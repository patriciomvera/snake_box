import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3309881) (lf 286739) (lf 286739)) (lf 7315234859) (lf 118210990497987) (lf 7181492323)) (node (node (lf 47832447049751) (lf 105565196386356) (lf 47832447049751) (lf 47832447049751)) (lf 34638441930775) (lf 15906480325) (lf 68727060930667)) (node (node (lf 6241361941) (lf 139652204838996) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 48384350765126) (lf 9445818464107209818288)) (node (lf 29140078338083) (lf 105015911309471) (lf 53332555816989) (lf 141304224555201))) (node (node (node (lf 147339658756124) (lf 3178833) (lf 147339658756124) (lf 147339658756124)) (lf 15906349229) (lf 3837319124235667931144) (lf 130857454854310)) (node (node (lf 1253401) (lf 1490998) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 1695943) (lf 1135037413930401964)) (node (node (lf 2080595991) (lf 139652607492186) (lf 2080595991) (lf 2080595991)) (lf 35738221977629) (lf 66526426882073) (lf 2039929)) (node (lf 56628003266595) (lf 141300197744829) (lf 139103322218715) (lf 3326211))) (node (node (node (lf 5570224147) (lf 3187075) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 58829979623499) (lf 132506789404841)) (node (node (lf 101715631349897) (lf 131953878499386) (lf 101715631349897) (lf 101715631349897)) (lf 35737953443865) (lf 123709085573321) (lf 110621361574202983892762670)) (node (node (lf 35736342732825) (lf 138553901154406) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138605) (lf 123709622509721) (lf 8255266907)) (node (lf 3837174991453258285064) (lf 5570601027) (lf 15101288607) (lf 3195157))) (node (node (node (lf 86321931657363) (lf 138548666662936) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 5436448843) (lf 59930565173291)) (node (node (lf 120409073885339) (lf 123158724870216) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 5839151123) (lf 508967238281003088)) (node (lf 1008894837821505688) (lf 69823350956063) (lf 51133398278171) (lf 8523825214)) (node (lf 6789194545579406164104) (lf 117111478853827) (lf 1144037465285836958) (lf 3277089)))) (node (node (node (node (lf 1597587) (lf 3309887) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 127008023060679) (lf 7181459491)) (node (node (lf 87421443301523) (lf 1474612) (lf 87421443301523) (lf 87421443301523)) (lf 279253966913945622) (lf 5436465227) (lf 68727060930605)) (node (node (lf 12684861595) (lf 126458199326806) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 14430036119) (lf 1007667)) (node (lf 99517145063587) (lf 864796144299327646) (lf 68725718605901) (lf 141303419248833))) (node (node (node (lf 13691617436) (lf 3277149) (lf 13691617436) (lf 13691617436)) (lf 4228243499) (lf 119311039013063) (lf 130857387475110)) (node (node (lf 18143619751945) (lf 136351656640566) (lf 18143619751945) (lf 18143619751945)) (lf 66524279136309) (lf 53331750412365) (lf 69826572574827)) (node (node (lf 10805829783) (lf 131956428636256) (lf 10805829783) (lf 10805829783)) (lf 68723570810925) (lf 66526426865737) (lf 16712016089)) (node (lf 10847144912193109418018) (lf 106115557171377) (lf 121510733455517) (lf 3195149))) (node (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (lf 11216124835161333661736) (lf 12175328513094859710530) (lf 136905372803273)) (node (node (lf 7969822186296669536392) (lf 116561118134336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94298575369917379513745432) (lf 132505178579145) (lf 140203907735783)) (node (node (lf 10625756950164884652056) (lf 138554169589866) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 7084401006900703232156) (lf 123709622493385) (lf 68726792364093)) (node (lf 101716168335525) (lf 5570650179) (lf 17114603727) (lf 3162391))) (node (node (node (lf 99516339658901) (lf 102265856147496) (lf 99516339658901) (lf 99516339658901)) (lf 3959840787) (lf 6241787981) (lf 4501501009324950700074)) (node (node (lf 120409073868947) (lf 136352864600136) (lf 120409073868947) (lf 120409073868947)) (lf 136901614182553) (lf 48933972369429) (lf 132507192107185)) (node (lf 2617548835) (lf 69823216705583) (lf 549489738181591066) (lf 17114718399)) (node (lf 8560118009301034123400) (lf 116561655931074) (lf 53332555735073) (lf 3227941)))) (node (node (node (node (lf 145138219417609) (lf 3342661) (lf 145138219417609) (lf 145138219417609)) (lf 11611234469) (lf 963883583378350274) (lf 495453140528414790)) (node (node (lf 118208171548823) (lf 138550545711156) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091735) (lf 7449731143) (lf 132507057873069)) (node (node (lf 14832378013) (lf 138552827412566) (lf 14832378013) (lf 14832378013)) (lf 35738222026805) (lf 48934106603593) (lf 67076786634802)) (node (lf 98967590576290) (lf 1581121) (lf 53332555767837) (lf 9482761497348356702400))) (node (node (node (lf 1695903) (lf 3309923) (lf 1695903) (lf 1695903)) (lf 4058562945784431853606) (lf 128106595131529) (lf 66527500755017)) (node (node (lf 3246879176145877762056) (lf 109963645616186) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 66524279136297) (lf 62127843418185) (lf 69826572574799)) (node (node (lf 12819095707) (lf 1884262) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 53332287234073) (lf 1153058409375531192)) (node (lf 127005875298467) (lf 9445602264933595545776) (lf 123709890928797) (lf 3326221))) (node (node (node (lf 29138736029715) (lf 116558433779736) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 129207314784459) (lf 1117024664621465800)) (node (node (lf 50031738724379) (lf 126456722931776) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719529) (lf 1080987069898670284) (lf 131407411994831)) (node (node (lf 106113677910169) (lf 139654083887216) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808193998979228) (lf 123709622395033) (lf 17249050813)) (node (lf 128104984289447) (lf 111063963566275) (lf 14698602655) (lf 3326231))) (node (node (node (lf 954862087519248530) (lf 123156577386536) (lf 954862087519248530) (lf 954862087519248530)) (lf 270246767524986916) (lf 7315628109) (lf 130307900137643)) (node (node (lf 2214830107) (lf 119860995244116) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 396363501956268052) (lf 132507057856689)) (node (lf 6644097059) (lf 96111964126363120197550110) (lf 14832853147) (lf 141304359002305)) (node (lf 129204227498147) (lf 47833655337027) (lf 53332220182560) (lf 3309863)))) (node (node (node (node (lf 11275534473) (lf 3342663) (lf 11275534473) (lf 11275534473)) (lf 12685025453) (lf 48933703852103) (lf 131407277777095)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (lf 104465954168982) (lf 16040730831) (lf 139104396091565)) (node (node (lf 8117414157133615939732) (lf 128657491050586) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860085) (lf 66526963769431) (lf 2072789)) (node (lf 56627600613411) (lf 292768064666533920) (lf 68725718556701) (lf 3219847))) (node (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (lf 62126769446959) (lf 8560262138234951729288) (lf 62129453998121)) (node (node (lf 88520954929289) (lf 123157785346106) (lf 88520954929289) (lf 88520954929289)) (lf 66524816023605) (lf 12396716465226540220488) (lf 69826438324271)) (node (node (lf 1564831) (lf 2064508) (lf 1564831) (lf 1564831)) (lf 103916399665309) (lf 119311441764553) (lf 8389615675)) (node (lf 126456052375714) (lf 9445602263833815416992) (lf 9298167940976408625308) (lf 3260687))) (node (node (node (lf 46732801155093) (lf 126454038577176) (lf 46732801155093) (lf 46732801155093)) (lf 3691421747) (lf 129207314768067) (lf 1117024664621220008)) (node (node (lf 10404368998033204142098) (lf 138551351017536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297257) (lf 5704933443) (lf 1974385)) (node (lf 123705863938201) (lf 35738356211759) (lf 8265118743802991411352) (lf 2089087)) (node (lf 128104984289445) (lf 46734412161093) (lf 17114521759) (lf 3277083))) (node (node (node (lf 47830433718291) (lf 138549740404776) (lf 47830433718291) (lf 47830433718291)) (lf 270246767524872212) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 2214830101) (lf 128657088397396) (lf 2214830101) (lf 2214830101)) (lf 4501284810151336230938) (lf 14295802005) (lf 141303419314353)) (node (lf 11476983971) (lf 140200686117051) (lf 1810525) (lf 141304358904001)) (node (lf 128654404575394) (lf 56630687883331) (lf 15101206689) (lf 3178801))))) (node (node (node (node (node (lf 548883) (lf 3277117) (lf 548883) (lf 548883)) (lf 3288703013) (lf 127007083520195) (lf 6913024067)) (node (node (lf 10256632915856673923090) (lf 116560312827956) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 34638307680279) (lf 15906611405) (lf 68726792478797)) (node (node (lf 6241624093) (lf 119861129461846) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 48384350765078) (lf 9445818464106941382832)) (node (lf 29140078370853) (lf 140200551866551) (lf 51133398294605) (lf 141303956250849))) (node (node (node (lf 1417373) (lf 3211601) (lf 1417373) (lf 1417373)) (lf 8707709976289488486564) (lf 3837319128084159971336) (lf 1071984270166769830)) (node (node (lf 18143619768341) (lf 126456051843126) (lf 18143619768341) (lf 18143619768341)) (lf 35737953558581) (lf 16040714439) (lf 1135039063399170220)) (node (node (lf 4228112411) (lf 1835104) (lf 4228112411) (lf 4228112411)) (lf 68723839311925) (lf 53332287332425) (lf 17249018089)) (node (lf 56628540137507) (lf 141300197744825) (lf 123709890977949) (lf 3350935))) (node (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (lf 11215908654132681343016) (lf 58829979639883) (lf 136904835915977)) (node (node (lf 6789122479188201341064) (lf 138550948364346) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023593) (lf 132505178595529) (lf 132507192090855)) (node (node (lf 53330676293661) (lf 139653412798566) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 136903762043081) (lf 8255266875)) (node (lf 3837174995301750325256) (lf 6644342851) (lf 15101255887) (lf 3227925))) (node (node (node (lf 99516071190675) (lf 139648178307096) (lf 99516071190675) (lf 99516071190675)) (lf 3691405347) (lf 5167996997) (lf 59930564976683)) (node (node (lf 102815008776339) (lf 1638472) (lf 102815008776339) (lf 102815008776339)) (lf 106115288604825) (lf 6107586627) (lf 508967238281003056)) (node (lf 1008911880453079196) (lf 34638576148527) (lf 549489738181656650) (lf 8523726910)) (node (lf 8560118009301034123428) (lf 117111747289283) (lf 1144037465017401502) (lf 3293473)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (lf 7315234853) (lf 127007486173379) (lf 13060772241828601151522)) (node (node (lf 100615582834835) (lf 126455917625396) (lf 100615582834835) (lf 100615582834835)) (lf 252231819058266134) (lf 5436465223) (lf 13429734148749316948012)) (node (node (lf 14832345243) (lf 128657222615126) (lf 14832345243) (lf 14832345243)) (lf 103366643761306) (lf 118761685827734) (lf 811091)) (node (lf 99517413499043) (lf 1144019871287689374) (lf 68725718605853) (lf 9482770506747171700960))) (node (node (node (lf 385055) (lf 3342685) (lf 385055) (lf 385055)) (lf 4228243495) (lf 119310502125705) (lf 1908841)) (node (node (lf 3246879176145877778452) (lf 138550679928886) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 35737953558569) (lf 53331750412361) (lf 69826572574823)) (node (node (lf 12819112095) (lf 136354475212896) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 48933972287513) (lf 16712016057)) (node (lf 100616656707747) (lf 106115557171361) (lf 139103053766861) (lf 3244301))) (node (node (node (lf 10403111059) (lf 102264782405656) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 120410416455883) (lf 136905372803241)) (node (node (lf 7969822190145161576584) (lf 117660629778496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719541) (lf 132506252353741) (lf 132507192058063)) (node (node (lf 10625756967207516225564) (lf 139653681234026) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9298023808194401697964) (lf 123709622493337) (lf 68727664902236)) (node (lf 128104447402149) (lf 13356277955) (lf 17114603679) (lf 3211543))) (node (node (node (lf 117108525703317) (lf 105564391079976) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 7315529805) (lf 4501501008774590709802)) (node (node (lf 837756402579759250) (lf 138551887888456) (lf 837756402579759250) (lf 837756402579759250)) (lf 9150449853405433594024) (lf 51132995624981) (lf 141303419363561)) (node (lf 2885984291) (lf 69823216705567) (lf 4501419935184131276826) (lf 140754603065534)) (node (lf 8560118009301034107016) (lf 116561924366530) (lf 53332488683600) (lf 3309861)))) (node (node (node (node (lf 145140366901257) (lf 3162439) (lf 145140366901257) (lf 145140366901257)) (lf 12684992683) (lf 1035945575865442498) (lf 495453140528414758)) (node (node (lf 118209782161559) (lf 139650057355316) (lf 118209782161559) (lf 118209782161559)) (lf 101717107859607) (lf 14027448523) (lf 139104127639757)) (node (node (lf 12684861589) (lf 139652339056726) (lf 12684861589) (lf 12684861589)) (lf 68723839311931) (lf 66526426882133) (lf 2072825)) (node (lf 98967590600869) (lf 35738356260897) (lf 68725987057741) (lf 3162371))) (node (node (node (lf 1687710) (lf 3195245) (lf 1687710) (lf 1687710)) (lf 1450033) (lf 8560262142083443769540) (lf 66527500754985)) (node (node (lf 88520954929301) (lf 116560715481146) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136281) (lf 62128917192781) (lf 69826572574767)) (node (node (lf 1302683) (lf 1917034) (lf 1302683) (lf 1302683)) (lf 106115557187741) (lf 66526963769369) (lf 8523849851)) (node (lf 100066833784994) (lf 9445602264933595545760) (lf 139103322218701) (lf 3162383))) (node (node (node (lf 46732801122323) (lf 117657945423896) (lf 46732801122323) (lf 46732801122323)) (lf 105564995944616) (lf 120410416439491) (lf 1117024664621465768)) (node (node (lf 50031738740763) (lf 128655746220096) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719513) (lf 1080987069898670280) (lf 140203773485263)) (node (node (lf 123705863954585) (lf 138555109113976) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 136904298930329) (lf 16980484317)) (node (lf 128105521160359) (lf 1613893) (lf 17114554575) (lf 3162395))) (node (node (node (lf 954862087519273109) (lf 1376296) (lf 954862087519273109) (lf 954862087519273109)) (lf 270246767524986900) (lf 14027432139) (lf 131407411765419)) (node (node (lf 1946378261) (lf 123159530176596) (lf 1946378261) (lf 1946378261)) (lf 34638710399019) (lf 414379549934518292) (lf 141303419347121)) (node (lf 6644129827) (lf 96114251522628260181950494) (lf 121510733373595) (lf 141304358969585)) (node (lf 129205167038635) (lf 47834058006599) (lf 436899747296051232) (lf 3162411)))) (node (node (node (node (lf 13423018121) (lf 3195211) (lf 13423018121) (lf 13423018121)) (lf 15906250925) (lf 57729796874311) (lf 128108608413863)) (node (node (lf 963857191877664914) (lf 116560447045686) (lf 963857191877664914) (lf 963857191877664914)) (lf 101167352037526) (lf 13893198023) (lf 1135039063399416012)) (node (node (lf 1302559) (lf 131956025983066) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 53332287348761) (lf 2072757)) (node (lf 30239724216359) (lf 292768064398032928) (lf 105180088500219139439820828) (lf 3227907))) (node (node (node (lf 5570207763) (lf 3309935) (lf 5570207763) (lf 5570207763)) (lf 35737416605737) (lf 8560262142083443769480) (lf 66527500509225)) (node (node (lf 101715094462601) (lf 1523770) (lf 101715094462601) (lf 101715094462601)) (lf 31339638497305) (lf 12396716473473078771788) (lf 69826438291535)) (node (node (lf 1318945) (lf 2080894) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 119311441764505) (lf 8523833451)) (node (lf 1384489) (lf 1597507) (lf 15101288663) (lf 3293455))) (node (node (node (lf 46732801187861) (lf 128653061865496) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 981897982156300482) (lf 1925227)) (node (node (lf 102815008792731) (lf 139650862661696) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297241) (lf 5704933395) (lf 62129856946281)) (node (lf 123708011454621) (lf 35738356211743) (lf 9150593986187843240088) (lf 69827243663423)) (node (lf 101716705222793) (lf 1459208065542299714) (lf 1144037465285902542) (lf 3178785))) (node (node (node (lf 47832447000599) (lf 139649252048936) (lf 47832447000599) (lf 47832447000599)) (lf 12148056213) (lf 14027432133) (lf 129758144315562)) (node (node (lf 4093911069) (lf 131955623329876) (lf 4093911069) (lf 4093911069)) (lf 4501275802401721630746) (lf 990910679573102740) (lf 9445818464107210014928)) (node (lf 93469629776035) (lf 106115691372703) (lf 53332555817045) (lf 141304358772929)) (node (lf 1417261) (lf 56630687948871) (lf 123709890896033) (lf 3211569))))) (node (node (node (node (node (lf 141841429446674) (lf 3244351) (lf 141841429446674) (lf 141841429446674)) (lf 4094042157) (lf 118211393167559) (lf 6913024035)) (node (node (lf 10256777031044749778962) (lf 117659824472116) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 34638307581975) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 10805813403) (lf 123159664394326) (lf 10805813403) (lf 10805813403)) (lf 104466222637226) (lf 396364601467912214) (lf 9445818463007429755056)) (node (lf 1315075283132653602) (lf 140200551866527) (lf 68725718605909) (lf 141303956250817))) (node (node (node (lf 1679517) (lf 3342673) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 3837319128084159954952) (lf 127558852591782)) (node (node (lf 13745439023113) (lf 128655075131446) (lf 13745439023113) (lf 13745439023113)) (lf 31339772813353) (lf 1958095) (lf 1957999)) (node (node (lf 4228112407) (lf 126458870415456) (lf 4228112407) (lf 4228112407)) (lf 68723839311917) (lf 66526963769429) (lf 17249018073)) (node (lf 56628540203047) (lf 141300197744817) (lf 121510733455565) (lf 3178761))) (node (node (node (lf 3025491222364862709779) (lf 92369177608216) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11216124826914795126824) (lf 58829979607107) (lf 136904835915945)) (node (node (lf 7969714099905612644488) (lf 139650460008506) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023577) (lf 132506252353743) (lf 140203907735787)) (node (node (lf 53330676293657) (lf 131957099724906) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472877) (lf 119311441666201) (lf 8255135803)) (node (lf 3837174995301750308872) (lf 5033746499) (lf 17114603735) (lf 3277077))) (node (node (node (lf 117108257235091) (lf 98967321215016) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 7315497035) (lf 61030076801099)) (node (node (lf 120407194820755) (lf 126457259802696) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184553) (lf 6107586579) (lf 508967238012370992)) (node (lf 1008911880453079192) (lf 34638576148511) (lf 414381199000682522) (lf 69827176546366)) (node (lf 8560081976655523119240) (lf 117111747322053) (lf 1144034166482518174) (lf 3178789)))) (node (node (node (node (lf 13020446866) (lf 3178821) (lf 13020446866) (lf 13020446866)) (lf 7315365933) (lf 127008023044291) (lf 1892455)) (node (node (lf 118207768879251) (lf 128654940913716) (lf 118207768879251) (lf 118207768879251)) (lf 279253966913847318) (lf 7449747535) (lf 139104396091627)) (node (node (lf 10805813397) (lf 131955757547606) (lf 10805813397) (lf 10805813397)) (lf 104466155389082) (lf 1777753) (lf 811059)) (node (lf 99517413531813) (lf 1144019871287656606) (lf 53332555767885) (lf 9482770506747171569856))) (node (node (node (lf 647199) (lf 3318163) (lf 647199) (lf 647199)) (lf 7449468967) (lf 128107132035269) (lf 66528037642343)) (node (node (lf 3246879172297385738248) (lf 139650191573046) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 35737953558553) (lf 62128917192783) (lf 62129856897103)) (node (node (lf 1319071) (lf 138553498501216) (lf 1319071) (lf 1319071)) (lf 95507501207548606221221916) (lf 66526426865689) (lf 16711884985)) (node (lf 127004935774371) (lf 106115557105825) (lf 139103053766813) (lf 3260685))) (node (node (node (lf 84672462880915) (lf 105563317338136) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 129206509478091) (lf 132506789159081)) (node (node (lf 7969822190145161560200) (lf 123158187999296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974313) (lf 132506252353737) (lf 140203907735759)) (node (node (lf 88521357631641) (lf 136355548954736) (lf 88521357631641) (lf 88521357631641)) (lf 9298023808194401697948) (lf 119311307448473) (lf 68727664902204)) (node (lf 101716705222823) (lf 13624713411) (lf 14698602703) (lf 3227927))) (node (node (node (lf 117110136316053) (lf 116559507521576) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834773) (lf 6241755205) (lf 131407546245323)) (node (node (lf 981871590655615122) (lf 139651399532616) (lf 981871590655615122) (lf 981871590655615122)) (lf 9150418326558640242840) (lf 414379549934633028) (lf 141303419363537)) (node (lf 6644080675) (lf 69823216672815) (lf 549489187821797402) (lf 141304359002361)) (node (lf 10994736874783114616866) (lf 116561924391109) (lf 53332488683552) (lf 3162407)))) (node (node (node (node (lf 145140367032329) (lf 3211591) (lf 145140367032329) (lf 145140367032329)) (lf 15906218155) (lf 1646665) (lf 468430992672604198)) (node (node (lf 100615985488019) (lf 102266795671606) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 14027448519) (lf 139104127639725)) (node (node (lf 14832345237) (lf 123159932829786) (lf 14832345237) (lf 14832345237)) (lf 33539064504365) (lf 48934106603545) (lf 2040021)) (node (lf 1368103) (lf 35738356162593) (lf 68725987057693) (lf 3187075))) (node (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 7969930299079227113608) (lf 66528037642313)) (node (node (lf 84122774184073) (lf 117660227125306) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542185) (lf 62128917192777) (lf 69826438324327)) (node (node (lf 12819095703) (lf 1966192) (lf 12819095703) (lf 12819095703)) (lf 139101174472891) (lf 66526426767385) (lf 8389615723)) (node (lf 126455112851618) (lf 9445602264933595480224) (lf 139103322218653) (lf 3211535))) (node (node (node (lf 29139004497941) (lf 123155503644696) (lf 29139004497941) (lf 29139004497941)) (lf 131953275011240) (lf 129206509461699) (lf 1080992019110232232)) (node (node (lf 50031738707987) (lf 131954281152576) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184567) (lf 5839167571) (lf 1144046262788341966)) (node (node (lf 123708011454623) (lf 139654620758136) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244535) (lf 136903761928345) (lf 16980353213)) (node (lf 128104447402121) (lf 46734143692867) (lf 17114554527) (lf 3195163))) (node (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 252230719546621972) (lf 13758980293) (lf 130857723322570)) (node (node (lf 4093878299) (lf 1736788) (lf 4093878299) (lf 4093878299)) (lf 33539064487963) (lf 14564368581) (lf 132507057660081)) (node (lf 11208532131) (lf 106115691405495) (lf 14698504347) (lf 141304358969537)) (node (lf 129205167022243) (lf 56630151028807) (lf 15101305041) (lf 3244331)))) (node (node (node (node (lf 13423149193) (lf 3260747) (lf 13423149193) (lf 13423149193)) (lf 12684992677) (lf 44535120453641) (lf 131407143297191)) (node (node (lf 963870386419859607) (lf 117659958689846) (lf 963870386419859607) (lf 963870386419859607)) (lf 855785096552431766) (lf 1695947) (lf 1135039063399415980)) (node (node (lf 2214846487) (lf 136354072559706) (lf 2214846487) (lf 2214846487)) (lf 68723570860061) (lf 66526426882121) (lf 1745077)) (node (lf 56628003282983) (lf 292766964886405152) (lf 123709890978005) (lf 3260675))) (node (node (node (lf 1812127763) (lf 3342703) (lf 1812127763) (lf 1812127763)) (lf 62125695672361) (lf 8560262142083443753096) (lf 136905372803303)) (node (node (lf 88520954912905) (lf 126456320278586) (lf 88520954912905) (lf 88520954912905)) (lf 66524279119913) (lf 114912858317001) (lf 69826438291503)) (node (node (lf 53328528793625) (lf 128658296356966) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 123709622509769) (lf 8523833435)) (node (lf 26940786647049) (lf 4765294659) (lf 15101288655) (lf 3326223))) (node (node (node (lf 10182836931263069331474) (lf 131951596797976) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3557187619) (lf 1053955576194228418) (lf 61030211084363)) (node (node (lf 120407194837147) (lf 116561655005256) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703145) (lf 6107619411) (lf 62129856946257)) (node (lf 123708011454617) (lf 69823350956087) (lf 9150562459341049888920) (lf 8523825262)) (node (lf 128105521225897) (lf 1459212463857246274) (lf 1008926177661403294) (lf 3211553))) (node (node (node (lf 30238650327059) (lf 100067638165556) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163456660) (lf 15906513101) (lf 130857655943338)) (node (node (lf 6241394717) (lf 136353669906516) (lf 6241394717) (lf 6241394717)) (lf 4501284809600976371738) (lf 1761367) (lf 9445818464107210014896)) (node (lf 1351717) (lf 140200686117047) (lf 53332555817037) (lf 141304224686305)) (node (lf 3020251173) (lf 12027736546106405347394) (lf 123709622460577) (lf 3309873))))) (node (node (node (node (node (lf 1335443) (lf 3277119) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 127007486189767) (lf 7181459523)) (node (node (lf 10256777044239291965458) (lf 123157382692916) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 279253966913945638) (lf 1695823) (lf 68727060930637)) (node (node (lf 10537361557) (lf 1753174) (lf 10537361557) (lf 10537361557)) (lf 104466222637210) (lf 48384350666774) (lf 1007699)) (node (lf 1315079681447600162) (lf 140200551833759) (lf 51133398294557) (lf 141303956119745))) (node (node (node (lf 1679533) (lf 3195229) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 128106595147973) (lf 1071984270166769830)) (node (node (lf 31337759301641) (lf 131953610063926) (lf 31337759301641) (lf 31337759301641)) (lf 31339772813337) (lf 1712209) (lf 62129856929895)) (node (node (lf 10805829787) (lf 128657893703776) (lf 10805829787) (lf 10805829787)) (lf 68723839311901) (lf 53332287332377) (lf 17249018041)) (node (lf 10846928735012546469922) (lf 141300197744801) (lf 139103053766869) (lf 3178765))) (node (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (lf 11216124835161333678124) (lf 12175256455500821782594) (lf 128108608430249)) (node (node (lf 7969822190145161576596) (lf 109964048269376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279021593) (lf 123709085556937) (lf 132507192090831)) (node (node (lf 10625612834976808796184) (lf 136355146301546) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 139101174472861) (lf 136903762043033) (lf 2072701)) (node (lf 97318121824421) (lf 6644359235) (lf 15101255839) (lf 3326229))) (node (node (node (lf 99516339626131) (lf 100066832859176) (lf 99516339626131) (lf 99516339626131)) (lf 3959840803) (lf 5436448837) (lf 58830516477995)) (node (node (lf 120409073901723) (lf 131954818023496) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184537) (lf 1744981) (lf 508966138500743216)) (node (lf 1335331) (lf 69823216705591) (lf 549489738181656602) (lf 17249067199)) (node (lf 8560118005452542083208) (lf 112163609419970) (lf 1843297) (lf 3195173)))) (node (node (node (node (lf 40134926082057) (lf 3227973) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 127008023109831) (lf 61029808365639)) (node (node (lf 100615985504407) (lf 131953475846196) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091751) (lf 7449731147) (lf 132507057873101)) (node (node (lf 12684894365) (lf 136353804124246) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 53332287348821) (lf 679987)) (node (lf 94569275629730) (lf 1144019321196298398) (lf 68725987057749) (lf 9482770504547611443392))) (node (node (node (lf 148439304618014) (lf 3195235) (lf 148439304618014) (lf 148439304618014)) (lf 7449600047) (lf 128107668906181) (lf 62129454243881)) (node (node (lf 3246879176145877778440) (lf 105565599039546) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 66524816023607) (lf 53331750395977) (lf 62129856897071)) (node (node (lf 10671579287) (lf 139653010145376) (lf 10671579287) (lf 10671579287)) (lf 106115557187765) (lf 66526963769417) (lf 141303956185273)) (node (lf 127005875314855) (lf 7121298999747529801888) (lf 123709890928845) (lf 3293453))) (node (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 129206375243971) (lf 136904835670185)) (node (node (lf 1269787) (lf 1572928) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 1008921229322191048) (lf 140203773485287)) (node (node (lf 106113677910173) (lf 138554572243056) (lf 106113677910173) (lf 106113677910173)) (lf 9298010295745849426076) (lf 136904298930377) (lf 68727664771132)) (node (lf 97318121824393) (lf 13624729795) (lf 17114554583) (lf 3277079))) (node (node (node (lf 954848893111279762) (lf 117659019165736) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538661720085) (lf 7315497029) (lf 131407546245291)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (lf 9150449853405299277976) (lf 414379549934632980) (lf 141303419347177)) (node (lf 2886000675) (lf 69823216672799) (lf 14832853195) (lf 141304359002353)) (node (lf 102815948431523) (lf 1630279) (lf 53332488618016) (lf 3227943)))) (node (node (node (node (lf 110512261243017) (lf 3227975) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 44535120453701) (lf 495453140528185382)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 104465954168998) (lf 1712335) (lf 139104396091597)) (node (node (lf 14832607389) (lf 1785946) (lf 14832607389) (lf 14832607389)) (lf 33539064504349) (lf 53332287348809) (lf 2039989)) (node (lf 30239321546787) (lf 292768064666533936) (lf 68725718556749) (lf 3195139))) (node (node (node (lf 1812111379) (lf 3342701) (lf 1812111379) (lf 1812111379)) (lf 62125695688745) (lf 8560226109437932765320) (lf 66528037642281)) (node (node (lf 101715094462613) (lf 119859250413626) (lf 101715094462613) (lf 101715094462613)) (lf 35737953542169) (lf 12396644407632502292552) (lf 69826438324303)) (node (node (lf 1302679) (lf 2031736) (lf 1302679) (lf 1302679)) (lf 103916399665325) (lf 123709622509781) (lf 8389615707)) (node (lf 126456052383911) (lf 9445602264933327044768) (lf 9298154428528259072156) (lf 3244303))) (node (node (node (lf 46731190542357) (lf 1245208) (lf 46731190542357) (lf 46731190542357)) (lf 131954281685164) (lf 129207314800843) (lf 1117020816129196200)) (node (node (lf 10404224882845128286226) (lf 136352327729216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107875993) (lf 6107603027) (lf 1144045712696983758)) (node (node (lf 106113677893785) (lf 139654889193596) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956091) (lf 9150593986187843240136) (lf 1153060608667254972)) (node (lf 97318121808009) (lf 46734412128323) (lf 17114521807) (lf 3244315))) (node (node (node (lf 17044108140563) (lf 128654135607336) (lf 17044108140563) (lf 17044108140563)) (lf 270245118056103956) (lf 14832738507) (lf 130857723322538)) (node (node (lf 6241361947) (lf 126458065109076) (lf 6241361947) (lf 6241361947)) (lf 4501284810151336230954) (lf 14832804037) (lf 141303419314385)) (node (lf 11476967587) (lf 106115691405471) (lf 120960977551514) (lf 141304358904033)) (node (lf 102266125508770) (lf 56630687899719) (lf 15101304993) (lf 3309867)))) (node (node (node (node (lf 368669) (lf 3342667) (lf 368669) (lf 368669)) (lf 15906218149) (lf 3837319128084159971396) (lf 130857454854342)) (node (node (lf 963870386419851410) (lf 123157516910646) (lf 963870386419851410) (lf 963870386419851410)) (lf 104465886920854) (lf 16040714443) (lf 1080994218401956012)) (node (node (lf 4228128799) (lf 138553095848026) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 48934106505241) (lf 138555109834932)) (node (lf 56628540153895) (lf 106115691421873) (lf 123709890977997) (lf 3293443))) (node (node (node (lf 3422740499) (lf 3252619) (lf 3422740499) (lf 3422740499)) (lf 62126769446957) (lf 1663051) (lf 132506789404873)) (node (node (lf 101715094446217) (lf 128655343566906) (lf 101715094446217) (lf 101715094446217)) (lf 66524279119897) (lf 132505178595533) (lf 110620845065368920025317422)) (node (node (lf 53330676293663) (lf 131956831289446) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021021) (lf 136904298930391) (lf 8523833403)) (node (lf 3837174995301750325284) (lf 5033730115) (lf 17114603739) (lf 3178773))) (node (node (node (lf 10182981046451145187346) (lf 136349643374616) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3557187603) (lf 1679437) (lf 59930565173323)) (node (node (lf 102814874558611) (lf 117661166649416) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703129) (lf 5839151171) (lf 62129856716849)) (node (lf 864779649745649816) (lf 69823350956079) (lf 1794139) (lf 69827176546366)) (node (lf 128104984289417) (lf 112713432342723) (lf 1144037465285902494) (lf 3244321))) (node (node (node (lf 47832446984211) (lf 102266661453876) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 14832738501) (lf 1941613)) (node (node (lf 4093878293) (lf 138552693194836) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 47834326425623) (lf 8892402629997261095088)) (node (lf 29139809902627) (lf 140200686117023) (lf 68725987057755) (lf 141304224686273)) (node (lf 4094009387) (lf 113812943986883) (lf 9445746396616225063072) (lf 3178809))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23f4487850f1255 0x1494289890492b3 0x23bc28c88f292b7 0x248a4acc95912b6) (w 0x24d24adc9070a32 0x257649b89310c5a 0x257e28c851d11c1 0x257c482852f11bd)) (q (w 0x225c161886692bf 0x258e049850a92c3 0x19d24b2c2d70195 0x1ed40174967879a) (w 0x1e5c42187b492d3 0x6944b5c005005e 0x114c1e841a38346 0x25be191874c92db))) (q (q (w 0xc1a4b8c3670ebd 0x1a4c0144973865e 0x21043d349758d2a 0x25de00280210f26) (w 0x116433d497980b6 0x1e4e3c9800492f7 0x1ea24bec79500a6 0x25fe01087998f32)) (q (w 0x210c3ee49818f6a 0x260e01081490f52 0xa2369c6d30065 0x19dc33e822108f2) (w 0xcfc19e8028930b 0x262619f8974930f 0xca4c5c5ab0051 0x263e2ea898d8ba6)))) (q (q (q (w 0xf6a3b4c769060d 0xbc3d98795101a 0x264e0cf82869323 0x68a4cac07b0511) (w 0x15da0d1c08100fe 0x1b0c33e499788f2 0x266e36580329333 0xca4cec1f50cf9)) (q (w 0xd04014499f8946 0x96c18c82709343 0x14e629c850a9347 0x269626e83fb0a01) (w 0x205e3db883f102d 0x14e24d3c4090c49 0x20fc3f749a98812 0x26ae2bf874e8fdf))) (q (q (w 0xa24d6c6ab0ebd 0x9441dc49af868a 0x26ce16582989363 0x1daa4dac37912e5) (w 0xc4c3a749b78d92 0x26ee26a84f09373 0xeda19dc33b060d 0x1ac43ae49bd84a2)) (q (w 0x1404248875c937f 0x270e19a83069383 0x1f4a3eac8430fa9 0x1a6401447d39082) (w 0x1236246875c938b 0x1adc3b249c78be2 0x272e204861e9393 0x18824e6c383060d))))) (q (q (q (q (w 0xdd414c49cf835e 0x274e1be89b293a3 0x1c124e2c6971389 0x1aec3ae49d58d2e) (w 0x2766074830c93af 0x159a4edc70f09e1 0x12d42f849dd89ba 0x278618c82f893bf)) (q (w 0x1e8e01787a30f79 0x201a3dec2dd1361 0xdc4403c7b91072 0xd743b049b1805e) (w 0x27960ca862093c7 0x1d824f3c35d0ebd 0x6c414d49e986ce 0x27b6365861e93d7))) (q (q (w 0x278a4f7c4050a15 0x9441d849f18e7a 0x27d636486fa93e7 0x187a29dc53b0a15) (w 0x57406549f7880e 0x124c38149f985c6 0x16b44c549fb893e 0x27f600780b09317)) (q (w 0x18e443949ff8576 0xfaa31cc93511c6 0x6cc3124a0188fe 0x281604c80329407) (w 0xa5a4f6c40f13d9 0xd1c4d74a0785a2 0x28260d781e8935f 0xd2e1a680230695)))) (q (q (q (w 0xd361e6847507d5 0x1afc3dd882d1075 0x164139483b805e 0x2836191874e9417) (w 0xed2507c3f70a01 0x1e4a508c353061e 0x16427747938f2a 0x82509c4d50f2b)) (q (w 0x1644dd47a78f4e 0x285602a82729377 0x50c4c0c981005d 0x1e5e4218796942f) (w 0x286626c84db12ed 0x286e03d83550511 0xee250ec4df0f25 0x1ad43094a1f8596))) (q (q (w 0x288e25a86e69443 0x15da512c6b50c21 0x6c43124a2788ba 0x28ae0d886289453) (w 0x17c2516c6a50eb9 0x13542774a2f827a 0x28ce354875c9463 0x1bfa51ac4d509d9)) (q (w 0x9043714a378d4a 0x28ee03d85029473 0x32a51ec1450bd9 0x14b43ca4a3f8126) (w 0x24c16980ca9483 0x291625a85ea9487 0x67c3094a478a46 0x292e02c82749493)))))) (q (q (q (q (q (w 0xba526c5271479 0x1cec5194817902e 0x29462998a3c949f 0x9c2529c3930bd9) (w 0x14bc2f54a5584b2 0x1b5433a4a57896a 0x26e639c89b894b3 0x296e39c83190e9d)) (q (w 0x1d2a52ec4dd1475 0x141252fc7350d02 0x1edc0174a6187ee 0x298e14286168f6f) (w 0x1d7a532c6ab0eb9 0x13745074a6786ae 0x29ae352875e94d3 0x1d72522c5171489))) (q (q (w 0xb8c1d74a6d8e7a 0x1b7e36f839a94df 0x1d7a538c2d10771 0xd4c1da4a738e76) (w 0x29de399874a94eb 0x1d7253cc2410dcd 0x11c04f4a7b8e66 0x9c253ec0cb019a)) (q (w 0x20e43e74a7f84b6 0x2a0601780830f72 0x1eca22ec3cd08b9 0x176401947b39082) (w 0x96c12c88949507 0x2a1e26b8710950b 0xa62544c47d099d 0x28d2545c37b011e)))) (q (q (q (w 0x4e41c54a8d8a1e 0x940138348951f 0x17c424585008693 0x2a4e2bd8a509523) (w 0x16ce2d985b50051 0x1d822dac70904e1 0x3ec2f64a9586de 0x2a662ca874f152f)) (q (w 0xa7a54dc3f70a0d 0xd5c44b4a9d8362 0x2a864b8875f153f 0x2a8e130836705f1) (w 0xa5a503c1af140d 0x21044094aa5835e 0xbc3d987f89027 0x1a6c013869c8ff3))) (q (q (w 0x1a7633f86768d37 0xc3418281091309 0x1e242668702930b 0x2aa63858504954f) (w 0xca555c4dd11e1 0x11541e84aad826e 0x2aa65548610955f 0x2ac6093810502c1)) (q (w 0xca559c1750321 0x7d41824ab5894a 0x2ae62a1850a956f 0x1d2a55dc12d02c1) (w 0xc1255ec7370afe 0x5c0614abf82f2 0x2b0e0bb81909583 0x1a9428383ef0c45))))) (q (q (q (q (w 0x2b163878a3a8c47 0x1fea407c83f101d 0x1e6612180210f32 0xba3cbc7970009) (w 0x1ccc3a64807900e 0x2b260d68190958f 0x96403d82a70515 0x2b3609683b69597)) (q (w 0x2b3e37e847d0e05 0x23c22fec5fd0e09 0x1a043a64ad18afe 0x3256ac73515a7) (w 0x137428040e381c6 0x8441687ae95af 0x2b6607183068f5f 0x9ca56dc3cf0821))) (q (q (w 0xcac1394add8202 0x8b41434adf80aa 0x164c0104ae1845e 0x1d343a5832b0652) (w 0x2b96195874e95c7 0xef41ee4ae78b2a 0x9c21eec423084a 0xfdc5544ae98416)) (q (w 0x1ece3d9802e9553 0xc12575c1010e9d 0x1a440144aed83e6 0x7cc0144aef8d1e) (w 0x2bce363803295e3 0xc1a57ac4dd11dd 0x49c1834af78266 0x1a14341802095f3)))) (q (q (q (w 0x1ed442187a915c6 0x1ccc57386b7005e 0x1ed608283b28f53 0xc1a571c1550065) (w 0x19c42bb4afb81ce 0x2bfe57183b295fb 0x2652580c0170199 0x1b4433a4b03854e)) (q (w 0x12643824b0588ae 0x125c3814b078dfa 0x55c1dc4b09894a 0x2c3622b86749617) (w 0x7ac0f4821f1565 0x2c3e20786289567 0x10d2588c1750371 0x5c0654b13897a))) (q (q (w 0x2c5e0138350962b 0xe6258cc1170b72 0x95a58dc145056e 0x148451d4b1d841e) (w 0x117623a845c963f 0x1d7a561c2111585 0x1ccc4b74b218e66 0x25c639f89709647)) (q (w 0x27a2592c2d31515 0x147454d4b278e7e 0x1e6e3cd80049537 0x123cec79d0009) (w 0x1e84002479f8f3e 0x1e863d68020800b 0x823d5c7ab0041 0x1ee401740218f62))))))) (q (q (q (q (q (q (w 0xbe3dd802e8f5b 0x182a3d8c8310c15 0x21043e4460b905e 0x1eee42087ec8f73) (w 0x1f023e4c8410fe5 0x210c3f347c19086 0x1fb6421881a8fcf 0x20ca3f9c843104d)) (q (w 0x210c305481b9086 0x1f0e41f87c28c17 0x1fa23e6c83f0f99 0x20fc3cd47e9907e) (w 0x207641c881c8f37 0x1e823cec8390f39 0x20e43d647a19072 0x1f8e41687e28f5b))) (q (q (w 0xba3cfc82d0f3d 0x202c3e3402f905a 0x1f4640587d08f8f 0x82002c80b0009) (w 0xdd44e140219016 0xd5415589929017 0xb041ce42ab84c2 0x85433e42c1828a)) (q (w 0x11641e848278cea 0x19d441386a2905b 0x20c627f828a905f 0x3aa419c7110c2a) (w 0x146c42f4839804a 0x20ba41fc92b121e 0x214a420c3cd07c6 0x19da421c5190a66)))) (q (q (q (w 0x95410d8b29841e 0x1cdc39c88b69657 0x24142908854965b 0x15fc48b48439086) (w 0x14cc42b4b2f9246 0x1a044994b319246 0x2cd631b89369667 0x10d241fc843107d)) (q (w 0x14c4474484387ca 0x213a59bc92b10be 0x215259cc8e10a66 0x2cdc59c852f0a6a) (w 0x1ce439988c4966f 0x1bac37786749673 0x177c01885da9677 0x177e25286d48bb7))) (q (q (w 0x2252599cb331269 0x3aa59ec8af13c6 0x293c4524b3f8266 0x2a7a5a0c9e9114e) (w 0x225a54fc76113d2 0x2cf25a1c35706ce 0x18045104a9f953e 0x1cdc39a89189443)) (q (w 0x27609b809c967b 0x2d16250849d07a1 0x2d1e39c8735117d 0x7da5a4c63f0c3d) (w 0x2d2e24e867d104e 0x19da5a6caef0ce9 0x7125a7c1f515de 0x21125a8c2c7001e))))) (q (q (q (q (w 0x21225a9c2b30562 0x2d4e5a98867058e 0x26025aac07b0a0d 0x26125abc4b3095a) (w 0xc4c1cb498583ea 0x128421d4b5986aa 0x175c5414b5b892e 0x2d7613082869507)) (q (w 0x22da54fc73f153d 0x233a5afc73f0e7a 0x2d8e3b08b6186ae 0x2d9643582bd1101) (w 0x2d9416182b910c9 0x271c2c6898096cb 0x13742814b678bda 0x25a43f6844896d3))) (q (q (w 0x21cc15e888896d7 0x2dbe3ea896896db 0x51c5b8c7a10fc1 0x2dd63e687b696e7) (w 0x204c3c9860507f9 0x24e25bbc3db101a 0xd1c4ba4b798e26 0xf407880d696f7)) (q (w 0x2dbc06b40f1823a 0x2df612d871096df 0x14c20b846716ed 0xf1c24584ef09da) (w 0xf6c002881096ef 0x248c287890696ff 0x205c1fe4b8191ea 0x2e0e1b4875d0922)))) (q (q (q (w 0x26025c2c0d512ed 0x2e261b58b8786d2 0x133a11bc2370dc9 0x128c2084b8b892a) (w 0x2e3e1b38288971b 0x2e4612082b5072d 0x2e4e287851711b9 0x2e4c479851111c1)) (q (w 0x1743e388109727 0x67c51047c787b6 0x2e5e409880c972b 0x7140e181690351) (w 0x2e660c182708353 0x24c14c4b9b862a 0xe5a5cfc2d3173b 0x4dc2f04ba18482))) (q (q (w 0x2e8e4d489cb094a 0x15f4257c4af0bd5 0x2e9e2718710974b 0x18ec4714ba98c0e) (w 0x128459285e09757 0x2ebe1ab8760975b 0x1e52272c4e50f35 0x136c3c94bb18a4e)) (q (w 0x1c4c49b4bb389b2 0x15ec26b8bb0976b 0x5fc0c18a18976f 0x2ee635589709433) (w 0x2e6a5ddcbb51271 0x2ef615e8b9b84b6 0x2efe2c8858d12fd 0x187a5e0c6a912e1)))))) (q (q (q (q (q (w 0x123c5c34bc38d86 0x1d843ae80d308c6 0x135c27685670ac6 0x2f1624e845c970f) (w 0x2f1e4998a4f1269 0x23d25e4c2bd126d 0x3c2124bcb8e32 0x19a4232866a884b)) (q (w 0x2f3e00781c2979b 0x24e25e8c12d0769 0x1cfc49d4bd39796 0x2f5e3f4818497ab) (w 0xc5c5ecc05b04e5 0x13542814bdb84b6 0x2f7e0f8867697bb 0x2f8649a86a91265))) (q (q (w 0x2efc5f1c48d0bd5 0x2f963ed87dd0f66 0xa245708b750109 0x13641eb84ec97cf) (w 0x136c02984ee87af 0x2efc1eb879b17d3 0x1ecc3db89690f4e 0x2fae1e1871087af)) (q (w 0x1ec21ebc52507ad 0x1ebc38884f10786 0x1adc2f5858d1432 0x1641eb848d13ae) (w 0xda45b38be5028e 0x2f6c3ae876106d6 0x5fc0c189370a4a 0x2d9a3d8c39104b6)))) (q (q (q (w 0x28662928be5028e 0x2d9e49889a711c5 0x1d841b583691431 0x2f6c5cd827500b2) (w 0xe4443987b1126e 0x1ec6389825b16c6 0x142a50cc40f0065 0xca5b1c5450812)) (q (w 0x1c4c5e44be58b9a 0x24c5b147b18f62 0x1ec63d8887297db 0x2fbe46d83551159) (w 0x2c6a5f8c4d51225 0x1ec449d4b1b8622 0x2f923d8cbd317aa 0x5e40fb4bd5964a))) (q (q (w 0x136426d879697e7 0x1ec63d8893897eb 0x248a5fbc46d09e1 0x102431447b18f62) (w 0x2fee31f89ca97f3 0x296a3d8c7b11111 0x7b417d4bfd8b1e 0x1f4c3e4860701b2)) (q (w 0x1e9c3d5879b0e22 0x11c40bf805309d6 0x2ef453f8bdb04e6 0x96c18c8a5b0e9a) (w 0x2ff44914bff857a 0x1e9a601c7b11803 0x51c5484c058fa6 0x301e08f85ec9523))))) (q (q (q (q (w 0x362604cb9b12fd 0x9cc3d080370fb2 0x140a605c25b1736 0x25da606c4e1007a) (w 0x1ea43ae4c0f82fe 0x1ebc17d87f703da 0x29fc5cd8c0b02fe 0xda41b5825b0632)) (q (w 0x157c52d859315ce 0x1ebc41a868a9817 0x304e33081ec9823 0x12342c98b730be1) (w 0x1c5447a4c1597c6 0x2ce45e48c0a982f 0x1c12605c7b105e2 0x30544b44c19849e))) (q (q (w 0x13842814c1592fe 0x305c6054c1b806a 0x1040414c039806 0x12ba605c5070a02) (w 0x300c43944af8b26 0x30765eb87aa9807 0xbc459c8c030ec1 0x2e6c0104c038f62)) (q (w 0x20ae238859b1056 0x307e2cd87a11051 0x1d342388b9b15be 0x308612d831914b6) (w 0x2ba601cc031245 0x24ea611c125023e 0xf406c4c039806 0x1ecc3ed403d8242)))) (q (q (q (w 0x15fc52d4121828e 0x238c5f68930984b 0x309e42b88a1120e 0x1ec4614cc25122d) (w 0x2b423d8c9231806 0x11cc2674ad18b1e 0xc6c23589809807 0x1d3c3a585eb17c6)) (q (w 0x30ae3b0836906d6 0x2222616c0e50019 0x9845c747b18f62 0x12342488422971f) (w 0xdac1b48968985f 0x8de35982369863 0xc6c3a6820105ed 0x30d625080329867))) (q (q (w 0xaf45ed4c3786f6 0x182e001860a9873 0x285612d83171429 0x25a261dc17f04e9) (w 0xc5c56e4c3d977e 0x67c5ae431784b6 0x310630f8930987f 0x137c38883c70a01)) (q (w 0x30ba03cc0790f2e 0x17b2617c63b001e 0x482621c5f108d2 0x15da622c5ed17c6) (w 0x11242b64c478266 0x312e1f0800c9893 0xca626c0d10acd 0x31463148c4f8da2)))))))) (q (q (q (q (q (q (q (w 0x27fc0578051010d 0xd9c4ca4c53801e 0x291407e85f098ab 0x2dc262bc517096a) (w 0x17ac08e81470966 0x16046264b718bda 0x31663e481ec989b 0x21ca62dc52511e9)) (q (w 0xc445c84c5d857a 0x302262fc3571723 0xff2604c2bb142a 0x13542804c61878e) (w 0x3196355893098c7 0x1a243714c67926a 0x137c2804c69847a 0x31b615d8a0a98d7))) (q (q (w 0x70a609c1731825 0xd40424c6f844e 0x1e4c1f88c0a98e3 0xfc46354c738f72) (w 0x31d626b84ec87e3 0x31de259846f0dc1 0x24c1bd8c350a75 0xf3423a83e698f3)) (q (w 0x18140cc861298f7 0x31f61bd80328333 0xc6c35f86850e99 0x1cfc3d18b89107a) (w 0x3235fc36906d6 0x1a243a64097812e 0x1e9a640c31b18ff 0x1d3a641ca99095e)))) (q (q (q (w 0x1d2a642c595063a 0x32143d385930d0e 0x1c2c2804c879902 0xc445d046118c22) (w 0xaf415a88d68623 0x1c440b881c09913 0x108c03c84ff02fe 0x52c25880af18a6)) (q (w 0x3c29a8a151812 0x1e631b82bd04b6 0xfbc27fc6590c3d 0x23ac4a9851d1816) (w 0xda41b587ad0f9e 0x150451f4c539282 0x5741698c531222 0x1f3c3f0807910c2))) (q (q (w 0x1aac35887ad12d2 0xdac1b488ab0d4a 0x179c3b089e90eba 0x254c1c8801d0e7e) (w 0x2352629c8eb129e 0x1e2645c73f175e 0x30c43d687cf0fc2 0x1d741b583690d62)) (q (w 0x2ebc463876113d2 0xd5c18840798e7e 0x1f8628e8c0a8623 0x232c646c5c71431) (w 0x1f3c27f83ef0fc2 0x1aac35888d10f5a 0x1d741b583690d4a 0x231c03c876113d2))))) (q (q (q (q (w 0x179c645831111ae 0x13b203ccc890e7e 0x2e2227fc3d90b06 0x16450984d517ee) (w 0x28545cd852111ea 0x182c38848c78576 0x5fc0558bf5010e 0x1f343ed82750296)) (q (w 0x1edc3d980590a5a 0x1c6446388f51862 0xdac1b486ab0d62 0x1d844f4875d149e) (w 0x1cfc12d85e7142a 0x1ec449b82bb0722 0x14041e38b828c17 0xdac26a85130e22))) (q (q (w 0x23d4613873f0ec2 0x27a43ae86ab0e32 0x231e20a873f04b6 0x354068858312ed) (w 0x20924f4c56d0ac6 0x24da5c1c4b70042 0x24d449c860b118e 0x231e30087108c17)) (q (w 0x7140e08225048d 0x2fde2338b888383 0x112009c7a50025 0x135c12d805301aa) (w 0x3561a285b2808b 0x32246458311119d 0x150452143118c16 0xf6420f460b82ba)))) (q (q (q (w 0x14a45c483ef0962 0x23d45ed88e31882 0x1c645de82bd0c6e 0x1a9435586b10cb2) (w 0x24dc39f87610eba 0x57416983b29487 0x3226359875e97b7 0x314a645c73f06d2)) (q (w 0xc443d889351486 0x1e63d8831100f2 0x171c188c5c30065 0x1e603c88729487) (w 0x314e52786ab1279 0x2de403c4c8f8eba 0xf3c24d841080f3 0xfdc1f986be9923))) (q (q (w 0x14043ae81010b12 0x137439f851d14b6 0x16242c58b888d7f 0x16642cb8b889927) (w 0xc5c3438b88992b 0xc6439f8a5b0e9a 0x2e1a64bc6b11736 0x2ef461c8bff0b0a)) (q (w 0x2e1e1b4836b0e7e 0x2f2439f8c970eb9 0x1e439f89350ec2 0x305c4df8c949793) (w 0x24d439f8c8114b6 0x1e45e4873f0ec2 0x5b60b6818480f3 0x7b25e4c3fd0a09)))))) (q (q (q (q (q (w 0x2f720fec16b03fa 0x1e44394bff8a26 0x21c0a580aa992b 0xeca64bc7cb0fba) (w 0x1bd42ff4c9982ba 0x93c38046f5876a 0x327626b85669937 0x1d5c4e2815b0de9)) (q (w 0x290442b46f58efa 0x93c26b83b105a6 0x15e42d085b3122e 0x1df446788a10dea) (w 0x1bd61b3835706a6 0x284c2778bf5192d 0x325e02c852d17d2 0x30c42368bf509e1))) (q (q (w 0x1bd449c4c9f9712 0x22845ed88568deb 0x132c2ff4bdb919e 0x26bc0ae85b31943) (w 0x1df44678857068a 0xaf41878a0b06ae 0x133400e4ca384b6 0x45c08985ff019a)) (q (w 0xb4c1db8219069e 0x21843c48ca582ba 0x282c65188ab11b2 0xbc415e86f5061e) (w 0xd5c1b3835304b6 0x32543d88bd3126e 0x24cc35b875c8deb 0x15e464f87570d1a)))) (q (q (q (w 0x16413a817f192e 0x2ef45e58c3917b6 0x1cfc12d85e7057a 0xd5c1b3836b06a6) (w 0x2f4e49b877d0a1a 0x108c210848d17ed 0x91c0d44bf78e7e 0xbc3f787fd0353)) (q (w 0x2fdc1fb83f30f6e 0x23ac488863b001e 0xd9c1b585490a6e 0x2fde286835706d2) (w 0x1e9a5e9cbd31271 0x117c471890718e6 0x215c4d785510a82 0x30e402c8053119e))) (q (q (w 0x9c4139817f1796 0xdac12d82bd177a 0xc3c286835706ce 0x28545fb4c39926e) (w 0x2ef415e854b10c2 0x30c03a8bdc97ef 0x574169801d1222 0x282c43085510a82)) (q (w 0x9cc0278bf711fe 0x22ac46c8953057a 0x14345e9830f1872 0x1b6412d87b10dea) (w 0x2de41ab8367192a 0x30846178c928deb 0x243a5e9c75d14b6 0x210a5fbc5350a3e))))) (q (q (q (q (w 0x93c421c029186a 0x5543ae86a50e02 0x15e433f85ff02b6 0x1cfc2668a5b0e9a) (w 0x2f4a61cc7890632 0x2e6c49b88e30a6a 0x28415d80191872 0x2f6c5cdc73f0bce)) (q (w 0x32543d887890e3e 0x1d1c1ab836706a6 0x2f4e1ab88cf0dea 0x308261cc6c30c41) (w 0x24dc47189070d7e 0x23d42a4853704e6 0x1cfc12d85e70576 0x152c47a4c218632))) (q (q (w 0x1ec45e98c2110ae 0x2f4e37a8c950db2 0x31ce18c825b18d9 0x31cc467878917b5) (w 0xd9c1a98c950f62 0x2f4e5e986f506ae 0x23d264bc15d0199 0x32543d88c731736)) (q (w 0x1bd43a38bd30696 0x329442b4b9b85e2 0xd9c1a988a11736 0x1d1c5e9834b0f12) (w 0x32543d882f10dea 0x15442a488508697 0x20ac35f88529737 0x179c428884f0a6e)))) (q (q (q (w 0xaf418b825b04e6 0x296c39f83190e9a 0x1afc41545379736 0x15042a588ef11ba) (w 0x1d342f38b9b0a6e 0x96c18c82730e7e 0x308415e8a5b062e 0xd2c49b850d170e)) (q (w 0x1bd464a86d90f62 0x14412f82728697 0x6bc16c81e68a6f 0xa24115828a8d7f) (w 0x20ae18c82728deb 0x9c20afc12d02bd 0x5041ce4b878e1a 0x18dc3724141864e))) (q (q (w 0x84c18646378482 0x14545094b9b860e 0x2f4e28d8b549427 0x104a610c4cd0bfd) (w 0x133421d4c9f8796 0x329607085769947 0xfe61fc83fb12d5 0x1a821fdc6490879)) (q (w 0x1e6a653c0250046 0x67c301828b00fe 0x32ae09681629953 0x28ea656c49d0aed) (w 0x19d2657c50f09aa 0x13545074cb18d1a 0x32d628a8a3a9967 0x1aac3714cb789aa))))))) (q (q (q (q (q (q (w 0x32ee09a80c29973 0x2fea65ec7331419 0x1cfc5334cbf8d86 0x33061ae828694cf) (w 0x330e1b68ae10ebd 0x17ca662c3190e99 0x28c2663c6e5072a 0x28c2664c10301fe)) (q (w 0x33241cc80fd01f2 0x119c2348a349997 0x333e2898a30999b 0x1d82668c2bf1415) (w 0xc12669c73f06d6 0xcd41824cd5865e 0x20ae02c882a99af 0x2b2643c739190d))) (q (q (w 0x200c1964015802a 0x204281432d8f42 0x111e1df84469007 0x1d2a64bc553192d) (w 0x1dfc4f94cd98b2e 0x336e067830693e7 0x1cf43b0856706a6 0xa2c0ca862299bb)) (q (w 0x337e1948c7e8c47 0x1eca670c1f90609 0x6cc3104ce38d6e 0x1e14324873099cb) (w 0x33a61918a0a99cf 0x1402675c6a914e5 0xc845ec4ced87e6 0x303e0c18c0e97b3)))) (q (q (q (w 0x2832677c323072d 0x50c1cc4cf18e6e 0xe5a190c32119e7 0x80e18f82710406) (w 0x13ba5ccc31f1731 0x1d3a67ac4d70b0a 0x231a67bc5850e6e 0x8941cb4cf98e6a)) (q (w 0xdf43b542258456 0x5741d74cfb8ef2 0x24c4e84cfd85a6 0x47c3b04cff85a6) (w 0x340e25286749a03 0x341630186050f35 0x28d235fc6450d7d 0x1cf43b04d078b1e))) (q (q (w 0x342e1b089809a13 0x42686c3830ed5 0x123425d40118f4a 0x2ae0a280aa9a1f) (w 0x1bfa688c4c50df5 0x29ca689c4a70466 0x1be43c54a738d6a 0x1d3a68ac3b3075e)) (q (w 0xdca68bc3270b16 0x19044e74373900e 0x3466097809a900f 0x1daa68dc76f0ed5) (w 0x192c3984d1d8d9e 0x348604c82989a3f 0x2a92691c54f19cd 0x1d8a692c2d106ea))))) (q (q (q (q (w 0xaa452a4d2786c2 0x34a608480ea94ab 0x34ae08b810b0611 0x2602635c3bd18d5) (w 0x1d143884d2d847e 0x242461f88b49a5f 0x50c2c885ec987f 0x12cc2c685ea9a63)) (q (w 0x96415182869a67 0x112440e87d89a6b 0x34de2878d30903b 0x17fa69cc46f1821) (w 0x260269dc4cd0f12 0x17ac2f684ab01f6 0x3dc5b744ab895e 0x2dbe2b685630246))) (q (q (w 0x139269ec10501d9 0x45c01444e389c6 0xc743d344e58906 0x34fe3a5874f0d0e) (w 0x20f26a0c2271911 0xce4014483d8f46 0x7d433d4339866e 0x1be004806e9a87)) (q (w 0x22fa6a2c1b50535 0x351e44a88c5172a 0x1bf2418c70f1061 0x327c21e4d4984a2) (w 0x1c1c3ae4c9f8876 0x1d8a6a5cced0d62 0x30ea6a6c36d0d66 0x2afc0d94c3b84ba)))) (q (q (q (w 0x354607485769a9f 0x283a6a9c58f14bd 0x163c53b4d558a3a 0x9e42da8aea9aaf) (w 0x3a41854aeb8656 0xa7c0e982989ab3 0x357610383969ab7 0x276a6afc13d0bd9)) (q (w 0x276e15f8a0b00b2 0x18a430f81d30cb1 0x26561ae899483a7 0x1d326b0c325072d) (w 0x2c826b1c7390626 0xc9463f4d658d7a 0x10fc33f867498ff 0x35a62b1874b1acf))) (q (q (w 0xa32696c2391a59 0xf642764d6b855e 0x81c1ce4d6d8b2e 0x1d3a6b7c3250e9a) (w 0x35ce1938d718b32 0x1d846bac1250a05 0x35e60808c1e9aef 0x1b926bdc0fd0731)) (q (w 0x143c5ee4d7d8d66 0x11c423585f29aff 0x81c106839c9b03 0x36161e583ea9b07) (w 0x1b02581c2591605 0x2c1f546c1907a 0x361e1bc876a907b 0x9126c4c6c50ef2)))))) (q (q (q (q (q (w 0x89e1cc839d044e 0xb842a6806d1601 0x362e0038070848b 0x19da6c6c1ab052d) (w 0x5dc0c74d8f83ea 0x364e28c8b689b23 0x36561048205037d 0x33126cbc35d1a69)) (q (w 0x1ccc4f14cc58e72 0x366e00480ea9b33 0xa6a6cec70b09dd 0x35f26cfc093059e) (w 0x97c02f4d7d9a82 0x368e2bf85ea9b43 0x285a255cd010955 0xd9c5ae4a17827e))) (q (q (w 0x23fc6bf89109b4b 0x34660258d189b4f 0x10f24fbc9f70065 0x304a6d4c439092a) (w 0x1b3c3144c138402 0x2a8e39f8aa29b57 0x28926d6c73d13ad 0x18ec5a84a258c02)) (q (w 0x2d2e2528b4a96a3 0x31325d4c7411751 0x1ce46404c4d8e8a 0x321639c8c849903) (w 0x33a25ccc2b51731 0x1cfc5d74ce9856e 0x2a8639f8aa09b5f 0x20aa54fc2f1153d)))) (q (q (q (w 0x1cfc5a0482b84b6 0x36c63ac87b09683 0x3252619c7391865 0x1d6403c4c9584d6) (w 0x276e29689da80f3 0x27a21a5c1bb0695 0x1ccc60a49e989ae 0x26561568994982b)) (q (w 0x32526d8c26b1b61 0x6ec03c4c958eb2 0xd2e135834a80f3 0x27a25bbc70b16ed) (w 0x2b443a549e98e8a 0x36d600b81ea9b67 0x267a6dbc3870065 0x19d45994db9826a))) (q (q (w 0x11ec1f54dbb8cfe 0x104c6dec4390876 0x36fe17383b28827 0xd426e0c4d50e21) (w 0x5c06443518226 0x5960b18165021a 0x2ae02c82b70155 0x1346249847309a1)) (q (w 0x2b4447985851229 0x370e02580ea95a3 0x17aa6e2c0230b71 0x98443e4dc78a1e) (w 0x1c5c4444dc990fe 0x19242a784329b97 0x8bc247883a9b9b 0x373e3b0875d0ac6))))) (q (q (q (q (w 0x187a6e8c5bd0065 0x318a6e9c139186a 0x6b40f34dd58a1e 0x376610782529baf) (w 0x4dc6edc1390531 0x326efc2d51bbb 0x124c6014de18112 0x76e0ed80188927)) (q (w 0x16ca601c9af0ead 0xee26f1c7531936 0x19343824de5849e 0x8940b78c589bcf) (w 0x11c407b86810f4e 0x32045ae82f905ee 0xc4c13089b91ac6 0x1e246a4416f8e72))) (q (q (w 0x27be04989ee98b3 0xc2a6f4c1390065 0x161453b4deb81c2 0x370e0978dc29bdb) (w 0x7e24d3c647134d 0x116a22ac00b08aa 0x347a6f7c49b079e 0x19ea68fc2e50f0a)) (q (w 0x1cf448f4df183ee 0x1cdc4904df38e66 0x1d8a6f9cdf312ae 0x16942bb4df586ba) (w 0x37e628b8a0e9bef 0x16be2d785b10051 0x1c1f580270321 0x4e457b45b18012)))) (q (q (q (w 0x18946dc862095ef 0x25d433b4db98536 0x36de2eb8db69bf7 0x37f6110821f04f9) (w 0x24920b7c2af02dd 0x272492c89f033e 0xd7446a4dff8a12 0x175401948d592a2)) (q (w 0x14de15b85369c03 0x642701c2d71739 0x14745304e05843a 0x16a42d2802894c3) (w 0x28fe16b8a3e8b53 0x381e48f8d0912ad 0x18fc36584070c4d 0x7cc07080289c13))) (q (q (w 0x24da705c305060e 0x8341964e0d9b96 0x21cc31989309c1f 0x157c59689aa9c23) (w 0x384e57986749357 0x357270ac30303ed 0xb0c4654d5d841a 0xdd414b4e1790de)) (q (w 0xccc19880289c33 0x4e42e480329c37 0xd540b74e1d8ed6 0xd5600c843482df) (w 0x1d8270fc6cd0065 0x1ecc69f4e218e8a 0xdac64087451926 0x1d146458e21137e))))))))) (q (q (q (q (q (q (q (q (w 0x18845c686249927 0x57e0af85fe971b 0x2fca710c33d15d9 0x1ccc3b04e23904e) (w 0x67c6cf88a09c4b 0xd0c4d04e27832a 0x15ae2c2856a9343 0x163c3a78a530ec1)) (q (w 0xa6a529c5190e66 0x387c3b54e29835e 0x144c26a85049c3f 0x38ae1bf876a8a0b) (w 0x338a716c2d313a1 0x63c13e4ce38d72 0x38c624a84109c5f 0x38a2719c3bb0891))) (q (q (w 0xb345524e35859a 0x38e63f487aa9c6f 0x1c0c37d821b04a5 0x38f62528de89c77) (w 0xb443208db9140d 0xdd41834e3f835e 0x390e1688e289c83 0xa7a722c37b1431)) (q (w 0xca723c09906f6 0x14a44274e498702 0x1ff41134e4b8a5a 0x39363e980d6844f) (w 0x21ca727c2950c51 0x84c0fc4bab9756 0x3946099830d15ee 0x1daa340c6811471)))) (q (q (q (w 0xd3421b4e538ef2 0x2e861618ba09cab 0x9f2068c0d11709 0x1b3c4e54b85831a) (w 0x9a613487109caf 0x396626e85190a01 0xf426ebc1891bad 0x11742bb4e5b88e6)) (q (w 0x19040f44e5d995a 0x11fc2ff4e5f84a2 0x1e246504e6188f6 0x94013834e9943) (w 0x4bc025809e9cc7 0xa42288b4c9ccb 0x39a62e880329ccf 0x383a735c20d1301))) (q (q (w 0x11a460f4e6d88d6 0x39be19f802888d3 0x24ca738c71907d5 0x163c4664e738e6a) (w 0x25bc3a588c91ceb 0x248a73bcb331ce6 0x13544834e798b1e 0x39ec73c84ec9cf7)) (q (w 0x39ee49c88f512b2 0x33442b89bb120d 0x22243c783a70746 0x39ec38d875700e2) (w 0x16f417f895911ea 0x10c400385770b9a 0xd341f48025085e 0x174c00583d307d6))))) (q (q (q (q (w 0x39f63548a7a8747 0x24da73fce251275 0xd4c73f4e8192b6 0x1c642e989391cff) (w 0x163c27643a38746 0x23f46a9892a9d07 0x252a6a9c94d128e 0x24e2742c7330e6a)) (q (w 0xdd43898dcb1cee 0x244a0dbc17b036e 0x39de49789010a1e 0xc0c0db87170325) (w 0x6de2de8d430aee 0x3a1e49986011261 0x24ec4998a211261 0x193c0db4a21832a))) (q (q (w 0xd341f480270c86 0x6de1d1800b07d6 0x323e49a8c8f1275 0x6de1d18715036d) (w 0xe8e129878d0e01 0x3a14744c7611275 0x1c6c746c9391d17 0x174c510817b0326)) (q (w 0x350c1a985770606 0xfa4013863f0c9a 0x2c31583eb069a 0x3a0c4974193836e) (w 0x24c20dbc9571202 0x24e2181c9330d6a 0x1cec4a44a218e66 0xd4c3b04e838e66)))) (q (q (q (w 0x3a4649d8e831d1f 0x1c6424e8d430ba6 0xfdc51241938326 0x24cc483893111c6) (w 0x940758576944b 0xd34003800b07d6 0x23d2749c1930062 0x3a563a58e799cf2)) (q (w 0x3a5e45a84d51165 0x22ea492c92510e1 0x3a6649c8b33198a 0x32b24f0c25b13c1) (w 0x1c1f3802501d6 0x3a6e01881930016 0x23a448785171255 0x41c075495f92be))) (q (q (w 0x3a763d888ba820f 0xa6a74fcdb11175 0x6ac1688b010136 0x17342de893b1d3e) (w 0x41c082871d1112 0xe2c0038cad01d6 0x3a6c2178031071e 0x64e0c98e930ba6)) (q (w 0x1c02656cd6311b5 0x3a0c4ab4e938f12 0x2ce439f88c29d37 0x3a6e7428e9a9d3f) (w 0x24ec4988a731265 0xbfe17f85769d43 0x24e2750c3531d41 0x56c0144ea39666)))))) (q (q (q (q (q (w 0x3a9e12088ce9d4b 0x22220c5c18b0445 0x3aae4678ea98646 0xfa20c9c1931bd1) (w 0xfb2756c4270796 0x20e2757c42d08f6 0x20e61f483ed0012 0x1d32758c5251245)) (q (w 0x2ccc74a4eb39666 0x354c4a94e959272 0x230c3a189489aa7 0x1240834b47968e) (w 0x4246cd83ea8093 0x41e3ab871b0692 0xd2646287431295 0xd2439f873b117d))) (q (q (w 0x252e1a98e888693 0x4e44c64d9b8692 0x3a4275bcd9b1d6b 0x3a40064eb99d6a) (w 0x241275ec5771d77 0xbfc3ab4ebf8a46 0x3b0639d893285ff 0xd4c49d8ec38ec2)) (q (w 0xd3475c82ff0ece 0x3a6444442ff9d6e 0x4c44c647678e3a 0x3a7274cce911cba) (w 0xaa44504eb78e3a 0x11c0064eb99112 0x22b41548892808f 0x3b161658e9c9127)))) (q (q (q (w 0xbfe17f87191d31 0x3a5c45a8b1f1095 0x3b1e64a88849d33 0x30fe44e8c3f10dd) (w 0x3b2628e851311b9 0x351e45e8d4710d1 0x21e26aac4d51aa9 0x25244558941172a)) (q (w 0xcc24e8d509d97 0x228415988569d9b 0x3b465a580329d9f 0x3b4e0c982ff0272) (w 0xd3476ace3d0ce9 0x31ec76a4ed785fe 0x3b3417f81931896 0x64e76b81391da6))) (q (q (w 0xbfe751874b1271 0x13b2625cea30e95 0x254c769c4d50a26 0x3a2276ac8ff1222) (w 0x3ad61a98b471d6a 0x3b5e4838a3511e9 0x173c3898ed992b2 0x3ad46cd85a10af2)) (q (w 0x24e26cdc19307a6 0x18a47434eb58e9a 0x3b76026800c9db7 0x366e0c984f71b35) (w 0x3b7e45d89b9119d 0x3b8618c83131101 0x3b8e09a81311db9 0x13dc500800b1da1))))) (q (q (q (q (w 0x366e6cd81930272 0x3b46296851310a5 0x1ec44598e9709d9 0x1ec4254ee592b2) (w 0xc41c74ee7916a 0x240464a88829dd3 0x168c01448839166 0x3bb63d888c49dd7)) (q (w 0x3bbe2b785df0ce9 0x1b52353c6a71471 0x7cc33b867b08ae 0x13dc50081929473) (w 0x2c0c4304ef18326 0x3bce48888911156 0xf9a77ace9b05fd 0xe144c64ef78c9a))) (q (q (w 0x3a4457989669df3 0x366c7788ef90272 0x18fc77c8ea09d23 0x366c0c9847f07da) (w 0x3bee0f9867a9df3 0x64c748898b1df2 0x366e77883cd1b36 0x366e6cd84f70325)) (q (w 0x23d44838ed3126d 0x24ea77cc5cf1d23 0x3be477a4efd8ebe 0x64c6cd857907a6) (w 0x16845f28ed89df3 0x15e41e981391df2 0x38f44b34ed98326 0x169c4c68ef49df3)))) (q (q (q (w 0x64c2bc8d9b1db2 0x366e7788ef90272 0x3b6623f84f707d5 0xfb4321898d1d41) (w 0x4e46cd819308fe 0x64c27b8ef11df2 0x24fc35a89448327 0x169c500494598a6)) (q (w 0x314e1e98e7a8b4f 0x366e461835711b1 0x22ea5b0cb611175 0x22aa750c8a106ce) (w 0x3a32778c8c306ce 0xc0c3ae4ef99d42 0x3a8675087609dff 0x24ac42f852711f9))) (q (q (w 0x2d843b0492b9662 0x24ec1a48ea09e03 0x3adc3208efe9d43 0x3c0e1a483e91276) (w 0x6d41d18ec50539 0x1c28585e3094a 0x9c59f8dc30266 0xfac1a68577004a)) (q (w 0x19347508eb71402 0x10bc213842d0c7e 0x109e4c781931e06 0x16f4781c5c10065) (w 0x3c1e77c893a9e0b 0x3c26429851d109d 0x3a32213cf05084d 0x1c641f44f0b96c2))))))) (q (q (q (q (q (q (w 0x4cc0244f0d884e 0x3c3e38d8e9c8093 0x109c786898f0c9a 0x22ec55188a09e23) (w 0x3c4e1b3889a9547 0xeac14c8aa31275 0x17fc3ab8107061e 0x33c0998f110efa)) (q (w 0xd3401285771b86 0x10bc216871907d6 0x64c21385a71e1a 0x2a146e44107931e) (w 0x109e39c88ba8757 0x19d2542cbdf0019 0x2a8e63d86570d86 0xa26e4c0490aed))) (q (q (w 0x2ce43ae4f0d950a 0x3c463d888c3118a 0x2bcc33a84570065 0x3740728f0c9e2b) (w 0x13454283a281cb 0x114407281370b82 0x170478840e5988e 0x1c7427c80e50d4a)) (q (w 0x10b478a8c47069a 0x3964c781071546 0x2cfc1d1c0071be1 0x9401384750aee) (w 0x3b6408380e51dee 0x34ec64d8ea481cb 0xc6417d4a858f12 0x22ec54287b09547)))) (q (q (q (w 0x3bdc27a871d085a 0x19d4228834d18f6 0x2bcc072898f020e 0x55469d442d820e) (w 0x3bdc2178eb709eb 0x311c228834d18f6 0x3944c78107085a 0xd7444a40e59db2)) (q (w 0x311c709442d915e 0x169c0838719069a 0x39e449c40e581ca 0x2a162df8e94820f) (w 0x3ad2752ced111e9 0x26cc44f4eb59d46 0x358c2c78367119a 0x256445d8ed71d12))) (q (q (w 0x24ec49c8ea3168e 0x1d9c5424ed191ea 0x142c7684a85968e 0x9421785771b86) (w 0xfa41a68ead0e3e 0x2d1e76c83d307d6 0x2d1a768cf0b1275 0x64c7828a850ece)) (q (w 0x311c019476781ca 0x2a165828a01069a 0x2a1475b8b051c01 0x2d1e3b380e50ca6) (w 0xf9c6fb81330065 0x191c5828a8518f6 0x24d40b788ce87cf 0x1d3a0b7c8bb1142))))) (q (q (q (q (w 0x1cfc5324427884e 0x230c4a7894112ae 0x24ec74f875c950b 0x22f459388a29c03) (w 0x229c59388c09d6f 0x3c3675b86ab1def 0x178a700ce011276 0x263c5f285df161a)) (q (w 0x3943b38b4707ce 0x2c366d788ba8bbf 0x3802780cf011275 0x2f7c33b8bf3053e) (w 0x38060fb867697bf 0x84c10783b51e01 0x2a1459c878b0cee 0x4b436a8bdf1c02))) (q (q (w 0x263c2ef8031026e 0x3940c98b4707ce 0x25c445043e78ece 0x1b5649d85df9176) (w 0x1d9e15482bf1091 0xf9a4b8c6a50da9 0xf9e1f385c11ba2 0xf9c1f486471e1d)) (q (w 0x2a161f38719131a 0x1d725a3ccb710bd 0xd246474bdf928a 0x394542898d1c03) (w 0x2a165a088ba81cb 0x37440724b419276 0x15dc1d180ea81cb 0xfac1a68025004e)))) (q (q (q (w 0x3941f387190b4e 0x3ae74c889481cb 0x22b443184d5163d 0x3ac54f89131202) (w 0x23f45a388a881d7 0x3ae07583a3921e 0x39c25a3c07f07f1 0xc4623845d08a2)) (q (w 0x3961f385a701ca 0x21ca1f3c7431265 0x39c637185a79d4e 0xec41da82e31561) (w 0x24142c788ee9d33 0x226450788a29d4f 0x1ed608487b49e03 0x7b2551c7391545))) (q (q (w 0x7b617d82f90452 0x243c47e851510bd 0x26ec42a4ea59d4a 0x26ee4798905110e) (w 0x81e37282070dc1 0x21664848a3b10b1 0x3c3e17b812301b1 0x11762bb85d308b9)) (q (w 0xed22e9c4571a05 0x1d720eecd1503ba 0x2fc44804f0d9e1a 0x22ca0dbc1b717e3) (w 0x3c4646188b90b1e 0x325f7cbef1189 0x32544464f158096 0x3254447488d917e)))))) (q (q (q (q (q (w 0x341c47c4f179182 0x341e4a4890b124e 0x3c245fb852111bd 0xa5c05b829e97ef) (w 0x3c5c519888c816f 0x2442519c3491dda 0xca784c8ff1da6 0x28344574f19811e)) (q (w 0x21fe3a78ee110fe 0x24a2770cb390e9d 0x244278dc94f0b1e 0x3afc4774f1d9d4e) (w 0x24e25c9cb9311be 0x16fc0834ebf8b1e 0x24e439c887e820f 0x41e08387171176))) (q (q (w 0xec41da82e702c1 0x1c5c73185d504aa 0x192432781070eea 0xfac1f48025004e) (w 0x1c540c980e50b7e 0x1c4c072410781ca 0x21fe38a83e88b7f 0x16fc0834f1f8c86)) (q (w 0x1cbc16d815e820f 0x236c15588ac8b7f 0x1cbe462894310f6 0x1a02790c5d314b1) (w 0x230445788bf0d56 0x1a0643488bd118a 0x219444082ab10f9 0x1cbc3408c951116)))) (q (q (q (w 0x222c5dc887c8557 0x392340cc95111e 0x370c2bb472f8e2e 0x16fe2df88658532) (w 0x16fc49d82ab1d95 0x41c0c98f210c56 0x941a68eaf1402 0x193c324842f07d6)) (q (w 0x1cbc07283e90c86 0x16fe16a88648557 0x16fc49d86811175 0x280408381930556) (w 0x19241f58025069a 0x3941f486430c9e 0x193c3978e9d0e5e 0x41e08380e507d2))) (q (q (w 0x22ec155cc951111 0x39438a81068b7f 0x2422072c0e50e26 0x24ea083c8f70a26) (w 0x1cbe74d86819dfe 0x39ea432ce9b1d29 0xf4c38d8f050b9e 0x346a1872f10d3)) (q (w 0x39438d834d1aa2 0x346a188649103 0x220431f8f0510d2 0x3941a68d510e36) (w 0x1cd417f486587d2 0x21a649c89331cf2 0x2192440c58f11f1 0x233a432ca010e2e))))) (q (q (q (q (w 0x22fe45088af86ba 0xc32432c71d10c9 0xc8c5694a0183ea 0x2ee678d88fa95a7) (w 0x2346468835d1145 0x228246ac8d5114d 0x7bc0bd4dc384b2 0x1cec4578e889d2b)) (q (w 0x216a757c93b1142 0x964757894719a2 0xbac06688891142 0x2afc187833502c6) (w 0x129473d86291456 0xcc47a85cd0b7a 0x311c038898d001a 0x10bc21886471aa2))) (q (q (w 0xfa41a68ead004a 0x21940c983d307d6 0x3a6c75a416381ca 0x7bc182830f067a) (w 0x38432c83e50052 0x129431441ef9cba 0x6b401982eb8942 0x3a44c6800d03de)) (q (w 0x64c0b18e5d01ce 0x1ecc641416381ca 0x1d3434288e31246 0x257c1b7836d1272) (w 0x2afc18789331142 0x128424382eb1456 0x24e20f7c5bd0b9a 0x1ae444489230f52)))) (q (q (q (w 0x24ec0f78e8890cb 0x3401986cb1d36 0x311c6a88193131e 0x3940b1863f18f6) (w 0x58c31f83e90e32 0x4dc27c804c82c7 0x3a46a88ecd069a 0xc32074c0e5001a)) (q (w 0x7d40f7c03301ce 0x64c0b18b0501d2 0x1cec3ae40e981ca 0x23d44ed885682c7) (w 0x399444480c50746 0x1174073898c8747 0x16f473d43e981ca 0x184c49e445d8b9a))) (q (q (w 0x1d8c5ee873b050a 0x251474389070eba 0x13e674d8efe850b 0x24ec4a3cec11dfd) (w 0x3a607483e91aa3 0x19ea1f4c1370099 0x3b3272ec5770602 0xa4089800d07d2)) (q (w 0x15d4500830d03e6 0x15d418341139cba 0x350c2ba8a0087d3 0x64c1f480e48aeb) (w 0x39407485751d7a 0x11d408943e98326 0x3940c983e91cba 0x1c541a640e981d2)))))))) (q (q (q (q (q (q (q (w 0x3942ba8ebd01d2 0x192443f41138326 0x3a6c647434d81d2 0x44c78f834d07d3) (w 0x2924439434d81d2 0x26341a645759142 0x44e0898bc5188e 0x44a1a6c73b1275)) (q (w 0xca074c0e90e26 0x21fe62381138ba6 0x234e46989e31149 0x21fc3974bc58d6a) (w 0x1c02647c0e9079a 0x1c7a756c497094a 0x3ad60148eaf87c6 0x23d275ece790e9d))) (q (q (w 0xca765c8e30a52 0x83c1824eff9d5a 0x3c7e0198ead1e37 0xf8c73d4eb59d6a) (w 0x16f475682190052 0x3ad401983d30b9a 0x15dc62380e10326 0x7e273dc0e9079a)) (q (w 0x3ad6182800b1e3e 0x3c7e01982531d59 0x258415782b110d5 0xcdc1978f1e92c3) (w 0x323c3208e7b1d6a 0xf3443f8c470326 0x1c741f6433781d2 0x39ee29488e0991f)))) (q (q (q (w 0x238c4838d5511e9 0x10740d44d559262 0x1eec2f885070ff6 0x47c0928a9512fe) (w 0xaf42578a991906 0x241c491888910ca 0x21cc499893911c6 0xe4449b875d045e)) (q (w 0x3a3449d878d12be 0x7ec01985cd0b7a 0x1b647578e9b0052 0x278c45047bb8c1a) (w 0x7e24afc8cf10cb 0x1eec1828c8f004e 0x38400581930c56 0x1eee39786410c7e))) (q (q (w 0x386c647cdd10f19 0x3a3675783cd188e 0x1eec746832f191d 0x21fc6238577066e) (w 0xfa219bc0e9079a 0xcdc07483cd10fe 0x2ee4769890c87d3 0x293c46a47bb91f6)) (q (w 0x3a62469c76111a6 0x323e1258dd10f16 0xcc46981af05d5 0x3a6c0c98c8f1276) (w 0xf8c01483e10cb2 0xc3c3a643e381c2 0x24e47518e9b07c6 0xf8c22e803287c7))))) (q (q (q (q (w 0x311c19b83e907a6 0x3a41e6887f0aee 0x3a41e68c47131a 0xf3443f8d50866f) (w 0xfa631f83e381d2 0x241c6ad807517fd 0x194c31582851142 0x26ec5df8814850b)) (q (w 0x1d42808e2d07fa 0x6cc4838bff09aa 0xa1430686470c52 0x3b5c3c7893b126e) (w 0x16f44ac83e911ea 0xcc24384a50b9a 0x7ec19e84150eae 0x64c1e9802907da))) (q (q (w 0x311c1e583bb0016 0xcdc38c871b10fe 0x3a41e6857701c2 0xcd43a88f1e850b) (w 0x64c1f1864119c2 0xcdc43f8c470016 0x3a41428027079a 0xf346238dd0867b)) (q (w 0x7541d143bb81d2 0x178c2ab82eb035e 0x1c45f286590ca2 0xeec0708cab0012) (w 0xcf4670830f066a 0xf4c142802707be 0x21fc623800b0326 0x15dc19b87190e36)))) (q (q (q (w 0x311c4c680e9079a 0x22320eac0e9079a 0x3c1a142cf17149e 0x195c12883af05a2) (w 0x24ec7628ef8866f 0xcde68a83370c82 0x193474e82cb1d41 0xcde6e88d15066e)) (q (w 0x34a459f81051da2 0x311c43f85770012 0x64c07481d5079a 0x37443c581dc867b) (w 0x2a14165827c83bb 0x7740c7893b050a 0x4140118d290016 0xcf47688009167e))) (q (q (w 0x21fc6e48c470326 0x3a41e6857703aa 0x3a41e68c47131a 0x237429788f2820b) (w 0x18fc1a4868083bb 0x191c51942858ede 0x20e41428dd11c02 0x1c6c4c68c470aee)) (q (w 0x21fc69487570e32 0x7540828577188e 0x41607483cd0012 0x24ea0eacbc50eb9) (w 0x14ac42b42858eba 0x1cba19ec8e311ea 0xf3443f8c47131a 0x1c4c082863d01d2)))))) (q (q (q (q (q (w 0x2f1c49d4349820a 0x222456988ce8747 0x2f7a1f1c9351266 0x1aa449a43e99d36) (w 0x1a06440892688bb 0x1cbe44f858f1135 0x21fc082871510d1 0xeec07483cd0692)) (q (w 0x223473e8f1681d3 0x173473443499dda 0x24e438b83488777 0xf3638a83ec8693) (w 0x3a6082871301d1 0xfac2b88b9b0b51 0x3a40c980e508fe 0x41627b80e881cb))) (q (q (w 0x262c0db8a7b1da9 0x25642ea857903e6 0x6d414f80ea836f 0x10bc218864d018a) (w 0x1c6c1da83ed00e2 0x37c40118b3b0d86 0xf4c38d8ee481d7 0x29641f686470af2)) (q (w 0x84c10785b901d6 0x4140db8df10046 0xcc2ea8137025a 0x174c3528f050776) (w 0x64c1e9896712f6 0x24074856f08fe 0x3a42072c0e50016 0x3a42bc83d30b76)))) (q (q (q (w 0x41462980eb820a 0xc1c19b8f0a836f 0x6dc2e785d11276 0x44407285710326) (w 0x41407585b9022e 0x341a088c0e908fe 0x354c78487bb14be 0x173c77a41b792b2)) (q (w 0xf4c0758111036e 0x41407280e90af2 0x15e41e98ed681cb 0x3942d0810512b2) (w 0xf32072c3bb01d2 0x394074847f0c92 0x7e4695834881d7 0x193c32180231dde))) (q (q (w 0xfac1f685b90016 0x11fc0c98f05020a 0x1c4c07580e501d2 0xc22072c98f01ca) (w 0x11fc1f640e99c36 0x4165a18bee81d7 0xa2088ccbd1111 0x7e418541939936)) (q (w 0x7742928e7a836f 0x84e0138dc483bb 0x1d3c2f681fb0955 0x1d7411785790b52) (w 0xca43a743378ec2 0xf362888a0e8693 0x10be22b86c70ce9 0x2982218c59f1dd5))))) (q (q (q (q (w 0x2afc74a44ab89aa 0x10c40ee44f78662 0x85418244318b52 0x19c418545118662) (w 0x16a670d8e408adf 0xc741798bcd1711 0x119c25d42f38636 0x31ba210c4210846)) (q (w 0xb1c42344bb833a 0x96c17b45b9857a 0x209421045cf8632 0x298c55444218f46) (w 0x322e9c51d07ee 0x165c3d347518116 0xb1442247bb8b32 0x31f414c42c58586))) (q (q (w 0x214429a88dc9073 0x1d44d948459c96 0x21a635a8162908f 0x1d3a440c3350ead) (w 0x342a446c5991992 0x99c1b848d39ae6 0xa0c01783f91012 0x1354092803f0a02)) (q (w 0x20265ff85131b82 0x17c2493c2111b21 0x25a425c89679a02 0x25ee010897f104a) (w 0x35824ddc32b1ae1 0x11442424a338476 0xc9c6bd874e94b3 0x167e2cf848494c3)))) (q (q (q (w 0x1d3a531c68f08a2 0x10140194aa9864e 0x1a3c0728a6295a7 0x64e577819294c7) (w 0x2cee2f888210971 0x360c13c80590291 0x22242cb868b0306 0xc3c19c8ac70e9e)) (q (w 0x1ecc40d87db1c16 0x1d841a9836112d2 0x22ec35d86bd1ae6 0x196c1618baf0eba) (w 0x183c2804b3f8e66 0x241c28684d51012 0x168c0ad85bb1a76 0x1d8435286bd0326))) (q (q (w 0x1334531875d13ae 0x298c59f88cf0f12 0x21cc36c85e7099a 0x11ac4bd41938e66) (w 0x275c2f5820d0d7a 0x2a646ab874f0eba 0x64c4918e790a4a 0x1b6447a89390e66)) (q (w 0x64e4a38657082a 0x168e7058e211cdd 0x1212404c7b11171 0x1a3422884c90b56) (w 0xd4c2d18b6092f7 0x1c6c7058e9c94c7 0x1d841a98a63135e 0x382c2178de894c7))))))) (q (q (q (q (q (q (w 0x22ec217c9870d1a 0x25ec7828a630e7e 0x195c0c9868d01ca 0x320c9c931128e) (w 0x1694242406580ca 0x1a3c22884c907ca 0x298e70d8e0a92f7 0x2cfe3b0835312f6)) (q (w 0x64a0c5c1f10315 0xb046d041f18e3a 0x60c11d8b9904f2 0x1f0440d85930d16) (w 0x25a44b78323197a 0x1d8435e88cf06c2 0x2b9c3ae8b3f13ae 0x22243d882bd1176))) (q (q (w 0x3c14399892303e2 0x196c32b86d91272 0x24c40c984e7128e 0x10bc74e41f190e6) (w 0x25ec0f88f050e36 0x64e32b89470326 0x28ba0f8c3770065 0x25fc41289690972)) (q (w 0xd7c46942c18042 0x234e68085ee885f 0x350a0c9c193126d 0x5741dc497b88a2) (w 0x2bcc7494a2f85c6 0x1ef22fdc1550bf6 0x26841d84b3f8f12 0x2d0e12882dd0f12)))) (q (q (q (w 0x307c01780fd044d 0x241a113ca0d06c2 0x23d42948cb30776 0x24c432688e3175f) (w 0x89a5e2c9370326 0x2bba113c7330646 0x2f360728c7b194a 0x3a625f2c71d1789)) (q (w 0x121433c83010dee 0x1bde34784511bee 0x89e46682b9044d 0xd840928a9b1195) (w 0x1ccc1138c830f66 0x94437b8a62844f 0x9d416688888def 0x228405280a7053a))) (q (q (w 0x6540d181691816 0x1edc30a879b0f9e 0x1c2c38784e10f5a 0x1af41a981250842) (w 0x1d844eb8a0f07e2 0xfdc54d80750c22 0x179c2dd89070a3a 0x24e439988e31262)) (q (w 0xae45748b22814b 0x233c113870f0646 0xeec48386f71bf2 0x157c5e68be51112) (w 0x12bc4eb84e70376 0x1d7435e86a5066e 0x14bc3b083531262 0x1b645e280a51246))))) (q (q (q (q (w 0x18ac0c9864d11c6 0x268a053c9390e66 0x1c7442b8889057e 0x68e16888bb173a) (w 0x2224387803d1545 0x241c38e8df91536 0x2b1c10582010346 0x2e2445087d50636)) (q (w 0x22ec5b08b271862 0x275c2578353014e 0x248c2978a990ec2 0x238c49c8733014a) (w 0x1b64315855f1262 0x24dc5e281930c9a 0x261c3ab403d89f2 0x238c38c8bae814b))) (q (q (w 0xf40c9864d1262 0x21a4499403d926e 0xb740c681e0814f 0x1a641a287568327) (w 0x89e26a889a8347 0x2f4214ec1f1060d 0x9a43c943378272 0xf449d42699766)) (q (w 0x24e43558a7a807b 0xfc601e8931126a 0x215a27cc59314ed 0x1c7447a46998a5a) (w 0x268e53289308def 0x24ea574c733126a 0x131c52c43f187e2 0x262c34a8a3894b3)))) (q (q (q (w 0x38457e8dea8d2b 0x2bf622889869473 0x44a5d7c73f16f9 0x262451c41138b82) (w 0x2f6251cc9750b5a 0x28e40894bc58e1e 0x24d43558a671176 0x296460141139262)) (q (w 0x29663c085a101ca 0x56c2ef823314e1 0x25d451c8b7b0dc6 0x233c3c08a590cfe) (w 0x24d4355862b0226 0x58c49941139262 0x24c449a86ab0226 0x1d5c57e8e5c8227))) (q (q (w 0x299c45d8a390d2a 0x24d4355878f119e 0x114479045df9262 0xd4c45d83351c16) (w 0x1aac3ae87630e7e 0x44c2ef8931126a 0xf4329865107e2 0xd4c2d188ba8227)) (q (w 0x1a4c3ae87630e7e 0x24c449a86ab0226 0x24c4053803d07e2 0x18c006403d9276) (w 0xfc6046800c8227 0xf22d1ce791dbd 0x116443f403d931e 0x194617183b68bbf)))))) (q (q (q (q (q (w 0x194e4678d631175 0xf9c45d46958cfe 0x23d4659890687cf 0x2834444487f9262) (w 0x1a044a44a39919e 0x21fe43f88e294b3 0xac40cf82611065 0x1d0e3a18b7c9067)) (q (w 0xeba2e7c7390b9d 0x62413e4a678496 0x4d40654a7185ba 0xc4c4674afd8256) (w 0x2f3622b882696f7 0x1fd21aac55b06a9 0xae446747f597ae 0x2ec44244bd19112))) (q (q (w 0x2f5e44f889b10fa 0x23ea1c4c0310711 0x1ad44804bd98a26 0xc0c49d4be591f2) (w 0x302e78988b29807 0xeda629ca4f1265 0x1aac49d4c6f84aa 0x329624186a2991f)) (q (w 0x23644488d9b1635 0x230c4ab892d10c2 0x323e64789349957 0x33864a786ab12ad) (w 0x24ea505ca0b10ad 0xd5c58d4d07992a 0x222449d892310ae 0x17f258dc8cf1176)))) (q (q (q (w 0x38140c883b9043e 0x9440f481eb02ea 0x9841568a1a8bfb 0x154c1738730855b) (w 0xba43984a1b8f0e 0x287268ac5531a17 0x21644514a1d89c2 0x34a6743871090b3)) (q (w 0x1d8a0f6c03703d9 0x25a2695c35f0d7a 0x8943094d438d5a 0x68430942258d5e) (w 0x4fc2f641a18d5e 0x356e1718db49aa7 0x34f2272c22109c9 0x1d6474f4d3d824e))) (q (q (w 0x111e23184469ac3 0x2fda231c71d1111 0x1dfc0d14bf78e42 0x41617881048347) (w 0x373261dc2bd1875 0x15144f74d71899a 0x364628b8a689af7 0x2a8a4f0c73913c1)) (q (w 0x92c0c94aa384b6 0x366e2bd8dc68327 0x15aa055c5270155 0x18140d0456b8e6e) (w 0x1e613580788343 0x378a6d0c50f1a65 0x148c6594db58f12 0xd2e3ac834a9967))))) (q (q (q (q (w 0x20ca6e2c71b1111 0x1e242fe48338c66 0x34fe39c8d3e8bfb 0x10ba617c535185d) (w 0x1ce4179442f8e66 0x371e39e8dce85e7 0x342a6e6cde90ed5 0x15aa685c64f0aaa)) (q (w 0x4e4728456b89ae 0x378e2f38db09b9f 0x34fa2e9c6310ba5 0x1d6474e4d3f9902) (w 0x32a63028ca89bd7 0x13ba3d4c6b90f51 0x16442774df180b6 0x13244ea405b80b6))) (q (q (w 0x37de26f871093ab 0x22ec600cc0111e9 0x2e645ab4b7996f2 0x218c51d88ac9c03) (w 0xb9c2aa8ce69c0b 0x1c0c54486fc8aab 0x178c09c8acc9513 0x1e1417282511612)) (q (w 0xb942fe8d1e9c97 0x327e00c8c9e8bfb 0x1cc2610c54f1841 0x2de2728c2e50c9e) (w 0x1d2a5bcc9371e0a 0x397639c8d631cea 0x2282737c7171121 0x372a73ac8571476)))) (q (q (q (w 0x79a5bcc93716f2 0x1cfc4ab4e7b8372 0x154c53e4e7d8e72 0x2d1e0408b469d1b) (w 0x1d741a986a51309 0xd440264e918ec2 0x329274acaf71736 0x32f44674e9f8426)) (q (w 0x248c49d88f50b1e 0x22244c789391d43 0xe543724eaf8e26 0x4fc2f843958ec6) (w 0xe561ca85f09d6b 0x3b1625a8d2d0dc9 0x8e61ac82390735 0xc22768cb9b03f1))) (q (q (w 0x32944cb4ed58ae6 0x1ccc49d49978d46 0x3b9657b838c9daf 0x132757c7171d5d) (w 0x1a9a775c0630112 0x233c43989330c5e 0x2ba449d46a79262 0x263c389893915d3)) (q (w 0x6d43258e4a9ddb 0xa5c531868f12f6 0x1c845bc837505aa 0x155443f497b9d5e) (w 0x143c4508caf10ae 0x248c7578eed12f6 0x21a449d497b91ea 0x263c498897b1266)))))))))) (q (q (q (q (q (q (w 0x3b5477d497b920e 0x3abe24083ec96f3 0x61254fca9f1175 0x13a413947e58fca) (w 0x148c298885089d3 0x2374293884e9dab 0x20441ed45279daa 0x23443b04ed58042)) (q (w 0x44446741d583aa 0x3bb612987048223 0x32aa777c58f0221 0xeec4bd4cab8b46) (w 0x2f965f288f692f7 0x3bd601280230d45 0x24d277cc05904ed 0x2c8449d46a78d4e))) (q (q (w 0x2272784c6a51e0f 0x5747464227844e 0x32dc4314e8d85ce 0x3c2e4808913115a) (w 0xc12789c21f0321 0x3c7e129820f0432 0x192c2fe8d150035 0x32dc42645fd8f06)) (q (w 0x19a2790c8cb112e 0x286c64f46698c02 0x327e3c3854f1ca2 0x34524bdcf0512f5) (w 0x215a325c7830c96 0x189268ac4ef00b2 0x187a251c6210946 0x241a791c49f0936)))) (q (q (q (w 0x2de2792c8f518c6 0x262c2d6897503e6 0x24ea4c5c5ab130e 0x7ba22ec93308ba) (w 0x22220f7c62102f2 0x32dc4304b799b86 0x25b26e1c9111156 0x1c8c1d8496d8816)) (q (w 0x127c24d8a2a9e4f 0x115c368899c8937 0x24b42878910933b 0x2c5e0128b169e53) (w 0x2352794cf2911fd 0x19da46acf071ce2 0x2eea738c1f30d22 0x62795c30f0e9e))) (q (q (w 0x1e1c2a7843b1ca2 0x117446a4f2d9436 0x18e631c8ea31272 0x241c4508b0310ad) (w 0x7e46ac48d59112 0x3476682131632 0xc434d80e512da 0x25b40064b038b7a)) (q (w 0x20bc74f84811d9a 0x16f40188b03160a 0x1284252861f093a 0x18e2581c97b0e2e) (w 0xbac581899d0362 0x128430f86430c8a 0x18e6389897b094a 0x3b441864b039e06))))) (q (q (q (q (w 0xcc07381391ab3 0x4e474a4ed18c72 0x2c641834e95826e 0x3a540068459188e) (w 0x1c5c0738e958272 0x18e40198ed11606 0x24e474d83e29607 0x18e631c803287c7)) (q (w 0x39c09c8a0107c5 0x1c4c38b8b030c72 0x1284252861e87c7 0x18f4581c0330c73) (w 0x25ec1f18dcf1da3 0xcc2e08e949b9f 0x1b0c7388e6701c2 0x18e438987171b9e))) (q (q (w 0x373e4bd83e30c7a 0x1c5c58c8b17144d 0x39c09c8af71402 0x373c00580330b82) (w 0xf8c31e87130c72 0xc0479343e392f6 0x2cac4cb837505aa 0x2c145e681b30cfa)) (q (w 0x1914175849d094a 0xe8c58180330e26 0xca180c97b07c6 0xe8c4bd8301133a) (w 0x267610781f88603 0x100c1e8847f14c5 0x25ec1f18139188e 0x289e1d184590602)))) (q (q (q (w 0x24ec582ca7b1271 0x24447948a309633 0x39dc5184bcd91fe 0x2f3453d89011226) (w 0x311c33a85790d4a 0x2e6c0278451132e 0x289c006804d14c6 0x280438985c1026e)) (q (w 0xf8c09c80e70746 0x311a4cbc3010ba2 0x289e22c83d101d6 0x244a531ca311221) (w 0x15e45318a7b1462 0x134339804f188e 0x23d4513800d13b2 0x1c4c09b861f0d4a))) (q (q (w 0x39c1d18a0112f6 0x17444cb8b930272 0x2c62339c3010b82 0x84c65286750d4a) (w 0x19cc20883cf188e 0x1c4c2e08031132e 0x19ce18085d10746 0x2e6c391872b18dd)) (q (w 0xf8c09686730c8a 0xc0409c80e712f6 0x19ce4bd8ed10603 0x6cc31086c31ab1) (w 0x23fa391c63d0016 0x1d7478549979b86 0x5e431284110aaa 0x35640f7830d0d4a)))))) (q (q (w 0x1c8c31c87131d36 0x4e431e8e4b1bbe 0x19cc2e085d101ce 0x7be4bd83e30602) (w 0x7bc3618a0119c9 0x392c09c80e71bbe 0xc0431e83e30ba2 0x7be33985c112f6)) (w 0xc060f785d5131a 0x1f1cf211191 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(8,213307940339721),(9,213310087823369),(10,653658939767295677173799763988),(16,224855228514332),(23,222656339492894),(30,136355080093915),(34,3357690259822614855699),(35,106663500767381),(36,12483518613),(45,3579064713801609158685),(50,959373384130699413),(55,954870333856481429),(60,1080933733517140009),(75,968380584794800279),(78,117659959230615),(82,9445872506202152861883),(83,15704514663),(85,3579051192005664382998),(91,855784545655660693),(104,27505866598602031528951835),(106,1139534415615500477),(113,873801142920011931),(114,129758010237125),(116,7527140881267734954138),(117,121510263587013),(120,1270046982970499095),(130,1144019870682701883),(131,8486466160783004581977),(136,864790093025484892),(137,873797844385079445),(144,23576414872910430543773720),(160,4611978783192714027033),(175,633893310309008307953239031960),(177,8523726955),(178,4543794602070552273357612181078166),(182,1315105519970877477),(183,8855301948775836131449),(197,71335294173754012357468323),(201,7121258459103539544200),(204,495453140527947811),(208,508963939410108451),(209,1139543211641413805),(212,3390113460851455305293176993968246139669258248),(219,8633923006041897058458),(224,6166129849513340479509106300059656),(233,74962256325246107747139769),(234,8634112159975696490618),(237,101716705083529),(238,1008922878186299481),(246,49516217559421186162194377146967957523),(247,1144051209248342203),(248,113262651236539),(254,1342130966160039973),(257,2398355983549021437997),(259,508967238012370989),(265,1135030266232471725),(274,279805884750276590171549270063),(275,963886880704323638),(283,4685981958660092715049),(284,4169256925424154697760),(290,7859218298442515480729),(308,117572537404476169526927394),(322,17046650990),(334,927847638728401050),(341,1080962877890748475),(342,391848905669009433),(352,18611159552621400204623219047195181081),(354,756688308402659385),(373,15503843494),(377,2576175537922991572939750506995771),(383,1135039063197171804),(384,136903896236219),(385,128658296529007),(392,15101255838),(395,418867204697006109),(400,3578961118364051087389),(406,22971952030670855738851356),(411,1153027620096835743),(412,112162871140533),(413,1139515171880214682),(414,116561655562329),(420,563017029805056045),(421,9150157052351189786665),(422,17046659179),(424,9298023808193998979221),(426,41210611658986027591526183109144150168),(441,38084041293694983679098910),(452,932350688801276086),(458,314470926191642827008131072065),(465,17047617770),(469,102266796671027),(477,1794263),(486,463918596079894601),(491,20106541040451789477260398259482116124),(494,802216580775241701820321046536),(497,7896161332234021961792),(499,15704998011),(500,9372081028507650277503),(504,968380583385440407),(508,31133049908326391303356434),(509,75264524574546076341141640),(521,4706088545755149233812123208401032),(528,18611301549298688783222800738016280584),(530,31435318297265438351237145),(531,102262970744892),(534,7084387493899240202298),(535,314474552046647362073450242092),(536,8154447278860722446425),(547,1486237360290619461),(554,932356736383549611),(558,139654084771951),(561,1744948),(564,29017651170518961557438492),(582,69827176308815),(585,123159329726664),(589,1040445327000658083),(593,127558852665510),(597,4464575984433791311894),(599,563003285641470025),(605,31435871623017108714364936),(616,131956429430987),(625,218259165700130),(626,15906611389),(628,26901735806749787940102194),(634,72846082657525255842046111),(635,7121298999197035692195),(636,572025879401341005),(639,3357703784917094735945),(642,544983389372465174),(648,1067459227311104173),(659,954873082366664793),(667,292766964684890131),(668,968391031363518614),(669,968391031161823382),(682,1121528811856863385),(693,562999986905235482),(695,8744815148463807750298),(698,6715371508047794724962),(719,71334925378498971968291012),(721,1008922877649961085),(723,105564391481393),(724,918840439406518426),(727,123709890928812),(728,954871434978828435),(729,139103322218668),(730,553975743273934884),(732,810731503931039785),(735,1080966177231274111),(743,562984042241630250),(745,36574064790957343910649911),(749,139653010899158),(751,1062978719441445059),(765,596758434229893701691321483425),(766,75264524615074074403963049),(773,8302003213204337139848),(776,4058752127208103010374),(785,4706090989896275897149655771136022),(795,4464621033074113126441),(796,15571149007),(805,1121528813467279513),(808,77378373754329416634466457),(809,105565599539308),(820,4501501009324950741034),(832,8634085149369223168093),(842,130305014317181),(844,83571004612693),(845,138554573168874),(846,130857655681133),(851,8855491124150112944236),(863,9187518980837935972488),(864,38085258972482823352860702),(873,140203773485214),(874,139650460467310),(879,34156249946124945812029472),(890,252231819058339862),(891,1482836),(919,8265096208206829166646),(929,481939041701814325),(936,873798943896707223),(947,819738703185780789),(948,1148549309236994202),(969,213859441066002),(970,3394597273064513642521),(971,216058464321554),(972,22971951976621062603735068),(973,218257487577106),(974,220456510832658),(975,222655534088210),(976,220457182003228),(977,224855362748446),(979,213310356422684),(980,38388006958741292705030174),(981,217708402933788),(982,220457316237342),(983,222656205258780),(984,1144037462735388731),(985,213860246470686),(986,9445602264933326889115),(987,217708537167902),(988,3186967),(989,1747465381138309164),(990,77380144655277889508679840),(992,3219733),(993,3252501),(995,1541641414099589639752234892959762),(996,3186987),(998,3252503),(1000,3350807),(1001,3186971),(1002,3219739),(1008,688331235058777045461239054360),(1009,3318049),(1010,1747420847360221218),(1011,3219749),(1012,3252517),(1014,3219787),(1015,3252519),(1017,3219805),(1018,1346600480524247074),(1020,167680758104094),(1025,396364601467789343),(1027,1085498367583641769),(1028,9371954898027645567072),(1029,1139516821147672730),(1031,3252549),(1033,3187015),(1035,179775386009630),(1037,3219821),(1038,10441334570166161858626),(1043,130857655943341),(1045,4612068856835065946137),(1046,1058466322244468931),(1047,9298240007917838893258),(1048,3210107306630955065382),(1049,302093943392146809388286795817),(1052,927847638459932822),(1053,33854018603831621241389086),(1054,116561924366499),(1055,1117015867252736089),(1056,76171182144862936817508547),(1057,534854479945929610516854177928),(1058,954873082366861401),(1059,869299193969549335),(1068,69521130654043427144663122),(1074,100064081952833),(1076,8523702375),(1087,1035945576268103768),(1088,9445872506202152771771),(1089,76775644937549720843518036),(1094,4612235505966277894173),(1097,9371765743541136859193),(1111,105561639608375),(1119,105565331120191),(1123,549497985324171314),(1128,8486367065098930667583),(1129,4686022487209253928991),(1130,963870387896254526),(1170,8486511180289757937703),(1171,11476992165),(1173,1117015867118518361),(1186,1080992568865448047),(1187,15705358463),(1189,17047216250),(1196,1117015867253227609),(1197,123159664599129),(1198,136355549855849),(1199,105565331120250),(1200,864791195288543289),(1201,972895730301067417),(1202,65288746528717261354745992),(1203,4686022487208985493535),(1204,215509513912350),(1205,2877989338365145890834),(1206,1040451924338966723),(1207,563017030878896181),(1208,139654017269942),(1209,869299194237984922),(1210,139104127639708),(1211,2804202360970796040210),(1212,210472778704296257388619669522),(1213,136904634491092),(1214,14351949731601798414357),(1215,216059135492124),(1216,2878034374362090684444),(1217,29017023774026831604449304),(1218,1071985916682657955),(1219,139101912670395),(1220,1139541013624758459),(1221,9335110968720198451387),(1223,2089179),(1224,23576857711881583510011934),(1225,3800308533151081578537),(1226,4685864843627626643481),(1227,9298122900030318903420),(1228,1085496718316355754),(1229,132507192058014),(1230,128654740119714),(1231,16040648862),(1232,112163139592373),(1233,126452361019505),(1234,463920795304517711),(1235,1040449724912836774),(1236,1040449725718405270),(1237,837738256677953596),(1238,572024230469492798),(1239,139101912703165),(1240,23576414949485369715179550),(1241,869299193969549462),(1242,1148524020402397338),(1243,1153061708514517182),(1244,68725651284027),(1245,563017029335293981),(1246,77380144655278989221634208),(1247,69827176570959),(1248,4686022482261116076111),(1249,1139516821349032090),(1250,139104396091548),(1251,4686022487208985485344),(1252,572024230066643006),(1253,1071984270166909129),(1254,1148521271623344282),(1255,1071984270166646953),(1256,869297544769233046),(1257,1148524020133961878),(1258,77380587593332631518388400),(1259,69827176489039),(1261,4464494909193460293657),(1262,549489738181697562),(1263,508960090112991264),(1264,562984042241630234),(1265,69827176177719),(1266,130857454854183),(1267,572024230267854903),(1268,27506198676028004617256994),(1269,1040432681274597526),(1270,1085495069049020623),(1271,7969961827575354810521),(1272,69825095802935),(1273,76473450290568017609162921),(1274,77380661380311127192035536),(1275,1071984270166794398),(1276,68010047216050380687458440),(1277,9445818460806728736944),(1278,26599061508380724706877460),(1279,26599061494869925824765972),(1281,8560329690579020873890),(1282,118211325911191),(1283,1040437629546848425),(1284,70126220762173494508462216),(1285,5608193037365137547314),(1286,563017029805154357),(1287,463919145969926217),(1288,9445602257235134111805),(1289,414379000178581529),(1290,265743167897444377),(1291,29319329160039565072105505),(1292,127008023044254),(1293,1121523865665151129),(1294,213860850753570),(1295,77378373745326066475860128),(1296,16912474235),(1297,4169450606599229481008),(1298,8634112172071532355688),(1300,1044962120432017571),(1301,1071983718196240547),(1302,16040059002),(1303,77379554359467530467483801),(1304,414379550068875284),(1305,4611978786491785912361),(1306,414379550068875332),(1307,8892393620597372223599),(1308,864790092891242588),(1309,396364601467789337),(1310,436899747295928345),(1311,65289927183393321821347976),(1312,4464526443738177118233),(1313,1843415),(1314,508960090381541449),(1315,508960090381525065),(1316,4058752127208773836841),(1317,3136198723250170396697),(1318,436899747094601753),(1319,8523751531),(1320,544988887400325145),(1321,38388007003771790749769793),(1322,544968543952085028),(1323,544997683829112905),(1324,9298212978621948969053),(1325,68725651234869),(1326,409875950441259033),(1327,68727060914268),(1328,4612235493320216215581),(1330,69827176570983),(1331,58337681405931763935813792),(1332,463920795304517705),(1333,131400163344446),(1334,8523726939),(1335,58337681405927365620793497),(1336,7121289988698977624212),(1337,69826169856062),(1338,9445602263833278414911),(1339,69827377856604),(1340,4169450606598088564777),(1341,8523849838),(1342,534854781291855223646099546248),(1343,270248416993779748),(1344,23576045938027306682605586),(1345,2089175),(1346,1080992565913108607),(1347,549493036716564530),(1348,633898146676441619514552549552),(1349,869295895434485913),(1350,436899747228983364),(1351,139650863194298),(1352,47854175459892269712993571265577189400),(1353,4464548965035050278937),(1354,69827176095775),(1355,436899747295895581),(1356,563017030140887069),(1357,544992185599729686),(1358,1040435979809480854),(1359,105565600006271),(1360,864791192536989755),(1361,562982392571445274),(1362,1040435979876753577),(1363,72846562326919315621159088),(1364,563017029805154333),(1365,981901272838471763),(1366,1687703),(1367,1058459725174702275),(1368,123156108107928),(1369,71637414930178279128506504),(1370,1958046),(1371,1058450378654703779),(1372,1121514518205743254),(1373,123156108116120),(1374,68726725288027),(1375,855787295844130979),(1376,60755311598650549368701076),(1377,12080996517),(1378,396364599655817241),(1379,69827377856572),(1380,8523206504556082290853),(1381,391843407708078105),(1382,9445602264933327044767),(1383,9445818464106941358256),(1384,1008926177526521949),(1385,118210990497950),(1386,68727060914236),(1387,50033685356614),(1388,7158192487895150117023),(1389,963883583579685063),(1390,3431364644477501587485),(1391,4611938249146934468633),(1392,499930348655099951),(1393,123708884132001),(1394,563017029805056029),(1395,563017030140600349),(1396,139654084739197),(1397,562980743303954461),(1398,1058450378654703789),(1399,132507057873052),(1400,1058458075168858268),(1401,132507192090782),(1402,963886874597425235),(1403,12617998495),(1404,855787295844081823),(1405,986392784616775839),(1406,7969853728537095381128),(1407,77379554418017075342049464),(1408,65289410679062857581273236),(1409,15571148958),(1410,16912474222),(1411,9445818463007429746864),(1412,1153054011328946352),(1413,77378373745326615895974041),(1414,12483289153),(1415,1071983719337287846),(1416,126456052375717),(1417,65289632134584929007206536),(1418,65289410679062857581273238),(1419,1135019818925662388),(1421,9371954901326583201944),(1422,131954281685163),(1423,544983389171015705),(1424,69827377872958),(1425,572025879401078837),(1426,106115154305177),(1427,8523309111),(1428,1071986469458288813),(1429,1080994768224657576),(1430,119859250700411),(1431,123159933067357),(1432,123155503849561),(1433,131957099831405),(1434,136347026006057),(1435,1117015866313211993),(1436,139650460000379),(1437,960675323987469012891528134688),(1438,128657491206267),(1439,72846082535912671397879968),(1440,1144046262452437174),(1441,72846082585455016682102953),(1442,13893140675),(1443,31133049908331339911020567),(1444,1085498367583789254),(1445,129206509322402),(1446,1085498367852232860),(1447,8892402629444485013660),(1448,4464440855001540362265),(1449,819747501359702073),(1450,396364600662482969),(1451,34155733437280435375947804),(1452,4611978784842518552624),(1453,1044953874698936456),(1454,279255616248537126),(1455,119859250716795),(1456,105565599555647),(1457,1040449724912705686),(1458,864790095776915513),(1459,1044953322190848072),(1460,50033685356566),(1461,32039412254177979615526942),(1462,98967321780281),(1463,2474679301518511058408004003414034),(1464,2292152473388800888027381011513367),(1465,22971951954095916701679640),(1466,153387106943006),(1467,29924308632735136520658997),(1468,12215287859),(1469,105561505374267),(1470,549493036112371765),(1471,2804229396314603143186),(1472,123159665344601),(1473,29017208394613598349262876),(1474,6936804533563641110676),(1475,445889352217042980),(1476,38386272807148185243189276),(1477,1008921229187940551),(1478,8560329699376322068646),(1479,571989592027619350),(1480,4169256928722958065705),(1481,1008923978503880793),(1482,4685954937063872061481),(1483,2679109),(1484,292763116193030185),(1485,104466155413658),(1486,968378385838825625),(1487,968380035508920473),(1488,4464621008333893500969),(1489,628943666177915516372429480137),(1490,436899197540212809),(1491,549493036716417074),(1492,58829979541554),(1493,109962438058089),(1494,76775054668768107600208025),(1495,572011034249224245),(1496,3579082728200118640665),(1497,213860716535842),(1498,2072696),(1499,436899197338689561),(1500,9298240000219713241181),(1501,1015928),(1502,544967994061987881),(1503,1769967986112372780),(1504,572019282264154167),(1505,1085496718383702214),(1506,3136320327037581959197),(1507,16108044415),(1508,6612318097158036910111605876342806),(1509,2072660),(1511,31434764786843090300485657),(1512,105565196853305),(1513,436896997308817433),(1514,986406528847634585),(1515,554661217383715512833328955446),(1516,8855391985029557723223),(1517,77379554345956724068237336),(1518,48384350789654),(1519,1080992568865448058),(1520,131957099847791),(1521,4686022487209253994575),(1522,9371999958215322099796),(1523,18444782921879008325203193786251018258),(1524,414379549934395411),(1525,549484239146999858),(1526,1040449724912951449),(1527,9371810782839703584831),(1528,1144031967324389459),(1529,102266125508775),(1530,216059739791394),(1531,963880281621602393),(1532,1071983719337238694),(1533,1085498367583903945),(1534,563003285439995957),(1535,66526292647958),(1536,1008922873152626741),(1537,139653682085999),(1538,155585995964444),(1539,436899747295911967),(1540,14499483147946537852953),(1541,7822257256847622438975),(1542,48384350314515),(1543,22972025781609006702493714),(1544,4132561623149539852316),(1545,1342132618984276011),(1546,172884213550882510722986643721084022784024),(1547,2039892),(1548,77380144848956864553558189),(1549,48384350265363),(1550,2804103279580172009500),(1551,29017651170518961221894172),(1552,77380440019376194557911200),(1553,3246910714537811582984),(1554,563003285842649141),(1555,459414445824065560),(1556,981853444753547317),(1557,314474553411792000718513594396),(1558,986394981894971547),(1559,314473646680596844846164287513),(1560,1765480878152605755),(1561,562984042241605677),(1562,1630366),(1563,109414360539319),(1564,1085496718383702182),(1565,544964694721716244),(1566,29319882602901319830568990),(1567,569517102465632852031327158328),(1568,130857454583910),(1569,53332220157984),(1570,21103969127245361148269781087869435928),(1571,120960977551519),(1572,6693497258614528769236812077482010),(1573,9298240005711432990812),(1574,436899197137412125),(1575,131407411994782),(1576,1058472919313989790),(1577,15704514673),(1578,38386604771976469790736409),(1579,508960090045882397),(1580,72846562344937564031951017),(1581,116556353511513),(1582,92367097372725),(1583,4685981937218206736425),(1584,12027736557651680100423),(1585,48384350789702),(1586,126452360945775),(1587,131956831412335),(1588,4612194985665399988265),(1589,48384350658627),(1590,3136216737648679919641),(1592,10256777031044749778965),(1593,4612068856834864521241),(1594,414381199403425860),(1595,4169459613798484254789),(1596,7933059324531428483225),(1597,13624737989),(1598,113262651236535),(1599,563017031214440493),(1600,68727060521005),(1601,117270416738129944093728812),(1602,68725986779165),(1603,1747465382480584763),(1604,572024230469156911),(1605,69826572148783),(1606,127008694264007),(1607,139654083764327),(1608,117661368910023),(1609,572025879736836155),(1610,1080956278068961333),(1611,75263934175139728844816520),(1612,77379554359468630784540825),(1613,77380144857966262831554733),(1614,549489738181681178),(1615,5050894465009030978569448900337857),(1616,72846082657525256110481568),(1617,72846340934460285912662152),(1618,1135039063399309484),(1619,138554371817629),(1620,982955524685294185523242745897),(1621,628949710548705114995243253912),(1622,9371810749850529398843),(1623,436896998315450393),(1624,1139543212849717450),(1625,463924093772275785),(1626,391859902328791065),(1627,47834460512281),(1628,4685981960860727042096),(1629,57732997009081030029770888),(1630,572025878327337013),(1631,1085496718316462281),(1632,4685765759488022167590),(1633,4686022464666782285871),(1634,68726724976693),(1635,2292184663456931934276724996972607),(1636,396364601669165085),(1637,26599578147832373921120285),(1638,396364601669328973),(1639,544986138285875220),(1640,4464494904794943995929),(1641,8523309087),(1642,869299194237984938),(1643,1139516821349032106),(1644,563017030879060045),(1645,104466222637083),(1646,6936818014670272815186),(1647,563017031214342189),(1648,9372081028500267327591),(1649,1751970081485447198),(1650,8781695141205104722082),(1651,9187564034978299257016),(1652,4612068860133399478297),(1653,69826572542014),(1654,396364601467985993),(1655,4611978786491785977904),(1656,563000537063628853),(1657,3578961118364319547421),(1658,562999987106652180),(1659,68725584339004),(1660,563008784206282802),(1661,1148550412104114359),(1662,68009198652322638539915417),(1663,968380035307593881),(1664,69827175915551),(1665,129758144356554),(1666,218259971137554),(1667,1144046258022211637),(1668,8523571262),(1669,1153058407294771353),(1670,1153061708312830135),(1671,101554454870124306534899788),(1672,77380144857966264442429647),(1673,8892402629997260054577),(1674,5608224577957638324277),(1675,563017029738045469),(1676,117658147291287),(1677,1148557009375576254),(1678,1153061708111863998),(1679,1121528812863496361),(1680,968378385838825631),(1681,9187564039926101582008),(1682,1040437629345521833),(1683,69826370871327),(1684,1053968764829843506),(1685,69825901109295),(1686,34155032438498081972142108),(1687,441402796764782642),(1688,436897548071346205),(1689,508960090113089613),(1690,292768064330965030),(1691,436896998315532317),(1692,4132561623149070090268),(1693,72846082657525255842046112),(1694,119857573224594),(1695,1747465382480543803),(1696,572024230469050415),(1697,14462756321575989264414),(1698,8486331036854419472534),(1699,628944270603760678959393341498),(1700,77380144857966264442167465),(1701,4685981949864469717065),(1702,69826572116015),(1703,7010609527556127654055),(1704,17047568614),(1705,436899747295928351),(1706,1035945576268103801),(1707,572025879401341013),(1708,1053946778960019610),(1709,70125113998057619821199513),(1710,490928097672495149),(1711,436899747295649817),(1712,138550948388987),(1713,68726725025851),(1714,572025879065509935),(1715,130857655181387),(1716,71939756799802109189644370),(1717,4464404833902042333206),(1718,4612082381929344245833),(1719,4612235493319813472288),(1720,9187564039926101622980),(1721,563017029335392285),(1722,396364601467854879),(1723,4686022482261116076063),(1724,29017651170518961221894165),(1725,968387732828512409),(1726,4686022496006152257583),(1727,53332153114646),(1728,490945691603542048),(1729,490928097269751840),(1730,116561924382917),(1731,1153061708312879291),(1732,1148550411902787771),(1733,954862087989067925),(1734,855785096552456355),(1735,1071986469458370723),(1736,463924094040727625),(1737,544988887333396502),(1738,3837197517698202148902),(1739,571992890495377446),(1740,69827377504311),(1741,436899197473169488),(1742,445906946550833172),(1743,968374537346662553),(1744,508960090045980749),(1745,563003285842886736),(1746,571989592027619366),(1747,9298122900026426138646),(1748,8560262141533687939208),(1749,1148547113099509926),(1750,69825901322319),(1751,8523358267),(1752,1008898684031033397),(1753,8043735247986031951969),(1754,76473450493249244509110465),(1755,140202162512055),(1756,8560329686730864517286),(1757,1080994766009639021),(1758,70125667485961969869537416),(1759,77380439803184168842821785),(1760,549493036448129074),(1762,2072628),(1763,314470623812604960813328515102),(1764,990912328102264981),(1765,2039860),(1766,140754603065550),(1768,15101288606),(1769,130857454854335),(1770,53332153114694),(1771,70126220762172394527023240),(1772,105564995936424),(1773,101167351980182),(1774,12349530271),(1776,873787398823288983),(1777,756674562896650293),(1778,77380144655277889710039200),(1779,77380144848943669944123561),(1780,1687743),(1781,1008908583193346175),(1782,572025879401291861),(1783,119860459299015),(1784,3394597273064513642525),(1785,139654889947259),(1786,69826370871351),(1787,549493036447981618),(1788,463924093772251209),(1789,1139541563380416668),(1790,1067454278904684692),(1791,109413622022295),(1792,18777313034759424281177816953681854492),(1793,968378385771602073),(1794,76773504844988201369788498),(1795,1144052858447953982),(1796,1085494517682479270),(1797,8670956115124821655739),(1798,983092),(1799,32946032777861764011687964),(1800,126455112474729),(1801,1085497268340605086),(1802,860282098304696475),(1803,7896071247043240837177),(1804,869297544769233062),(1805,112163139592379),(1806,140754603065569),(1807,1153061708514181278),(1808,1139539911093215405),(1809,8781708636061336690855),(1810,8523849790),(1811,7932915187347213328423),(1812,1040432681274646678),(1813,1153061708312879263),(1814,869297544701878422),(1815,56826302738952798155849876),(1816,963885232645791938),(1817,12175729348854992699467),(1818,1040432131384615062),(1819,1040435979809628329),(1820,161083554103324),(1821,77380144857964063808290984),(1822,1958079),(1823,1085494516742807721),(1824,869298094726373530),(1825,1040437629076971670),(1826,8523364145388058042551),(1827,968380035039019167),(1828,113262516986039),(1829,628948804481619792116099588265),(1830,14351828114618972332050),(1831,8781690619464139595927),(1832,9445854480807251943593),(1833,1148550412104114366),(1834,70125519893996081396629640),(1835,9408897951063156121801),(1836,544988887333396550),(1837,941365035351441603),(1838,8265006104877059448891),(1839,72846303896839356083912840),(1840,9445746394416463519904),(1841,1135019818724311220),(1842,117659959255191),(1844,14698602702),(1845,32946106618881253572853788),(1846,32946217245302501107204124),(1847,138555176222772),(1848,1085498367852109997),(1849,15704498299),(1850,819738700971434066),(1852,123159530414173),(1853,574473698252265855907775398024),(1854,139654889168955),(1855,17047216253),(1856,136354475982937),(1857,138554169614459),(1858,139653681225851),(1859,15705358435),(1860,17046650942),(1861,139653681225790),(1862,616562149537548458132774264968),(1863,12818833530),(1864,1058448727709048954),(1865,72846562344933714600403120),(1867,963886880972759098),(1868,633893007081312119729128022171),(1869,139654890078331),(1870,1144037463138140328),(1871,9298240007367345021140),(1872,9371954912322101682229),(1873,138554573144173),(1874,1117010369560379481),(1875,8265105231898758324310),(1876,98964435640381),(1877,105565196886077),(1878,1153054011597381808),(1879,130306356609221),(1880,123153423212629),(1881,1080992561818976316),(1882,436897547735801887),(1883,1035930181091450982),(1884,100067638714425),(1885,986394983572717723),(1886,1008922873153142844),(1887,138544975421525),(1888,15704514683),(1889,15704514622),(1890,18777576763039185889032050067512737820),(1891,72543445194081598597414971),(1892,954873080286224471),(1893,116561655308377),(1894,990912327095402643),(1895,100065759666233),(1897,544986138285875268),(1898,2804229396314603225116),(1899,17046675579),(1900,14832672962),(1901,1071985367463542883),(1902,873787398487720084),(1903,105565599539292),(1904,1144016568322850876),(1905,873803341943267476),(1906,9371810785588885807286),(1907,7896044216645155479575),(1908,1144028117624897718),(1909,815238954064486547),(1910,633898146602654634422681567400),(1911,7084360442064772276309),(1912,9297996782744386895935),(1913,76170222661939284124074046),(1914,138554573168797),(1915,1080966177365155952),(1916,3136216737648679878681),(1917,1062978718233223341),(1918,139646164910142),(1919,1153054011597127838),(1920,69520614145174177898446902),(1921,15101288654),(1922,1843419),(1923,139646366236734),(1924,139654016770110),(1926,8855473085561676226682),(1927,46857761528237273159254593129721061394),(1928,9298167936026860560442),(1929,130304208838818),(1930,106663500800151),(1931,8855274923878597517424),(1932,113261979836567),(1933,855787295844212909),(1934,9298167937128117018710),(1935,864795594610581672),(1937,127558852665547),(1938,117661971972166),(1941,103912037089372),(1942,75264192573685146215563457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a5c44a8cb51095 0x2a922eac8b51166 0x18960d782d91b72 0x9ca339c14510ad) (w 0x54453747238646 0x25b64b68032931b 0x88a4ecc2b11141 0x72612583af0392)) (q (w 0xc1a500c63511c5 0x39cc7594a279c36 0x7ac10f86fe94c7 0x18c44714a6f849a) (w 0x2f362538a369633 0x636126818d03d5 0x37da637c2cf0531 0x100c1e84cb58c06))) (q (q (w 0x11b423385ea9b87 0x2c561718b149b9f 0x24c26efc1951a69 0x28c0904b199632) (w 0x43c1a74df7823a 0xedc70d89a10442 0x358c459410f8762 0x318c5a38bfe869f)) (q (w 0x2d1e26a87110c0a 0x17ac2f6848b1bed 0x2a645188c6317fe 0x6845bf4a318b1e) (w 0x13462688e548343 0x37de45082af119d 0x24da72aceb111e9 0x399e49a8a019402)))) (q (q (q (w 0x24d459acb3510e5 0x39de1ec89809ce7 0x3a563c9807f0a05 0x3702637c08f18dd) (w 0x8440fc4e9784b2 0x3c2e06c82fa9da3 0x1c4274ace950f4d 0x2c446ad4f2196f2)) (q (w 0x3c9e0bc81b29623 0x1eee64087bb1a7d 0x189269fc3d309e5 0x54432846258c8a) (w 0x3ca628989068ca3 0x1d1c6254f2f91ea 0x33663438cd89897 0x213643582c71099))) (q (q (w 0x3cc634186850f55 0x2ca63488b290df9 0x3cce46585131191 0x200a79ac98f1275) (w 0x3cd279bca950e0e 0x189a79cc93518a6 0x16145094f3b832a 0x3cfe10f80289e7b)) (q (w 0x25da7a0c4d71241 0x9d24bbc03901fe 0x14615f825f00a2 0x24e27a1c135071d) (w 0x6ac0f34f4595a2 0x3d1e006809f0312 0x2e164d08b850051 0x10ec21c815708f6))))) (q (q (q (q (w 0x3d2617180171602 0x3d2e568857b123d 0x241c47a8d7f1245 0x15142a6855100ea) (w 0x109e56884269e9b 0x2b4648b8b69120d 0x3d3e48d8b691219 0x109e19784271271)) (q (w 0x3d4620384bd086d 0x299e4d08a670051 0x1a421d843908f6 0x5440068b010806) (w 0x375c7a68089026a 0x22632382e3002e 0x12644e789cb013d 0x101c7a4843b00c6))) (q (q (w 0x5c32380890066 0x10146de40899e9a 0xca21cc0331e8e 0x11ee7a6801716b6) (w 0x23c00b827b1cf5 0x11ec0a88b010112 0x104a24ccf4d05c6 0x54412284990016)) (q (w 0x5c23d80310122 0x240a122c0891e9a 0x13c4209c4d709aa 0x109e187842688f7) (w 0x12662098f4b09dd 0x12644778b6911e1 0x241a73dc9591246 0xfbc47a89370a0a)))) (q (q (q (w 0x5744ac8ad09e8f 0x5c09b8a7d15a3 0xf47a6807505c6 0x1c7404482450c9e) (w 0xb8c5688b009e93 0x193c01e8f4d00ea 0x2b4638e8089048a 0x193c01e80751cf5)) (q (w 0x13c38e8089048a 0x3d1c21a4e7b95a2 0x91438e864f00ea 0xca7a3c0171e9a) (w 0x144c23d4f4b8982 0xf4c47a8937120e 0x1c6c73d8f4b1e8e 0x23c38e8ad1009e))) (q (q (w 0x914327803d1e92 0x9a4643447b8112 0x135c26c891f1236 0xcbc27888bb0e16) (w 0x1e2c49183b30a4a 0x23d449b8df30b86 0x11c0b380330bae 0x13c0348a6707be)) (q (w 0x19347a682e31602 0x193c0448091007a 0x11ec38e824507a6 0x24ec6f98f0c82cf) (w 0x34538832f0bae 0x6e40c9802884d3 0xcc134800b07be 0x5c0b380b302ae)))))) (q (q (q (q (q (w 0x914327803d0c9a 0x244049808d0112 0x125c21a416788f6 0x5c0b38033080a) (w 0x59e23d80911e9a 0x1a40c9c1571601 0x3d1417f426985c6 0xcc2eb8df30b86)) (q (w 0x1c74048803d0c9a 0x914327808908f6 0x13662eb803285ff 0xa400683df1625) (w 0xcbc18581f303ea 0x1364019838f080a 0x9a40768093002e 0x914327803d1e9a))) (q (q (w 0x11ec048808d0112 0x22638d816705fe 0x59e2ee898f0bc5 0xca122c40107fe) (w 0x9a60448b1502a2 0x13c417fc4d7122d 0x24dc47a89230a4a 0x193c01e843507a6)) (q (w 0x2d6c25084970c8e 0x1b402789f904d2 0x22400b82e30192 0x5c58881e884d3) (w 0x3afc27743ff85c6 0x23d4483892309aa 0x15342a285510a1a 0x2c9c49d447b84d2)))) (q (q (q (w 0x22842eec8bb09b3 0x27e62f689228bc7 0x23fc48f857b0bd9 0x248c73c85ec94cf) (w 0x13c560813b1272 0x143404482e308f6 0x1c6c134854d0aa2 0x397c5648d5a8113)) (q (w 0x5c044825105c6 0x10dc3768b4884d3 0x18742148a6e88f7 0x30c03885b108f6) (w 0xee457e81350a9a 0x87c108821d0392 0xcc0a882690046 0x2241288e5f1ab6))) (q (q (w 0x59a0e4c01705c6 0x32b4462421d826e 0x11ee304871084d3 0x1a2a2d8c25d0d16) (w 0x14ac42a46ed8c0e 0x269a293c52711c2 0x146c5b449a7835e 0xd744504a6f80f6)) (q (w 0x2a84216875e9583 0x2e6c1a883069543 0xfd4356861686a3 0x1a406143f5833e) (w 0x23220a6c08f029a 0x2aaa356c8d90b0a 0x1b2c71d4aab8826 0x2b462c288f49593))))) (q (q (q (q (w 0x4165f781050859 0x104e555841311dd 0x10b62088e311591 0x2aae5f8898f0825) (w 0x2b2648284d511e5 0x2652501c3cb1405 0x1cbc4554ac5958a 0x2c4624e821c9603)) (q (w 0x2414488857f1205 0x2e6e4c789169627 0x9c1294bef9276 0xdc64e4bf1899e) (w 0x16c43c94c878e6e 0x32b6276846f17d2 0xdc388865f0ad5 0x1a2c656805d0072))) (q (q (w 0x13b4237873707aa 0xc1ed4d5b89ae 0x32b437687109c63 0x356c718805d04da) (w 0x843e28811106e 0x3fc23787a70f42 0x33dc3a584ed041a 0x3942376c73709ae)) (q (w 0x240241bc7870a9e 0x1b6027806d09de 0x2d8c5fd80911335 0xcc09b850a96c7) (w 0x10243218639195b 0x2440194d5b8a86 0x2a245f88e3a9c63 0x24042c7895697e3)))) (q (q (q (w 0x244046843892af 0x10e62a2801705c2 0x1c42728c1170b6d 0x1c4273dc79b0c0a) (w 0x37ea75fc4df0c0e 0x158a6fdc02303e6 0x5640624d679ace 0x1924651415980d6)) (q (w 0x19345534f478a9e 0x193421d4f4984a2 0xf142244f4b899a 0x3d3626e8b6f0a02) (w 0x12ea7a9c21b04ad 0x1fc1fc87930026 0x185c0cc85d300f6 0xa2c14381250c06))) (q (q (w 0xac431986130e1a 0x32a43db4013833e 0xd9413089a51066 0xac40cf8b5d06c6) (w 0xd8e3a088c68333 0xa7a1b2c5491945 0x373c27644bb86ea 0x165c3418a768ba7)) (q (w 0xe24252876a8c2f 0x20ce53688ac8713 0x17b24d2c4d70799 0xb8c4de4ca38a32) (w 0x18f43228c94937b 0x1d7411787609b9f 0x197e32f85629eab 0x5927abc0911351))))))) (q (q (q (q (q (q (w 0x5c0498a3f025a 0x2fd41de84f082cb 0x100421c4a3f8f2e 0x154400b8f4a8803) (w 0x3d2e1678b9c8873 0x95252ec52114b9 0x101c5a44f59841e 0xbac71189989693)) (q (w 0x388e3658d89093a 0x3d6e3c089af0765 0x247647e85851239 0x151c0498bad0a15) (w 0x6bc3208c38975b 0x5742a88b149ebb 0x386c1bb83b49ebf 0x1a3c26586fa9ec3))) (q (q (w 0x1bfc23986749ec7 0x381a239c6c30d1e 0x38da703cdf30e96 0x9440f14f6598fa) (w 0x26340194f678c82 0x2f40f041d183a2 0x7c40fb40bd875e 0x1b3c59c8efc83c3)) (q (w 0x19f4352899f06ee 0xf44205893903c2 0xebc1a98a71001a 0x4c4775499f85ba) (w 0x381c2c289029dd7 0x72c31445058a0a 0x141449b41cb8c3e 0x23449c81cb07de)))) (q (q (q (w 0x23d4766804d00ea 0x19f40fb8e1506f2 0x1c5c77580330da2 0x29c41d78353133e) (w 0x30a026c2dd04fa 0x71c0eb84a3155a 0x3abc33f804d03b2 0x37f4652871d0112)) (q (w 0x3bd45c2847904fa 0x30d2026c2dd0e36 0x72a046c04d02a2 0x1340a8808d189e) (w 0xc12026c2dd04fa 0x6b40bd408d86ee 0x18c13d83d1001a 0x224757866d0cde))) (q (q (w 0x245a0e3c04d0e3a 0x24e470381cb8b0a 0x23c464988b283af 0x24e449d81d711f6) (w 0x20b41a9837706fe 0x6b400681d10066 0x19fc0e3861f0c52 0x1c74044871b1d5e)) (q (w 0x320e3c04d00c6 0x1b4431481ad155e 0x1c740448eaf038e 0x245a0e3c04d00c6) (w 0x14340e8c93919ea 0x73c0ebce650196 0x311c1d788f5060e 0x209c24181e117e6))))) (q (q (q (q (w 0x1c7416e882f0cfa 0x2c026804f0e36 0x5447b283cf081a 0x7660e3840b0066) (w 0x311c47a81d7060d 0x77c01981f702a2 0x209c24181e1017a 0x764310882f0cfa)) (q (w 0x134027871b0e3a 0x3d941e7840d0016 0x75e16e81c70816 0x32946238df30509) (w 0x187401981e30496 0x75c35286cf0c32 0x102c1e7871b05ba 0x4dc53e41d7838e))) (q (q (w 0x13413d81d683b3 0x78e250841083af 0x32c09c81df0179 0x23d205ec09102a2) (w 0xcc05e850d03a2 0x32946e481e3081e 0x19c40fa866f0c42 0x6b40c4817b042a)) (q (w 0x18c0e381d7001a 0x1c7416e804d009e 0x23a2026c71b0112 0x211442f88fd0a56) (w 0x63a031cea50812 0x18fc58140bd843e 0x142c09b831082f7 0x3a94031850d038f)))) (q (q (q (w 0x14b447d40639256 0x147c47441d790ba 0x78e5fb890f10be 0x2e9a10ac40d038d) (w 0x2c9c45c43cf8c06 0xda43af44a3913e 0x284c42a45058d7a 0x3c228fc887120a)) (q (w 0x122440e4619980a 0x12266a985eb01ae 0xe32337c6ab14d9 0x4c618583050262) (w 0xe362e485cb0065 0x27422e4c57b1241 0x11e422d481d85a2 0x2c3a413c6770cfa))) (q (q (w 0x127c33d48458da2 0x2c5c6485d8cee 0x23a62508aac90bf 0x59a487c2550771) (w 0x19c006499f894a 0x5a60b4818680cf 0x10da0c3c13902cd 0x1e043ab4aaf9a7e)) (q (w 0x5742a885fe961f 0x16cc1a28de4971b 0xebc78d8254868b 0x2fde4cf876a974f) (w 0x30160ae87890771 0x34fe20484a51959 0x3d044804dc98a86 0x25604a800c9bcb)))))) (q (q (q (q (q (w 0x23d26fec10b060d 0x385648b8e0789ae 0x387a605cc0b1201 0xb6c1c18299026e) (w 0x2a2e54580329c3f 0xe245a584a11455 0x3474367813902ce 0x399624e86748713)) (q (w 0x247a2e4c5c91201 0x149c68a4ecd8e82 0x32e63448cb88a4f 0x81a68acbb110ad) (w 0x1d0448b42078d66 0x3bf63a089329dd7 0x246677e8eeb1231 0x252659e8ecd1291))) (q (q (w 0x24644c7834d1265 0x2466206861e869b 0x1c0a59ec96d0019 0x2a820e6c621039a) (w 0x1cc431281cd0d4a 0x2c6c2a78783099a 0x19144c781ef069a 0x1c5c79a8f3912f6)) (q (w 0x233c6748856839b 0x265444d4b1b8756 0x2c6c46488ef10a2 0x222449d83ab1272) (w 0x217c10b8190932b 0xb640d786bf1412 0x1c4c0e6801b132a 0x25ec322898f03de)))) (q (q (q (w 0x1c4c65541918e2e 0x6442dd898f03de 0x27b473441918e2e 0x15620e6c97b0c8a) (w 0x392a16ccd1f0bfa 0x6440e682d9106e 0x19144c787171e72 0x263c725419192f6)) (q (w 0x3ce44bd86451436 0x37244e541cd8322 0x347c3128a8485b3 0x7bc0e685471276) (w 0x6460c8897b131e 0x7bc49d834d1541 0x25ec3128191131e 0x4143b041cd8d4a))) (q (q (w 0x7bc1a6898f1276 0x7344e7898f0322 0x189a0c8c97b0c8a 0x1ea43ae41cd9336) (w 0x15662c9879883df 0x13423ccc7150321 0x3d4c013867b1bde 0x95e0f58b1d04ae)) (q (w 0x2c0a1a1c343075d 0x1bb424c44d186f6 0x246c4a789290afe 0xde41d9449991f6) (w 0x1dac5928ab490bf 0x2c8248dc77506fa 0xc6c5b949958d4a 0x1d3c4018ba51946))))) (q (q (q (q (w 0x15fc26e85191532 0x3ec0818ca2950b 0x23c0458b3c9543 0x2ad657087b68117) (w 0x28c628c8f551461 0x122c3ed881307f9 0x328c2f58c6b028e 0x204e28c8c63151a)) (q (w 0x2a361b68ae10ec5 0x34f4349898b0bbd 0x3634025800d03f2 0x3d64107802913a2) (w 0xcd41d883b30f6a 0x12e1ba8cd71016 0x1c3c2efc52509dd 0xcc36889f68d27))) (q (q (w 0x135428989c09317 0x135428985009637 0x39f459c88c2963b 0x2cf62c78bb09673) (w 0x2322655c957125d 0xeca674cd631cba 0x33a47884d3d86a6 0x3726596874a99d3)) (q (w 0x140c507807b109d 0x33d2427c8591e02 0x37b44894859809e 0x2045ff49039206) (w 0x259600b89648103 0xd0a0ccc7450331 0x135c27f434385ba 0x283e2bd8d5289ff)))) (q (q (q (w 0x26a04fc007013d 0x1c076409b800e 0x3b600480ec800f 0x32004c00900e1) (w 0x37c006406180c2 0x1c63678674801b 0x2d3206fc26b1b95 0x38c6ac4b4d8d86)) (q (w 0x277e29789de9aa7 0x1412319c6331729 0x98462a45058e7e 0x13fe29484fe972b) (w 0xd2a501c00b1405 0x1d641f44c558e42 0x213e27e884e87d3 0x3af2654c70d1951))) (q (q (w 0x1d1c6744e4b9d06 0x397628e8a6899d3 0x30aa5a3c513168d 0x1db43b54c2b8e66) (w 0x105c20c84ec8edb 0x106609b8c4e882f 0x39a612f805304e9 0x59616b854502c9)) (q (w 0x17b2376c6ed19e9 0xd7c3af4e7d9a02 0x1d8275ec6b31d07 0x1af47414ecd86c2) (w 0x10bc671875e9d07 0x185e6b986170f4e 0x165c769846f14ed 0x15e02b84ee9dd7)))))))) (q (q (q (q (q (q (q (w 0xcdc0194f018b32 0x9447a48f1b894a 0xdf416883b09e73 0x35c01684489e83) (w 0x1cdc2b38563190e 0x1cfc45d402d89ae 0x3d9628988b49ea7 0x3da60ae82d3076d)) (q (w 0x18bc4c9870d1491 0x26e09a809a9327 0xe227b5c49d030d 0xe265418d1d06fa) (w 0x6bc50382d11b71 0x27de4cd89f69edb 0x33da69fcd3f1395 0x1e244de4f6f8646))) (q (q (w 0x1e242494f7182ba 0x19041288d490dfe 0x30e45948bf29ee7 0x2b743a74f758d86) (w 0x2b7612c82a90656 0x31227bbcdb9052d 0x13747a68c0d0006 0x3c5409780ec9893)) (q (w 0x3c5409780069e2b 0x1de43648d869e2b 0x3de626186fa9b0f 0x125c37d4f7b8c7e) (w 0xa27bec7790d92 0xec40ad8f7f849e 0x3e063c489a10766 0x21cc15d82c71c19)))) (q (q (q (w 0xad470642bb90ae 0x3e0e43988cf0586 0x2eb27c2cc7d1e95 0x246e3058bd51236) (w 0x104c48383cd1261 0x238c00e891b12f6 0x228438a88f50aaa 0x222415e8937054a)) (q (w 0xaec7c18ea310e6 0x187c24a8032879b 0x18f4592899b0df6 0x228449b8785079a) (w 0x19fc44482a5057a 0x21cc7c182bb1d46 0x34ea06fc0df054b 0x57451283cd8aa2))) (q (q (w 0x24dc28986f69237 0xa925d6c2a501be 0x15e448d4bd58e3a 0x246e751874f1c96) (w 0x300c70782f314e5 0x3b4c23789331262 0x2c6c48d87491992 0x3a6c49d8bd511ea)) (q (w 0x9ac7c183910576 0x24dc7088e87054a 0x24e44838bad01be 0xcc3668e5285e7) (w 0x2c9475182f306fa 0x24dc15888a11f06 0xbce15d887301be 0x195c25f84a50df5))))) (q (q (q (q (w 0x9f40348d7b0052 0x3e14756824f073e 0x367c7a581b502ea 0x12fc53586fe873f) (w 0x1a46bd80290cae 0xe841d2827d0446 0x24ec0ba8179073e 0xd4c1be81b51d36)) (q (w 0xbcc7a58d9f1f0a 0xaec1508ea30cfe 0x24dc15888a11f06 0x88e152887301be) (w 0xac4450837d1cfd 0x24e443980df126e 0x342448b42f39f06 0x245c072808a873f))) (q (q (w 0x2d24471851d16d2 0x6c43a8840b0c3e 0xa5c48380750066 0x266c1798f4b1366) (w 0xac44508223164a 0x21cc15280df126e 0x19fc15082bb1f06 0x15fc491408b9d46)) (q (w 0x88e342898081bf 0x6a443942a59266 0x25fc69287ef0ff6 0x24c445d86851e62) (w 0x107420d8933119e 0x17c445085071536 0x3404766836f024a 0x2ccc36c82a519a6)))) (q (q (q (w 0x1ccc28e8f550ec2 0xaee35b89328353 0x1ccc3ae85950352 0x2f8c0d442f388e2) (w 0x1ccc54c84af05e6 0x1bfa0d4c51d1246 0x2a6415242f384a2 0x1d7415d84af180e)) (q (w 0x248c39987611eaa 0x24c71443a18a3a 0x10764cd86fe8837 0x2c0a3f7c40f1c61) (w 0x1bb23fdc50b0122 0xb5c20d491b8b0a 0x6260c48f668837 0xca23dc26308f5))) (q (q (w 0x246404b4bad8b8e 0x31cc4394bd59336 0xc0479e8916980f 0x10542fe8c071176) (w 0x2ccc38b8889120e 0xea457b45fd91ea 0x133460387051176 0x17f447188371a46)) (q (w 0x1c54444885711ea 0x1e2433f87171436 0x1d7a2feca431666 0x1c34671866b0452) (w 0x276c6bb82a5088e 0x161458d881f19a2 0x13bc01087a70e92 0x1a1439a80591e02)))))) (q (q (q (q (q (w 0x145426a89330d06 0x228468c89b2888f 0x1d7c1a9836d060e 0x2c6c6bb82a519c6) (w 0x1a1439a8f010f4e 0x28426a89330d06 0x111c444832f0a2a 0x241c5998d871276)) (q (w 0x266c6888032888f 0x301c0b445158f12 0x3c5a888bb0386 0x22c4998685088e) (w 0x5a6439863b0e8e 0x26840348cbb0765 0x25f4139444785be 0x1cd418c825b1d7e))) (q (q (w 0x96466182a48cd7 0x386c49d8bdb19da 0x19ac45d8d8706ee 0x215c22388890b62) (w 0x1cd436c84d502d2 0x55408d87890722 0x22c3d3801d0996 0x1334471851d0e8e)) (q (w 0x3cc43f489071666 0x1a0c07787af106a 0x5620b4c9330d0a 0x215c2a58159826e) (w 0x5a447a83dd001e 0xa40778f31101e 0x74119824f0c76 0x1a0c6a486fd10e6)))) (q (q (q (w 0x132c25387891266 0x24dc26688e30a3a 0x19fc59985150bfa 0x16ba0b4ca43120e) (w 0x338c53d4447849e 0x4f448b898f1276 0x24cc2f585f10afe 0x123472c8bee8b63)) (q (w 0x20942d884b90916 0x1b6454c80210f4e 0x1a0c34287351666 0x1de44fa44b99266) (w 0x6a42d8893b094e 0x1e9c599867f0972 0x1a1439a89231532 0x2a122d8c9330d06))) (q (q (w 0x303407880830626 0x1d3c2b387d30f72 0x1374651811d1906 0x1cd42bf851716d2) (w 0x3a72189c9330d0a 0x263c38b83010322 0x1c5c5bc8cf88be3 0x25ec70a89311266)) (q (w 0x33e2335c9370e2a 0x222470f88bb04b6 0x385449889330e2e 0x2ccc3b9871512f6) (w 0x203e45f8d348fd3 0x1fa449d8c0314f5 0x3a82335c7210cd6 0x1cc43b987830f0a))))) (q (q (q (q (w 0x2ccc38b88890c7a 0x17c437689168fd3 0x23d473c8b330db2 0x1c543f4850d0aa6) (w 0x22223f4c66b0142 0x22ea412c7170f2a 0xcf4412497d980e 0x215c59982d51a46)) (q (w 0x245c2c28e150cd6 0x3c8438a88f512f6 0x1c544bd8e150e2e 0x19ae49987351d0e) (w 0x19ac31e85fd0a29 0x38522fecb330cfe 0x2ec444445f18be2 0x1c5c2f88e790cd7))) (q (q (w 0x17c62fe892311ea 0x17c442b82e70fd1 0xe1c24b80328be3 0x1dcc36489b70df6) (w 0x364449845fd8c7a 0x276e4d58916904b 0x27d66128799122d 0x9ac2f3898f0f61)) (q (w 0xc6417889db13ea 0x1bf458386d693b7 0x17b468082a48daf 0x15fc2978a991eaa) (w 0x3a4c326892311c6 0x2ccc128867f0dfe 0x2a164038b3293eb 0x3a14583ca2d1275)))) (q (q (q (w 0x2ccc5428bb18d92 0x2f6e1d286fe950b 0x3dec26185d70f1a 0xa540198ab91486) (w 0x102409c899b0c4e 0x1645574ab98c7e 0x26cc2f58889094e 0x24dc2c78a51119e)) (q (w 0x143429e85431246 0x215c4d4850b11ea 0x18fc2048bed0032 0x19fc5998ab9150a) (w 0x2645ea4aaf8e8e 0x18fc2048a29155e 0x5ec5994aaf9666 0x3c0c48b4137826e))) (q (q (w 0x148428084dd02f7 0x2ae61f78aaf120e 0xfec0968e6107d5 0x153c3c187150066) (w 0x2ccc2668ab9126e 0x2ae6542801910ae 0x1c5447a84d51679 0x241c49187171112)) (q (w 0x12e449b4b3d955e 0x2ae4491851b167a 0x238c557890710ae 0x222402f8c3a8973) (w 0x1f2c16787c10f2e 0x49404184df0532 0x141c28083530082 0x3a143b08b1d1532))))))) (q (q (q (q (q (q (w 0x396448b898f1276 0x28413f89370a32 0xe0445d40419246 0x222414c89db0066) (w 0x248c020871705b6 0x2abc4838a8510e6 0x37a414c4041826e 0x2d8471244df826e)) (q (w 0x1f0407183088f83 0x94c49d820f0432 0xcc37d86ff0eee 0x37a454e829f0c3a) (w 0x10426684df05a6 0x18fc33f83ef0972 0x238c09b8a851666 0xa3c1c081cc8083))) (q (q (w 0x7346a98032839b 0xa620e6c63f1452 0x3b720e6c1cd1c92 0x168c48b8065185a) (w 0xf9c4918a0d0afe 0x4cc76e420f919e 0x13342a8843b017e 0xa641698033041e)) (q (w 0x18fc51488891bd2 0x2fe5998137039a 0xb3c14c8ee30065 0x28a409b80bf0226) (w 0x376a05fcb330c7e 0x29ac3134137826e 0xe1c14783e71276 0xa920e6c3530702)))) (q (q (q (w 0x233a107c397046a 0x172c491428f961a 0x24ec4c789171356 0xc2676f8749051e) (w 0x4dc16581cd1aa6 0x4de599863f1452 0x18fc51483811aa5 0x276c49141cd9666)) (q (w 0x12e65998f471176 0xc2448385210b61 0x2a140458b330c7e 0x23d2184caaf0e8e) (w 0x24dc184836512fa 0x4dc44481cd0972 0x6442b8b330c7e 0x1040198a85017e))) (q (q (w 0x2ec430f404191c6 0x2fe59984030c7e 0x29ea09bc5c1122d 0x1b2449d81cd8d4a) (w 0x238c05f80408613 0x2fe3658b488083 0x10659988e30082 0x17c2184c3091665)) (q (w 0x174448b43658e2a 0x137e5d282228973 0x2a644998f551abe 0x24ec14c82d310ae) (w 0x143402084870bae 0xeec48b857f1292 0x142c52189230e8e 0x24cc7aa84de8b63))))) (q (q (q (q (w 0x24dc3ae8a99185e 0xa64439885705aa 0x46c0208e43164a 0x16c401985d91276) (w 0x1d1c1dd8949122e 0x142c52189230a1a 0x17341cf893a89bf 0x137c1a98c7d06fa)) (q (w 0x137e7aa82a4873f 0x3a143a7813d08e2 0x1de418789231276 0x3e41db83af0f12) (w 0x2b405782330276 0x3c24385350386 0xa4c14a8033126e 0x18f4439808b032a))) (q (q (w 0x246440386290c56 0x264049809710ae 0x2ccc3a3839f00ea 0x2b61848a2b0082) (w 0xd84057c2bb0549 0x1d747aa84af0ec2 0x1ccc05688cf1532 0x189a056c0410a5e)) (q (w 0x24ea07cc641035e 0x2b6056813d9506 0x2b449b863d0c3d 0x248a056cb330612) (w 0x3a22056c0ad1486 0xcc1dd85d71292 0x103c6f442938e8e 0x11c410742bb815a)))) (q (q (q (w 0x233c76f8a610e92 0x171c3938bf0841f 0x2864056439f85aa 0x70c6898422895f) (w 0x16c631d8535001e 0x22241a58d531175 0x24dc2d888571e96 0xa641508b330cfe)) (q (w 0xe7c04c829f032a 0xc2402084151666 0xa64712840f07de 0x6bc439861b153a) (w 0xaec2578099053e 0x2b609e80ad081a 0xb3c14c807516d1 0x294450688571112))) (q (q (w 0x233c3bb89230afe 0x24dc28e8cfb136e 0x241c18480411666 0x263c48b8949015a) (w 0x2ccc33f85fd0e8e 0x4743a48398827b 0x22c10785031dbe 0x147426e874710e6)) (q (w 0x128407c420f919e 0x121c2fe8937041e 0xdf41c383830066 0x252448b813d06a6) (w 0x2ccc33f8747131e 0x2b448383090082 0x83e38a8300827b 0x2b5c45d82bb922e)))))) (q (q (q (q (q (w 0x1e0c49187b10a2e 0x10541f7840b085a 0x2b4483813d0082 0x2ccc38b863d150a) (w 0x2ccc31e83090c3e 0x18f4208861e870f 0x4bc39382988733 0x18f478f8d590dfa)) (q (w 0xcc005867f0702 0x10540568a850732 0xe1c59983090082 0x1bf41198cee870f) (w 0x22ec1ab87b10f06 0x1c5c31e8889070e 0x233c1848b330cfe 0x2a14045813d1276))) (q (q (w 0x270415243878e8e 0xe6623884dd0b16 0x343c1ce81bd07b9 0x20846b98aeb01fa) (w 0x1b643d982a5101a 0x11c431d83231666 0x2e646bc41bd941a 0x2c6c676870f0e46)) (q (w 0x1d841af8399037a 0x179c28e8a0d08e2 0x1bda0dececd0352 0x35cc37b43999636) (w 0x3b342388399054a 0xf763418932873f 0xf741cf8aa90549 0x260a1cfc3991d9a)))) (q (q (q (w 0x28cc11681c3001e 0xd7c1cd8a611642 0x6f4444839f046a 0x18ec0d485e71d9a) (w 0x21cc0458387126e 0x1041ee88cf150a 0x1d1c09e893b1d0a 0xd940dec0ad120e)) (q (w 0x23d426a8f00846b 0x3d521c3c51d0e3a 0xe6e09e893b1d0a 0x245c1a9884716d1) (w 0x2c9401985bd0ec2 0x241c0d4851d1d0a 0x1d1c09e893b0116 0x10418480ad100e))) (q (q (w 0x215a1cfc1bd1666 0xe64152839f070e 0x241c1cd8e8507ba 0x104056813d1276) (w 0x1d3c07e89fe870f 0x108a02ac32b00aa 0x15415283f3091a 0x18ec28e83dd001e)) (q (w 0xdc43e6880480ab 0xfcc3b087e10696 0x26c43b043718e42 0xa94195874f062e) (w 0xe1c444805506e2 0x24ec742827f07ba 0x21cc1c88907027a 0x2b40de88070116))))) (q (q (q (q (w 0x1d1c59980410612 0x374448b40558736 0x46c6bb84dd037b 0x24dc28e81a900aa) (w 0x3a14403808b046a 0x2b4483813d1276 0x2ccc3a380410612 0x1561f387608083)) (q (w 0x88c068831d05f1 0x2ea45ae819b032e 0x15a2056c68504c2 0xbe417e87490cc6) (w 0xcc24380ad01a6 0x24ec4c7837f122e 0xf9c1a983dd1d1e 0x24cc45088bb04c2))) (q (q (w 0x21cc3a3808b0082 0x3a2a056cb330c82 0x2ccc1a980ad1b0e 0x13742e18906815b) (w 0x162c3a780f50ace 0x3d543b0836f054a 0x22841ee838d1276 0x1d1c48b89490082)) (q (w 0x2a5426f40d3890e 0x2974189413d87ba 0x24ec2eb81a9920e 0x1044508a99027a) (w 0x14bc48b84871292 0x1d1c599863f11c6 0x24ca069c0d31246 0x88e1b68b210d72)))) (q (q (q (w 0xf24247865d16d5 0x1d3c07a85690ace 0x1d7405782358b16 0x245c4a483dd1eaa) (w 0x34c019811b0e8e 0x17640d48922815f 0xcc057893b071a 0x104450891701a6)) (q (w 0x2be599863f11c6 0x167c2188a991245 0xa425f844b090a 0xcc4b68ebb09ee) (w 0x25cc18280e7124e 0x3bc56e8889065e 0x24cc34286b71302 0x1d84593836f1176))) (q (q (w 0x39405683dd0eba 0x3a1449d82230cfe 0x18fc32080af131e 0x2b602088a11666) (w 0xca057c0e712e5 0x165409e40d393da 0x24ec74289230742 0x130c1798d4e81cb)) (q (w 0x121c07288e31c12 0xcbc069890702ce 0x14544cd80411142 0x263c33f8b33015a) (w 0x3cdc3d489328353 0x24ec491851914f6 0x34c48342239142 0x1040d488890446))))))))) (q (q (q (q (q (q (q (q (w 0x19fc59980ad0a2a 0x2f6c7bd41a9931e 0x241c07288e30986 0x6a4019848713da) (w 0x14544cd80411142 0x263c33f8b33015a 0x6a659388a081cb 0xd9c02a42f39276)) (q (w 0x15602088a11176 0x396072898f1276 0xca184c0410351 0x2fec47143139efa) (w 0x2ccc28c852f120e 0xe1e2538da286e3 0xcc59980ad13d9 0x27d41d28d4e8733))) (q (q (w 0x130c7bd8e090dfe 0xe8444488e3065e 0x121c1cc89070446 0x24ec18488bb0066) (w 0x252448b857f0626 0x266c28a892301ca 0xf74599867f0e8e 0x4f2072c0ad0082)) (q (w 0x15fc3998a9917c6 0x4f61b880411142 0x241a184c37715f5 0x2bc44483bb0446) (w 0x4f448b85e306ee 0x179c07280410eb2 0x245c1c386fa815f 0x2bc49d898f0ef2)))) (q (q (q (w 0x2b4599867f06e2 0x1e240b486fa815f 0x2ccc33f80af1246 0x2b65998bb1015a) (w 0x23d44718f571335 0x14bc1b88857120e 0x2ccc29985190a4a 0xe141878cda815f)) (q (w 0x137476f874f0ace 0x263c4a489170afe 0x233c3a38d991276 0x24ec74289e281cb) (w 0x241c46785d9027b 0x10445080ad01ca 0x1542bf8bee81cb 0xa4a02ac0ad1dbe))) (q (q (w 0x1d3c07285ed0726 0x233c05789170afe 0x1d1c4c78949015a 0x17b430c856681cb) (w 0x39448384dd16d2 0x15fc3a7820d064e 0xf744c78949122e 0x1d1c05688cf015e)) (q (w 0x228409e805505e2 0x15605688cf0082 0x22840568d99119d 0xe3449140ad8082) (w 0x154056893b015f 0x1dcc24b8dcc80ab 0x3964ed8dca815b 0x19fc3b980ad0df5))))) (q (q (q (q (w 0x2ccc02a89370c7a 0x1540728936815b 0x4f6153882a81cb 0x1c5447a80411142) (w 0x15449b87171112 0x88e6ef862082d3 0x5a442b8a1b119e 0x39449187171112)) (q (w 0x2284056893b06ce 0x15449b863d0082 0x22fc11140e59666 0x24ec31e8a1b119e) (w 0x222402088a1015a 0x15449b8b330e2e 0x14ac02c8cf482d3 0x238c48b816910ae))) (q (q (w 0x133447a83011112 0x19fc37d87150e2e 0x39445d8b330c7a 0x23d20b4c055126e) (w 0x356c38a8907195e 0x1044508055126e 0x368c15d42239246 0x24dc11188e30a62)) (q (w 0x88e42b892300aa 0x15449b872d0fd1 0xb9c40788ce8527 0x18840ca82930e62) (w 0x5a411187171112 0x1bec25380e51176 0x15449b863d0cfe 0x2284056893b1666)))) (q (q (q (w 0x1c5c77740e58082 0x1e14056893b11ea 0x2ccc07287831246 0x24dc38a8055126e) (w 0xd344f340ad80aa 0x2b4364893b0d4a 0x10602088a11666 0x24dc0208365119d)) (q (w 0x28b437e404180aa 0x123c11a82a480ab 0x3d5464e85630246 0x16141ee875d0ec2) (w 0xe3449d80ad89ae 0x1d1c7828949122e 0x57474789bc81cb 0x3a1449d8b330f12))) (q (q (w 0xa40ac803282d3 0x195c00e86fd049e 0x1e2426584cd098a 0x326c2d741598a96) (w 0x1d7435281590bfe 0x1c8449d8e8502d2 0x57407288f50a96 0x19fc59980410f12)) (q (w 0x2c9c45d40e5871a 0x2ccc2658e1b02b3 0x10449841699276 0x8d62c58ae48447) (w 0x152149c4cd1bcd 0x24ec59987890cfe 0x46c4c040559d0a 0x1314014803301de)))))) (q (q (q (q (q (w 0x1bea077c20b0996 0x70c0ce80ef145a 0x154119824f16a2 0x19fc20a800f0cae) (w 0x2ccc3c4872107ba 0x275c43980e510ae 0x22c742893b0446 0x1560208e110e8e)) (q (w 0x3be3c482510525 0x171448b8a69120d 0x22820cec223131e 0xed41db82d102d2) (w 0x1e2433f8e930bf2 0x1d7435280551666 0x3a1449d876106a6 0x39442b8535033a))) (q (q (w 0x67402a825111c6 0x215c59988e30a6a 0x56c421405581ca 0x16bc2a485ff09ea) (w 0xf448b80ad11ea 0x1d7435286fb1936 0x64390893b1d0a 0x15426680ef01ca)) (q (w 0x19fc59980410f12 0xbd4726403d871a 0x159c08e803f0f4e 0x140c5508ca30e22) (w 0x1d3c106851909ba 0xf745418907007f 0x15fc4a480411d0e 0x248c3a3898f122e)))) (q (q (q (w 0x241a01ec03d00ab 0x15fc01f40ad9506 0x29e0538222807f 0x32201ec03d1276) (w 0xd9449b406580ca 0x11fc0af403d807a 0x118a064c0250996 0x248a072c74f0646)) (q (w 0x5a62c789170b76 0x100406581530065 0x67620280170a1a 0x29c0e1c38d1275) (w 0x156053893b00aa 0x245c4a4857f01c9 0x233c053893b131e 0x1c02072c747007a))) (q (q (w 0x39405742238466 0x29e47a80a71276 0x20442b183bf07b5 0x15470640e58042) (w 0xd3401e88cf141a 0x139c4bd89170b0a 0x29c02a89370082 0x15654a87a8807b)) (q (w 0x26e2053c645139d 0x1abc6a142938b0a 0xa9e2c587aa854b 0xaee2be84a90bd5) (w 0x328a189c57f0691 0xd262998b690146 0x26fa1a6cdd90dfd 0x40f643658e7a))))) (q (q (q (q (w 0x338c3ae41ed80be 0x19c76e43719d9a 0xe1e361867680cf 0x392471e849d0cf9) (w 0x24c5ce8d4503ea 0xe6e67089408733 0x27441cfcd191c81 0xe966e9876a8743)) (q (w 0x37a43b643c98eea 0x32438a83ea87bb 0x647a3843d0796 0x13343c186490a9e) (w 0xfae08287648193 0x100601384831dd9 0x38ec49d86a507d5 0x2eb41f5c5e515ee))) (q (q (w 0xe344bd8df31ca2 0x128438a82db0e26 0x3042ff84011ae2 0x153c39880c907f6) (w 0x10463248783099a 0x16dc0118ca71dd9 0x38ec01986c30b82 0x17fc25084010822)) (q (w 0x1c4c6b883fb0182 0x19243c18731099a 0xfee38a80c90a9e 0x142c1f584a51c75) (w 0x3d1c6f98e510176 0x3b6450183cb12f6 0xb6c2668713071a 0x19243c187310192)))) (q (q (q (w 0x2ee1fd87150a9e 0x30840608d851e8d 0x19243c187310176 0xfec38a80c90a9e) (w 0x9c2408eec8177 0x1e0c26683fb0176 0x341c45d40bb8c92 0x32672483048183)) (q (w 0x100c21e8ed909e9 0x1554796801913ee 0x190c2a780bb099a 0xfae0aa8f608797) (w 0xfee6f983011671 0x2c2200ccb7120d 0xa62058c0fb01fe 0x1c1c02d44119e32))) (q (q (w 0xefc22444239376 0x65e0cb828a8863 0x1a4a225c4ad0bd5 0xac443d426d84da) (w 0x1d4414c4463915a 0xff2004c0730012 0x2faa23fc3db172e 0x19046a443c18782)) (q (w 0xad40b58c1c891b 0x3c5a15ac27304ee 0x9ac17881bb1722 0x123e0b5818506ae) (w 0x3640158c130e21 0xadc02f829309d6 0x1f0c3e9848f14fe 0x1eac3d387eb0fee))))))) (q (q (q (q (q (q (w 0xc6415a80370f5e 0x173c12d8c330e72 0x278407b8b2308e2 0x166a149ccbd06ae) (w 0x36c438885e70ac2 0x2c8c238873904b6 0x32f41ab89e101ee 0x1a2c32d803c856b)) (q (w 0x96c61987af106a 0x278407b8b2308e2 0xa4c36c8cbd06ae 0x23d418c8cf68527) (w 0x123e7a28a5a856f 0x233a15bc2b7122d 0xb9c50542938526 0x129e18c825b0542))) (q (q (w 0x22840be86bf10e5 0x4f477c8c6d0036 0x286c39888570a9e 0x4f63c3831904b6) (w 0x4f431e86450555 0xadc4bd84a704d6 0x1c5460088f50526 0xae01580d8827b)) (q (w 0x24ea0bec6391bd1 0x4f479a4293827a 0x1d1c1c6848e8557 0x33dc48042b78556) (w 0x4f418c82b71242 0x38e40b6413d8556 0x30a449142b78416 0xa4c155838d091f)))) (q (q (q (w 0x138c0b58aa28527 0x263c24742ab8ac2 0x152c42b448f871a 0x72e0e588f4894f) (w 0x3872254c293126d 0x1c42257c77b0d9e 0x8a40fe44bf856e 0xc6412d82f91546)) (q (w 0xaac25f41fd8e72 0x162c662847104b6 0x8a639c83190e9e 0x29fc13b82bf03d9) (w 0x1f143fb80790452 0x24043d087af0f56 0x157c67b858b123a 0x11c466f8ad504b6))) (q (q (w 0x123c36c874f198a 0xaae39c83190526 0x173c4f0802b1825 0xdac6098f0a8057) (w 0x34144a1436986d2 0xd4c1b48893154a 0x13ac02987110056 0x1f643e287f703da)) (q (w 0x21cc3d087af0f56 0xa8415e82bf0202 0x96c1358a7f04ee 0x33142388cdf15aa) (w 0x1ce418c848f0e9e 0x364091802a897f 0x96c27580530e22 0x26ec18c874f198a))))) (q (q (q (q (w 0x5ac787402b8e72 0xaf40c2800109bf 0x1fac0fe802b04e6 0x1eec3d787d30f92) (w 0x337c56a825b1376 0x1ce418c874f08e2 0x137a271c4bf198a 0x1c440c281fd0086)) (q (w 0xadc3ec87eb0fee 0x2b5412d87a10f5e 0xc643a7847119be 0x1fd2021ccc50e72) (w 0x3dc55181fd02d6 0x240403c84df8086 0x2b543a784bf09c6 0x1b6439c8cdf0632))) (q (q (w 0xbe2271c2ab091e 0x14c015871106d2 0x1e4021827709d6 0xc643a78cc504b6) (w 0x1ce44dd89550556 0x23f43dd87c90fa6 0xa4c271848f0db2 0x337c56a84de8057)) (q (w 0x12fc39c83190e9e 0x179c60f40438952 0x6ec15e87b1062e 0x337c13584a90086) (w 0x123c3a78cc508e2 0xac27387390632 0x5b403c893a8087 0x15843f5825b0e22)))) (q (q (q (w 0x162c3d787f703fa 0x337c3a78cc508e2 0x123c36c8ad50e72 0x24da0b6c0430632) (w 0x1fdc0f681fd857e 0x9dc3d087af0f8a 0x10c2c5816d14fe 0x337c238802b09ce)) (q (w 0x96c662874f15aa 0xae14987390632 0x33dc02f4043926a 0x1f643e287f706d2) (w 0x1814301879d0f3e 0x3d7417d8931006e 0x3ae41008c3310e6 0x24dc49d8c11057a))) (q (q (w 0xac247829304d6 0x404238804314fe 0x196c18c82770e9e 0x96c3888cc5007a) (w 0x29fc14981fd0e72 0x158406c416d8632 0x30cc49d82fb06d6 0x1f143e987a10402)) (q (w 0x11c4247825b0f7e 0x1ce418c874f198a 0x7b40fe805e83db 0xa4c0b684eb0076) (w 0x1ce43a7810114fe 0xee12d831904ee 0x3da20b6c0950065 0x3dc43b341ed8f12)))))) (q (q (q (q (q (w 0x21cc154889f112e 0x19842e741fd857a 0x1ce412d87110696 0x307a100ccc50526) (w 0x154400e42778ac2 0xa9a155c0c3018e 0xc643a784710452 0xec662820b0e72)) (q (w 0x80427582768453 0x278413983171822 0xac12d8c55057a 0x1ce418c874f08e2) (w 0x80601d8cc50416 0x9cc2758229183d 0xadc388820b0bce 0xc643a78cc508e2))) (q (q (w 0xc5c39c825b0076 0xafc56f8c1084ef 0xec105802b04b6 0x1ce418c874f08e2) (w 0x196c2548857198a 0x307a153ccc5007a 0x27840b585611766 0x21cc4de83530b9e)) (q (w 0x57410082b70e22 0xa9c12d85e70f12 0x11c410587a70086 0x331439c83190e9e) (w 0x11c460e42b78076 0x82c39c83190e9e 0x36215ec03b198a 0x5ac17b82fb06d6)))) (q (q (q (w 0x36611482bd0002 0x1f6415b8db10376 0xec105825b0f42 0x1ce418c874f08e2) (w 0x7b44914229998a 0x21cc1a9825103fa 0x3dc18b820105f2 0x1d3c02182290b2a)) (q (w 0xe4439c831904b6 0x1a2a021c4a9054e 0xad20f6c20b0cc2 0x1c445d982bd0376) (w 0x1e9c41a882903da 0x5ac07b87af0f42 0x235c1ab85cf13c2 0xec105802b04b6))) (q (q (w 0x1ce418c874f08e2 0xae1498043198a 0x96c3d087d901b1 0x1d3c238803b0416) (w 0xee66287390632 0xec07b8b6105f1 0x1d3c12d82f10376 0xee39c83190086)) (q (w 0x2d946d8820104ed 0x10c3a7826b1bc6 0xec01587390632 0xee2a48d3a8057) (w 0xae247802b1275 0xa2021c5350849 0xb7c60240d98496 0x5ae3a88edc81ef))))) (q (q (q (q (w 0x142a0f6cd410485 0x7f620686290832 0x27fa100c7b51e29 0x1d82114c0590a56) (w 0x30dc29c42438e76 0x326213bc0931c06 0x3401442b585c6 0x3ce434b89ae856f)) (q (w 0x7647af42bd81de 0x284459042f782ba 0x5c12b42f9958e 0x187c25083dc84af) (w 0x2a0c537890685f7 0x17b2057c0af10ae 0x22742bf81450a36 0x2a0c0578897113e))) (q (q (w 0x191436783c9014e 0x263c48b8857071a 0x22ac5658e6e815f 0x65442b80af1222) (w 0xbec05386211506 0xe92053c6450d9e 0x140448340af8ee6 0x2aac1c68b9305f7)) (q (w 0x3c4c33b43178eb2 0xc5c12b83199586 0x1c5417480af0e2e 0xfbc0d68a83014e) (w 0x1b3c1e4861f0c42 0x29e322898f071a 0x2c1a057c1cb1471 0x27c4455425787f6)))) (q (q (q (w 0xba6057891f11b2 0xc0445d82931775 0x1c5c6e5872105d2 0x1c4c38a82e987f6) (w 0xc5e31280a71276 0x248a142c3fb0509 0x3d1447a82ff1a2a 0xcc656853f0ba2)) (q (w 0x1c546e5861f0da2 0x149a1a5c6450e26 0x372c60b8f4505fe 0xbfe2e387130e2a) (w 0x2eec45d82931b95 0xcc17f83010e42 0xb6438a834b081e 0x3cac4c642ff8c8a))) (q (q (w 0x3d143528621039e 0x5440658de9160a 0xeec20780330122 0xbfc50d85470ff6) (w 0xfec49d86450e42 0xb9438980a70e2a 0xfec3ae41cf862e 0xbea17fc7130e2a)) (q (w 0xbee5c9820f0826 0xbec45d82931de1 0x187c1f787611b96 0x73c32282ff0d4a) (w 0x24ec38a83fb0c4a 0x215a149c713014e 0x241c48b85851426 0x83c47a893905f7)))))))) (q (q (q (q (q (q (w 0x286c38987151b96 0xc5c0e786450526 0xa9c7788ef285ff 0x372c49d82ff1176) (w 0x18940e787130e2e 0xc5c1498a1b014e 0x125438142938c8a 0x10a438142a79512)) (q (w 0x339c3c28bc304a2 0xc5c17286450d86 0x1d3c4cb42ff8526 0x38c7a28307061e) (w 0x19dc0f08bf3041e 0x262c018862507f6 0xc5c41b8713014e 0xa4c2018715039e))) (q (q (w 0x7863228621035a 0x265c4818dd50a3d 0x311c7a2820f91ea 0x19fc65286a308f2) (w 0xc640f5824b03c2 0xb9438b8621035a 0xbfc322898b0c4a 0xc5c41b8713014e)) (q (w 0xa4c1f78715039e 0xfec49d842b145a 0x342c38980a70e2a 0xc5c17287310526) (w 0x28b430f42e58c8a 0x24ec32282e50633 0x1c4c053871507f6 0x5446f08b1485cb)))) (q (q (q (w 0x8c35181e08697 0x18840d6834b004a 0xa14352861f0806 0x29c389871505fe) (w 0x19144c582e50e4a 0x3b721b4c3170526 0x20ba1d2cc2d1bfe 0x19fc10743c99bde)) (q (w 0x3d141e4802703c2 0xd2c1b48073074a 0x18841f78403035a 0x1c9414286a50c3e) (w 0x20dc4c582ff05ca 0x189418b81cf0526 0x191438987170e2a 0x19346a44073814e))) (q (q (w 0xc40648130839f 0x36c227802883c3 0x38e0fa81f301c6 0x3b2446f852911dd) (w 0x230c67b88b6841f 0x144c44e42859166 0x3d460842939136 0x158c2b3820d08ca)) (q (w 0x1cdc2bf8abd0e9e 0x10242a287fa85cb 0x2c944fb42ff8c8e 0xd2e0448872862f) (w 0x243a1b4c15d0799 0xd2a10dc3b90436 0x1ccc518434b93b2 0x135c2bd85de874b))))) (q (q (q (q (w 0xf266648e0e8773 0x1d449c8859018d 0x23d448b851316d2 0x3c140ae82df120e) (w 0xf3638d85510e3a 0xa121e4c5130791 0xd4c1d8830f065e 0x1e2c49d8b270ec2)) (q (w 0x31221eec7211be6 0x1aa43d18da1103e 0x22d4459836f0d62 0x3d5425188c1116e) (w 0x2d7c59387610eba 0x204a20cc72112b2 0x66662688030332 0x17244808913118a))) (q (q (w 0x106443d892f1242 0x106639089590826 0x1b649785c900d9 0x10962778cdd11e1) (w 0xf7616f871b07b9 0x2284044871d04aa 0x3d142124255879a 0x9f438d804f00da)) (q (w 0x256420c83dd042e 0x2841c887210826 0x95438e834105be 0xf344508089082a) (w 0x3d5454c8c4480db 0x23cc48d891484ab 0x3cc090434184aa 0x32744e083b914ce)))) (q (q (q (w 0x247c48888ff125a 0x1d847aa836f0682 0x25642098df31e8a 0x2841c8871b0e42) (w 0x1b438e893b0db2 0xff2036c3cd1142 0x1ccc12a43419032 0x23bc47988ff1e6e)) (q (w 0xf0c66683da87bb 0x20346e085eb146a 0x330c54a8be30f66 0xf0423783da8833) (w 0x2140cb442589da 0x355c21284db17ea 0x1f3420c886f1222 0x1ecc3db8969101a))) (q (q (w 0x65e6618a9517c6 0x1d3c3a5888d1cd5 0x24144968b1b1dd6 0x65e54a8cc3032e) (w 0x10664938e8f0609 0x13bc45d804f04fa 0x28840cb870f04c2 0x10ae7aa87b28853)) (q (w 0x9ac132805d0f7e 0x306c02e444f8202 0x113c66187b30f7e 0x2c6c54a826b0202) (w 0x113e78e872112b2 0x264223cc07f1791 0x2c6c54a8cc30782 0x25a451f8f248783)))))) (q (q (q (q (w 0xf047aa826504c6 0x135422784f108da 0x10a478e8b1b152a 0x98e20a872112b2) (w 0x1f0c3d987df1521 0x121c01943c18f7e 0x13c463589910612 0x2a3403f83c100ba)) (q (w 0x369c2c685911e6e 0x1c2439989231ac2 0x10a478e84d504c6 0xe44390895904d6) (w 0xf7c4164263882a 0x382c1838ebb048a 0x3c441a983091d22 0xf7459387330ec2))) (q (q (w 0x25641c8826311fe 0x2c9c78842458e42 0x65c13088c284c7 0x358413183dd0e9e) (w 0x1054122830f065e 0x91639089590722 0xc3c197874f1185 0x9f420c88ba84c7)) (q (w 0x984277804f04c6 0xe441ee81970e1e 0x65e74d872112b2 0x1c3c3b082830a05) (w 0x3c7474d872112b2 0x206423c879a84c7 0x182430087a30f6e 0x2a546e08b1b09aa)))) (q (q (q (w 0x48459d42839986 0x16542c986b719c6 0x23cc47f8a4f14f6 0x98c6618ebf0506) (w 0x65c78e8a59152a 0x24ec38d82451d36 0xe4420a872112b2 0xd2c04482df0142)) (q (w 0x1c7403683cd1142 0x65e5ec890c80db 0x24b2122c32f10bd 0x21e448888ff0332) (w 0x1c844ac8413123e 0x2cb43a741999e8a 0x98e7a282850332 0x2dc4408842511e5))) (q (q (w 0xa0e28186870042 0x23bc01088110849 0x320418e86870506 0x104c0cc8dc9165a) (w 0x9847a2872112b2 0x27e2141c2f104c6 0xc147ac83af0276 0xa0c45d832f06f2)) (w 0x263c7a283910932 0x141c72112b2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(3,981874339568910491),(4,524944007422659008266870423701),(6,873801142919995547),(8,213307940339721),(9,4464607518427409997865),(10,653658939767295677173799763988),(16,224855228514332),(21,8389091381),(22,3680006817038777234305951219926092193789607957),(23,222656339492894),(29,72846082657523606574604448),(30,15704498285),(31,2535603294400072310737178918051916),(32,128658363621485),(33,36573843326437971049390105),(34,3357690259822614855699),(35,106663500767381),(36,12483518613),(37,77380587588807590206177463),(38,4868365159487937339417254643966105),(40,544964694386090003),(42,314474553411855059360237936693),(43,3394597273064513445913),(45,3579064713801609158685),(48,873787398689071253),(49,1117019715409215577),(50,534854479429344209761427701896),(51,7158151941202839290006),(54,628938224904782974736630227065),(55,954870333856481429),(56,1148547663124029642),(57,136904970133673),(60,1080933733517140009),(64,544983389372342303),(68,905329640121639065),(69,1135035760232996921),(70,869298094726267039),(74,873798943896756375),(75,968380584794800279),(77,963875334557728919),(78,117659959230615),(79,963870386755453079),(82,9445872506202152861883),(83,1148554809949610153),(85,3579051192005664382998),(86,2089046),(87,8043735284823563935866),(88,3246901707338422624264),(91,855784545655660693),(93,9187564039926101573800),(94,130303403532450),(95,132506654990537),(96,1144046259231064117),(100,927844889882189994),(104,27505866598602031528951835),(105,1085495069049020574),(106,1139534415615500477),(108,918840438735315100),(111,123153691680859),(113,8670884048183659585691),(114,2474681780118820306266206916411420),(116,7527140881267734954138),(117,121510263587013),(118,981891931754954907),(119,8892393616748611903657),(120,1270046982970499095),(123,72846082535912671397937305),(124,8892402627246200119465),(130,1144019870952112191),(131,8486466160783004581977),(135,633901471185425953764293410992),(136,864790093025484892),(137,873797844385079445),(144,23576414872910430543773720),(152,9371810783939551215786),(155,15100797018),(158,1121512863836889141),(160,4611978783192714027033),(166,55617340025842873998188680),(172,12483289143),(175,633893310309008307953239031960),(177,8523726955),(178,67707778903700019390783641),(179,123159665295518),(180,968342645603254357),(181,7158160948401892696212),(182,927848188148465815),(183,8855301948775836131449),(189,15101182042),(190,15571148991),(195,123159665295551),(196,596756921522908011636685324451),(197,71335294173754012357468323),(198,72846340749793457857699976),(200,1121524964774281385),(201,534850852614991881575043637396),(203,8855401042257195696217),(204,23021148768185741495732296063909690758320995360792),(206,315819425401255356970568266193768551751769),(208,2292169807873454201476234265092114),(209,1139543211641413805),(212,12214853691),(219,8633923006041897058458),(222,15100788826),(224,6166129849513340479509106300059656),(225,1843326),(227,123709555400902),(228,596757225156414555084433989785),(229,119860995530845),(230,16040059005),(231,77380144857966262361792681),(232,1135026958771068948),(233,74962256325246107747139769),(234,8634112159975696490618),(235,8855392002072592121945),(236,534854781291855223645763985544),(237,101716705083529),(238,1008922878186299481),(240,9371810783939551117471),(241,1117010368755073113),(246,752705931781798467545648693288),(247,38388007008280888606105630),(248,113262651236539),(254,8671010164919097647270),(256,77379296105051598582145175),(257,2398355983549021437997),(259,4685981958660092715053),(263,963886881912594521),(265,1135030266232471725),(266,1040455223477985475),(269,633897844407917567531686363296),(270,123159665295511),(273,9445818464107209818161),(274,279805884750276590171549270063),(275,963886880704323638),(276,3136275284443231682585),(282,563017029737947165),(283,4685981958660092715049),(284,4169256925424154697760),(289,8523702334),(290,77380661164111403821736096),(298,2576175541549400069886063700852760),(299,1144052860529270996),(305,23021148768185741495776875203507980209138352709656),(308,9371810782835945480300),(310,36573585126070731244216371),(315,64987622022591358665302169),(321,190836675097104999107219973626048753513701057195597848),(327,12886425727),(329,7896161326732369666102),(334,927847638728401050),(338,1765473183786131486),(339,633898146676441619514149888176),(341,68008866511834724789567636),(342,391848905669009433),(346,77379554359468630784417945),(347,7527145383217088184475),(349,436899197540229197),(350,77380587593328782959190185),(352,18611159552621400204623219047195181081),(354,756688308402659385),(364,1121523866067984585),(370,4612190479866279977042),(372,76776087826054970542047359),(373,15503843494),(377,17047142459),(379,37388918911824240144081513799740498056),(380,633883637278885666319550496876),(381,8043744270028894806069),(383,1040449724912836761),(384,136903896236219),(385,128658296529007),(392,15101255838),(393,4612235510914348392493),(395,72846340961473636802683033),(396,1044962120431558778),(400,3578961118364051087389),(406,22971952030670855738851356),(411,1153027620096835743),(412,112162871140533),(413,1139515171880214682),(414,116561655562329),(416,15053002574194771812418),(417,58337681374402168229200029),(418,633901773564549400996802396320),(420,36573585126074031523700757),(421,60755643698602216168300601),(422,596759038729728515203826802856),(423,7822257225510265978945),(424,76169411041232688092758165),(426,41210611658986027591526183109144150168),(433,481941791085051954),(434,69826572410959),(436,8892344074403931758745),(440,1751970082223644737),(441,38084041293694983679098910),(451,1085497268340842666),(452,77380661353286780111503543),(454,2089185),(458,314470926191642827008131072065),(460,581901339631698796372911521945),(461,9372081028507380973679),(463,64684652639374659298721943),(464,64684652639374659366084760),(465,17047617770),(466,38388007003771790749769792),(469,102266796671027),(476,544988887333380116),(477,1794263),(484,2454441459267689199617020734685236),(485,9187564043226247143592),(487,549495785495486514),(491,20106541040451789477260398259482116124),(497,7896161332234021961792),(499,15704998011),(500,1135039063198056575),(501,77379554409009875885883551),(504,968380583385440407),(506,34155991790794803000041513),(508,31133049908326391303356434),(509,1144052860529049723),(511,574473698879504701157432172697),(512,117653448876057),(520,927845989192491161),(521,119861130461267),(523,3394583760616297144391),(525,1040449723704877209),(526,72846488539946319787458718),(528,18611301549298688783222800738016280584),(529,4612122915975459151901),(531,76170591758967939838484661),(533,1751970082223407134),(534,42540184500305789576100482492153725096),(535,314474552046647362073450242092),(536,12175328513094859710533),(540,8892344063958369771673),(547,8892344074954492879025),(549,508960090381549647),(554,932356736383549611),(558,139654084771951),(561,9371765736944067092537),(564,29017651170518961557438492),(569,8892389116999288594608),(573,549497983914663971),(575,30830486434561701509111874),(580,1182071540368395342386426508947694912069132306),(582,77380144857966264375058601),(585,123159329726664),(589,1040445327000658083),(595,123709622493208),(597,4464575984433791311894),(599,1148547113099731137),(604,14429708378),(605,869297544701984918),(616,1044962120096538807),(620,17046134839),(626,15906611389),(628,26901735806749787940102194),(634,72846082657525255842046111),(636,572025879401341005),(639,544985588395778121),(642,69825901060143),(648,1067459227311104173),(650,72846488539946320928448670),(667,292766964684890131),(669,968391031161823382),(682,1121528811856863385),(684,2535541388933966876749973437087772),(693,562999986905235482),(695,8744815148463807750298),(698,6715371508047794724962),(721,1008922877649961085),(723,105564391481393),(724,918840439406518426),(727,123709890928812),(729,139103322218668),(730,553975743273934884),(732,810731503931039785),(735,1080966177231274111),(745,3579082729849587646541),(746,7896161328935487078458),(749,139653010899158),(750,17047175223),(753,17047175350),(765,596758434229893701691321483425),(773,8302003213204337139848),(776,4058752127208103010374),(779,2576175541549768973236843009376286),(785,4706090989896275897149655771136022),(793,4686017989107922690089),(795,4464621033074113126441),(796,15571149007),(805,1121528813467279513),(808,77378373754329416634458265),(809,105565599539308),(815,36876259370393850639769682),(820,4501501009324950741034),(821,6641264766282533322777),(823,69826572509275),(825,83569393803297),(832,8634085149369223168093),(841,4464548965584805978132),(842,130305014317181),(844,83571004612693),(845,138554573168874),(846,130857655681133),(851,8855491124150112944236),(854,9298113881829974696000),(864,38085258972482823352860702),(873,140203773485214),(874,139650460467310),(875,633902075796053851399440351408),(879,34156249946124945812029472),(886,37783064348010872052555800),(890,252231819058339862),(891,1482836),(919,8265096208206829166646),(929,481939041701814325),(936,873798943896707223),(948,1148549309236994202),(969,213859441066002),(970,3394597273064513642521),(971,216058464321554),(972,136904902926505),(973,218257487577106),(976,220457182003228),(977,224855362748446),(979,213310356422684),(981,217708402933788),(982,220457316237342),(983,222656205258780),(984,1144037462735388731),(985,213860246470686),(986,9445602264933326889115),(987,217708537167902),(988,3186967),(989,1747465382480486459),(990,77380144655277889508679840),(993,3252501),(995,1541641414099589639752234892959762),(998,3252503),(1000,3350807),(1002,3219739),(1008,688331235058777045461239054360),(1009,3318049),(1010,1747420847360221218),(1011,3219749),(1014,3219787),(1015,1040449724778487959),(1017,3219805),(1020,167680758104094),(1025,396364601467789343),(1027,1085498367583641769),(1028,9371954898027645567072),(1029,1139516821147672730),(1035,179775386009630),(1037,3219821),(1038,869297544702009494),(1042,1035881246716780617),(1043,8781708644858772078762),(1047,9298240007917838893258),(1048,3210107306630955065382),(1049,1144014368292954166),(1051,1121520015763841193),(1052,927847638459932822),(1053,33854018603831621241389086),(1054,116561924366499),(1055,1117015867252736089),(1056,76171182144862936817508547),(1058,1058472920455176358),(1062,7084306412612870471737),(1063,69520614145209362337685586),(1070,129758144356522),(1074,100064081952833),(1076,8523702375),(1087,1035945576268103768),(1088,9445872506202152771771),(1089,76775644937549720843518036),(1094,4612235505966277894173),(1111,105561639608375),(1123,549497985324171314),(1128,8486367065098930667583),(1129,4686022487209253928991),(1130,963870387896254526),(1140,1630359),(1153,76774833289784136940830805),(1159,633897842784581568847280406688),(1164,1071984270166909123),(1165,4612190471619338739736),(1170,8486511180289757937703),(1171,11476992165),(1173,1117015867118518361),(1186,1080992568865448047),(1187,15705358463),(1188,138554170359931),(1189,17047216250),(1195,9372081013107238641757),(1196,1117015867253227609),(1197,123159664599129),(1198,136355549855849),(1199,105565331120250),(1200,864791195288543289),(1201,972895730301067417),(1202,65289410674559257953902742),(1203,4686022487208985493535),(1204,215509513912350),(1205,2877989338365145890834),(1207,563017030878896181),(1208,139654017269942),(1209,869299194237984922),(1210,139104127639708),(1211,22972025817643301749407765),(1212,210472778704296257388619669522),(1213,136904634491092),(1215,216059135492124),(1216,2878034374362090684444),(1218,1071985916682657955),(1219,139101912670395),(1220,1139541013624758459),(1221,1058473471284682910),(1223,2089179),(1225,34156213151714340524974121),(1226,131400163369022),(1228,1085496718316355754),(1229,132507192058014),(1230,128654740119714),(1231,131406673658014),(1232,112163139592373),(1233,126452361019505),(1234,463920795237392457),(1235,1040449724912951465),(1236,1040449725718405270),(1237,837738256677953596),(1238,572024230469492798),(1239,139101912703165),(1240,23576414949485369715179550),(1241,869299193969549462),(1242,1148524020402397338),(1243,1153061708514517182),(1245,563017029335293981),(1246,77380144655278988214927513),(1247,69827176570959),(1248,4686022482261116076111),(1249,1139516821349032090),(1250,139104396091548),(1251,4686022487208985485344),(1252,572024230066643006),(1253,1071984270166909129),(1254,1148521271623344282),(1255,1071984270166646953),(1256,869297544769233046),(1257,1148524020133961878),(1258,77380587593332631518388400),(1259,69827176489039),(1260,100063678767145),(1262,549489738181697562),(1263,544997683828957216),(1265,69827176177719),(1266,130857454854183),(1268,27506198676028004617256994),(1269,1040432681274597526),(1270,1085495069049020623),(1271,7969961827575354810521),(1273,76473450290568017609162921),(1275,1085495069048905886),(1277,9445818460806728736944),(1278,26599061508380724706877460),(1280,136352864542825),(1282,118211325911191),(1283,1040437629546848425),(1284,70126220762173494508462216),(1286,563017029805154357),(1287,3579078226249960136735),(1290,265743167897444377),(1291,29319329160039565072105505),(1293,1121523865665151129),(1294,213860850753570),(1295,77378373745326066475860128),(1297,4169450606599229481008),(1298,8634112172071532355688),(1299,918840439607877786),(1300,1044962120432017571),(1303,77379554359467530467483801),(1306,414379550068875332),(1307,8892393620597372223599),(1308,864790092891242588),(1309,396364601467789337),(1310,436899747295928345),(1312,4464526443738177118233),(1313,1843415),(1314,508960090381541449),(1315,508960090381525065),(1316,4058752127208773836841),(1317,3136198723250170396697),(1318,436899747094601753),(1319,8523751531),(1320,544988887400325145),(1321,38388007003771790749769793),(1322,544968543952085028),(1323,544997683829112905),(1325,68725651234869),(1326,544985588529815577),(1327,68727060914268),(1328,4612235493320216215581),(1329,131957099831356),(1330,69827176570983),(1332,463920795304517705),(1334,8523726939),(1335,436899197472923673),(1336,7121289988698977624212),(1337,69826169856062),(1338,9445602263833278414911),(1339,69827377856604),(1340,4169450606598088564777),(1341,8523849838),(1342,534854781291855223646099546248),(1343,270248416993779748),(1344,23576045938027306682605586),(1345,2089175),(1347,549493036716564530),(1349,927847638459932825),(1351,139650863194298),(1353,4464548965035050278937),(1354,69827176095775),(1355,436899747295895581),(1356,563017030140887069),(1357,544992185599729686),(1358,1040435979809480854),(1359,105565600006271),(1362,1040435979876753577),(1363,72846562326919315621159088),(1365,117661972283475),(1366,1687703),(1368,123156108107928),(1369,71637414930178279128506504),(1370,119687751670344212768243742),(1371,1058450378654703779),(1373,123156108116120),(1374,68726725288027),(1375,855787295844130979),(1376,100064081485887),(1378,4685869359322553049113),(1380,1008923978503028819),(1382,9445602264933327044767),(1383,9445818464106941358256),(1384,116556621914203),(1385,118210990497950),(1387,50033685356614),(1388,7158192487895150117023),(1389,963883583579685063),(1392,499930348655099951),(1393,123708884132001),(1395,563017030140600349),(1396,139654084739197),(1398,1058450378654703789),(1399,132507057873052),(1400,1058458075168858268),(1401,132507192090782),(1402,963886874597425235),(1403,12617998495),(1404,855787295844081823),(1406,7969853728537095381128),(1407,77379554418017075342049464),(1408,9298167936026592124982),(1409,15571148958),(1412,1153054011328946352),(1413,77378373745326615895974041),(1414,12483289153),(1415,9335115474518916210876),(1416,123159665270935),(1417,9298167939327274491990),(1419,1135019818925662388),(1420,126457259958377),(1421,4686022500403057958991),(1422,66526292648006),(1423,544983389171015705),(1424,69827377872958),(1425,572025879401078837),(1426,106115154305177),(1427,8523309111),(1428,9445818464107142906029),(1429,1080994768224657576),(1431,123159933067357),(1432,123155503849561),(1434,136350717059177),(1435,1117015866313211993),(1439,72846082535912671397879968),(1440,1144046262452437174),(1441,72846082585455016682102953),(1442,13893140675),(1443,302093943392097268692605616174),(1445,129206509322402),(1446,1085496718316355740),(1447,8892402629444485013660),(1448,4464440855001540362265),(1449,819747501359702073),(1450,396364600662482969),(1451,34155733437280435375947804),(1452,4611978784842518552624),(1453,1044953874698936456),(1454,279255616248537126),(1456,105565599555647),(1457,1085494518219350169),(1459,1044953322190848072),(1460,50033685356566),(1461,32039412254177979615526942),(1462,98967321780281),(1463,2474679301518511058408004003414034),(1465,22971951954095916701679640),(1466,153387106943006),(1467,29924308632735136520658997),(1468,12215287859),(1469,105561505374267),(1470,549493036112371765),(1471,2804229396314603143186),(1472,123159665344601),(1473,29017208394613598349262876),(1474,61662338072320388378099860),(1475,445889352217042980),(1476,38386272807148185243189276),(1477,1008921229187940551),(1478,77379554481075717200683161),(1479,571989592027619350),(1481,1008923978503880793),(1482,4685864840329158909977),(1484,292763116193030185),(1485,2089050),(1486,968378385838825625),(1487,968380035508920473),(1488,4464621008333893500969),(1489,628943666177915516372429480137),(1491,594269556538388465365521072288),(1492,58829979541554),(1493,109962438058089),(1495,572011034249224245),(1498,2072696),(1499,436899197338689561),(1500,9298240000219713241181),(1502,544967994061987881),(1503,1769967986112372780),(1504,572019282264154167),(1505,1085496718383702214),(1506,3136320327037581959197),(1507,16108044415),(1509,2072660),(1510,8892393620595224207441),(1511,31434764786843090300485657),(1512,105565196853305),(1513,436896997308817433),(1515,554661217383715512833328955446),(1518,48384350789654),(1519,1080992568865448058),(1520,131957099847791),(1521,4686022487209253994575),(1522,9371999958215322099796),(1523,18444782921879008325203193786251018258),(1524,414379549934395411),(1526,1040449724912951449),(1527,1032282),(1529,102266125508775),(1531,9445881506803935068318),(1532,1071983719337238694),(1533,1085498367583903945),(1534,563003285439995957),(1535,66526292647958),(1537,139653682085999),(1538,72846082535912671599263897),(1540,14499483147946537852953),(1541,9371900854832250650687),(1542,48384350314515),(1543,22972025781609006702493714),(1544,4132561623149539852316),(1546,172884213550882510722986643721084022784024),(1548,77380144848956864553558189),(1549,48384350265363),(1551,29017651170518961221894172),(1552,77380440019376194557911200),(1553,3246910714537811582984),(1555,459414445824065560),(1557,38388006895682650980704284),(1558,986394981894971547),(1559,314473646680596844846164287513),(1560,1765480878152605755),(1561,562984042241605677),(1562,1630366),(1564,1085496718383702182),(1565,544964694721716244),(1566,29319882602901319830568990),(1567,569517102465632852031327158328),(1568,130857454583910),(1569,53332220157984),(1573,1080992561818976348),(1575,131407411994782),(1576,1058472919313989790),(1577,15704514673),(1579,508960090045882397),(1580,72846562344937564031951017),(1581,116556353511513),(1582,92367097372725),(1583,4685981937218206736425),(1584,12027736557651680100423),(1585,48384350789702),(1586,126452360945775),(1587,131956831412335),(1588,4612194985665399988265),(1589,48384350658627),(1590,3136216737648679919641),(1591,855784546662342809),(1592,10256777031044749778965),(1594,414381199403425860),(1595,4169459613798484254789),(1596,7933059324531428483225),(1597,13624737989),(1598,113262651236535),(1599,563017031214440493),(1602,68725986779165),(1603,4612100399626589478931),(1604,572024230469156911),(1605,69826572148783),(1606,127008694264007),(1607,139654083764327),(1608,117661368910023),(1609,572025879736836155),(1610,1080956278068961333),(1611,75263934175139728844816520),(1613,77380144857966262831554733),(1614,549489738181681178),(1615,5050894465009030978569448900337857),(1616,72846082657525256110481568),(1617,544988887400505376),(1619,138554371817629),(1620,119989688071935325381255209),(1621,9372081019710080008285),(1623,436896998315450393),(1624,1139543212849717450),(1625,463924093772275785),(1626,549495785227051058),(1628,38388006967746843094941741),(1630,572025878327337013),(1631,1085496718316462281),(1632,4685765759488022167590),(1633,4686022464666782285871),(1634,68726724976693),(1635,2292184663456931934276724996972607),(1637,26599578147832373921120285),(1638,396364601669328973),(1639,544986138285875220),(1640,4464494904794943995929),(1641,8523309087),(1642,869299194237984938),(1643,1139516821349032106),(1644,563017031214604365),(1646,6936818014670272815186),(1647,563017031214342189),(1649,1751970081485447198),(1650,8781695141205104722082),(1652,67707668182699878059442269),(1653,69826572542014),(1654,396364601467985993),(1656,563000537063628853),(1657,3578961118364319547421),(1658,562999987106652180),(1659,68725584339004),(1661,1148550412104114359),(1662,68009198652322638539915417),(1663,968380035307593881),(1664,69827175915551),(1665,129758144356554),(1668,8523571262),(1670,1153061708312830135),(1675,563017029738045469),(1676,117658147291287),(1677,1148557009375576254),(1678,1153061708111863998),(1679,1121528812863496361),(1680,968378385838825631),(1682,1040437629345521833),(1683,69826370871327),(1684,1053968764829843506),(1685,69825901109295),(1686,34155032438498081972142108),(1687,441402796764782642),(1688,436897548071346205),(1689,508960090113089613),(1691,436896998315532317),(1692,4132561623149070090268),(1693,72846082657525255842046112),(1694,9445602263833815285823),(1695,1044962121640239305),(1696,572024230469050415),(1699,628944270603760678959393341498),(1701,4685981949864469717065),(1702,69826572116015),(1704,17047568614),(1706,1035945576268103801),(1707,572025879401341013),(1708,1053946778960019610),(1710,490928097672495149),(1713,68726725025851),(1714,572025879065509935),(1715,71939756786284163481952338),(1716,71939756799802109189644370),(1717,4464404833902042333206),(1718,4612082381929344245833),(1719,4612235493319813472288),(1721,563017029335392285),(1722,396364601467854879),(1723,4686022482261116076063),(1726,4686022496006152257583),(1727,53332153114646),(1728,490945691603542048),(1729,490928097269751840),(1732,1148550411902787771),(1733,954862087989067925),(1734,855785096552456355),(1735,1071986469458370723),(1737,544988887333396502),(1738,3837197517698202148902),(1739,571992890495377446),(1741,436899197473169488),(1742,445906946550833172),(1743,968374537346662553),(1744,508960090045980749),(1745,563003285842886736),(1746,571989592027619366),(1748,8560262141533687939208),(1749,1148547113099509926),(1750,69825901322319),(1751,8523358267),(1753,8043735247986031951969),(1754,76473450493249244509110465),(1755,140202162512055),(1756,8560329686730864517286),(1757,1080994766009639021),(1758,70125667485961969869537416),(1759,77380439803184168842821785),(1760,549493036448129074),(1761,1040442578087477443),(1762,2072628),(1763,314470623812604960813328515102),(1764,981886981737644124),(1765,2039860),(1766,140754603065550),(1767,9187528014422650347573),(1770,53332153114694),(1771,70126220762172394527023240),(1772,105564995936424),(1774,12349530271),(1776,873787398823288983),(1778,1144034166347645011),(1780,1687743),(1781,1008908583193346175),(1782,572025879401291861),(1784,3394597273064513642525),(1785,139654889947259),(1786,69826370871351),(1787,105565331071033),(1788,463924093772251209),(1789,1139541563380555949),(1790,995399983871516829),(1792,18777313034759424281177816953681854492),(1793,968378385771602073),(1794,76773504844988201369788498),(1795,14227824723),(1796,1085494517682479270),(1799,32946032777861764011687964),(1800,126455112474729),(1801,1085497268340605086),(1803,7896071247043240837177),(1804,869297544769233062),(1805,112163139592379),(1808,1139539911093215405),(1809,9408924974310187720897),(1810,8523849790),(1811,7932915187347213328423),(1813,1153061708312879263),(1814,869297544701878422),(1815,56826302738952798155849876),(1817,12175729348854992699467),(1818,1040432131384615062),(1819,1040435979809628329),(1822,1958079),(1823,1085494516742807721),(1824,869298094726373530),(1825,1040437629076971670),(1826,8523364145388058042551),(1827,968380035039019167),(1829,76170960720871007364030524),(1831,8781690619464139595927),(1832,9298154428528259072189),(1834,123159530381401),(1835,9408897951063156121801),(1836,544988887333396550),(1837,941365035351441603),(1838,544992185868279881),(1839,72846303896839356083912840),(1841,1135019818724311220),(1842,130857723322575),(1843,136355549610089),(1844,382836758209134611),(1846,32946217245302501107204124),(1848,1085498367852109997),(1849,136355549347945),(1850,819738700971434066),(1851,210473383425532540429361463324),(1852,123159530414173),(1853,119990389066221776745676818),(1854,4686022487209253994527),(1856,136354475982937),(1857,572024229798092847),(1859,15705358435),(1860,17046650942),(1862,616562149537548458132774264968),(1864,1058448727709048954),(1865,72846562344933714600403120),(1866,1785067471473966157942107423391772),(1867,4501446954583073415221),(1868,633893007081312119729128022171),(1870,1144037463138140328),(1871,9298240007367345021140),(1873,138554573144173),(1874,1117010369560379481),(1875,8265105231898758324310),(1876,98964435640381),(1877,105565196886077),(1878,1153054011597381808),(1879,130306356609221),(1880,123153423212629),(1881,1080992561818976316),(1882,436897547735801887),(1883,1035930181091450982),(1884,100067638714425),(1885,986394983572717723),(1886,572024230469181487),(1887,549497984250306610),(1888,15704514683),(1889,15704514622),(1890,18777576763039185889032050067512737820),(1891,72543445194081598597414971),(1893,116561655308377),(1894,69827176177695),(1895,100065759666233),(1896,128654337417378),(1898,2804229396314603225116),(1899,17046675579),(1901,1071985367463542883),(1902,873787398487720084),(1903,105565599539292),(1904,1144016568322850876),(1906,9371810785588885807286),(1907,7896044216645155479575),(1908,1144028117624897718),(1909,4686036011201940070477),(1914,138554573168797),(1915,1080966177365155952),(1917,1062978718233223341),(1918,15704481883),(1919,1153054011597127838),(1920,4612082381929343852569),(1923,139646366236734),(1924,139654016770110),(1926,8855473085561676226682),(1928,9298167936026860560442),(1930,119857237680279),(1933,1153052909199917232),(1936,819754096416014418),(1937,127558852665547),(1938,117661971972166),(1939,100067035119783),(1940,117655865073749),(1942,75264192573685146215563457),(1943,117661972242521),(1945,7896161332229927804992),(1947,572005537026596895),(1949,1071984270166769703),(1951,130305819451548),(1952,77380661164111953510400169),(1953,1144019321196298391),(1954,1135030266031145053),(1956,8892402623947866644649),(1957,968378385771700377),(1958,3679789033166727097651375188617359375630450706),(1959,8855419057754612629526),(1960,70126220865768382243831944),(1961,12483289211),(1962,8523825199),(1964,131953275003048),(1965,76472860044298904206246048),(1966,1085496718316200105),(1967,8301940162808614428822),(1969,77380144857965714686615757),(1970,7896044199604805869626),(1971,72846303896839356083912868),(1972,77379554359468630448930969),(1973,123159665270975),(1974,1044962120096473257),(1975,562999986905161781),(1976,8892344059559786389657),(1977,596759038729724008855957414057),(1978,77380144844453266469634219),(1979,1044962119492493478),(1980,77380144857966264442282185),(1983,1085479673335783580),(1984,72846082585455016682127541),(1986,7933027799333500002457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b400381131c5d 0x1ed41d88151049e 0xcbc4da8379048a 0x9163bc898f05be) (w 0x17b447986ed1229 0xecc09d88bb0332 0x1b647a2872112b2 0x263c131830f0ef2)) (q (w 0x21d20ccc3910142 0x17b2142c19b034a 0x200c1428a970242 0x6547048925187e) (w 0x1c844ac841316ba 0xdfc01988bb090e 0x914131819906a6 0x10541c68f450506))) (q (q (w 0x22416f80a10722 0x2284036871d131e 0xeec036c71b0696 0x2e605c850a8333) (w 0x98e70884d91a8d 0x24ec3c58d3d0ec1 0x1be41d742838e42 0xa0c4a582858766)) (q (w 0x1b416f8a831be6 0x142a141c1990e36 0x1c42059c27d0166 0xc261308b271bca) (w 0x3a1c18483051a8d 0x127405982110cf2 0xe9c3758ad30bc2 0x228404482df0dde)))) (q (q (q (w 0x6646f981510a8a 0x1b438e862b0e36 0x87c75643098c7e 0xcc2a284050166) (w 0x1b416f824f0612 0x85c1d8421f82a2 0x1d8420283530166 0x87c49d878b0bc2)) (q (w 0x151416f87211be6 0x5440cc871b00da 0xa0c0ab80291506 0x20f40c7421f80da) (w 0x1a47bf878a8507 0x4e406383b3075e 0xb7c2f0850902a2 0x1c6c2a28721080a))) (q (q (w 0xc2603681991506 0x3c541d7830b1dd1 0x66401182170422 0x9f414182df04fa) (w 0x2d6c24b80b50866 0x22416f80910bc2 0x87c541871d0a8a 0x142c184806d0332)) (q (w 0x8e184806d0a8a 0x5442f080b916b5 0x87c54183090046 0x8e0cc806d0a8a) (w 0x1294175867d04c5 0x1c18585e1093a 0x54404880c68173 0x84454180b88423))))) (q (q (q (q (w 0x1514450808905be 0x8c012819900da 0x63c0bb817504f6 0x2e601180270112) (w 0x63e1ef8e5b0869 0x1e2a108c4bd0065 0x3a2210fc90f1506 0x38f433a89491506)) (q (w 0x11d410f828506a6 0x36f410884350902 0x142c04880b5031e 0x151404487210166) (w 0x1b438e871b0332 0x2e413e8023004e 0x17642ee402385be 0x8c202803315ee))) (q (q (w 0x664213806d1142 0x1b2011c71d0e36 0x262a011c0231486 0x3adc4a140278c8e) (w 0xa6c04d829680db 0x2ce29488e28137 0x1d2a020c0410e95 0x32f449c40b599d2)) (q (w 0x2ea05cc889119e 0x2e205dc64b0aaa 0x3d6418640b98396 0x1374388418f876e) (w 0x2a547aa87b68333 0x32d40cc86050f36 0x72e5f489d704b2 0xac40098ca91569)))) (q (q (q (w 0xf43a540138e1a 0x307a10fc9390423 0x148448342638206 0x2e84439427b90ae) (w 0x215c5988a3c8507 0x1b4433e42859246 0xc2609c8c3485d7 0x2fec4d486cb1559)) (q (w 0xe9e4d78b0e8697 0x3160a98de10189 0x19d21ddcb5714f1 0x32221e0c76b1ed6) (w 0x37744cf43cd86da 0xf7e358896887bb 0x10163c3815d1b7d 0x27441ba82011c81))) (q (q (w 0xfac019420185aa 0xfae74984c50996 0x264a209c2a50c6d 0x12f421e44198d56) (w 0x85c0f443e587ca 0x1d4403241e783ce 0x36a41f081e70356 0x5c16b83e50052)) (q (w 0x79e047896480cb 0x32a0f4c0650065 0x10ea093c127025e 0x64a10bc4070986) (w 0x2cbc3a7419385c6 0xf962e88b0285af 0x1942035c06b0325 0xa9c30f419386fe)))))) (q (q (q (q (q (w 0x25e2153c2510c82 0x1dcc4db442580a6 0x5d60ba81b4884f 0x100c214cf27104d) (w 0x1b3c310861f080e 0x3d544b44433931e 0x20dc1e544359d9a 0x10ee26e89068797)) (q (w 0x10ca227c31d1711 0x4f445d40a7814e 0x10ce6e584e7027b 0x11d62a1864f1a7d) (w 0x7561f48d1f03a9 0xfec2a18d1f12bd 0xfa63a3893b09ce 0x24d40dc86ab16cd))) (q (q (w 0x1d740ea8e9107d2 0x193c20a874707f6 0x150c49d84e70866 0x72c49841b988ea) (w 0x163c45089070a1e 0x245c6e5874707f6 0x24ec27384330602 0x8420dcc1b91246)) (q (w 0xfec2c781b900e6 0x6e6491874709ce 0x10a20e5cdd51205 0x72c01e8c390d86) (w 0x72e1f784070806 0xc040e58bc30421 0x163c38b87b11176 0x248c3a384e707f6)))) (q (q (q (w 0x33920e5c6430372 0x37ac3ae8e910d4a 0xfec0e58bc70e2e 0x6e449d874709ce) (w 0x6e632182d90c86 0x1d1c2aa87170171 0x2ba449d84e712f6 0x72e1878cdc8173)) (q (w 0x75642b87170cd5 0x245c26b858f0172 0x248c0dc84e712f6 0x1d1c27382e88173) (w 0x1cc3cc41b99276 0x22ec4bd87170f62 0x260216cc4e70602 0x22844448a9515ce))) (q (q (w 0x29dc10686b119b2 0x3d5449a858f0e9e 0x1d1c27383fb0eba 0x19e2174c7171276) (w 0x1bec24981b302f2 0x19fc03986c31872 0x1e1431e8a770422 0x139c1fd858f05d2)) (q (w 0x24ec0dc80b90e8e 0x11242b141b99246 0x13b44b483d50fda 0x24c42918d6d13ae) (w 0x2a547aa84d711c6 0xfec3ae83030cb6 0x163c49d874709ce 0x245c0dc88a11246))))) (q (q (q (q (w 0x35a05cc0b905b2 0x327206bc03701e6 0x1c5c51c8e41019e 0x245c2c7874f061e) (w 0x372c5fe88bb0602 0x1d1c27383fb09ce 0x2e7205cc9230172 0x3ce05c82db1b6e)) (q (w 0x135c491858f03a9 0x6e605c898f122e 0x37745fb40f381e6 0x7561be82d50eea) (w 0x245c38b8eab19ed 0x2e407981d5131e 0x318c5bb8d9a81e7 0x163c52341d58a1e))) (q (q (w 0x29c01e8db285ab 0x1cdc49184e70c86 0x3cc05c898f122e 0x29f409d85ec814f) (w 0x5f4395872915fa 0x3cc491858f003a 0x4ee05384e71726 0x2a0c09d864502f9)) (q (w 0xb54471413b8172 0x2e44918427126a 0x2e2053c0a70276 0x32bc42b413b9506) (w 0x3cc49189071142 0x29e05381b881e7 0x13b466f8cd901c9 0x1cdc26b858f0846)))) (q (q (q (w 0x163c50640e58a1e 0x2e44c789170e6e 0x233a0becdcb1246 0x248c41288e30aaa) (w 0x29c05c898f122e 0x241c0be80f3126a 0x24c465980e481e7 0x248c07989071112)) (q (w 0x29c05c898f122e 0x233a053c7170276 0x290c05340b98ce6 0x3cb42508c9e81cb) (w 0x3ce32484cd0796 0x4ee58481db16b5 0x4b458b8e511841 0xc041c685e515ee))) (q (q (w 0x1924398813b0e2e 0x3cc2a780bb0f06 0x3ce2c281108177 0x16143a383fb1471) (w 0xe342738301122e 0x4b638b8111814e 0x24d4321866f1261 0xc0448b893b1436)) (q (w 0x139c1c680e50176 0x2ee053812d0e8e 0x1c5c05d82fb1111 0x4f4273830101ca) (w 0x2ee38b888909ce 0x1ce4bd80730321 0x22ec18783010401 0xe341fd8a5b0e9e))))))) (q (q (q (q (q (q (w 0x372c3a384e7014e 0x317c6198c10825b 0x196c45d8b6104b6 0x245c2cb803d0602) (w 0x233c7b78cbd1646 0xfec6e589bb1276 0x1d1c27380a7071a 0xf47ba83868277)) (q (w 0x373c6628c950cfe 0x139c4bd83011176 0x372c053838d1276 0x29c09d878703a2) (w 0x2ec273833d0e8e 0x21cc6e5885700b2 0x215c19e87948277 0x1cc48b84d70b0a))) (q (q (w 0x372c05d84e70276 0x77c1888e8c8277 0x1014517812d06ee 0x22ec18787871436) (w 0xfec52d874f1472 0x29c6e58747071a 0x1cc48b85850276 0x286c057407389ce)) (q (w 0xe341fd897b0caa 0x2ec3a384e7014e 0x22057c13b00e6 0x101464b81b10666) (w 0x16fc0888e1906ea 0xe3449d84e705b6 0x2ec039801d014e 0x63a004c0af0276)))) (q (q (q (w 0x5741738afd024e 0x3040888e8d0f0e 0x29c2a98dcb071a 0x4ec05d8073003a) (w 0x260538a430012 0x4541e88d8b0ea1 0x17fc24e84a101d6 0x1e0c01884c51d1a)) (q (w 0x57417380cb192e 0xb9c0658aad0aa6 0x1c02057c55302ba 0x245a060c6771bb2) (w 0xe3449d897b01e6 0x7400480e5015e 0x29c05d813b00e6 0x2c21640eb89ce))) (q (q (w 0x2e310861f0366 0xe34273874704ad 0xa1c45040f3814e 0xb6c079800a8223) (w 0x2bc075863d0e62 0x74004878301ca 0x29c09d855300e6 0xa22004c0bb09ce)) (q (w 0x8fc65c400b806a 0x2638b8008806b 0x23d2039cf2315b5 0x36b43d940098012) (w 0x1c5400440a79d9a 0xebc37983b28013 0x2ee1288a2e815f 0x3962668db51a75))))) (q (q (q (q (w 0x132c2628c7d1f01 0xb8c58540eb8596 0x11042c1856281e7 0x4b612c86f4824f) (w 0x28a410a80970a15 0x2e9a09dc4090c7e 0xcbc1ba83b30f12 0x2f3a09ec15d059e)) (q (w 0x14f409d417d858e 0x1ef409580328277 0x132c3c48b431342 0x47c1ce412b898a) (w 0x69c309411f872e 0x9c45c3825d044a 0xa1a0c7c62d14aa 0x34e20c8c1a506b2))) (q (q (w 0xc76a41a7841a 0x6e6162884c8367 0x37220e8c7d501ad 0x39b20edc70b1ace) (w 0x17ac3a5874f1856 0x295a0efc7331532 0x197c01f42018afe 0xfe3a0857f157a)) (q (w 0x26c210ace7d04a9 0x1bfa12ace7d17c6 0xa546dc42578d86 0x27047758980852b) (w 0xf44b742c58e66 0x82c235897e85ab 0xcb216cc6e50dc6 0xe343c842db81fe)))) (q (q (q (w 0xba61ad896885cf 0x79a17dc2511809 0x153403581e902a2 0x322c3d987ba83cf) (w 0x94416e83b083d3 0xec40ad80d88603 0x3663c089af1eb6 0xcc2268455056d)) (q (w 0x330a071c1f301c6 0x26bc78d42b784b2 0xcce37487890d2e 0x27f219ec4e10e21) (w 0x44210435b8a6a 0x42400340118f66 0xa5e16582968213 0xe1e342831b0e99))) (q (q (w 0x1da21e5c36d1ac9 0xde43b5899f0266 0xfa619a877107ab 0xf563bf833507a9) (w 0xa1e4228195050d 0x6bc4228c7d140d 0x9443208b0887f7 0x101e12f879a880b)) (q (w 0x13bc34984db17cd 0x8b414644218a4a 0x8b63dc87b318e2 0x33ca005c0390015) (w 0x1efc005805d01fe 0x360427c400b845a 0x2a6462187a68073 0x21c18f8536845b)))))) (q (q (q (q (q (w 0xcf2055c0ab177e 0x7ba12fc3f904be 0x2d5c209428d9d9a 0x8941ce811f0286) (w 0x32219ec2410c5a 0x19ec33b8131093e 0x8e418f89808193 0x4c669682a3073a)) (q (w 0x24e211ccdad0869 0x2332004c7130012 0x2af43a688870646 0x4a609481608547) (w 0x158a191ce9117bd 0x2b5c48343f98876 0x241c52288e28827 0x23242bd88cc8847))) (q (q (w 0x5de0bb8ed0884f 0x291a02ac05514f5 0x3b5c49c44298af6 0x1cdc49c442d931e) (w 0x3472216c42d122e 0x1daa219c00905ce 0x3b72173c00905ce 0x38c33a406180c2)) (q (w 0x42418644418cee 0x1641dc4109860a 0x23fc7a28c9c88ab 0x11d64c78917085a) (w 0x232c4428b131419 0x245c216895b16d2 0x4bc0194479931e 0xc3c7a789cd0d9a)))) (q (q (q (w 0x1d44c7874f14be 0x263c5b48916891f 0x2c4c247449580ea 0x263c21684951216) (w 0x12560048936891f 0x42608481330619 0x24e4099c03d0545 0x263c48b842d0547)) (q (w 0xe341c18299059a 0x10b410f430d903a 0xa7c18681b4843f 0x5e4084430d8706) (w 0xe0c14f898f061a 0x248c55e89388213 0x3a8c4c78917071a 0x3d140208474861b))) (q (q (w 0xa8a23ac98f085a 0x1b2467d84750e3a 0x3564067830d071a 0x245c2168109153a) (w 0x24da084c383131e 0x1d467d8a8308f2 0x240848939071a 0x26441f848e8547)) (q (w 0xa8c3668033011e 0x24084838d1272 0x1c747a2821e8213 0x4264c7838d0212) (w 0x245c1c680df0e95 0x424751842d131e 0x38ac0b341099272 0x1de41c686c51c46))))) (q (q (q (q (w 0xbd4388421f9506 0x15fc2b381db1356 0x1b14216898f122e 0x263c48b843b1272) (w 0xe3449188bb1506 0xf020edc8cf1b12 0x1dbc1c686c51506 0x76e0ed82a38d1a)) (q (w 0x187a142c2850929 0x5940ee407380e6 0xb5a0b2c0091256 0x10b449c898f1d52) (w 0xc360a185ec85af 0xe340ed871d05ad 0x294448d42d78546 0x244ac88f51246))) (q (q (w 0x3d1448b86d91272 0x2a0c16b8937131e 0x241c682a303b6 0xa8e766842a83b7) (w 0x6a04cc09913d5 0x25720f2c1e505c6 0x2432c42d78012 0x10ae004855c8783)) (q (w 0x254a21dc0090f21 0x2438f44758012 0x123e004878c88f3 0x253224cc0090f15) (w 0x24454449d8012 0xbb600482ec893f 0x1e3a251c0090ab5 0x2446b44a98012)))) (q (q (q (w 0xbbe00482ee897b 0x2cda25fc0090aad 0x240e944d98012 0x136e0048ea483a7) (w 0xd5226fc0091d01 0x2459a43558012 0x13ae0048a0089c7 0x18a27bc0091255)) (q (w 0x240f140638012 0x13e60048e6683c7 0x182004c0091ce5 0x29944a0406187e2) (w 0x23621f8c42d129e 0xae644884750572 0x1f8435d86bd16e9 0x11d631883f70c22))) (q (q (w 0x1252280cb310929 0x3ccc25e45039d72 0x14260ed893a897b 0x127a0ebc1d70939) (w 0x9ec24a42938526 0x38e0fa80e284f7 0xaf20fac2dd1709 0xb2c41c42bd8f02)) (q (w 0x127e3238f6c893b 0x1aa10bc63f042d 0xe341ea406b8a9a 0xfd631783f487ab) (w 0xd120e4c6470391 0x1cf476643458f02 0x23604681e08a17 0xd6a021c63b0085)))))))) (q (q (q (q (q (q (q (w 0x18ec0be41e1858e 0x49e26b812682fb 0x12520b2c1651701 0x45c6fe416f82de) (w 0xd6e2968f00822f 0xc4a287c2d31515 0x18fc18b43138e6e 0x1962a68064862f)) (q (w 0x2fda1f2c3e51745 0x1cd41c3451786fa 0x29e39e80a6870f 0x8e2227c31b089d) (w 0x355424a42398e7a 0x147e3a38e4a8a37 0x321a26fc4df1e49 0x1cec1b845238b0a))) (q (q (w 0x10d639e843486e3 0xa32154c2a9056d 0x1cd402a428d8e6a 0x676170819c80ab) (w 0x752016c5850059 0x1cf47a641d58af6 0x149e36c82d6856f 0x14ae3a3842d1419)) (q (w 0x14c63a3842d0e9d 0x14d63a3842d15cd 0x245a228c451122d 0x173448b445988b2) (w 0x115e22b89168a6f 0x245a29cc59d122d 0x16ec48b453d8b42 0x150e2de89168a7f)))) (q (q (q (w 0x245a2a3c5ab122d 0x38448b40e781ce 0x153e2b8891681c3 0x245a06ec0dd122d) (w 0x16b448b45538ae6 0x155e2d289168aab 0x245a229c453122d 0x30b448b455b9d76)) (q (w 0x15862bb89168abb 0x116a2b8c55f0bb5 0x157c076445b8abe 0x1e2af800681db) (w 0xf522afc55f0b6d 0xb3c0a643d59506 0xa461488294829b 0x1102093c741024d))) (q (q (w 0x165418642959b1e 0x7b60f68248861b 0x926371846b0dc9 0x3dda220c1b11eed) (w 0x3d5461e45738c7e 0x135466789c11aee 0x1a0c55e45778a4a 0x1f1a01fc4dd007e)) (q (w 0x16143a5457d9836 0x161426b8d688b23 0x158c3f684308b3b 0x119c09f85e912d2) (w 0x1d0423084488863 0x20c60685670aca 0x205440c87ed0fa2 0x20e24584dd07fa))))) (q (q (q (q (w 0xff646782830929 0x10ec4e98a831621 0x76c1c4871b0893 0xcec224438980e2) (w 0xe246868383052a 0x1c436781db071a 0x24e2038c8890cfe 0x346a038c071007a)) (q (w 0x1c6c038433b8d92 0x1242b040719112 0xe263bf848c8093 0x112625c85370065) (w 0xc1a230c77f1101 0x94436b446781ce 0x153c183448b8efe 0x2322a7c33508c2))) (q (q (w 0x1c089408d82ee 0x151c01440ed81da 0xec455f899c82ef 0x159e1ba83051c32) (w 0x29ca0bbc55502ed 0x7947b3459f885e 0x31f41da41e584a2 0x17d46da824f094a)) (q (w 0x1e243ab85b30bee 0x16960aa899a8b43 0xa7a206c40d07a1 0x1934129412f825e) (w 0x133438086fb0432 0x16ae50282988433 0x4745b982070241 0x315c4ef8d4b17ba)))) (q (q (q (w 0x368428c8635096a 0x81e0708560823b 0x14663c085b30bfd 0x944261841d07fd) (w 0x1b2c0e4441d8c9a 0xffe326825107fe 0x32a261cd010241 0x3ba46f441d983b2)) (q (w 0x25fa2d8c3350b5b 0x115c33a45b78d0e 0x3ce1a380f28b77 0x8861258221145d) (w 0x88434f847d0a31 0x8860ae869b0f02 0x7660ae8a4303b1 0x11f600b864d1565))) (q (q (w 0x9444e2877f01e5 0xdb41b78c1481e7 0x1d745e685ea86db 0x2c6c54a89688b7b) (w 0x1e0429e87568b7f 0xffe1ff81ce8b83 0x16ca2e3c4510051 0x1e0451787570496)) (q (w 0x724018841c8b93 0x7262e386748063 0x1d7220ec6d10b75 0x16ee1e68a9507be) (w 0x2b621efc6b307bd 0x11440f880331c36 0x363c33a845708b2 0x172e22b81f08b8f)))))) (q (q (q (q (q (w 0x1b440f884670065 0x154c07445cd8b8e 0x3a60f98efb03e2 0x3545c684c7135d) (w 0x3a22a9c7810b92 0x5c17b40e990ba 0x3dc217bc54d05fe 0x116433a454d8b62)) (q (w 0x173e7b986748b63 0x17460a881391379 0x3842d88b4f0ab5 0x173619785cc8bb7) (w 0x177637886ef0761 0x2e721f0c3e11b85 0xd6417445df98f2 0x17860d8809a85d3))) (q (q (w 0x111e1b484471ed1 0x386425d83a9073d 0xe7e119817d032a 0x26a1d4c1350715) (w 0xb0c43d409b8356 0x11442b041ab91b6 0x17961ae8cea8977 0x244a175c49b05d5)) (q (w 0x218c45688c5055a 0xfcc56b42ad91b6 0xfce1b288ed1226 0x257a2f4cb611275) (w 0x1fb415b45f18e7a 0x176c0738af28beb 0x17de22885610bb7 0xe00183c516dd)))) (q (q (q (w 0x328a1e2c45907c1 0x285a0a1c1430b02 0x17b42f5844b0966 0x1e4c19e87e487c3) (w 0x29a4482433d8f2e 0x974203458192b6 0x24d42f288a084bb 0x101e46789331276)) (q (w 0x6f202bc58700ad 0x25d40e441bd826e 0x38dc1d48e348393 0x18a40d783c08753) (w 0x6f22f2c9311882 0x2e0c37245eb9a12 0x1d40e982988bdb 0x6f456b8b6907de))) (q (q (w 0x74e477889b11ee 0x33c0068e330ad9 0x196c4ba8989060e 0x19d464885e4801b) (w 0x135c4c284ff001a 0x22ec1a981bd11c6 0xf7c3f681d31142 0x1a9435586b10eb6)) (q (w 0x6f2006c20f06a6 0x1c6400681d394da 0x17e61ae835706c2 0x22844988c8d0bc9) (w 0xd742fc86a50d56 0x17f61d189350bd6 0x17f42fc8a6d0a7d 0x233c2f589350746))))) (q (q (q (q (w 0x58a2f5c4951276 0xd022fcc933128a 0x34241a0c7a30006 0x6f439e8b1d0a16) (w 0x1acc5e5890709aa 0x17ac20a86ab0d62 0x12122f5c93505e2 0x11c451a448588a2)) (q (w 0x17ac0e945fd88de 0x9242f641d3919e 0x74e0e984948493 0xa3a2f5cdaf119d) (w 0x6bc7bb41d383a6 0x74c49d45ed8c8e 0x18ac4e582d683a7 0x71e20481c68c03))) (q (q (w 0x74a308c5f10a7d 0x3af41a041d39486 0x2c7458d8ecd0ec2 0xd0626b873d14ca) (w 0x88a309cccd1705 0xc3c4c383970996 0x2b0476142238eae 0x10921cbc93b119e)) (q (w 0x190406044258b06 0x1d5c4c384cb1ec6 0x1a343be8e710b66 0x3d4c3b046198d86) (w 0x1876082893b0c37 0x18960e983970c32 0x226444e89a51135 0x29b2316c8af0c4f)))) (q (q (q (w 0x17dc31682190d4a 0x38842d98757130e 0x18943b0835311a2 0xe5c34687190efa) (w 0x17dc052462583a6 0x296346877d0a7a 0xe5c052873d0c49 0x186a1cbc93b03a6)) (q (w 0xe5c30e4625820a 0x88a1cbc93b0c22 0x1d7c3528e710b66 0x15b2111c68d0efa) (w 0x9740678dc10cca 0xc53687b71ab2 0x2ffc03a8b1b153a 0x22244838933163a))) (q (q (w 0xd4c26b873d05e2 0x2f2c684835f06c2 0x233c521871b037a 0x201c09b899a8007) (w 0x233c0018b0c819f 0x161c6f84003872e 0x300c536439789ae 0xe00181bd0adb)) (q (w 0x24ea274c4e90e21 0x86410740038006 0x17fc0a98a4315e6 0x261c19f84cb02be) (w 0x1864147415f8eae 0x97a10cc1d30006 0x29b415b860f0002 0x2224521890715ae))))))) (q (q (q (q (q (q (w 0x25a43f682f10cb6 0x1cf4741850b1b5a 0x16cc3ab898708be 0x1df411183531c42) (w 0x1cf438d89310d1a 0x233c38d8bd1014a 0x74c0018219161a 0x1c640af40a5919e)) (q (w 0x57e346850d0efa 0x16cc3aa81f30191 0x74c001868d02be 0x24ec46780a5161a) (w 0x34cc3d34003892a 0xc49140a59a62 0x18ac4e7800882bf 0x1f603e87b283a7))) (q (q (w 0x1c244c082031111 0x3cdc6d08ccb0e36 0x241c1ae82af13c6 0x57c5e585251142) (w 0x24d449d86b30d62 0x107c75a8e768433 0x13e447183ef096a 0xc840ca8bf90c52)) (q (w 0x22245bc8d970406 0x22841ae82af0e36 0x57c5e585250432 0x24ec35986b10d4a) (w 0x74421a4203926a 0x15bc3ab41d1993a 0x155419f80e1040e 0x37ec20a83410392)))) (q (q (q (w 0x36bc1f788bb0bca 0x1a94306890709be 0x4fc36f8eb48433 0x1ac415187b30eb6) (w 0x10a4224413f8d66 0xc7c1ce8145184e 0x222409f80a5047e 0x1c6c5e8821909fa)) (q (w 0x24ec38c820304fe 0xe8c30680030952 0x57c5e58525126a 0x24ec6fa88a0814b) (w 0x21cc7008394827f 0x1d414f81af0012 0xd7c4448bff1a6e 0x1d8c38d870906a6))) (q (q (w 0x4fc4838d270eba 0x57c5e58525126a 0x112209fc93b014a 0x29409f820394da) (w 0x319c052c8cf1276 0x12cc663413f9276 0x2f1402d42198b1a 0x1fc418f818e80b7)) (q (w 0x2d5c5cc8d2d05b2 0x8642568969005e 0xe54695870906c2 0x222402d875d0ec6) (w 0x24d447a85251262 0x1c6c5e88923027e 0xb5c001893b0e32 0xbe24a88cf014a))))) (q (q (q (q (w 0xbba02dc0ab1499 0x1d41f7829901f2 0x214a052cd7f18c6 0x9fc052888500b6) (w 0x21cc0c183d680b7 0x2a0407c80011cd2 0x137c6bf80a107de 0x34c413f890700b6)) (q (w 0x1eb43e789690a4a 0x1c6c224888917a2 0x3b341a986a50d6e 0x1c64121875d1eaa) (w 0x24cc39d895f005e 0x233c001815f1796 0x744277405b928e 0x15ec29284d70d6e))) (q (q (w 0x36bc49188f51266 0xc3ae87190a16 0x16e467805b0e7a 0x29627780d71939) (w 0x16e24a805b1275 0x1f54052c4d70149 0x1cf411c850b0157 0x9743eb40f98af6)) (q (w 0x135c2b180a5088a 0x2f94536413f8e82 0x63e2c685d282bf 0xc2c2aa854715e1) (w 0x866772830683a3 0x13bc2bc85f7130e 0x16c46c78edd009e 0xa2403a87630d4a)))) (q (q (q (w 0x16c017868d0bb6 0x1c6c5e88bcb1142 0x2b0443287090e0e 0x88e49d8625119e) (w 0x88c11cceb11795 0x155410342238006 0x7cc019802908ae 0x261c183830b0702)) (q (w 0x8fc2a385f6847f 0x186c11fc68d0bb6 0x2d84017805b0446 0xbc02d8223047e) (w 0x371a111c4951276 0x1f3c04240f981f2 0x1cf473e80f8810b 0x2daa07cc57b09ae))) (q (q (w 0x158c7aa8dad077e 0x39f46e3818f09da 0x23d2121c4d70e7a 0x196c36c8daf01f2) (w 0x2324213824281f3 0x196c36c892301f2 0x90e2bd824281f3 0x88c01780f900b5)) (q (w 0x395449d87190006 0xe24a80030e32 0x50c635818f0af9 0x108c483841514de) (w 0x135c27688cf0772 0x105c041402f8af6 0x364c6cd834918d6 0x15ec27684ef1cb2)))))) (q (q (q (q (q (w 0x59a041ca0f00b7 0x1c6479740f995ee 0x88e1c680028287 0x3a1c5bc8efd0e21) (w 0x20c44e425d9556 0x1c4412c8897113e 0x7560ea89228107 0x20e0418259920e)) (q (w 0x1c6455588f51dfa 0xc4448b9b0eb2 0x97e306871b0446 0x1edc3e58c710259) (w 0x112c5f4879b0f2e 0x2edc5078ba908f6 0x228449a857b0772 0x233c26b89231266))) (q (q (w 0x3732096cbd116f2 0x4b43b786c90bae 0x13f438d82231112 0xc5cd825f1796) (w 0x8e40018b9b1dfa 0x2a0c12e412d8446 0x1c643ac871b025a 0xca096c0031736)) (q (w 0x1b0211cc5d9050e 0xd64118425d95c2 0x2dfc218817102e6 0x34b476281310dca) (w 0x13aa0b8c3c318ee 0x9740b881738c02 0x1c445f484ed0896 0x228449a857b141e)))) (q (q (q (w 0xe5c32d892316f2 0x2f443068083119e 0x31ac0c7847e8107 0x112c2768e59148a) (w 0xb642da41718af6 0x34b409882e90726 0x1c2412e8c770472 0x5cc3ac865b0c1a)) (q (w 0x24d42258171120e 0x18340ed8a0f1142 0x13b444483970d9e 0x233c5cd89230af6) (w 0x2e6c3ac88f50106 0x1b3c5e881db1112 0x39ea041cb9b1c0e 0xefc2b24131879e))) (q (q (w 0xc7c2da81810f2e 0x4c43a280d707c2 0x1edc3d689690fb2 0x112c0c88be909da) (w 0x24c42bd83b9141e 0x248c5bc88a1126a 0x20c47a84d7119e 0x76c5e888891736)) (q (w 0xc38c812d1caa 0x2aaa041c71b0446 0x2b206bc7591506 0x233c4918a0f00b6) (w 0x1c6430680d71796 0x9fc11180031736 0x4fc463405b8106 0x24c44998e870e86))))) (q (q (q (q (w 0x158a06bc4d70af6 0x31ac5be818f0912 0xe5c483825913ba 0x135c491857b09da) (w 0xdcc7018282825b 0x9b445d82250706 0x9fc3ac871116fa 0x2edc42b857b09ae)) (q (w 0x3b141ed41739736 0x14152881118ee 0x1630186050f2e 0x35c0b9865b0259) (w 0x24d416b844b000a 0x15ec5f484d709da 0xe5c4918931141e 0x68454040d79736))) (q (q (w 0x364c6fc8c6b031e 0x15ec22584d709da 0x5fc137833c825b 0x2e6430a81bf077a) (w 0xa7c43985a7032a 0x4b448380931c06 0x1c243a288bb0706 0xb5c225800501ae)) (q (w 0x24c41cb827f126a 0x13b45f48a0f0772 0x2edc42b84d70af6 0xd8a002cb9b1246) (w 0x24cc7438743027e 0x15ec507800503b6 0x20c44489231262 0x2f4402d8bcb09ae)))) (q (q (q (w 0xc5cd82230e36 0x88c38c8e55119e 0x6a445d4003892a 0x16e03f8b68800b) (w 0x20cc6848d770019 0x1cf438c8227113a 0x16c27f85f4801b 0x241c47185bf1a12)) (q (w 0xbc400683cd11ea 0x1c641f9873d0cb6 0xe8c49a81bd000a 0x36c4ba400d9276) (w 0xcd41bb8757060e 0x135c57a40838006 0xf3440b8c6081af 0x1cf456b8b1b1d2e))) (q (q (w 0x241c4448081037a 0x183438c88f51142 0x24d400684150e36 0x23a4628400d9276) (w 0x20ea096c1af1c86 0x2ffc1178491024a 0x23ec5368d09163a 0x281c64a413f921a)) (q (w 0x34247aa83531362 0x1cf413f83911aee 0xc48388891382 0x1c6406b800d0e36) (w 0x3649d81bd0e7a 0x24cc0b9c73b1d2d 0x60647a88a1120e 0x6f20c7c2210aa5))))))))) (q (q (q (q (q (q (q (q (w 0x3449a89310cde 0x14fa006ca431276 0x20c01941918e7a 0x199c61882fc8107) (w 0x27a44bf80d10886 0xe5c5de81270c12 0x34612d8baf1d7e 0x136a0bec22b02f9)) (q (w 0x1434001820f031e 0xc11085c8831f 0x23d429688570343 0x6fe2868003066a) (w 0x14a442b82ff11c5 0x63c47a82238a5a 0x7620c7c00d0e32 0x83c26d801705c6))) (q (q (w 0x76600187190a1a 0x7c471085b30105 0x1d82041c0030f02 0x64404182231816) (w 0x63c38c81d90b86 0x37ec28c418f801a 0xc04186d10982 0x22ec2898ec683b3)) (q (w 0x5740ec82239106 0x34286820f09b6 0x76600187190e36 0x22ec64a8b2710f9) (w 0x1c6c0ec85c30106 0x320c7c18f178e 0x2f0442441438286 0x23d4296884b10b6)))) (q (q (q (w 0x8842a988e683b3 0xc47d81d70a52 0x6fc0ec41d78a1a 0x6fe006871903ae) (w 0x3d4c1d584e911e9 0x68418783351112 0xc38d8503037e 0x63c743800d0a1a)) (q (w 0x292449e41a18e32 0x6840b188a510ee 0x63c16b8e87128a 0x3c342e180828343) (w 0x6840a18191031e 0x125c63e80d88287 0xb443c085ff098e 0x16e443940d98006))) (q (q (w 0x1c6c0258222831f 0xc3c084db05a6 0x290c26d404b801a 0x154c3a980d88323) (w 0x6440ae8a43041e 0x36600187190a1a 0x1c6406c8a430095 0x239a006c143001a)) (q (w 0x24ea025c8fb0a52 0x188c45a400d801a 0x3a206ccb271dce 0x151c4ba802903e6) (w 0x3e2074c0030aaa 0xc19a820708ae 0x50e59385d481f3 0x267c07c8dfb0391))))) (q (q (q (q (w 0x3a6074844915ee 0x3e649a8c650da9 0x227c42a8a5d1209 0x24c435585748323) (w 0x135c2bd8cdc8343 0x2a5405585ba837f 0x3a2055c73d0af6 0x2aa074c003066a)) (q (w 0xbc438c88f50a4a 0x228400680e91246 0x24cc22e81628157 0x22840ac89350156) (w 0xcc4ba8d028157 0x335c07180e701c2 0x56600183751016 0x13cc04383d90029))) (q (q (w 0x26045df85770002 0x1e943e68315030a 0x1edc6688a4b0fce 0x96c4df89690f66) (w 0x1e46458cd3142a 0x615f80590e7e 0x445d815918a5 0x222447a80590772)) (q (w 0x1c6427b892310ae 0x6055827f001a 0xc67f857102b1 0x5600680010156) (w 0x17b4483811d11c5 0x23d449180a10836 0x1cfc3d887191346 0x341c880151176)))) (q (q (q (w 0xc055800105a6 0x23d413b88e28003 0x314a006c5250a5e 0xdd466b40018002) (w 0xbac05e40158006 0x1e6545892710ba 0x649a871b0001 0x2c0a043cc7d0b55)) (q (w 0x24ea055c6470972 0x1a406640018002 0x241a066c2df02ae 0x754697411d82e2) (w 0xeac47a89071176 0x1d645418aab07d2 0x400188891736 0x56638c8001071a))) (q (q (w 0x23d442b857b1481 0x2aac0b1c50f1246 0x1d641c68a830e32 0x1dac25288891736) (w 0x40ac877106fa 0x125438d80018006 0x1b0c346848c82b3 0x28220b8c0030efe)) (q (w 0x616168841b0036 0xc19a81f10769 0x215c22a888883ab 0x266a0ebc4491246) (w 0x75c07983890ba2 0x125400181590efe 0x3ce38c88f51486 0x75e0aa837b076d)))))) (q (q (q (q (q (w 0x76600183350acd 0x1a340e7833715e5 0x19343bf89d5135e 0x248a0e7c00304a2) (w 0x23d40ee81f38486 0x73c5da865b0db2 0x24ec0ac8a430892 0xc0c10141cf9506)) (q (w 0x2a0c49d80f3039e 0x2ea079c71b0e32 0x2c2463e41cf8a9a 0x19344ea89af13e6) (w 0xc16882510efe 0x80c306851a8407 0x80e38c815901e6 0x24c2110ce3f0005))) (q (q (w 0x80e0ac82210406 0x21fa110cb27044d 0xd9c5eb422392b6 0x26bc3ab857911aa) (w 0x88c32689d507fe 0x5c434682510efe 0x1c6c24a80f30e32 0x56445d82030006)) (q (w 0x3a445d822101d2 0x3a607982030e32 0x256c07481f311e9 0x196c24a86d901e6) (w 0x722074c1590e32 0x68c09b834715e6 0xc346853d0b82 0x241c0d28b468347)))) (q (q (q (w 0xeac45d88f51b4a 0x36d20d2c73d0a06 0x20c23084c50d8e 0x68c31381a50107) (w 0x125407980e9057a 0x56438d87190d1a 0x5c449882030006 0x88438840e982b2)) (q (w 0x5c61f383ab1176 0x81c07089fb0539 0x1dfc24589c50ea6 0x696001833504a2) (w 0x694315864d1449 0x56438d871902e2 0x3a1c07982030eb2 0x3c820b8c0e90c1a))) (q (q (w 0x3cc101871901ae 0x1cf4074860d1d0e 0x5cc445417182e2 0x5ce743893d1146) (w 0x190458e83ef0631 0x5c438c88f502e6 0x125410180e90e36 0x5ce0748ec102b2)) (q (w 0x7540f88af90065 0xa9a0d2c003066a 0x24240d286cb017e 0x1dfc079800502e6) (w 0x1c6c0b8800304a2 0x16fa002c1590406 0x3d5405282550faa 0x1cf42bd8d091cfa))))) (q (q (q (q (w 0xd9c5f28764814b 0x3a1c388822709aa 0x1dfc0e741718eb2 0x2c240bd41738006) (w 0xeac45d81710c82 0x1dfc079871b0e32 0x80c002800304a2 0x3a607483e702b2)) (q (w 0x80c0b981e31ce9 0x1415e80f30eb2 0x3a426e81590006 0x213a074c0f3120e) (w 0x2c240d2417183c6 0xc128877f0c82 0x35c0b88906834b 0x3a438c81bd034a))) (q (q (w 0x80c00282bd02e6 0x56407980030eb2 0xdf45668516800b 0xb4449d80030efe) (w 0x3cc0ac800304a2 0x145f740e9800a 0x5ce002893a82e3 0x34a419d8405030d)) (q (w 0x5cc1ea83ab07ce 0x1374001877f01e6 0x1407481710a12 0x3cc38d890702b2) (w 0x3a400281c281d3 0xed41278176800b 0xb4c4e2816108c2 0x202c0ec80e101ce)))) (q (q (q (w 0xc3bf833506ea 0x2fc25c803281d3 0x1411f8e9c81e7 0x22ca0b0c15903b6) (w 0xe443d888b5014a 0x2964ad80050006 0x5c649d80051012 0x2d3457981b5025d)) (q (w 0x2adc071810b1962 0xdd4405801508c2 0x1a340b08171066a 0x564002871903b6) (w 0x3a72097c4950006 0x5640028b9b01d2 0x1474e4161825e 0x35c366816282e3))) (q (q (w 0x5c438c8cfb1112 0x58424a800302b2 0x5e412781f882c3 0x3464558829f076a) (w 0x202c00a81d905a6 0x4bc0b0833506ea 0x4be00181590efe 0x13dc4b18309173d)) (q (w 0x2a0c0b841618a1a 0x6d47234163825e 0x42c6588b4d15e6 0x542308ab701c6) (w 0x58c19a83751016 0x56400280030d1a 0x6fc0af4171825e 0x1bc44f689231276))))))) (q (q (q (q (q (q (w 0xcc003811708c2 0x93c0fc8abf1c8e 0x3a438c8ab1076a 0xdd4405801519fe) (w 0x2a0c0b88163066a 0xc0ac877f025e 0x11144b540078e36 0x158c73e847b006e)) (q (w 0x135c1dc8255193a 0x1adc7aa8d090af6 0xe4447a873d0eba 0x90c47c40158006) (w 0x5600086d9002a 0x19dc45d80e31385 0x1a9400a868d1962 0x1ec4684875d06a6))) (q (q (w 0x2a0c00180050e7a 0x2a0c49d89230002 0x337201bc92318b6 0x5434684610af2) (w 0xc05282f1066a 0xdc06b895b0002 0x44200ac93b1246 0x12843888edb032a)) (q (w 0x1b241a9837f02ce 0xeac1f38d290676 0x35c00a83d503b6 0x1c2818003006e) (w 0x3844e240158002 0xc19a854f060e 0xdc29b81f0806f 0x400187b11176)))) (q (q (q (w 0xde00280151736 0x11ec03f8b1b12d5 0x60439d82a9078e 0x137c26a8bdd1006) (w 0x241c44489331142 0x23d4003803712b6 0x1e00a8b9b1276 0xcd42ed81d108c1)) (q (w 0x1c74e868d0006 0x400280151736 0x2ef421240018e32 0x11ec5d484f109da) (w 0x424a400789ae 0x13dc01181dc8003 0x638d8000802b 0x56c1da8a43073d))) (q (q (w 0x29042bc8461138a 0xdd419a878111c6 0x10da01bc8f50006 0xed401986f10942) (w 0x13c40ad80db07a6 0x29042bc8461138a 0x16400183350f02 0x135c01b84cd0a5a)) (q (w 0xdd4405888911ea 0x228400280190006 0x52c114403790ae 0x1f7402281b300ee) (w 0x2ef413a8c09181e 0x161c2c18ba909e2 0x16429684d71482 0x23d445d804584b6))))) (q (q (q (q (w 0x179c00183911112 0x401b8005031e 0x14439893310ae 0x3440ec88ba806f) (w 0x238c3058529120e 0x135c1a28369003a 0x24cc45088f505a6 0x1cf43c080051112)) (q (w 0x4001803702ba 0x306201bc00510e6 0x18fc07285b30666 0x5743c08369099a) (w 0x11442b40598006 0xc00085e70722 0x1662a88058808b 0x1e9c0cd807d0f35))) (q (q (w 0x27246d28b8f0f56 0x1c1cb8bbd07b2 0x2a1c304860706ce 0x16447185290e7a) (w 0x43198931008a 0x1160aa83b2800f 0x100203bc1f115fd 0xbb442b80770b86)) (q (w 0xcd413f8781000a 0x365203ec0010006 0x303c4b482710336 0x16c6768e950f2e) (w 0x18241cb81270102 0x2eac4718a870c0e 0x241c2898d2900b2 0x1c45d807d1486)))) (q (q (q (w 0x24cc5bc88f509ae 0x1cf400080051112 0x21cc01b827f0a06 0x70c0004007800a) (w 0x31746e24007800e 0x1c0de4037800a 0x3bfa003c4950002 0xe9c6508155075a)) (q (w 0x1a3400187810eae 0x16e2d0800280b3 0x1f6001868d0105 0xc06a868d00b5) (w 0x15041e3841280b7 0x5fc02988570f36 0x2ef41398c6d0f56 0x96c5d7839714fe))) (q (q (w 0xc3c22f850d09ae 0x1a343ab83a700b2 0x1f445d8bb50346 0x41c6893b0f02) (w 0xcdc1c740538006 0x16c12785fb076a 0x23d402980d50b66 0xdc03e868d1112)) (q (w 0x1e04003838d176a 0x1443980030002 0x638d871902b2 0x449c4003885a) (w 0x1e0008478800b 0xc46782d51271 0x116420640378002 0xc6bb82c480a7)))))) (q (q (q (q (q (w 0x2bcc0a782f880b3 0x3d2433f8aef0d4a 0x16e3c480ef04a2 0x1f60708aef0bb5) (w 0x2de412d81091175 0x2a6a03fc0011112 0x2060018761024a 0x20e12882e308f9)) (q (w 0xc2052c6c30b8d 0x162018c49f0106 0x135458d8613046e 0x135c09840838006) (w 0x18fc37d40d18006 0x8bc41d40d5899a 0x34245368d7719da 0x36e001851d09ba))) (q (q (w 0x13d400c82170065 0xd32070c54906d2 0x29b2071c4cd0c7e 0x3a606d80e599c6) (w 0x3d22077c0fb1c1d 0x16ba01dc03b0b4a 0x18fc07084cd1832 0x290c48340fb8f12)) (q (w 0x3ec47180db0223 0x196c33f89350c1a 0x45e0008939007a 0x116c793850d03f9) (w 0x390448384870576 0x48c26e883b08be 0xb947aa8c11061e 0xc4c684874f0ad2)))) (q (q (q (w 0x45c491857f14da 0x8d414a865b0c1a 0x22ec33a843f0cee 0x19fc49a86c30056) (w 0x40018939007a 0x13ec05484a6822f 0xd440e2827918f6 0x360c0c1823b01c6)) (q (w 0x16241a989231822 0x14ac71285790afe 0x19d408b88cf1d56 0x22ec14a82350cee) (w 0x19fc43980070056 0x24e401e86c30cb6 0x45e0018001126a 0x256c2bf8e7d1b8d))) (q (q (w 0x241c26e89391246 0x3042091c0010006 0x94a093c003046a 0x14aa097c25703f6) (w 0x233c097812708e2 0x32fc09180fb099a 0x196c08b862b1756 0x1834003867f007a)) (q (w 0x3ee00089351272 0x13740748d751a11 0x238c3d381110a3a 0x248c3a680e10652) (w 0x15e42bf85890b16 0x24d449c860d0e96 0x233a070c0010006 0x24ec07d80e11646))))) (q (q (q (q (w 0x444480071272 0xf43618c5881c3 0x20ea07dc6410cfe 0x29b44e08d771eaa) (w 0x16f208bc00309ba 0xc55e857f0cfe 0x11cc5c5861e824f 0x19fc01e82570d86)) (q (w 0x23c0328032825f 0xb8c0358f5f05ee 0x297442b4065800e 0x22843a6830f0176) (w 0x1e2449c80fb1c7e 0x1ae08880010006 0x24e4483803f0245 0x49a01fc0011246))) (q (q (w 0xfc1f288e30a5e 0x1c128806b1246 0x190449d89390c1a 0xfe00080e1126a) (w 0xc01b8f5d12bd 0x24ec01f806b926a 0xf201fc88901c2 0x2602052c67f014a)) (q (w 0x3860018d771382 0x2a44e38b510581 0x5fc61d805f0382 0x91c0708a1d09c2) (w 0x248c483895b1eaa 0x1f143d787fd0f4e 0xca422480030f42 0x1d2c2c985950e9a)))) (q (q (q (w 0x294491839109ce 0x40018939126a 0x124405185068153 0x30ec02f82c1138e) (w 0x1e8450e84e10f8a 0x3d542c980e10f4e 0x1d34194832b14ee 0x24e4483895b14f6)) (q (w 0xd2c00080031246 0x2940548bab0c76 0x21cc0de87b11176 0x22242738939126a) (w 0x17e0008007007e 0x133c53d803101b1 0x107412b83ab112a 0x19fc01e80a508e6))) (q (q (w 0x256c71f82510c82 0x56c79f81e48063 0x119c1da81950a2a 0x1ec1a9845f0516) (w 0x29dc42b88d504c6 0xc3c19488bb145e 0x139c483874d198a 0x2de445082510c82)) (q (w 0x3ec3c485e71c7e 0x1c29c803b1272 0xee29f80010006 0x164c1b6849117a5) (w 0x29dc3b082a91076 0x3cdc02a8a990652 0x6a453d80310e9a 0xe44306890712b6)))))))) (q (q (q (q (q (q (w 0x248c71f88a11272 0x400189350076 0xfc444805f0892 0xee20e817a8063) (w 0x1b0c02ac0e30ced 0x2ca412986fc80bf 0x18fc24980c080f7 0xf4361867500f6)) (q (w 0xac45d407b8cfe 0xf433f803a8147 0x1ea01dc0011272 0x449c803b091e) (w 0x24e449a88cf12de 0xc018803f1112 0x1074019403b8002 0xc4035803a807f))) (q (q (w 0x16a2018c93b1112 0x22846dd8295089a 0x46c54a8c4f0066 0x208c25b82370f66) (w 0x19fc34387a712fe 0x2da201dc0030db2 0x33f4092890704f6 0x22843b083751486)) (q (w 0x1b9c1ef8233152a 0x25fc41184b70dc2 0x1d2c3a68589061e 0x10542f38c530076) (w 0x22ec66f823506ca 0x3af44c0403b8006 0x233c755811f0b12 0x21cc01d85a71472)))) (q (q (q (w 0xd94002823519be 0x1b6444484e3192a 0x241a01dc0030062 0x127c45081c714ba) (w 0x191c2a4806510ae 0x10d201dc0070076 0x337c3a689bf0b6e 0xc44448003046a)) (q (w 0x1401d8eab119e 0x1a1c2c4874a8077 0x3d5407040658006 0x44400184dd0a3a) (w 0x8d466f806511c6 0xc4444803b000a 0x1b74469403b8006 0x15fc5368abd07be))) (q (q (w 0xc032892312fe 0x14001823519be 0xee01888890076 0xcac234845d0dc1) (w 0x139c7518eb30422 0x138c66f86d9000e 0x1442035c0010006 0x20bc351845703e2)) (q (w 0x1d34467826308be 0xfc33f896f0e96 0x325445d8137189e 0x42f38cdf0db2) (w 0x139c2f3806b0006 0x1c01d80311112 0x14bc4b3406b800a 0x314c01840a5896a))))) (q (q (q (q (w 0x260408d803e8153 0x1d342c9867f0183 0x156c183830f0e9e 0x3d543b08e9106a6) (w 0x3660018923078a 0x30633f86870181 0x29dc2c980a51301 0x238c25a82370182)) (q (w 0x22ec29a89bf01b2 0x1ac05488731246 0x1c2718c9519be 0xec01886d91112) (w 0x1fe2035c003000a 0x1acc35881ed152a 0x11a445086e10dce 0x1d34467832b1a4a))) (q (q (w 0xfc33f874b12de 0xac66f88bb026e 0x14018888909ce 0xec2f3806b0376) (w 0x29600180a9000e 0x2942758137004d 0x1ac01d80310152 0x1b6422e8a7a814b)) (q (w 0x3860018d7c8153 0x1d2c4b785591445 0x238c25a80e10182 0x14d445d89bf01b2) (w 0xc491802b19be 0x164c4bf85ba8183 0x74c53b8cdf1142 0x29ec35286db1532)))) (q (q (q (w 0x18ac27583e512b6 0x29405489230182 0xec002806b0376 0xc436c8889000e) (w 0x10ca018c93b0006 0xee0008027070a 0x842035c38d0061 0x24e403589230afe)) (q (w 0x400180311736 0x10fc54183f8814b 0x248c2bf874b1b76 0x1b3c5cd893900d6) (w 0xc01880a503b6 0x345c3d340318002 0x16a2035c003014e 0x9fc12a85790976))) (q (q (w 0x17da052c0030722 0x16a2053c5570d1e 0x1d72054c0a700fa 0x14cc26140c19806) (w 0x30442358da30bde 0x2af418988690d7a 0x275c2248a6d0afe 0xc449888890a6a)) (q (w 0xe4449c893b0db2 0x36649180010006 0x29e053807d144d 0xd4c05384dd05c9) (w 0x1ad401588bb0ec2 0x3644838a7b0606 0xc44988889000e 0x248c49c893b0db2)))))) (q (q (q (q (q (w 0x5aa06cc0010006 0x16c403e80b9009e 0x22846c182791b1e 0x304410586a51176) (w 0x164c6d789e30cfe 0x1d341868a7b1aa2 0x11244ad828d141a 0x24ec36c80311112)) (q (w 0x36475588cf1246 0x13e00080031272 0x233c027857f19e1 0x24e4444892301b2) (w 0x172c2b0404f8002 0x22ec060807d014e 0x14e449c893b0056 0x222400380010006))) (q (q (w 0x13a053c04f0062 0xc3ae40b99486 0x26c413d8d768183 0x1e241c8827f088e) (w 0x3660018353120e 0x2de454a80130e21 0x16c43980d91142 0x1af46848e5d11c6)) (q (w 0x24c4003875d0d76 0x137449d804f0062 0xac05380b9120e 0x400189391112) (w 0x24ec01880a70ada 0x14429082b68027 0x360c105859b0292 0x206c3ed868b003e)))) (q (q (q (w 0x25a43d987ed0fe6 0x38944eb8ecd1d06 0x14ac59184710056 0x222400384e70006) (w 0x24ec36c80311262 0x233c02785e71272 0x196c05c89070026 0x222400980370002)) (q (w 0x241a00fca830027 0x7c0018b9b0332 0x76c0188e8700fe 0x323c3ae40138026) (w 0xc449880131276 0x3c44ee401f8006 0x2a0c4838d931946 0x1f6401589230afe))) (q (q (w 0x222466f82350f42 0x24d400f8b9b00ca 0x400189390026 0x4c1c6801e8027) (w 0x7e00088c28027 0x1d32018c00110f1 0xc3a540378006 0x146000869a809f)) (q (w 0x244202dc0010d41 0x4475407f8002 0x2e60008940814f 0x10ea06cc00110c1) (w 0x446c40e18002 0x44600088aa81c7 0x126208fc001091d 0xc3b041238002))))) (q (q (w 0x49e0018562824b 0x271a098c0030ebd 0xc4f141498006 0x53e000882e8297) (w 0x2f8a0acc0011081 0xc4eb415f8006 0x5ae0018c2e82c7 0x35020b8c001194d)) (q (w 0xc4e041738006 0x5fe0018c7e82ef 0x26fa0c0c0031ae5 0x473141838006) (w 0x63e0008ea2830f 0x2ee20cac0011e21 0x410941998002 0x68e0018a608337)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,253),(1,123),(2,124),(3,1736884),(4,16107503721),(5,1237823402367598052066932141075186686647009301),(6,532372554315779447499784986713),(8,152463782291854858512161183645830041813016),(9,12080586808),(10,67707668187201282421760089),(15,12483264570),(16,224855228514332),(17,7416460412427028340857),(19,1058472919515340958),(21,8389091381),(22,449219582158053861307160329655697751113749),(23,35560743409506045961442602784479698996),(24,11275305000),(26,38388006967746843095081005),(27,8389492796),(28,4686035998007867580448),(29,631421964255730974620252594345),(30,15704498285),(31,1062978720179142746),(32,1053969314787311708),(33,4464472393944639283225),(34,77379554359468630784540831),(35,106663500767381),(36,990902981179383898),(37,8855392028460871188569),(38,4868365159487937339417254643966105),(39,8389492828),(40,16108069098),(41,8671010164368066764890),(42,4888650045274046780615126811148456),(43,3357703784917094342681),(44,21104030033894085026360798732645400604),(45,130307833036972),(47,596758434229920725488645963944),(48,7932973739093796274329),(49,127007821332569),(50,68727060783181),(51,7158151941202839290006),(53,314474552710788695522149777452),(54,1144040761673039974),(55,954870333856481429),(56,1148544910854299700),(57,8781695141207252492488),(59,77379554418017075207823544),(60,581901641051483449437340344473),(61,633898146418151156090863067245),(62,1085496715363180634),(63,14362312790),(64,4686017986907825840159),(65,11602063207604393121971082461950278202331131879452),(66,14757782585029880373266),(67,968387182535835831),(68,905329640121639065),(69,1135035760232996921),(70,9371999935123900637343),(74,873798943896756375),(75,968380584794800279),(76,8523364137141049516191),(77,7896035226495780937880),(78,117659959230615),(79,963870386755453079),(81,12483272757),(82,2620600289889027647378036480790803977133834286),(83,13422788680),(84,72846451560868887318159450),(85,1040449724912836698),(86,2089046),(87,72846525257771540408631456),(88,3246901707338422624264),(89,109959283679317),(90,67707668182699878059556972),(91,855784545655660693),(92,15436054630),(93,77380144799395826833367193),(94,130303403532450),(95,132506654990537),(96,1040494),(98,557138306830746684840423358600),(100,76775497467183221668536490),(102,7969862734086948462728),(103,8892371098749266894938),(104,14647178715320486871058),(105,1085495069049020574),(106,77380144857966264375320777),(107,117661971996755),(108,10201563160),(109,314473344117078042509553885257),(110,87421711769690),(111,123153691680859),(112,141303352131776),(113,12885917760),(114,1751970081216880670),(115,102815008776282),(116,7890171809164616854937544212160542),(117,8892344068356080853173),(118,54709723211336026663592027),(119,32946032777861764011687969),(120,1270046982970499095),(121,1085494518219350106),(123,72846082535912671397937305),(124,9372026979811342073983),(125,72846304040959491961757805),(130,1144019870952112191),(131,8486466160783004581977),(132,1148556459149582519),(135,633901471185425953764293410992),(136,12214829110),(137,873797844385079445),(139,38387527320874628938399831),(142,4340735270826882509554745837527122),(143,141304291655872),(144,23576414872910430543773720),(145,141304291786976),(146,1040446),(147,50583642456138),(148,1008894837687255191),(149,8892344068356080836777),(150,8671010152272566231198),(151,596757225156495619326829633645),(152,8523726910),(153,70730425453590921490677851),(155,15100797018),(157,8892371098751414640823),(158,68009198638809090744451225),(159,4868308207290969502072200296710235),(160,4611978783192714027033),(161,64685353606639510147293239),(164,572010484896227360),(165,8523358263),(166,6752323569931961704584),(167,1080994768224878794),(172,8855509141298811019459),(175,572010485164736591),(176,8265109735502949834841),(177,8523669583),(178,67707668182698231744897113),(179,123159665295518),(180,968342645603254357),(181,38387859384773308255117337),(182,927848188148465815),(183,1080969476168925309),(184,15906717853),(185,69826572066863),(186,126455112851621),(187,572005537026818127),(189,15101182042),(190,36572699551730462087258137),(191,68727060570157),(192,68725181521949),(193,8523751503),(194,574474001627499970123768660137),(195,112712626946228),(196,596756921522908011636685324451),(197,71335294173754012357468323),(198,72846340749793457857699976),(199,16108044397),(200,67707741924621484657737819),(201,77380661164105355500970137),(202,1008922877246545978),(203,8855401042257195696217),(204,1080987070099226717),(205,123160135106733),(206,38552175952301679317696319906783633497),(208,69519949999358571793154146),(209,562985691710423069),(211,4132561623149070229532),(213,9371810772940340797497),(219,8633923006041897058458),(220,864783497633407033),(222,1843290),(225,1843326),(229,6899654291303690813501),(230,16040059005),(235,77379554359465331914047647),(237,17114734827),(238,1008922878186299481),(239,38388006895682650980745268),(240,4464440851152645595156),(243,70125556755953532657803417),(244,38388006967736396056846366),(247,38388007008280888606105630),(248,113262651236539),(250,7527140876318724554900),(256,4612231016111217008713),(263,963886881912594521),(264,128651250057308),(266,314474553411792000718513635352),(267,8892371093803075444872),(268,9371810783939551215770),(269,633897844407917567531686363296),(270,123159665295511),(271,1148550411903099073),(278,117270416738129944093491232),(290,77077913200373682459181209),(292,2292184663456894977729384554004508),(298,21103969127245361148269790435597533230),(299,72846488553457669969150128),(308,9371810782835945480300),(321,6198651006448090726460),(322,123155503611969),(327,12886425727),(328,1044962119962255511),(329,963886880704372790),(331,869299193969549478),(341,68008866511834724789567636),(342,76774685616785895533510782),(346,77379554359468630784417945),(348,1135012671294242873),(354,172884214037660344535947663217831121764380),(363,16108011625),(365,22971952030670855738851349),(371,9408974516655337504958),(377,17047142459),(381,72846082535912671599206553),(384,77380144655278989490167977),(385,128658296529007),(388,1630399),(390,563003285641371677),(392,15101255838),(395,8892371085555798565017),(401,8855473086110156972154),(406,22971952030670855738851356),(412,112162871140533),(417,58337681374402168229200029),(423,7822257225510265978945),(426,4543789653635531508164240453468312),(429,4612231000717047078937),(434,69826572410959),(436,8892344074403931758745),(440,213863535304769),(451,68726657867821),(454,2089185),(460,581901339631698796372911521945),(461,9372081028507380973679),(464,64684652639374659366084760),(466,38388007003771790749769792),(468,76775312806084401725612201),(477,18777536198219978105940732323211493404),(480,131957033337000),(484,2454441459267689199617020734685236),(485,572025879065452591),(494,1076483470606663863),(495,1765480880501809182),(497,7896161332234021961792),(501,633898146676459634461945323696),(504,1135039062928777340),(506,4169428074855586521129),(509,8671010164367865340073),(510,864783495015678012),(515,1144046262452486326),(520,927845989192491161),(524,38387564200829984893755433),(526,1062978720179544154),(528,11053843955718318000273071433172065873353930637332),(533,977398781112287384),(535,314474552046647362073450242092),(540,8892344063958369771673),(544,1044962119492493475),(548,1761370),(551,38388006810105460289937467),(552,129206375243866),(553,113813078171738),(555,129206509461594),(556,129206240960602),(561,9371765736944067092537),(569,8892389116999288594608),(570,2576165632286356079754804010926104),(578,71335294317884045786644570),(586,120),(589,1040445327000658083),(590,927847638392807574),(591,1040442027794686121),(593,1008925627905638552),(597,4464575984433791311894),(599,1148547113099731137),(606,963886881375461440),(607,1008925627905638600),(616,1044962120096538807),(620,123158725328985),(621,117661972496473),(625,11275214953),(626,15906611389),(635,123159530635353),(636,16107765865),(640,15033630809),(641,12215287865),(642,69825901060143),(644,16175161470),(645,69825095802911),(647,113262651170969),(650,72846488539946320928448670),(655,8634085149369357541436),(657,562999986904801299),(659,15435964521),(664,8389361724),(667,14430101594),(669,968391031161823382),(671,15101255770),(673,15101190234),(685,873801142919979098),(686,873787398823305306),(687,9298154425229186924635),(688,120959836307546),(693,562999986905235482),(697,8892371085555194585254),(704,67707741649874967675494473),(712,563017030879109205),(718,8781708593725843398741),(719,2576175537016149575729394666184748),(721,1008922877649961085),(722,8892407130847639511201),(725,968387182334509239),(726,139650796044470),(728,1071986469458436186),(742,71335294367415394142429274),(743,596759038729742038647629684905),(746,7896161328935487078458),(750,72846525437917174905143480),(751,7933059324530958721177),(752,8523359633541422145688),(753,17047175350),(756,139650863153215),(757,12885942331),(758,1040442027190706345),(760,105565331120219),(763,72846488553451071154380890),(764,131957100691583),(766,490940743734173773),(779,2576175541549768973236843009376286),(796,15571149007),(809,105565599539308),(820,4501501009324950741034),(823,69826572509275),(832,8634085149369223168093),(842,130305014317181),(844,83571004612693),(846,130857655681133),(851,8855491124150112944236),(854,9298113881829974696000),(873,140203773485214),(891,1482836),(919,8265096208206829166646),(936,873798943896707223),(976,220457182003228),(979,213310356422684),(981,217708402933788),(982,220457316237342),(985,213860246470686),(990,77380144655277889508679840),(993,3252501),(1009,3318049),(1015,1040449724778487959),(1038,869297544702009494),(1048,3210107306630955065382),(1053,33854018603831621241389086),(1070,129758144356522),(1094,4612235505966277894173),(1128,8486367065098930667583),(1164,1071984270166909123),(1165,4612190471619338739736),(1171,11476992165),(1195,9372081013107238641757),(1197,123159664599129),(1199,105565331120250),(1200,864791195288543289),(1204,215509513912350),(1208,139654017269942),(1209,869299194237984922),(1211,22972025817643301749407765),(1215,216059135492124),(1216,2878034374362090684444),(1226,131400163369022),(1228,1085496718316355754),(1229,132507192058014),(1231,131406673658014),(1232,112163139592373),(1235,1040449724912951465),(1237,837738256677953596),(1238,572024230469492798),(1241,869299193969549462),(1242,1148524020402397338),(1257,1148524020133961878),(1260,100063678767145),(1262,549489738181697562),(1266,130857454854183),(1270,1085495069049020623),(1271,7969961827575354810521),(1275,1085495069048905886),(1282,118211325911191),(1295,77378373745326066475860128),(1298,8634112172071532355688),(1306,414379550068875332),(1307,8892393620597372223599),(1309,396364601467789337),(1313,1843415),(1315,508960090381525065),(1319,8523751531),(1321,38388007003771790749769793),(1329,131957099831356),(1330,69827176570983),(1335,436899197472923673),(1336,7121289988698977624212),(1337,69826169856062),(1338,9445602263833278414911),(1339,69827377856604),(1341,8523849838),(1345,2089175),(1349,927847638459932825),(1351,139650863194298),(1353,4464548965035050278937),(1357,544992185599729686),(1359,105565600006271),(1362,1040435979876753577),(1363,72846562326919315621159088),(1365,117661972283475),(1366,1687703),(1371,1058450378654703779),(1373,123156108116120),(1374,68726725288027),(1378,4685869359322553049113),(1380,1008923978503028819),(1383,9445818464106941358256),(1384,116556621914203),(1393,123708884132001),(1398,1058450378654703789),(1399,132507057873052),(1401,132507192090782),(1403,12617998495),(1408,9298167936026592124982),(1420,126457259958377),(1421,4686022500403057958991),(1423,544983389171015705),(1424,69827377872958),(1426,106115154305177),(1427,8523309111),(1429,1080994768224657576),(1439,72846082535912671397879968),(1440,1144046262452437174),(1441,72846082585455016682102953),(1442,13893140675),(1445,129206509322402),(1448,4464440855001540362265),(1449,819747501359702073),(1450,396364600662482969),(1452,4611978784842518552624),(1456,105565599555647),(1457,1085494518219350169),(1460,50033685356566),(1462,98967321780281),(1469,105561505374267),(1476,38386272807148185243189276),(1482,4685864840329158909977),(1485,2089050),(1486,968378385838825625),(1493,109962438058089),(1505,1085496718383702214),(1512,105565196853305),(1520,131957099847791),(1526,1040449724912951449),(1529,102266125508775),(1544,4132561623149539852316),(1546,172884213550882510722986643721084022784024),(1553,3246910714537811582984),(1561,562984042241605677),(1564,1085496718383702182),(1573,1080992561818976348),(1575,131407411994782),(1582,92367097372725),(1588,4612194985665399988265),(1591,855784546662342809),(1594,414381199403425860),(1598,113262651236535),(1602,68725986779165),(1607,139654083764327),(1608,117661368910023),(1609,572025879736836155),(1613,77380144857966262831554733),(1616,72846082657525256110481568),(1617,544988887400505376),(1621,9372081019710080008285),(1631,1085496718316462281),(1632,4685765759488022167590),(1641,8523309087),(1642,869299194237984938),(1644,563017031214604365),(1646,6936818014670272815186),(1649,1751970081485447198),(1658,562999987106652180),(1659,68725584339004),(1663,968380035307593881),(1668,8523571262),(1670,1153061708312830135),(1676,117658147291287),(1680,968378385838825631),(1682,1040437629345521833),(1685,69825901109295),(1692,4132561623149070090268),(1702,69826572116015),(1707,572025879401341013),(1710,490928097672495149),(1713,68726725025851),(1717,4464404833902042333206),(1719,4612235493319813472288),(1723,4686022482261116076063),(1734,855785096552456355),(1737,544988887333396502),(1738,3837197517698202148902),(1742,445906946550833172),(1743,968374537346662553),(1749,1148547113099509926),(1750,69825901322319),(1757,1080994766009639021),(1771,70126220762172394527023240),(1782,572025879401291861),(1787,105565331071033),(1794,76773504844988201369788498),(1799,32946032777861764011687964),(1800,126455112474729),(1801,1085497268340605086),(1803,7896071247043240837177),(1811,7932915187347213328423),(1814,869297544701878422),(1815,56826302738952798155849876),(1818,1040432131384615062),(1819,1040435979809628329),(1823,1085494516742807721),(1824,869298094726373530),(1826,8523364145388058042551),(1831,8781690619464139595927),(1835,9408897951063156121801),(1838,544992185868279881),(1839,72846303896839356083912840),(1842,130857723322575),(1852,123159530414173),(1854,4686022487209253994527),(1865,72846562344933714600403120),(1868,633893007081312119729128022171),(1871,9298240007367345021140),(1875,8265105231898758324310),(1878,1153054011597381808),(1879,130306356609221),(1886,572024230469181487),(1893,116561655308377),(1894,69827176177695),(1895,100065759666233),(1902,873787398487720084),(1903,105565599539292),(1904,1144016568322850876),(1908,1144028117624897718),(1909,4686036011201940070477),(1914,138554573168797),(1915,1080966177365155952),(1923,139646366236734),(1924,139654016770110),(1939,100067035119783),(1940,117655865073749),(1949,1071984270166769703),(1952,77380661164111953510400169),(1953,1144019321196298391),(1956,8892402623947866644649),(1957,968378385771700377),(1960,70126220865768382243831944),(1962,8523825199),(1964,131953275003048),(1966,1085496718316200105),(1970,7896044199604805869626),(1974,1044962120096473257),(1976,8892344059559786389657),(1980,77380144857966264442282185),(1984,72846082585455016682127541),(1986,7933027799333500002457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a20d2c00312bd 0x474f41a98006 0x6fe0018c4a8367 0x43a0e0c00319b1) (w 0x4580410f8002 0x71e0008956838b 0x1ab20e4c00314c9 0xc7aa41cf8002)) (q (w 0x74e001861683a3 0x3af20eac0031635 0xc76641d98006 0x7960008caa83c7) (w 0x35da0f6c0010735 0x404541f38006 0x10600180408117 0x26b20fcc0031119))) (q (q (w 0xc05a41fd8006 0x80e0018210816b 0x3bd2103c0031add 0xc12a420b8002) (w 0x84e00182148423 0x7ba10ac0031cf9 0xc11641ef8006 0x88e00183228443)) (q (w 0x4ca112c00105cd 0x408441338006 0x89e00083f08213 0x157a114c0010571) (w 0xc2c840018002 0x8b6001859c8457 0x2d12001c00313b9 0x1a94098422f82b2)))) (q (q (q (w 0x8d600984948463 0xfaa11bc3750609 0x74410842398d8e 0x22d2108c57f1a12) (w 0x7e459801f074a 0x57c41d81ef03bd 0x15fc06081d1042a 0x8ee1d288ca83df)) (q (w 0x34240b1844f1dc1 0x49a11fc5851dd6 0x3482121c06b08ca 0x15fc47942478702) (w 0x140c15085de84a7 0x215a12ac23517a2 0x95412cc235057e 0x95624a8889000e))) (q (q (w 0x11d20f3c64d03cd 0x22d445880818102 0x1604470425b92b6 0x9fc12d80a90422) (w 0x2a212ec95b0722 0x22f448488e501b6 0x196c36c802b04ba 0x2e404080a68153)) (q (w 0x289203fc95b00fe 0xafc13f807f0152 0x215a053c93b1632 0x140c00380a703ce) (w 0x317415f825517a2 0x29e24a8889046a 0x12942ff84e51d25 0x31f426280070a96))))) (q (q (q (q (w 0x140c7b880bb02ba 0x215c3c48251046a 0x8d415f8c5d17a2 0x147404040a7814e) (w 0x125405388888103 0x64c7568166814f 0x215c12887791506 0x9447a08187021e)) (q (w 0x222415082bf18ba 0xdf43bc81db0212 0x125405382350a06 0x2a409982288153) (w 0x29c0ed8b9b046a 0x2a41c680a68153 0x2a65e88494814f 0x29c2818e3f16d9))) (q (q (w 0x8d40548495046a 0x36006895a814f 0x5641e884a102cd 0x294073855b08b2) (w 0x17e411181d10d4a 0x22ec67f812514f6 0x34002802b0422 0x9fc1c880071246)) (q (w 0x223a006c0a71276 0x24ec006888b0392 0x28c002400d814e 0xcc11780068057) (w 0x38b459287510da6 0xdf46c6802b0212 0xb8c053800d1112 0x1c2818012800f)))) (q (q (q (w 0x222462e8012800f 0x1e4448259000e 0xc5b480f11945 0xae0538934801b) (w 0x1a243718205006d 0x19bc0de8006814b 0x24c400381c30056 0xd940328980800f)) (q (w 0x22741d2889a8057 0x13c2c288f280cb 0x308c09240a7957a 0x13c23680428153) (w 0x2d42021c6870962 0x1a2411e80370412 0x2c840b9817c8173 0x2a44bf83df12d2))) (q (q (w 0x10e0c1800f0086 0x14c407e810103c1 0x2e400780430162 0x3494051400f8a42) (w 0x4c281800718ba 0x1e24a80051112 0x922021c33115d9 0x4a051c00f0282)) (q (w 0x1e24a800717a2 0x1c74003401384d6 0x2c62bf81de8153 0x4c49d89230a02) (w 0x2ee3d982208173 0x23d473c852503bd 0x2a41c8893b1246 0x1405485a30026)))))) (q (q (q (q (q (w 0xf4579870081b7 0x1e2416581d70cfe 0x36a078c00701d6 0xb6c67a40db9486) (w 0x49207ec01319ee 0xc74298410186a6 0x4dc579410f8b32 0x31f2099c4510cea)) (q (w 0x5667c081418a86 0xdc499867f0266 0x7a418d8387126a 0x43c2828cd300b2) (w 0x144c26a892302c6 0x2a447a83a5047e 0x24c449d88bb120e 0x1c1c880db0596))) (q (q (w 0x68a06dc0050bc6 0x11c4608410f86ae 0x3b7c6b18a731aba 0x2d8445d88cf021e) (w 0x36c4988b6103fa 0x29206dc0051276 0x4c058410f8d56 0xb2c01281588267)) (q (w 0x15040654025800e 0x566003815d05be 0xf40b9c0a71735 0x60e05481db02fb) (w 0x73a0c3c03d0ca5 0x291c48d41939ac6 0x36c5cd857f11ea 0x2a40ee88e31246)))) (q (q (q (w 0x37e06f8ede8347 0xf43698e650a1d 0x2c9405480a70cfe 0x70e0038b9b0046) (w 0x36c5cd80df0346 0x246c47d40df8142 0x37e06f80048347 0x248c5cd8d930159)) (q (w 0x2b600389d300ea 0x25dc17a83bf0ad5 0x1eac29180d104ce 0x135c67a84ed08de) (w 0x32144d588f5041a 0x24c405389230afe 0x2e6c05488bb09ee 0x34600280df01b6))) (q (q (w 0x346068838d01b5 0x246a06dcad11dbd 0x68a06fc8fb032e 0x3cec418404b8096) (w 0x28ec5aa86a507de 0x212c44a88b50182 0x2c9c4244197918a 0x355c42841d790c6)) (q (w 0x29c07941e190aa 0x1272079ccbf007a 0x2fc4fb8403012a 0x18fc16584411786) (w 0x87424e4095800e 0x18fc7b68019042e 0x1c18b80f30946 0x654593872e81e7))))) (q (q (q (q (w 0x3cc65f820303ca 0x227a0f3c0a901a2 0x24ec5ca806580ca 0x19445641fd920e) (w 0x65c0fe81d680cb 0x3cc011801503ce 0x34431f83910152 0x60c05485a3000e)) (q (w 0x27dc1bd804481e7 0x18fc01e8037061e 0x1c3c482cb012a 0x226a022c0f301a2) (w 0x161448088b3164e 0x35433f8095809e 0x1e2405486c3037a 0x3d242d28b3e81ab))) (q (q (w 0x12047a84197800e 0x5c412780290066 0x18fc4cd8515154e 0x1e9c072890082e3) (w 0x4dc2c2858911f2 0x22ec18d81710236 0x40c18781970032 0x35401e8203006e)) (q (w 0x3cc02280230152 0x3cc1c6800701a2 0x6bc1668572808b 0x3c2430f40d5800e) (w 0xd4c06381130806 0x11040a98c6f011e 0x18fc2a882cf13ee 0x39600380d101e6)))) (q (q (q (w 0x6be31f813713ed 0x2b44027867f00a9 0x2a406a86c3035e 0x13540e882c480ab) (w 0xc6c46588c919a6 0xdc08188bb1ac6 0xf476f826901ab 0x18c09d8055035f)) (q (w 0x34407980a901ca 0x2fcc61c4055808a 0x95c12686c30cee 0x3cc26680d10c7e) (w 0xcc08980c481cb 0x10e46eb82170806 0x18fc2a882e1002e 0x35415640c5800e))) (q (q (w 0x18c02a80f30a7e 0x35602280d10152 0x3540e78585069d 0xf406280d59dbe) (w 0x11407980d101ca 0x49428440c58152 0x3960228055020a 0x63421e848100b5)) (q (w 0x13342a882e1002e 0x19fc07280d5000e 0x3cc068863f018a 0x22ca02dc0a9008a) (w 0x28dc59040c59eca 0x3145ac893b0466 0x4140d784bd0526 0x154266863f16c6))))))) (q (q (q (q (q (q (w 0x11402d805f0152 0x6ba062c0d101e6 0x16c079805f0a7e 0x34405480c500c6) (w 0x64c76f40c5808a 0x17c062803d1176 0x16c054804501e6 0x2a7c134405b81a2)) (q (w 0x2b4402740c58cfe 0x154062805a81ab 0x116079838d008a 0x22ec02acc931275) (w 0x2fb420e80df00b7 0x31606880a1008a 0x24ec0cc8a4f0d01 0xf4027854301cb))) (q (q (w 0xb7c54580450152 0x23ea079c0070046 0x41645d89011926 0x3cc027813b8b0a) (w 0x2a2c05480c5007a 0x1c022802305be 0x1074556849c818b 0x4cc49140f3800e)) (q (w 0x4fc4a841939276 0x64c521805b027f 0x11432d80d10c1a 0xe44054806301e6) (w 0x16e2f180d1018a 0x4cc45c8c931251 0x39e410141939276 0x21da0ebc53f035f)))) (q (q (q (w 0x293c47c890b0106 0x24d449d831b0206 0x2445d80e50bce 0x10541018a63093e) (w 0x2a4062806303ae 0x316068804500b6 0x16c06280451681 0x3962c28202818b)) (q (w 0x16c05480c5020a 0x115c024405b808a 0xb2c03c8a8b04fa 0x4a44d94079800e) (w 0x24ec09181010436 0x1c24f82cb0a7e 0x11c22b849c818b 0x2f413e806f0092))) (q (q (w 0xc3c03c80c50bc2 0x127c0278579006e 0x344054867f0596 0x1c022805b0416) (w 0x16c02280510bc6 0x16140548104808f 0x16c023867f009e 0xe340534047808a)) (q (w 0x2e6c03880a900a3 0x29bc450405b8026 0x1be4918857120e 0x395c01e85c5014d) (w 0x1a72038cb9b0c8e 0x36ac062c0a71e4e 0x4165cd84af0d9e 0x414028c03d00a1))))) (q (q (q (q (w 0x1c65cd840900e2 0x12bc082cad10405 0x2a45cd807100de 0x344023805b0046) (w 0xb342f64047800e 0x11449a405b800e 0x1bc2f483fc80df 0x16c02388bb16f6)) (q (w 0xa4471a406f81a2 0x1140b74071954a 0x36a022c04700de 0x2e6c023806f8152) (w 0x27b42d54045808a 0x940f281010bba 0x1a3c577804f1342 0x2e6c16580f30cfe))) (q (q (w 0x178a023c0070152 0x11e06880471736 0x652094c6c30b9d 0x2e6c07b8065164e) (w 0x3de00382510722 0x397c5f980731331 0x1a4402780f70036 0x11cc4d081290cfe)) (q (w 0x3d7432082510a12 0x34405486c305ba 0x3de0038047008a 0x21241b5816b1075) (w 0x3040e8889910ce 0x3443068143024a 0x18a20a1c0450baa 0x19dc0798c911e4e)))) (q (q (q (w 0x34407b86c30cea 0x2ba0b5c047008a 0x17847178101021a 0x9425f893b019a) (w 0x2bbc00e8b9b0596 0x1c34789a10d22 0x38bc09a809e804b 0x55c03480c3015e)) (q (w 0x50a04fc00705be 0x9404f893b0db2 0x1a3c57786911342 0x2a407b801d02d6) (w 0x196c02280d1008e 0x1422012c0071736 0x940688f5d153e 0x47c03d80b4808f))) (q (q (w 0x11c054817b1736 0x1a54068841d004a 0x62c0894025804a 0x268401481f50496) (w 0x3740194029800e 0xa40ab80690232 0x1c26984851342 0x178a023c41d0a7e)) (q (w 0x27e0688b9b01e6 0x2be5cd83fb05e5 0x40414c8441012d 0xf0449d82f30596) (w 0x3abc02988bb015e 0x3445cd809f0152 0x2be0038025008a 0x4b205acb27114d)))))) (q (q (q (q (q (w 0x178c0038e3706f6 0x1ca061cb9b01a2 0x2f413e80490cda 0x178c00382cb0882) (w 0xc3c2bc80c30782 0x27c33f8037009e 0x9402280d1015e 0xea400340739736)) (q (w 0x233a057c16f013f 0x2dec49a8b610506 0x2ba05ec8bb1276 0x3440128b9b00e6) (w 0x2e6c0128073017a 0x1ce2c28252804b 0x2be48081ef11e5 0x2bc48d80a10171))) (q (q (w 0x114068860d03ba 0x26424d8032815f 0x326c33a867703ee 0xb2c057878901d6) (w 0x1b0c36c8391004a 0x1c06880a9043e 0x266068821f0bc6 0x287c1bd86f101a5)) (q (w 0x2bc3c4815b1f02 0x1b641c880250596 0x2bbc05480d1043e 0x1c04c868f1342) (w 0x2a404c867f012a 0x256068821f004a 0x83c49d8117120d 0x196c022860d0152)))) (q (q (q (w 0x34410f86d9004a 0x324c05a4095812a 0x266012893b1176 0x9402a8ef712a1) (w 0x1b3c11688f4815f 0xfec05488bb015e 0x2be0688095004a 0x16ac04b86d11231)) (q (w 0xb2c22084d11366 0xf0404c8097800e 0x34404a8045015e 0x1c7406286208133) (w 0x25c04c86cf095e 0x34401280af0782 0x25e0038045012a 0x24d202ac055027d))) (q (q (w 0x12bc47a8923023a 0x83c06b88bb00aa 0x9432d860d0152 0x25c022809501a2) (w 0x25605488f480ab 0x96012805500dd 0x4c202ac30f006d 0x14fc73c406f99c6)) (q (w 0x34401280a90082 0x344054804115a2 0x6f473c4097804a 0x9406880410133) (w 0x3a43d340af8152 0x162466988dd11de 0x24ec04b80af0b0a 0x22ec01b831d0636))))) (q (q (q (q (w 0x114068860d0082 0x2a436c8025007a 0x2a409d80ae8083 0x9401e8041009e) (w 0x2e6c01280508083 0x3812012c0a90082 0xd4c09289131556 0x11626a80588083)) (q (w 0x1463d38b8900dd 0x12037c6b90261 0x128429d4025804a 0x13640ee80931f0a) (w 0x2a40b04093800e 0x1c0548014812f 0x334c0284097812e 0x71c34085930636))) (q (q (w 0xf46428203006e 0x1c502849c80a3 0x2d60b188f6815f 0x2402057c537015d) (w 0x3d2c48d83531a12 0x1c05c80a10152 0x25c1c886d9015e 0x84c59381c4815f)) (q (w 0x22ec1c8893b017b 0x25c05780a10152 0x2bc0128ecf1246 0x21c4158889e812f) (w 0x1ecc2828930815f 0x334c64281470292 0x20043f180a9003e 0x9405082c90ffe)))) (q (q (q (w 0x6ec13f895b0722 0x15e40ef40c38026 0x355c05a40c58026 0x19f2028c03d00a2) (w 0x2d60cd81f707ba 0x158468c8b4b0939 0x2d6003809b016a 0x1c04d816d0939)) (q (w 0x2a405a845908ae 0x9415080a9035e 0x248c49d80970186 0x9f40ba82968137) (w 0xe4406280490202 0x143a024c0071342 0x384a024c04908ae 0x124228868f164a))) (q (q (w 0x94150801f00a2 0x25c4ad80a90722 0x21ca00fc9230136 0x7c024c857058e) (w 0x7e49d80250136 0x256c1c880b11245 0x24ec0098097003e 0x4941408a9a803f)) (q (w 0x9445a825b1162 0x9841b38c3280a3 0x1ffc01c82c9182a 0x141466987b30242) (w 0x2840118051190a 0x58c4ad8391004a 0xe6003801300da 0x248a028cecf0049)))))))) (q (q (q (q (q (q (q (w 0x14449d80398072 0x14600f80970376 0x118c5a989d90071 0x25c00f8051004a) (w 0xe66f688f4803f 0x302028c5ad1ee1 0x290c00f406d8d4a 0x26e0488310812f)) (q (w 0x50418040b18196 0x3c43c48037061e 0x2d600f800704a2 0x3c438e80391275) (w 0x1c05a801f04a2 0x2cfc7748ae2816b 0x30600389a11686 0xd4c062c1251275))) (q (q (w 0x3b3c00f8f710197 0x7a05ac025016a 0x249c13e40cd837a 0x463e806910ba) (w 0x1c38e89a11f02 0x29ec35286748003 0x19fc045800108ee 0xda401280390542)) (q (w 0x2d449d80070e3a 0x2372000c0cd003e 0x246c47b88ef0102 0x7e36c893b041e) (w 0x23dc4778e5d11b9 0x7a01cc20f1236 0x25c050871d0002 0x6003827f019a)))) (q (q (q (w 0x405a80490049 0x8c38e80388003 0x3340008b530142 0x1b640128097016a) (w 0x21b2000c005000e 0x7e435887114a6 0xe607182c30061 0x6000828f1275)) (q (w 0x1c21c864d0339 0x269c12881848103 0x4045ce40978c82 0x404b82a10092) (w 0x147a04bc93b004a 0x3cc22f88bb089e 0x114c1e88eaf07da 0x23ca05ac40b090e))) (q (q (w 0x1d42066c91b0266 0xa5c4d981b1016a 0x941508a8b06a6 0xc5c0668125000e) (w 0x256c1c886d90142 0x1240548001012e 0x140008e3f004a 0x170c04340979276)) (q (w 0x2d648d88f4810f 0x14068c20f0db2 0x21c0508317037a 0x401282a1012e) (w 0x9471f80490152 0x2a3c5ce40878002 0x94150809f0372 0x1c204bc0870002))))) (q (q (q (q (w 0x233a038c0070c82 0x6ac38e801f0586 0x403880391c2e 0x25c01280870542) (w 0x265430f409f800e 0xd4c06381130806 0x11042088153011e 0x18fc2a880bf13ee)) (q (w 0x44a069c0070542 0xaac57781b10b62 0x54c047814d0536 0x1b0c2a184110716) (w 0x34c00e80d1030e 0x2a401c80a10356 0x25c038809f0372 0x9404382a10002))) (q (q (w 0x19044f64039800e 0x3b74053855c80e3 0x2462043c0070226 0x1c4019808700da) (w 0x9440448641025e 0x6b40c4406d800e 0x1b40024071800e 0x1b601282a100e2)) (q (w 0x2443f7899b0c3d 0x2a449d864100da 0x146000803900a2 0x1b608882b301b1) (w 0x9401c80511d9d 0xc4158811080a3 0x2a400a80bc8063 0x28423188bb0722)))) (q (q (q (w 0x144057803116a6 0x21e00380250072 0x21c0ae85410161 0x1445a98023003a) (w 0x1c01c80250542 0x19e033800680a3 0x8c01280391d9d 0x31a043c0070072)) (q (w 0x1a40ab83431e86 0x1c128812915de 0x23c0d78004811f 0xe402880a9097e) (w 0x404380250542 0x21e01280391d9e 0x268456781391335 0x9443208f7105f6))) (q (q (w 0x65a047c0070f12 0x3282048c0fb00aa 0x1c7424181550856 0x1c0c382899b0182) (w 0x23c03680910256 0x190412880870f12 0xe400080250542 0x192000c00700a2)) (q (w 0x118c0188065964e 0x1441c880a9010f 0x401c80251176 0x28406881bc811f) (w 0x8c047871d0062 0xe4012800116a6 0xe46fb800700a2 0x64c2244001804a)))))) (q (q (q (q (q (w 0x24c1a9813103da 0xe4401282a1173a 0x1c00080891276 0x248c061807e8073) (w 0x9fc04480a11276 0x4c201cc0070072 0x24ea028c931191e 0xe601c800101f2)) (q (w 0x24d203fc133044d 0x1122047ccd303d2 0xe442b853300fe 0x41c8893b1246) (w 0x89c1d286f68073 0xe444918039120e 0xe600380011276 0xe449d81011c6d))) (q (q (w 0x64c055407f800e 0x8c03680a9002a 0xe40008391004a 0x182036c00700fe) (w 0xa408a810b14e2 0xfb40268053008e 0x19d2014c0071342 0x132023c45112e2)) (q (w 0xa4023867f00aa 0x541c88193035e 0x1b401c80a900fe 0x3b3c00280070002) (w 0x22ea014c07f004a 0x2a4002893b00ca 0xa61c8807f0052 0x1449d81d5011d)))) (q (q (q (w 0x2a447a8a43120e 0xa401cc0011176 0x11e118893a8053 0x224029c0b30129) (w 0x27bc7c24055800e 0x18600380230a8a 0x1465ce835300a1 0x449d80250542)) (q (w 0x194722861e80cb 0x2e741a981310d4a 0xf0449d80250542 0x19600080610052) (w 0x19401880bd015d 0xe44012806103ba 0x2a445d893b0052 0xe9411340318142))) (q (q (w 0x24ec491890711ea 0xdc187807880c3 0x3cc3688dbb0366 0x2a2c0c981af08ae) (w 0x256c04382a100c2 0x2a400088bb0052 0x1401280310722 0xe401480250092)) (q (w 0x42f5893a8003 0xe3405640019176 0x5f400040298002 0x40ed838d000a) (w 0x80447140318152 0x45cd804b1246 0x2a4000838d0073 0x1c04480310142))))) (q (q (q (q (w 0x940148ecf000a 0x22c0b980008053 0x2a4014802503b6 0x70c01c40318002) (w 0x405480a10062 0x1240028001071a 0x2e6a012c0250052 0x94000871d01b6)) (q (w 0x25ca000c005000e 0x1c000807d0196 0x1b640d7891b004b 0x3a62014c8f503ba) (w 0xcbc4da83790ef2 0x12018c00704a2 0x22417d80310052 0x1c7416f832f0142))) (q (q (w 0x2da014c0070002 0x10c55b8e2f036a 0xdd418b813d035e 0xb7c38e832f0046) (w 0xe600380010052 0x774107809b02b1 0x2402021c0070e3a 0x6bc012891b019a)) (q (w 0xeca012c6d90722 0x940ae87890196 0x28401c801d0086 0x91438e82df065e) (w 0x1400380010052 0xcbc66e8508803b 0x9600384d70002 0x1c197804d0b99)))) (q (q (q (w 0x248c2c781de8053 0x2240ee893b11ea 0x1c00983910e3a 0xf2c0e480108073) (w 0x12ac03a881d1142 0x5dc0f9893107ee 0x14fc48384d51276 0x6ec050802911c6)) (q (w 0x1542f384f911ea 0x74000871d0072 0x24d2008c0070112 0x165c1968be1014a) (w 0x24ec1018a630b32 0x23d41c882f10022 0x22427c80010e3a 0x460038013003a))) (q (q (w 0xf6407e86891bd9 0xbc4276893b11c6 0x2cc2c284d70002 0x284008804b0053) (w 0x22438e88f50722 0x3f2008c007003a 0x29c02586870d12 0xe600082f103ba)) (q (w 0xde401c877b0569 0xe4405080111736 0x23d4044801d065e 0x1400380010e3a) (w 0xec47ac82368023 0x1c16f832f06ea 0x70407785f28073 0x24d46ab84b50a62))))))) (q (q (q (q (q (q (w 0x417889231cf2 0x5447a88e30026 0x24ec09180390046 0x44000871d0722) (w 0x2ca00ac007003a 0x4008813d0046 0xdbc4c04039800e 0x1734498841907ea)) (q (w 0x10e003867f0d12 0x365435289e51261 0xdc1968c69021e 0x241e082f10086) (w 0x70443982b111c6 0x8c49d89351a9a 0x4f447a85991142 0x1c7400e8011002a))) (q (q (w 0x4c00383910002 0x2f84052832c8087 0xbc42cc804314c6 0x24d40e0893b0012) (w 0x7438e839111ea 0x1c00980110002 0x3fc6ce81a08087 0x80c33f8e0f0b9a)) (q (w 0x7040218531009e 0x23d401c893b126a 0x2438e839105e2 0x400a813d003a) (w 0xe600980070022 0xe4025802911e9 0x28400a813d0046 0x44000871d0722)))) (q (q (q (w 0x3b200ac007003a 0x9f41d7806902a2 0xde466a89271eb2 0xb7c1978b9b136a) (w 0x540024023800e 0x400e80110046 0x1a3c2bc85f68023 0xc3c19c85310a3e)) (q (w 0xc1a00ac0070002 0x76000807d0202 0x132434781cd0df5 0x86400380010672) (w 0x72011c00100fa 0xa60d7801d802a 0x86201cc0a91276 0x56000807d002a))) (q (q (w 0x3ca2021c1bd0071 0x1c38e88f50102 0x13600881a48093 0x2d2021c0430009) (w 0x1c7436c80a102ca 0x15600380430022 0x24ec032c0110be1 0x2d202ac04300aa)) (q (w 0x2d2034c0a903ba 0x161463a406d8142 0xf4c38e88f50092 0x13342a88017087a) (w 0x15402180070c9a 0x1b64029806c802f 0x10c00b80070e3a 0x8ec4664017800a))))) (q (q (q (q (w 0x7e00f886e8087 0x31ba014c0a90051 0x80a024c9f70702 0xb3c000895b0732) (w 0x1cc05080b5000e 0x12631f804880a7 0x1b6400080a900a6 0x5c0148065000e)) (q (w 0x1a401c40299276 0xa636c80a10052 0x167a01cc049000d 0x24c4499832502c6) (w 0x6f40144049919e 0x7540f181d280a7 0x196452889d00ab 0x13c101867f00bd))) (q (q (w 0x23d4775890680bf 0x14c41068d2b00d6 0x2b4425e8107009e 0xb3c123831080d3) (w 0x1a405a406b800e 0x246a034c0110142 0x1a448989010a26 0x401c80a900d6)) (q (w 0x14c01486d90142 0x1eb413280848073 0x36b41ae8cc11ad6 0x2284713850b0796) (w 0x13f446788731262 0x444b080a100d2 0x2b4402f4069800e 0x24ec00886d900d2)))) (q (q (q (w 0x5c02980390152 0x290c10740178052 0x14c05480a1016a 0x1400b80290db2) (w 0xd7c12188d0802f 0x33dc10684d70b0a 0x60c00b40299bda 0x5e00b838d000a)) (q (w 0x1a01cc2e1000d 0xb340034053859e 0x1a616e800680bf 0x172035c32f000d) (w 0x25cc003405d8026 0x1d6165800680db 0x383a03cc7bd000d 0x367c003407f8026))) (q (q (w 0x21671b80068103 0xcb2043ce35000d 0x63400340898026 0x23e63780068117) (w 0x1a048c0130791 0x4c00540938602 0x1e2e680068017 0x24ea009c013005d)) (q (w 0xe400b8b9b00a2 0x4c40058420805f 0x2e05082af06ba 0xbc0da81790191) (w 0x19fc00588a10102 0x854187804f02be 0x163c29281bf0a62 0x24ec47a8923119e)))))) (q (q (q (q (q (w 0x13f400880011736 0xaa017c0a9002e 0x854053835f0d12 0x1494092830d0346) (w 0x24ec47a8923119e 0x1cc00b80110142 0xae054802f1506 0x83409384650f41)) (q (w 0x14c426e80f50fb2 0x241c55e8003001a 0xe00082f10afe 0x248c4838a53119d) (w 0x24ec054802b11ea 0x23c4cf400d8022 0x32017c3831a1a 0xc491400d9736))) (q (q (w 0xe006802b12b6 0x1eac3e1852300b9 0x3605084ef01fe 0xae1a983830189) (w 0xc01cc001010a 0x40158b9c80a3 0xe04047402b80a6 0x19fc01f818e80a7)) (q (w 0xd8419283ba80bb 0x355c09288c903a2 0xc9402c40818022 0x23344798ac903b2) (w 0x66475381030102 0x2402e803714ee 0xbc49d801f12b6 0x2a4015801701c2)))) (q (q (q (w 0xc029801100a2 0x72c298401f8002 0x4070802f1276 0x35c03980170022) (w 0x7e054802b003e 0x294c0af800b1139 0x256c00f80110086 0x39e422480a911ea)) (q (w 0xc491805d0236 0x5c5cd893b0152 0x13c0548e788007 0x7c02640038006) (w 0x2282005ca831276 0x4405081a30026 0x2c4ad88f5003e 0x248c00b80a90006))) (q (q (w 0x3b2c00685308007 0x28402586870d12 0x5c47a858509ae 0x4e52180028017) (w 0x24c200fc1bd0005 0x24ec289891b0392 0x23d400980a1120e 0xc054801f071a)) (q (w 0x5c05080de8007 0xae00f80a90026 0x232c46480910a61 0x4400082f1039e) (w 0xac343801f0026 0x23d4627822c805f 0x2a400f8017031e 0x12e000800300a6))))) (q (q (q (q (w 0xbc025814b1141 0x34141402f8152 0xd4c2c285130076 0x2a411288f50016) (w 0x63c49d88cf0d9e 0x137434486870022 0xc015802f120e 0x7c00080170026)) (q (w 0x1400f80a901aa 0x83423780fc8007 0x4178853109da 0x1a64005c4d70b0a) (w 0x23d41c880030892 0x8ac224400d8152 0x3605488f5001a 0x1dc0ad8aef0471))) (q (q (w 0x6a2008c07904a2 0x24c449d89330606 0x165c01b808903fe 0x4178804f0b32) (w 0x1040364013807a 0x136c035807d1c82 0x13a00bc0010006 0x182005c5850016)) (q (w 0x2c00b801f837a 0x3426d88f50722 0x23d400980030152 0x34e2006c0a90722) (w 0x4e0058c750302 0x23d4015c0030d31 0x13c1068013005f 0x112447a858519ee)))) (q (q (q (w 0x4e32d80a90db2 0x1e9c49a81d90f65 0x83449d846f0a16 0x33dc0278c7506b6) (w 0x11242c284d70016 0x17c1238033090e 0x2a447a852d0002 0x106001801310ae)) (q (w 0x51449a86dd0be5 0xd744918e791642 0x14b449d853f119e 0x2284001885711ea) (w 0x12c0b4804e8097 0x3400980a911ea 0xa409240138082 0x104009800b1276))) (q (q (w 0xc42b88f50a5a 0x24ea009c00d0152 0xa605481bd003a 0xc942768d39009d) (w 0x35c2c28cf70302 0xa400184db119e 0x4c32d86d911ea 0x248a020c00d0152)) (q (w 0x2c82025c58f037a 0x10bc02289350d66 0x17f403f820d02ee 0xbc402785311276) (w 0x23d40fc84d50002 0x1342c2804a809b 0x136c020890711ea 0x4e05480030026))))))))) (q (q (q (q (q (q (w 0x23d42cb80491275 0x3405480370406 0xb2006c013007a 0x207c3ec8127077e) (w 0x13c23780210f42 0x13b4193832519ea 0x4178800b0a62 0xac009c4d70b0a)) (q (w 0x865cd865b012a 0x4145cd402b801a 0x36054800d0056 0x23d2015c0030321) (w 0x2a400e402d8026 0xb2020c53f1276 0x196c0208049805e 0x136c01640418152))) (q (q (w 0x2a402080290006 0x76449f40418cb6 0x81c0a480bb1a56 0x248c49d814503c6) (w 0x12e467800310ae 0x323c12080350145 0xd60b18873126a 0x2a42248391003d)) (q (w 0x3c041401f8082 0xd449f887502fe 0x215c290800d03f2 0x12c2f3893b0006) (w 0x23d400f81b9119e 0x112448385210152 0xc0208857001a 0x23d42968012801f)))) (q (q (q (w 0x196c42b800f0152 0x6f40d7800f8006 0x2a4017401f8152 0x7c05480d4805f) (w 0x3652007c00f007a 0x21cc49888a1033e 0x162c2c482f10112 0x2d4c01b8b9b009e)) (q (w 0xc000800f0212 0x41200fc03d001a 0xd65cd81db0152 0x840074041801e) (w 0x3c1c8801e801f 0x104007803d0d4e 0x112400b400d801a 0x2a403188f50026))) (q (q (w 0x3e32d8003001a 0x266c30f840b0065 0x6dc07380138ab6 0x2c2cb808903f6) (w 0x190403488f500e2 0x4035839105e2 0xf401b82030206 0x5e001800d00c6)) (q (w 0x7e054800f035d 0x215c4398b5111c5 0x224102820902e2 0x7c09b88f50b2e) (w 0x40c1c8800105e2 0x3401e80370406 0x2a400780170032 0x2c47a400f8006))))) (q (q (q (q (w 0xe440548063001e 0x52007c00d0006 0x342848f5d037a 0x18c32d800f005a) (w 0x56001800d0152 0x1ec027801d03c9 0x2a400781bd023e 0x18c0168015001a)) (q (w 0x34001865b0152 0x5e05481ae802b 0x241a00ec53f002a 0xdc192893300aa) (w 0x3c467893b007a 0x7400a80a911ea 0x23e41b887a6803b 0x73c2c283251202))) (q (q (w 0x80c081801d0b12 0x5401e80a9006e 0x2cac53a400f801e 0x2bdc4cf8abb024a) (w 0x400180070416 0x103c0238e4e802b 0x21412383530066 0x34000805f010e)) (q (w 0x23d40058448803b 0xc00680630722 0x2f84371401f8152 0x224102893b126a) (w 0x298c10181030b2e 0xb42244021807a 0x3405480630cb6 0x7400f84070006)))) (q (q (q (w 0x2c7c42a401d801e 0x6f45648ea7038a 0x1c33f804f0b1e 0x84003c0010006) (w 0xe4447a8d250016 0x2a4031800105e2 0x740078003001a 0x14c41878af68017)) (q (w 0x3c054805d0132 0x78200fc001001a 0x24ec75381c5158a 0x13c010c3e3037a) (w 0x740058039003e 0x34054800300c6 0x76054865b0092 0x740058039080d))) (q (q (w 0xe82005c00d001e 0x4035800300ea 0x24040918014803b 0x1ac00e8007037a) (w 0x2c00680a9001e 0x14c200ac4490002 0xe04183830f0132 0x4006805d01ce)) (q (w 0x53c24083548073 0xfc22b84970942 0xc57b8167133e 0xf0431c403f8002) (w 0x457b8167007e 0xe401b830f037a 0x18c0104039801a 0xe400f804f0006)))))) (q (q (q (q (q (w 0x2a40078449002a 0x196c016800b001a 0xc00680a900c6 0x2c04c82028017) (w 0x2c1018ad10152 0x4dc0b8400b8152 0x2e6c32d802c801f 0x3405480630016)) (q (w 0x2e6c05481050006 0x42005c0050016 0x363c4806b00d2 0x15a008c35f00dd) (w 0x1fa00ac4d70a5a 0x10c464401f88de 0xe4405c84488043 0x2c70882d7001a))) (q (q (w 0xb600180050002 0x14c4027846f0121 0x13dc0168907146a 0x4178800d1cf2) (w 0x23d470882d70006 0xe4400580050152 0x5e00b8004801b 0x24c35283531e0d)) (q (w 0x3400b8789154e 0x1ac0028b190c56 0x384416b82510002 0xe34018400d8016) (w 0x384416b8001001a 0x3de4019400d8016 0x402f824715e6 0x8a00bc00b0c56)))) (q (q (q (w 0x13c33f80170be2 0xb5c3158e79023e 0x140548e111632 0x5e49d800d0016) (w 0x241c77581f91821 0x13c32d8017041a 0x149c73c82030a62 0x24ec00580a911ea)) (q (w 0x69a00bc02f000a 0x31d467b8ded002a 0x196c0de85851236 0x233c19281d2802b) (w 0x13540ea81f31266 0x37b401b853f120e 0x24ec00b8015007a 0x1405488f50a4e))) (q (q (w 0x36017800d0016 0x345cd81db01c9 0xb5c00280a911ea 0xc42b400d8016) (w 0x342248006802f 0xcc073806c800f 0x400680bf03e2 0x18340f7802a8047)) (q (w 0x142465f802b801a 0x161410186d9001a 0xc03181970046 0x2a447a806b0722) (w 0x8e000800d1a4a 0x27418483d100cd 0xc2c5778eaf0ce2 0x112403e812900da))))) (q (q (q (q (w 0x340388d2500d6 0xb600180690002 0xb40db808d0025 0x34038800100d6) (w 0xc00d81eb0116 0x944005862b00d2 0x80c2c280248027 0x23d401180130b0a)) (q (w 0x78c67140138152 0x8e067800c8037 0xd74590801b1265 0x1e9c011893b00ca) (w 0x165c2cc83250a7e 0x23d410180371cf2 0x2a4014803d119e 0x54491401b8026))) (q (q (w 0x233c47a80171526 0x2a403186d90a12 0x6c0098003001a 0xd4054801b020a) (w 0x31d407f801e8027 0x33d42c28cf7009e 0x41788391000e 0x5e001800d00c6)) (q (w 0x16c055814b07c5 0x24ec2f88003001a 0x228405488f5002e 0x2c27c800d00b6) (w 0x161404c40178026 0x2a447a80170406 0x9c0358af6802f 0x80c00680010076)))) (q (q (q (w 0x13e405488f50b0a 0x5c5cd80130016 0x5401580068003 0x24ec2718391003a) (w 0x18c0048bab197e 0x2a447a8003001a 0xa12003c0010016 0x1c00a80211cf2)) (q (w 0x32fc054806311ea 0x2eac004800d0006 0x4005893b09c6 0x16140078922800f) (w 0x2400c8d570406 0x1c01e893b1756 0x2a447a8003001a 0x112007c0010016))) (q (q (w 0xc9448389330022 0x40c2c2853f119e 0x355c01b82031246 0x2a403188f5001e) (w 0xc49d8007007a 0x2c0048035001a 0x24a80050002 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h50 h58 h59 h64 h87 h111 h114 h122 h123 h125 h188
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3586,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1067 6),Z1774,(R u57 Z2499 57)⟩,⟨⟨Z493,Z4050,Z493,Z493⟩,Z1328,(R u70 Z1950 70),Z2755⟩,⟨⟨(R u6 Z651 6),Z4122,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,(R (R (R Z2191 u47 47) u59 59) u171 171),Z2909⟩,⟨Z850,Z1572,Z2333,Z3306⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3689,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1103 70),(R Z1823 u164 164),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z527,(R (R Z4070 u50 50) u114 114),Z527,Z527⟩,Z1375,(R u111 (R u71 Z2002 71) 111),(R Z2804 u114 114)⟩,⟨⟨(R u7 Z697 7),Z4139,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1493,Z2233,Z3052⟩,⟨Z911,Z1617,Z2358,Z3327⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3866,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1181,Z1860,Z2680⟩,⟨⟨Z570,Z4086,Z570,Z570⟩,Z1392,Z2042,Z2832⟩,⟨⟨Z751,Z4156,Z751,Z751⟩,Z1518,Z2256,(R u57 Z3122 57)⟩,⟨(R Z975 u148 148),(R u1 Z1649 1),(R u111 Z2412 111),Z3413⟩⟩,⟨⟨⟨Z448,Z4030,Z448,Z448⟩,(R u57 Z1229 57),(R u6 Z1909 6),Z2707⟩,⟨⟨Z616,Z4105,Z616,Z616⟩,Z1415,(R u57 Z2080 57),(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z787 u72 72),Z1544,Z2283,(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z998,Z1721,(R u111 Z2432 111),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3611,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1074 6),Z1780,(R u57 Z2506 57)⟩,⟨⟨Z501,(R (R Z4056 u50 50) u114 114),Z501,Z501⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1962 7),Z2768⟩,⟨⟨(R u70 Z667 70),Z4126,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),(R u111 Z2214 111),(R u57 Z2925 57)⟩,⟨Z873,(R Z1581 u87 87),Z2337,Z3310⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3746,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1124 7),Z1830,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z538,Z4074,Z538,Z538⟩,Z1379,Z2013,Z2808⟩,⟨⟨(R u71 Z717 71),Z4143,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1499,Z2237,(R u122 Z3092 122)⟩,⟨(R Z924 u3 3),Z1624,Z2362,Z3373⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4017,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1189 u8 8),(R Z1875 u5 5),Z2690⟩,⟨⟨Z577,Z4091,Z577,Z577⟩,Z1396,Z2049,Z2837⟩,⟨⟨(R Z761 u8 8),Z4160,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1528,Z2260,Z3178⟩,⟨Z979,(R u1 Z1658 1),(R u111 Z2416 111),Z3422⟩⟩,⟨⟨⟨Z459,Z4034,Z459,Z459⟩,(R u57 Z1235 57),(R u6 Z1920 6),(R Z2722 u181 181)⟩,⟨⟨Z625,Z4110,Z625,Z625⟩,Z1421,Z2121,Z2889⟩,⟨(R u1 Z795 1),Z1549,(R (R Z2300 u47 47) u173 173),(R u111 Z3257 111)⟩,⟨Z1002,(R (R Z1743 u66 66) u114 114),Z2450,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3641,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1089 70),(R Z1794 u67 67),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z507,Z4061,Z507,Z507⟩,Z1354,(R u7 Z1977 7),Z2783⟩,⟨⟨(R u70 Z674 70),Z4130,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1482,Z2225,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z896 u66 66) u114 114),Z1587,Z2342,Z3316⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3773,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1132 u151 151),Z1841,Z2655⟩,⟨⟨(R Z553 u140 140),Z4078,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1384,Z2023,Z2814⟩,⟨⟨(R u71 Z726 71),(R (R Z4147 u50 50) u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1509,Z2241,(R Z3103 u123 123)⟩,⟨Z939,Z1635,Z2368,Z3380⟩⟩,⟨⟨⟨Z424,Z4021,Z424,Z424⟩,Z1207,Z1886,(R Z2694 u114 114)⟩,⟨⟨Z590,Z4096,Z590,Z590⟩,Z1406,(R Z2061 u72 72),Z2844⟩,⟨⟨Z771,Z4164,Z771,Z771⟩,Z1533,Z2267,(R u122 Z3197 122)⟩,⟨Z984,(R (R Z1687 u105 105) u113 113),(R u111 Z2421 111),Z3430⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4040,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1925 6),Z2736⟩,⟨⟨(R u6 Z635 6),Z4114,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,(R (R Z2141 u58 58) u170 170),Z2898⟩,⟨(R u1 Z808 1),Z1555,(R u111 Z2306 111),Z3294⟩,⟨Z1037,Z1748,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3651,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1097 70),Z1804,Z2626⟩,⟨⟨Z519,Z4065,Z519,Z519⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1994 71),Z2794⟩,⟨⟨Z682,Z4135,Z682,Z682⟩,Z1488,Z2229,(R u122 (R u121 Z2978 121) 122)⟩,⟨Z902,(R (R Z1610 u64 64) u160 160),Z2348,Z3320⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3823,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1172,Z1849,Z2666⟩,⟨⟨Z558,Z4082,Z558,Z558⟩,Z1388,(R Z2034 u8 8),Z2821⟩,⟨⟨(R u111 (R u71 Z732 71) 111),(R (R Z4151 u50 50) u114 114),(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,Z1513,Z2251,(R u57 Z3112 57)⟩,⟨(R (R Z950 u67 67) u87 87),Z1639,Z2381,Z3386⟩⟩,⟨⟨⟨Z437,Z4026,Z437,Z437⟩,(R u57 Z1220 57),Z1895,(R Z2699 u114 114)⟩,⟨⟨(R Z602 u5 5),Z4100,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1410,(R u57 Z2072 57),Z2859⟩,⟨Z778,Z1539,Z2271,Z3211⟩,⟨Z990,Z1704,(R u111 Z2427 111),Z3446⟩⟩,⟨⟨⟨Z478,Z4046,Z478,Z478⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z644 6),Z4118,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1451 u157 157),(R u122 Z2163 122),Z2903⟩,⟨(R u65 Z830 65),Z1564,Z2329,Z3299⟩,⟨(R (R Z1053 u69 69) u87 87),Z1760,(R u111 Z2470 111),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3602,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1069 6),Z1775,(R u57 Z2502 57)⟩,⟨⟨(R Z495 u3 3),Z4052,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1334,(R u70 Z1951 70),Z2761⟩,⟨⟨(R u6 Z653 6),Z4123,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,(R (R (R Z2193 u47 47) u59 59) u171 171),Z2910⟩,⟨Z856,Z1573,Z2334,Z3307⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3690,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1105,(R Z1824 u164 164),(R Z2643 u113 113)⟩,⟨⟨Z528,Z4071,Z528,Z528⟩,Z1376,(R u71 Z2003 71),(R Z2805 u114 114)⟩,⟨⟨(R u7 Z700 7),(R (R Z4140 u50 50) u114 114),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1494,Z2234,(R u122 Z3089 122)⟩,⟨Z913,Z1620,Z2359,Z3328⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3868,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1184 u8 8),Z1866,Z2681⟩,⟨⟨Z574,Z4088,Z574,Z574⟩,Z1393,Z2043,Z2833⟩,⟨⟨Z755,Z4157,Z755,Z755⟩,Z1519,Z2257,(R u57 Z3123 57)⟩,⟨(R Z976 u148 148),(R u1 Z1650 1),(R u111 Z2413 111),Z3415⟩⟩,⟨⟨⟨Z450,Z4031,Z450,Z450⟩,(R u57 Z1231 57),(R u6 Z1912 6),Z2710⟩,⟨⟨Z618,(R (R Z4106 u50 50) u114 114),Z618,Z618⟩,Z1418,(R u57 Z2081 57),(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z789 u72 72),Z1545,(R (R Z2297 u47 47) u173 173),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z999,Z1724,(R u111 Z2433 111),Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1076 6),Z1784,(R Z2511 u50 50)⟩,⟨⟨Z503,Z4057,Z503,Z503⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1965 7),(R Z2776 u50 50)⟩,⟨⟨(R u70 Z668 70),Z4127,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨Z876,(R Z1584 u87 87),Z2339,Z3311⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3749,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1127 7),Z1834,Z2647⟩,⟨⟨(R Z550 u140 140),Z4075,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1380,Z2016,Z2811⟩,⟨⟨(R u71 Z720 71),Z4144,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,Z2238,(R u122 Z3093 122)⟩,⟨Z926,Z1625,Z2363,Z3375⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4018,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,Z1880,Z2691⟩,⟨⟨Z578,Z4092,Z578,Z578⟩,Z1402,Z2051,Z2838⟩,⟨⟨(R Z763 u8 8),Z4161,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1529,Z2262,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z981,(R u65 Z1670 65),(R u111 Z2418 111),Z3424⟩⟩,⟨⟨⟨Z460,Z4035,Z460,Z460⟩,Z1269,(R u6 Z1921 6),(R Z2726 u181 181)⟩,⟨⟨(R Z627 u69 69),Z4111,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1423,Z2124,Z2890⟩,⟨(R u1 Z798 1),Z1550,(R Z2301 u173 173),(R (R Z3259 u123 123) u125 125)⟩,⟨Z1003,(R (R Z1744 u66 66) u114 114),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3642,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1091 70),(R Z1798 u67 67),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z510,Z4062,Z510,Z510⟩,Z1356,(R u71 Z1988 71),Z2787⟩,⟨⟨(R u70 Z676 70),Z4131,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1485,Z2226,(R u122 (R u121 Z2973 121) 122)⟩,⟨(R (R Z897 u66 66) u114 114),Z1590,Z2343,Z3317⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72) u87 87),Z3811,(R (R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72) u87 87),(R (R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72) u87 87)⟩,Z1163,Z1846,Z2656⟩,⟨⟨Z554,Z4079,Z554,Z554⟩,Z1385,Z2025,Z2815⟩,⟨⟨(R u111 (R u71 Z727 71) 111),(R (R Z4148 u50 50) u114 114),(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,Z1510,Z2242,(R u57 Z3106 57)⟩,⟨(R (R Z945 u67 67) u87 87),Z1636,Z2369,Z3382⟩⟩,⟨⟨⟨Z431,Z4022,Z431,Z431⟩,(R (R Z1210 u72 72) u87 87),Z1889,(R Z2695 u114 114)⟩,⟨⟨Z596,Z4097,Z596,Z596⟩,Z1407,(R Z2062 u72 72),Z2846⟩,⟨⟨Z772,Z4165,Z772,Z772⟩,Z1534,Z2268,(R u122 Z3201 122)⟩,⟨Z986,Z1693,(R u111 Z2422 111),Z3441⟩⟩,⟨⟨⟨(R Z473 u66 66),(R (R Z4041 u50 50) u114 114),(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1935 70),Z2742⟩,⟨⟨(R u6 Z638 6),Z4115,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1430,(R (R Z2143 u58 58) u170 170),Z2900⟩,⟨(R u1 Z811 1),Z1560,Z2311,Z3295⟩,⟨Z1039,Z1751,(R (R Z2461 u64 64) u176 176),Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3663,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1099 70),Z1805,Z2630⟩,⟨⟨(R Z522 u67 67),Z4066,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1997 71),(R Z2800 u114 114)⟩,⟨⟨Z686,Z4136,Z686,Z686⟩,Z1490,Z2230,(R u122 (R u121 Z2979 121) 122)⟩,⟨Z903,(R (R Z1612 u64 64) u160 160),Z2351,Z3321⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3824,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1174,Z1850,Z2667⟩,⟨⟨Z561,(R (R Z4083 u50 50) u114 114),Z561,Z561⟩,Z1389,(R Z2035 u8 8),Z2823⟩,⟨⟨Z739,(R (R Z4152 u50 50) u114 114),Z739,Z739⟩,Z1514,Z2253,(R u57 Z3116 57)⟩,⟨Z951,Z1640,(R u111 Z2409 111),Z3388⟩⟩,⟨⟨⟨Z440,Z4027,Z440,Z440⟩,(R u57 Z1223 57),(R Z1900 u69 69),Z2700⟩,⟨⟨Z609,Z4101,Z609,Z609⟩,Z1411,(R u57 Z2074 57),Z2860⟩,⟨Z781,Z1540,Z2272,Z3226⟩,⟨Z994,(R (R Z1716 u2 2) u50 50),(R u111 Z2429 111),Z3469⟩⟩,⟨⟨⟨Z484,Z4047,Z484,Z484⟩,(R u122 Z1315 122),(R u70 Z1944 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4119,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1453 u157 157),(R Z2165 u105 105),Z2906⟩,⟨(R (R Z840 u89 89) u113 113),Z1566,Z2330,Z3300⟩,⟨Z1057,Z1763,Z2476,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3609,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1071 6),Z1777,(R u57 Z2503 57)⟩,⟨⟨(R Z496 u3 3),Z4053,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1339,Z1952,Z2762⟩,⟨⟨(R u70 Z661 70),Z4124,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2194 u59 59) u171 171),Z2911⟩,⟨(R (R Z868 u2 2) u50 50),Z1576,Z2335,Z3308⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3696,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),(R Z1825 u164 164),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z529,Z4072,Z529,Z529⟩,Z1377,(R u111 (R u71 Z2004 71) 111),Z2806⟩,⟨⟨(R u7 Z703 7),Z4141,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1496,Z2235,(R u122 Z3090 122)⟩,⟨Z916,Z1622,Z2360,Z3351⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4015,(R Z391 u137 137),(R Z391 u137 137)⟩,(R Z1186 u8 8),Z1869,Z2682⟩,⟨⟨Z575,Z4089,Z575,Z575⟩,Z1394,Z2045,Z2834⟩,⟨⟨Z758,Z4158,Z758,Z758⟩,Z1522,Z2258,(R u57 Z3124 57)⟩,⟨(R Z977 u148 148),(R u1 Z1653 1),(R u111 Z2414 111),Z3417⟩⟩,⟨⟨⟨Z451,Z4032,Z451,Z451⟩,(R u57 Z1232 57),(R u6 Z1915 6),Z2712⟩,⟨⟨Z619,Z4107,Z619,Z619⟩,Z1419,(R u57 Z2083 57),(R (R Z2884 u64 64) u184 184)⟩,⟨(R Z790 u72 72),Z1546,(R (R Z2298 u47 47) u173 173),(R (R (R Z3237 u47 47) u59 59) u191 191)⟩,⟨Z1000,Z1730,(R u111 Z2434 111),Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3632,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1077 6),Z1786,Z2594⟩,⟨⟨Z504,Z4058,Z504,Z504⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1968 7),Z2781⟩,⟨⟨(R u70 Z670 70),Z4128,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1480 u89 89) u125 125),Z2223,(R u57 Z2927 57)⟩,⟨Z882,(R Z1585 u87 87),Z2340,Z3313⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3756,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1129 7),Z1837,Z2652⟩,⟨⟨(R Z551 u140 140),Z4076,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1381,Z2019,Z2812⟩,⟨⟨(R u111 (R u71 Z721 71) 111),Z4145,(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,Z1502,Z2239,(R u122 Z3094 122)⟩,⟨Z928,Z1627,Z2365,Z3376⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4019,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,Z1881,Z2692⟩,⟨⟨Z579,Z4094,Z579,Z579⟩,Z1403,Z2054,Z2840⟩,⟨⟨Z766,Z4162,Z766,Z766⟩,Z1530,Z2264,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z982,(R u65 Z1673 65),(R u111 Z2419 111),Z3425⟩⟩,⟨⟨⟨Z463,Z4037,Z463,Z463⟩,Z1275,(R u6 Z1923 6),Z2729⟩,⟨⟨(R Z628 u69 69),Z4112,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1425,(R (R Z2138 u58 58) u170 170),Z2893⟩,⟨(R u1 Z802 1),Z1552,(R (R Z2302 u47 47) u173 173),Z3291⟩,⟨(R Z1027 u5 5),(R (R Z1745 u66 66) u114 114),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3644,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1093 70),Z1799,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,Z1365,(R u71 Z1991 71),Z2788⟩,⟨⟨(R u70 Z677 70),Z4132,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1486,Z2227,(R u122 (R u121 Z2975 121) 122)⟩,⟨Z898,Z1595,Z2345,Z3318⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3816,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1168,Z1847,Z2664⟩,⟨⟨Z555,Z4080,Z555,Z555⟩,Z1386,Z2028,Z2817⟩,⟨⟨(R u71 Z729 71),(R (R Z4149 u50 50) u114 114),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1511,Z2243,(R u57 Z3110 57)⟩,⟨(R (R Z947 u67 67) u87 87),Z1637,Z2371,Z3384⟩⟩,⟨⟨⟨Z433,Z4024,Z433,Z433⟩,(R (R Z1212 u72 72) u87 87),Z1890,(R Z2696 u114 114)⟩,⟨⟨Z599,Z4098,Z599,Z599⟩,Z1408,(R u57 Z2067 57),(R Z2857 u87 87)⟩,⟨⟨Z775,Z4166,Z775,Z775⟩,Z1535,Z2269,(R u122 Z3203 122)⟩,⟨Z987,Z1695,(R u111 Z2424 111),Z3443⟩⟩,⟨⟨⟨Z474,Z4042,Z474,Z474⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1938 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),(R (R Z4116 u50 50) u114 114),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1434,(R u122 Z2157 122),Z2901⟩,⟨(R u65 Z821 65),Z1561,(R u111 Z2317 111),Z3297⟩,⟨Z1048,Z1752,(R u111 Z2463 111),Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3666,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),Z1806,Z2639⟩,⟨⟨(R Z525 u67 67),Z4067,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1373 u123 123),(R u111 (R u71 Z1999 71) 111),(R Z2801 u114 114)⟩,⟨⟨(R u7 Z691 7),Z4137,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1491,Z2231,(R u122 (R u121 Z2982 121) 122)⟩,⟨Z905,(R (R Z1613 u64 64) u160 160),Z2356,Z3323⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3825,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1176,Z1851,Z2678⟩,⟨⟨Z564,Z4084,Z564,Z564⟩,Z1390,Z2038,Z2824⟩,⟨⟨Z746,Z4153,Z746,Z746⟩,Z1516,Z2254,(R u57 Z3117 57)⟩,⟨Z963,(R u1 Z1644 1),(R u111 Z2410 111),Z3390⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4028,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1225 57),(R Z1901 u69 69),Z2703⟩,⟨⟨Z610,Z4102,Z610,Z610⟩,Z1412,(R u57 Z2076 57),Z2862⟩,⟨Z784,Z1541,Z2273,(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z995,(R (R Z1718 u2 2) u50 50),(R u111 Z2430 111),Z3470⟩⟩,⟨⟨⟨Z486,Z4048,Z486,Z486⟩,(R Z1316 u89 89),(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z648 6),Z4120,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1454 u157 157),Z2170,Z2907⟩,⟨Z845,Z1567,Z2331,Z3304⟩,⟨(R u6 Z1063 6),(R Z1769 u3 3),Z2479,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3610,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1073 6),Z1778,(R u57 Z2505 57)⟩,⟨⟨(R Z500 u3 3),Z4055,(R Z500 u3 3),(R Z500 u3 3)⟩,(R (R Z1344 u59 59) u155 155),Z1958,Z2767⟩,⟨⟨(R u70 Z664 70),(R (R Z4125 u50 50) u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2195 u47 47) u59 59) u171 171),(R u57 Z2924 57)⟩,⟨(R (R Z870 u2 2) u50 50),Z1579,Z2336,Z3309⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3743,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),Z1828,(R Z2645 u123 123)⟩,⟨⟨Z535,Z4073,Z535,Z535⟩,Z1378,Z2011,Z2807⟩,⟨⟨(R u71 Z714 71),Z4142,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1497,Z2236,(R u122 Z3091 122)⟩,⟨(R Z919 u3 3),Z1623,Z2361,Z3372⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4016,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1187 u8 8),(R Z1874 u5 5),Z2683⟩,⟨⟨Z576,Z4090,Z576,Z576⟩,Z1395,Z2048,Z2835⟩,⟨⟨(R Z760 u8 8),Z4159,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1523,Z2259,Z3158⟩,⟨Z978,(R u1 Z1656 1),(R u111 Z2415 111),Z3420⟩⟩,⟨⟨⟨Z453,Z4033,Z453,Z453⟩,(R u57 Z1234 57),(R u6 Z1918 6),Z2719⟩,⟨⟨Z622,Z4109,Z622,Z622⟩,Z1420,Z2117,(R (R Z2885 u64 64) u184 184)⟩,⟨Z792,Z1547,(R (R Z2299 u47 47) u173 173),(R u111 Z3247 111)⟩,⟨Z1001,(R (R Z1742 u66 66) u114 114),Z2435,Z3489⟩⟩⟩,⟨⟨⟨⟨Z161,Z3635,Z161,Z161⟩,(R u70 Z1086 70),Z1789,Z2606⟩,⟨⟨Z506,Z4059,Z506,Z506⟩,Z1353,(R u7 Z1974 7),Z2782⟩,⟨⟨(R u70 Z673 70),Z4129,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2224,(R u57 Z2928 57)⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1586 u87 87),Z2341,Z3315⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3767,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1130 7),Z1839,Z2654⟩,⟨⟨(R Z552 u140 140),Z4077,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1382,Z2022,Z2813⟩,⟨⟨(R u71 Z723 71),Z4146,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1508,Z2240,Z3096⟩,⟨Z933,Z1634,Z2366,Z3378⟩⟩,⟨⟨⟨Z421,Z4020,Z421,Z421⟩,Z1204,Z1884,Z2693⟩,⟨⟨Z580,(R (R Z4095 u50 50) u114 114),Z580,Z580⟩,Z1404,(R Z2059 u72 72),Z2843⟩,⟨⟨Z768,Z4163,Z768,Z768⟩,Z1532,Z2266,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z983,(R u65 Z1679 65),(R u111 Z2420 111),Z3427⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4038,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1286,(R u6 Z1924 6),Z2730⟩,⟨⟨Z633,Z4113,Z633,Z633⟩,Z1427,(R (R Z2140 u58 58) u170 170),Z2896⟩,⟨(R u1 Z804 1),Z1553,(R u111 Z2304 111),Z3292⟩,⟨Z1035,Z1746,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3501⟩⟩⟩,⟨⟨⟨⟨Z187,Z3645,Z187,Z187⟩,(R u70 Z1095 70),Z1800,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z516,Z4064,Z516,Z516⟩,(R (R Z1370 u89 89) u123 123),(R u111 (R u71 Z1993 71) 111),Z2793⟩,⟨⟨(R u70 Z679 70),(R (R Z4133 u50 50) u114 114),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1487,Z2228,(R u122 (R u121 Z2976 121) 122)⟩,⟨Z900,(R (R Z1609 u64 64) u160 160),Z2346,Z3319⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3817,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1170,Z1848,Z2665⟩,⟨⟨Z556,Z4081,Z556,Z556⟩,Z1387,(R Z2033 u8 8),Z2820⟩,⟨⟨(R u111 (R u71 Z730 71) 111),(R (R Z4150 u50 50) u114 114),(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,Z1512,Z2250,(R u57 Z3111 57)⟩,⟨(R (R Z949 u67 67) u87 87),Z1638,Z2380,Z3385⟩⟩,⟨⟨⟨Z434,(R (R Z4025 u50 50) u114 114),Z434,Z434⟩,(R (R Z1213 u72 72) u87 87),Z1892,(R Z2697 u114 114)⟩,⟨⟨(R Z601 u5 5),Z4099,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1409,(R u57 Z2070 57),(R Z2858 u87 87)⟩,⟨⟨Z777,Z4167,Z777,Z777⟩,Z1538,Z2270,(R Z3208 u125 125)⟩,⟨Z989,Z1698,(R u111 Z2425 111),Z3445⟩⟩,⟨⟨⟨Z475,Z4043,Z475,Z475⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1940 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z642 6),Z4117,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1450 u157 157),(R u122 Z2160 122),Z2902⟩,⟨(R u65 Z824 65),Z1563,(R (R Z2327 u105 105) u125 125),Z3298⟩,⟨(R (R Z1051 u69 69) u87 87),Z1754,(R u111 Z2465 111),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3670,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),(R Z1820 u164 164),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z526 u67 67),Z4069,(R Z526 u67 67),(R Z526 u67 67)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2000 71),(R Z2802 u114 114)⟩,⟨⟨(R u7 Z694 7),Z4138,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,Z2232,(R u122 (R Z2998 u114 114) 122)⟩,⟨Z907,Z1615,Z2357,Z3325⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3854,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1178,Z1852,Z2679⟩,⟨⟨Z567,Z4085,Z567,Z567⟩,Z1391,Z2040,Z2829⟩,⟨⟨Z749,Z4154,Z749,Z749⟩,Z1517,Z2255,(R u57 Z3118 57)⟩,⟨(R Z973 u148 148),(R u1 Z1647 1),(R u111 Z2411 111),Z3412⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4029,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1226 57),Z1905,Z2706⟩,⟨⟨Z612,Z4103,Z612,Z612⟩,Z1413,(R u57 Z2078 57),Z2869⟩,⟨(R Z786 u72 72),Z1543,Z2276,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z996,Z1720,(R u111 Z2431 111),Z3471⟩⟩,⟨⟨⟨Z490,Z4049,Z490,Z490⟩,Z1322,(R u70 Z1949 70),Z2753⟩,⟨⟨(R u6 Z650 6),Z4121,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,Z2185,Z2908⟩,⟨Z847,Z1570,Z2332,Z3305⟩,⟨(R u6 Z1065 6),Z1773,Z2487,Z3581⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
