import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (lf 131954281685160) (lf 7315497029) (lf 1941613)) (node (node (lf 18143619768341) (lf 123155503644696) (lf 18143619768341) (lf 18143619768341)) (lf 101717107875993) (lf 122060287959190) (lf 811091)) (node (node (lf 6375858207) (lf 1572928) (lf 6375858207) (lf 6375858207)) (lf 35738356244527) (lf 68725718605901) (lf 141304358969537)) (node (lf 89464347790445215167578120) (lf 13691822274) (lf 1892455) (lf 3424553))) (node (node (node (lf 630813) (lf 3359079) (lf 630813) (lf 630813)) (lf 11363446580124630417428) (lf 1663175) (lf 1080994218401956012)) (node (node (lf 6789122479188201341064) (lf 1376296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638576115755) (lf 8120967257) (lf 17249018041)) (node (node (lf 123158188531864) (lf 119861129461846) (lf 123158188531864) (lf 123158188531864)) (lf 140200551866551) (lf 139103322218653) (lf 9482770504547611443392)) (node (lf 58827831861283) (lf 127008023044291) (lf 127558852591782) (lf 3424567))) (node (node (node (lf 10403094675) (lf 3457393) (lf 10403094675) (lf 10403094675)) (lf 104465954168982) (lf 16174948557) (lf 16175194343)) (node (node (lf 102265051635858) (lf 131953475846196) (lf 102265051635858) (lf 102265051635858)) (lf 68723839311931) (lf 136904298930377) (lf 8255266875)) (node (node (lf 95119098552483) (lf 1835104) (lf 95119098552483) (lf 95119098552483)) (lf 106115691389105) (lf 140202833862875) (lf 3326217)) (node (lf 11611234469) (lf 119311039013063) (lf 132506789404841) (lf 3522881))) (node (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (lf 66524816023605) (lf 6107586579) (lf 132507192107217)) (node (node (lf 10537361557) (lf 105565599039546) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 122610379350219) (lf 1720444884831944766)) (node (node (lf 100616656707747) (lf 138553901154406) (lf 100616656707747) (lf 100616656707747)) (lf 5033730115) (lf 141302345474265) (lf 3211543)) (node (lf 7449468967) (lf 13758980291) (lf 59930565173291) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3342685) (lf 1597587) (lf 1597587)) (lf 3557187603) (lf 14832738507) (lf 68727060930637)) (node (node (lf 84628054144109948558278664) (lf 131951596797976) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106115288703129) (lf 1777753) (lf 2072825)) (node (node (lf 53328528777241) (lf 136352327729216) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956087) (lf 6510321693) (lf 141304224751857)) (node (lf 92919941079177) (lf 56630687899719) (lf 61029808365639) (lf 3195179))) (node (node (node (lf 1679517) (lf 3506535) (lf 1679517) (lf 1679517)) (lf 846777897163456660) (lf 1958087) (lf 62129856929895)) (node (node (lf 7969822190145161560200) (lf 136350717116456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94905178115550791936065562) (lf 8120901657) (lf 141303956185305)) (node (node (lf 2886000675) (lf 128657222615126) (lf 2886000675) (lf 2886000675)) (lf 139650796044470) (lf 53332690034775) (lf 3195139)) (node (lf 129205167022243) (lf 48933166964805) (lf 66528037642343) (lf 3178809))) (node (node (node (lf 29138736029715) (lf 3424627) (lf 29138736029715) (lf 29138736029715)) (lf 35737953558581) (lf 123709085556937) (lf 17114718443)) (node (node (lf 2214830107) (lf 105565330604086) (lf 2214830107) (lf 2214830107)) (lf 68723570860077) (lf 1117015867454570696) (lf 1711436586065690716)) (node (node (lf 94569275629730) (lf 136354475212896) (lf 94569275629730) (lf 94569275629730)) (lf 141300197744817) (lf 14967070935) (lf 3260685)) (node (lf 12685025453) (lf 8560262142083443769540) (lf 136905372803273) (lf 3227973))) (node (node (node (lf 47832446984211) (lf 3408255) (lf 47832446984211) (lf 47832446984211)) (lf 35737953443865) (lf 1531274456747098132) (lf 141303419347121)) (node (node (lf 14832378013) (lf 123157785346106) (lf 14832378013) (lf 14832378013)) (lf 106115557138605) (lf 122060556427466) (lf 140203773386943)) (node (node (lf 100066833784994) (lf 138554169589866) (lf 100066833784994) (lf 100066833784994)) (lf 6644392003) (lf 9445746397716005191888) (lf 3522841)) (node (lf 62125695688745) (lf 14698504387) (lf 109412288176133265261609034) (lf 3375445)))) (node (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (lf 3959840803) (lf 15906513101) (lf 132507057873101)) (node (node (lf 84628054252200188107194376) (lf 98967321215016) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280857) (lf 5973401625) (lf 2039929)) (node (node (lf 10625756967207516225564) (lf 119860189937736) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 69823216705583) (lf 8389369885) (lf 141304224555201)) (node (lf 128104984289417) (lf 1468229559387742274) (lf 13208364209916567371814) (lf 3375413))) (node (node (node (lf 18119770142) (lf 3457387) (lf 18119770142) (lf 18119770142)) (lf 34638307680279) (lf 53331750395977) (lf 69826572574767)) (node (node (lf 50031738707987) (lf 102266661453876) (lf 50031738707987) (lf 50031738707987)) (lf 105015911211163) (lf 66526426767385) (lf 8523849851)) (node (node (lf 11208532131) (lf 139652339056726) (lf 11208532131) (lf 11208532131)) (lf 35738222010401) (lf 53332690001951) (lf 3350935)) (node (lf 1417261) (lf 57729796874311) (lf 66527500754985) (lf 3522875))) (node (node (node (lf 3556974613) (lf 3449251) (lf 3556974613) (lf 3556974613)) (lf 35737953558569) (lf 712787) (lf 62129856946281)) (node (node (lf 2214830101) (lf 123157516910646) (lf 2214830101) (lf 2214830101)) (lf 68723839311925) (lf 1117015867454455960) (lf 17249050845)) (node (node (lf 1368103) (lf 1917034) (lf 1368103) (lf 1368103)) (lf 7121298999747529801888) (lf 1843297) (lf 3211535)) (node (lf 15906349229) (lf 8560262142083443753096) (lf 1080992019110232232) (lf 3342663))) (node (node (node (lf 100615582834835) (lf 3539327) (lf 100615582834835) (lf 100615582834835)) (lf 94300641436780481776779288) (lf 1761367) (lf 9445818464107210014896)) (node (node (lf 2214846487) (lf 131953878499386) (lf 2214846487) (lf 2214846487)) (lf 139101174472861) (lf 122060489179290) (lf 1153061708313116862)) (node (node (lf 1384489) (lf 139654083887216) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 9445746397715736690848) (lf 3277083)) (node (lf 11216124835161333678124) (lf 1679437) (lf 109412288167125515646877738) (lf 3539285)))) (node (node (node (node (lf 11275534473) (lf 3514795) (lf 11275534473) (lf 11275534473)) (lf 33538661834773) (lf 1712331) (lf 139104396091597)) (node (node (lf 119309428007063) (lf 109962437656616) (lf 119309428007063) (lf 119309428007063)) (lf 136901614182553) (lf 66526426882121) (lf 66527433523256)) (node (node (lf 123708011454617) (lf 128656283091016) (lf 123708011454617) (lf 123708011454617)) (lf 96111964126363120197550110) (lf 123709890977949) (lf 141303419248833)) (node (lf 8560118009301034107016) (lf 15503794375) (lf 131407277777063) (lf 3506485))) (node (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 11437233557518980268054) (lf 1513262256791060552) (lf 132507192090855)) (node (node (lf 102814874558611) (lf 123157382692916) (lf 102814874558611) (lf 102814874558611)) (lf 103366643761306) (lf 123709622509721) (lf 8523833451)) (node (node (lf 1351717) (lf 131956025983066) (lf 1351717) (lf 1351717)) (lf 11806208974138999439392) (lf 69825364418591) (lf 3514795)) (node (lf 7315267629) (lf 99135754527527676485877768) (lf 62129453998121) (lf 3350935))) (node (node (node (lf 99516339658901) (lf 3391869) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136297) (lf 6107619411) (lf 13577312605488510992432)) (node (node (lf 6241361941) (lf 131953610063926) (lf 6241361941) (lf 6241361941)) (lf 106115557187765) (lf 104576584825608357357961290) (lf 2089087)) (node (node (lf 56628540137507) (lf 2080894) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933327044768) (lf 12986944728738600452128) (lf 3326223)) (node (lf 3154468903) (lf 58829979623499) (lf 61030211084387) (lf 3490121))) (node (node (node (lf 100065759912082) (lf 105563317338136) (lf 100065759912082) (lf 100065759912082)) (lf 136901614297269) (lf 12617996333166656798742) (lf 9445818463007429755056)) (node (node (lf 4228112411) (lf 109964048269376) (lf 4228112411) (lf 4228112411)) (lf 9298010295745849426076) (lf 53332555816989) (lf 141304359002337)) (node (lf 57728185999397) (lf 1459208065542299714) (lf 6913024035) (lf 3506467)) (node (lf 132504104607913) (lf 5436448837) (lf 130857723322538) (lf 3473751))))) (node (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (lf 3691421747) (lf 7315628109) (lf 68727060930667)) (node (node (lf 31337759301653) (lf 1245208) (lf 31337759301653) (lf 31337759301653)) (lf 136901614297257) (lf 118761685827734) (lf 811059)) (node (node (lf 1318945) (lf 126456722931776) (lf 1318945) (lf 1318945)) (lf 35738356244511) (lf 68725718605853) (lf 141304358904033)) (node (lf 89464347826477860678582280) (lf 13691846853) (lf 61029942616163) (lf 3457321))) (node (node (node (lf 630829) (lf 3408231) (lf 630829) (lf 630829)) (lf 11363464594523139899412) (lf 1827019) (lf 1135037413930401964)) (node (node (lf 7969822190145161576596) (lf 126455112319016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638576115739) (lf 6510288921) (lf 16712016089)) (node (node (lf 2617548835) (lf 123159664394326) (lf 2617548835) (lf 2617548835)) (lf 105565935583414) (lf 1135028616763637916) (lf 9482761497348356702400)) (node (lf 10994736874783114616866) (lf 15503909063) (lf 1071984270166769830) (lf 3473719))) (node (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (lf 101167352037526) (lf 15101206729) (lf 17114734831)) (node (node (lf 119857237680274) (lf 138550545711156) (lf 119857237680274) (lf 119857237680274)) (lf 33539064504365) (lf 123709622395033) (lf 8255135803)) (node (node (lf 99517145063587) (lf 126458870415456) (lf 99517145063587) (lf 99517145063587)) (lf 106115691389089) (lf 15101321431) (lf 3178765)) (node (lf 12684992683) (lf 128107668906183) (lf 136904835915977) (lf 3547567))) (node (node (node (lf 47830433718291) (lf 3539325) (lf 47830433718291) (lf 47830433718291)) (lf 31339638497305) (lf 5973368853) (lf 141303419347177)) (node (node (lf 12684861595) (lf 109963645616186) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 122610379350171) (lf 141304358887647)) (node (node (lf 127004935774371) (lf 139653412798566) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 141302345474209) (lf 3277079)) (node (lf 7449600047) (lf 14698520779) (lf 61030076801099) (lf 3178833)))) (node (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (lf 3959873587) (lf 15906480331) (lf 68727060930605)) (node (node (lf 84628054252200188107210772) (lf 136349643374616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184565) (lf 6510288983) (lf 2039989)) (node (node (lf 53330676293661) (lf 138551351017536) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956079) (lf 68725987057741) (lf 141304224751809)) (node (lf 97318121824393) (lf 56630687883331) (lf 61029808365607) (lf 3260715))) (node (node (node (lf 1679533) (lf 3539303) (lf 1679533) (lf 1679533)) (lf 1499191) (lf 1958111) (lf 69826572574827)) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (lf 94905178124557991190806554) (lf 66526963769417) (lf 141303956185273)) (node (node (lf 3422871587) (lf 131955757547606) (lf 3422871587) (lf 3422871587)) (lf 1581121) (lf 69825498701915) (lf 3219847)) (node (lf 102266125508770) (lf 57729259987013) (lf 62129454243913) (lf 3359035))) (node (node (node (lf 3556941843) (lf 3473779) (lf 3556941843) (lf 3556941843)) (lf 31339772813353) (lf 132505178579145) (lf 17114718439)) (node (node (lf 1946378261) (lf 109963377180726) (lf 1946378261) (lf 1946378261)) (lf 68723570860061) (lf 1008925627905540248) (lf 1711436586065690684)) (node (node (lf 98967322140834) (lf 138553498501216) (lf 98967322140834) (lf 98967322140834)) (lf 141300197744801) (lf 140202699612375) (lf 3293453)) (node (lf 15906250925) (lf 8560226109437932765320) (lf 136905372803241) (lf 3342661))) (node (node (node (lf 47832447049751) (lf 3441023) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023593) (lf 1531272257321074708) (lf 141303419314385)) (node (node (lf 14832345237) (lf 1523770) (lf 14832345237) (lf 14832345237)) (lf 106115557138589) (lf 122060556427418) (lf 140754603065566)) (node (node (lf 126455112851618) (lf 139653681234026) (lf 126455112851618) (lf 126455112851618)) (lf 13356277955) (lf 8302034753247350751392) (lf 3162395)) (node (lf 62125695672361) (lf 15772246211) (lf 109412288176133265261609002) (lf 3391829)))) (node (node (node (node (lf 145140366901257) (lf 3440993) (lf 145140366901257) (lf 145140366901257)) (lf 3959840787) (lf 14832738501) (lf 132507057873069)) (node (node (lf 88520954929301) (lf 100066832859176) (lf 88520954929301) (lf 88520954929301)) (lf 106115288604825) (lf 53332287348809) (lf 8121024600)) (node (node (lf 106113677893785) (lf 123158724870216) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705567) (lf 105181121531399715726917660) (lf 141303956250849)) (node (lf 8560118009301034123428) (lf 13490512067) (lf 13208337187768711561254) (lf 3391797))) (node (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (lf 30239992635415) (lf 62127843418185) (lf 69826438324327)) (node (node (lf 10404224882845128286226) (lf 105565196386356) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104466222637226) (lf 103972048137830297584074776) (lf 8389615723)) (node (node (lf 11476967587) (lf 123159932829786) (lf 11476967587) (lf 11476967587)) (lf 11806208975238779568176) (lf 69825498701855) (lf 3416479)) (node (lf 3020251173) (lf 48933703852041) (lf 57731273269289) (lf 3277117))) (node (node (node (lf 3557007381) (lf 3187075) (lf 3557007381) (lf 3557007381)) (lf 35737953558553) (lf 745555) (lf 62129856946225)) (node (node (lf 4093911069) (lf 1490998) (lf 4093911069) (lf 4093911069)) (lf 68723570810925) (lf 1794139) (lf 16980484317)) (node (node (lf 56627600613411) (lf 1966192) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595545776) (lf 53332690018385) (lf 3244303)) (node (lf 8707709976289488486564) (lf 1663051) (lf 1117020816129196200) (lf 3408201))) (node (node (node (lf 118207768879251) (lf 92369177608216) (lf 118207768879251) (lf 118207768879251)) (lf 106115288719541) (lf 12617996333166656897094) (lf 8892402629997261095088)) (node (node (lf 4228128799) (lf 136351925076026) (lf 4228128799) (lf 4228128799)) (lf 9298023808194401697964) (lf 1810525) (lf 140203706269886)) (node (node (lf 26940786663461) (lf 138555109113976) (lf 26940786663461) (lf 26940786663461)) (lf 4899512387) (lf 9445746396616225063072) (lf 3490077)) (node (lf 106114751766697) (lf 5436448843) (lf 109412288176132714901618730) (lf 3359063)))) (node (node (node (node (lf 13423018121) (lf 3162467) (lf 13423018121) (lf 13423018121)) (lf 33538930286629) (lf 1712327) (lf 139104396091565)) (node (node (lf 88520954912905) (lf 117659019165736) (lf 88520954912905) (lf 88520954912905)) (lf 1531963) (lf 48934106505241) (lf 66527433523256)) (node (node (lf 105563922071704) (lf 131954818023496) (lf 105563922071704) (lf 105563922071704)) (lf 106115691405495) (lf 139103053766861) (lf 9482770506747171700960)) (node (lf 1400875) (lf 127008023060679) (lf 128108608413863) (lf 3522869))) (node (node (node (lf 5570256915) (lf 3309935) (lf 5570256915) (lf 5570256915)) (lf 105015777091735) (lf 1513271052884082760) (lf 140203907735787)) (node (node (lf 120407060603027) (lf 1474612) (lf 120407060603027) (lf 120407060603027)) (lf 104466155389082) (lf 136903762043081) (lf 8523833435)) (node (node (lf 29139809902627) (lf 136354072559706) (lf 29139809902627) (lf 29139809902627)) (lf 106115691421881) (lf 12913153249393756520478) (lf 3547567)) (node (lf 7315234853) (lf 99135754527527676485861384) (lf 66527500509225) (lf 3375425))) (node (node (node (lf 85772108734610) (lf 3416479) (lf 85772108734610) (lf 85772108734610)) (lf 66524279136281) (lf 5839151171) (lf 13577312605488510795824)) (node (node (lf 6241624093) (lf 136351656640566) (lf 6241624093) (lf 6241624093)) (lf 106115557187757) (lf 104576584825608357357961242) (lf 69826438225983)) (node (node (lf 56628540203047) (lf 128658296356966) (lf 56628540203047) (lf 56628540203047)) (lf 9445602263833815416992) (lf 12986944728738332016672) (lf 3522835)) (node (lf 4228243499) (lf 58829979607107) (lf 61030211084363) (lf 3162443))) (node (node (node (lf 117657945956498) (lf 109961363914776) (lf 117657945956498) (lf 117657945956498)) (lf 106115288719529) (lf 12617996332616565440534) (lf 1007715)) (node (node (lf 6375596059) (lf 117660629778496) (lf 6375596059) (lf 6375596059)) (lf 9298023808193998979228) (lf 6241869901) (lf 141304359002305)) (node (lf 57728186064937) (lf 112713432342723) (lf 7181459523) (lf 3227941)) (node (lf 105564995944616) (lf 6241787981) (lf 1071986469458493610) (lf 3490135))))) (node (node (node (node (node (lf 141841429446674) (lf 3440987) (lf 141841429446674) (lf 141841429446674)) (lf 3959857203) (lf 14027432139) (lf 68726792478797)) (node (node (lf 31338296188951) (lf 126454038577176) (lf 31338296188951) (lf 31338296188951)) (lf 136901614297241) (lf 999917878962077846) (lf 679987)) (node (node (lf 53328528793625) (lf 128655746220096) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956091) (lf 6510321741) (lf 141304358904001)) (node (lf 89464347826477860678565896) (lf 1630279) (lf 61029942616135) (lf 3522857))) (node (node (node (lf 147339658756124) (lf 3424615) (lf 147339658756124) (lf 147339658756124)) (lf 11363464596172608667668) (lf 1958091) (lf 1135039063399170220)) (node (node (lf 7969822186296669536392) (lf 128654135607336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94905178124558541550665770) (lf 8120901705) (lf 16712016057)) (node (node (lf 2885984291) (lf 1753174) (lf 2885984291) (lf 2885984291)) (lf 139650863194298) (lf 1135030266232406172) (lf 3162371)) (node (lf 102815948431523) (lf 1646665) (lf 130857387475110) (lf 3506487))) (node (node (node (lf 84672462880915) (lf 3359091) (lf 84672462880915) (lf 84672462880915)) (lf 104465886920854) (lf 16174948553) (lf 140203773485287)) (node (node (lf 119859250954395) (lf 139650057355316) (lf 119859250954395) (lf 119859250954395)) (lf 33539064504349) (lf 136904298930329) (lf 2072701)) (node (node (lf 99517413499043) (lf 128657893703776) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744825) (lf 140202833862871) (lf 3195149)) (node (lf 15906218155) (lf 128107132035269) (lf 136904835915945) (lf 3178821))) (node (node (node (lf 47830836387863) (lf 3359103) (lf 47830836387863) (lf 47830836387863)) (lf 66524279119913) (lf 6241804309) (lf 132507057856689)) (node (node (lf 14832345243) (lf 117660227125306) (lf 14832345243) (lf 14832345243)) (lf 139100906021037) (lf 121510733373595) (lf 141304358887615)) (node (node (lf 127005875314855) (lf 131957099724906) (lf 127005875314855) (lf 127005875314855)) (lf 5033746499) (lf 123709622460577) (lf 3424537)) (node (lf 1450033) (lf 15772262603) (lf 61030076801067) (lf 3211601)))) (node (node (node (node (lf 13020446866) (lf 3342687) (lf 13020446866) (lf 13020446866)) (lf 3691405347) (lf 14027432133) (lf 13429734148749316948012)) (node (node (lf 84628054252196339615170568) (lf 138548666662936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101716973658265) (lf 5973401673) (lf 2072757)) (node (node (lf 53330676293657) (lf 139650862661696) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956063) (lf 68725987057693) (lf 141304224686305)) (node (lf 97318121808009) (lf 1468220762355195970) (lf 61029808136231) (lf 3309867))) (node (node (node (lf 13691617436) (lf 3359083) (lf 13691617436) (lf 13691617436)) (lf 34638441930791) (lf 1071978771065159878) (lf 62129856929839)) (node (node (lf 50031738724379) (lf 139649252048936) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559963) (lf 53332287234073) (lf 141303956054201)) (node (node (lf 6644129827) (lf 136353804124246) (lf 6644129827) (lf 6644129827)) (lf 35738356260921) (lf 53332690034719) (lf 3227907)) (node (lf 128654404575394) (lf 40136939708425) (lf 62129454243881) (lf 3391803))) (node (node (node (lf 29139004497941) (lf 3506547) (lf 29139004497941) (lf 29139004497941)) (lf 31339772813337) (lf 132506252353741) (lf 1144046262788374758)) (node (node (lf 4093878299) (lf 117659958689846) (lf 4093878299) (lf 4093878299)) (lf 35738221977645) (lf 1117015867454570648) (lf 1711436586065559612)) (node (node (lf 98967590576290) (lf 139653010145376) (lf 98967590576290) (lf 98967590576290)) (lf 106115557105825) (lf 17114587355) (lf 3326221)) (node (lf 12684992677) (lf 8560262138234951729288) (lf 132506789159081) (lf 3162439))) (node (node (node (lf 10256632915856673923090) (lf 3473791) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 66524816023577) (lf 1531274456344330260) (lf 141303419314353)) (node (node (lf 14832607389) (lf 126456320278586) (lf 14832607389) (lf 14832607389)) (lf 139101174472885) (lf 999920078253801626) (lf 140754603065534)) (node (node (lf 126456052383911) (lf 136355548954736) (lf 126456052383911) (lf 126456052383911)) (lf 13624713411) (lf 9445746397716005191840) (lf 3195163)) (node (lf 62126769446953) (lf 15772377291) (lf 109411845445267746617638954) (lf 3424597)))) (node (node (node (node (lf 145140367032329) (lf 3473761) (lf 145140367032329) (lf 145140367032329)) (lf 1482805) (lf 15906480325) (lf 139104127639757)) (node (node (lf 119307280507029) (lf 102265856147496) (lf 119307280507029) (lf 119307280507029)) (lf 136902151184553) (lf 66526963769431) (lf 8121024568)) (node (node (lf 123705863938201) (lf 1638472) (lf 123705863938201) (lf 123705863938201)) (lf 69823216672815) (lf 123709890977997) (lf 141303956250817)) (node (lf 8560118005452542083208) (lf 118210990497987) (lf 13208364209916567142438) (lf 3424565))) (node (node (node (lf 1812111379) (lf 3309933) (lf 1812111379) (lf 1812111379)) (lf 11437260579666835947558) (lf 62128917192781) (lf 69826438291503)) (node (node (lf 10404368998033204142098) (lf 109963242962996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466222637210) (lf 123709622509769) (lf 8389615707)) (node (node (lf 11476983971) (lf 1785946) (lf 11476983971) (lf 11476983971)) (lf 11806208975238779568160) (lf 69825364451415) (lf 3449251)) (node (lf 7315234859) (lf 99135754527527676485877828) (lf 66528037642313) (lf 3162431))) (node (node (node (lf 10182836931263069331474) (lf 3219847) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 66524816023607) (lf 680003) (lf 62129856913489)) (node (node (lf 6241394717) (lf 126456051843126) (lf 6241394717) (lf 6241394717)) (lf 68723570810909) (lf 52233044189211) (lf 16980484285)) (node (node (lf 56628003282983) (lf 2031736) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545760) (lf 12986944728738600517712) (lf 3260687)) (node (lf 4228259887) (lf 50032947060803) (lf 1117024664621220008) (lf 3424585))) (node (node (node (lf 118209782161559) (lf 98966247473176) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974313) (lf 12617996333166656897046) (lf 9445818464107209818288)) (node (node (lf 6375612447) (lf 138550948364346) (lf 6375612447) (lf 6375612447)) (lf 9298023808194401697948) (lf 6510321755) (lf 141304359002361)) (node (node (lf 31339370061861) (lf 139654620758136) (lf 31339370061861) (lf 31339370061861)) (lf 5167947843) (lf 7181492323) (lf 3178785)) (node (lf 132503030833321) (lf 5167996997) (lf 131407546245323) (lf 3408215)))) (node (node (node (node (lf 13423149193) (lf 3195235) (lf 13423149193) (lf 13423149193)) (lf 11363464596172608782372) (lf 1827025) (lf 1135039063399416012)) (node (node (lf 119307817394325) (lf 119858042454056) (lf 119307817394325) (lf 119307817394325)) (lf 34638710399019) (lf 66526426882073) (lf 17249018089)) (node (node (lf 123156108116120) (lf 136352864600136) (lf 123156108116120) (lf 123156108116120)) (lf 140200686117051) (lf 139103053766813) (lf 9482770506747171569856)) (node (lf 32438613270563) (lf 14430036163) (lf 130857454854342) (lf 3359031))) (node (node (node (lf 82814444134824463330082835) (lf 3375473) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015642742935) (lf 1513271053890756684) (lf 16175194347)) (node (node (lf 120409073885339) (lf 126455917625396) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 119311441666201) (lf 8523833403)) (node (node (lf 29140078370853) (lf 138553095848026) (lf 29140078370853) (lf 29140078370853)) (lf 106115691421873) (lf 123710025195735) (lf 3383707)) (node (lf 7315365933) (lf 119310502125765) (lf 136905372803303) (lf 3408193))) (node (node (node (lf 98966516703378) (lf 3441021) (lf 98966516703378) (lf 98966516703378)) (lf 35737953542185) (lf 5839151123) (lf 13577312605488242360368)) (node (node (lf 85837127663781805736280084) (lf 138550679928886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557187741) (lf 104576584816600607743361050) (lf 1720444884832075870)) (node (node (lf 10847144912193109426215) (lf 131956831289446) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 1597507) (lf 12986944727638820388896) (lf 3178773)) (node (lf 7449468971) (lf 1486237360156401730) (lf 61030211084331) (lf 3195211))) (node (node (node (lf 117659959222418) (lf 117657945423896) (lf 117659959222418) (lf 117659959222418)) (lf 106115288719513) (lf 119311441649815) (lf 1007699)) (node (node (lf 4228112407) (lf 119859653066816) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 8389369947) (lf 141304358969585)) (node (lf 89462576903014139050622984) (lf 112163609419970) (lf 7181459491) (lf 3309861)) (node (lf 131953275011240) (lf 7315529805) (lf 129758144315562) (lf 3539287))))) (node (node (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (lf 3557187619) (lf 13758980293) (lf 68726792478765)) (node (node (lf 31338296188949) (lf 128653061865496) (lf 31338296188949) (lf 31338296188949)) (lf 106115288703145) (lf 122060220711062) (lf 1666398938913718322)) (node (node (lf 53330676293663) (lf 131954281152576) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211743) (lf 8389402717) (lf 141304358772929)) (node (lf 97318121824421) (lf 47833655337027) (lf 61029942616103) (lf 3162411))) (node (node (node (lf 1417373) (lf 3457383) (lf 1417373) (lf 1417373)) (lf 103915996881045) (lf 1827015) (lf 1957999)) (node (node (lf 7969822190145161576584) (lf 131952670539816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94905178124558541550665754) (lf 5973286937) (lf 16711884985)) (node (node (lf 6644080675) (lf 126458199326806) (lf 6644080675) (lf 6644080675)) (lf 139650863194294) (lf 1826911) (lf 3187075)) (node (lf 129205167038635) (lf 44535120453701) (lf 1908841) (lf 3522871))) (node (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (lf 1515577) (lf 16175079633) (lf 16040943847)) (node (node (lf 1286173) (lf 102266795671606) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 136903761928345) (lf 68726792364093)) (node (node (lf 99517413531813) (lf 131956428636256) (lf 99517413531813) (lf 99517413531813)) (lf 106115691323553) (lf 17114603743) (lf 3244301)) (node (lf 11879686309) (lf 128107668906181) (lf 128108608430249) (lf 3195205))) (node (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (lf 66524279119897) (lf 1531274456747098180) (lf 141303419347153)) (node (node (lf 10805813397) (lf 119859250413626) (lf 10805813397) (lf 10805813397)) (lf 139100906021021) (lf 122610245001371) (lf 141304358756543)) (node (node (lf 127005875298467) (lf 136355146301546) (lf 127005875298467) (lf 127005875298467)) (lf 6644359235) (lf 141302345441441) (lf 3490073)) (node (lf 35737416622121) (lf 129207314784459) (lf 58830516477995) (lf 3342673)))) (node (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (lf 3691405331) (lf 14832771277) (lf 139104396091627)) (node (node (lf 84628054252200188107210760) (lf 139648178307096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614280873) (lf 8120901719) (lf 16913465524)) (node (node (lf 10625612834976808796184) (lf 117661166649416) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 69823216705591) (lf 8389369933) (lf 141304224686273)) (node (lf 101716705222793) (lf 1468229558448218178) (lf 13208364209916567371846) (lf 3178801))) (node (node (node (lf 385055) (lf 3391851) (lf 385055) (lf 385055)) (lf 31339772698647) (lf 1712209) (lf 69826572574823)) (node (node (lf 50031738740763) (lf 100067638165556) (lf 50031738740763) (lf 50031738740763)) (lf 103916399583387) (lf 66526963769369) (lf 1153058409375531192)) (node (node (lf 87650737709102135901454371) (lf 138552827412566) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356228129) (lf 69825498701911) (lf 3326211)) (node (lf 128655344099490) (lf 48933703852103) (lf 66527500755017) (lf 3440955))) (node (node (node (lf 1946361877) (lf 3252619) (lf 1946361877) (lf 1946361877)) (lf 66524279136309) (lf 132506252353737) (lf 1974385)) (node (node (lf 6241361947) (lf 119858981978166) (lf 6241361947) (lf 6241361947)) (lf 35738221977629) (lf 1117012018962432152) (lf 1711436585126035516)) (node (node (lf 98967590600869) (lf 1884262) (lf 98967590600869) (lf 98967590600869)) (lf 141300197728417) (lf 17114587351) (lf 3162383)) (node (lf 15906218149) (lf 8560262142083443769480) (lf 136904835670185) (lf 3227975))) (node (node (node (lf 10256777031044749778962) (lf 3506559) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 66524279021593) (lf 1531274456746983444) (lf 9445818464107210014928)) (node (node (lf 2214846491) (lf 128655343566906) (lf 2214846491) (lf 2214846491)) (lf 139101174472877) (lf 120960977551514) (lf 140754602934462)) (node (node (lf 126456052375714) (lf 138554572243056) (lf 126456052375714) (lf 126456052375714)) (lf 111063963566275) (lf 9445746397716005126304) (lf 3244315)) (node (lf 11215908654132681343016) (lf 129207314768067) (lf 109412288176133265261412394) (lf 3490133)))) (node (node (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (lf 33538930286643) (lf 15906611405) (lf 139104127639725)) (node (node (lf 119307817394327) (lf 105564391079976) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184537) (lf 53332287348761) (lf 8120893496)) (node (node (lf 123708011454621) (lf 126457259802696) (lf 123708011454621) (lf 123708011454621)) (lf 69823216672799) (lf 139103322218715) (lf 141303956119745)) (node (lf 8560118009301034123400) (lf 14430052551) (lf 13208364209366475784230) (lf 3473717))) (node (node (node (lf 3422724115) (lf 3342701) (lf 3422724115) (lf 3422724115)) (lf 11437260579666835947542) (lf 62128917192777) (lf 13503521126143666995246)) (node (node (lf 10404369013426501156891) (lf 117659824472116) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 855787295844155546) (lf 136904298930391) (lf 8389615675)) (node (node (lf 93469629776035) (lf 128657491050586) (lf 93469629776035) (lf 93469629776035)) (lf 11806208975238779502624) (lf 69825364451359) (lf 3482023)) (node (lf 3288703013) (lf 99135754527523827993837576) (lf 66528037642281) (lf 3277119))) (node (node (node (lf 99516071190675) (lf 3375485) (lf 99516071190675) (lf 99516071190675)) (lf 31339772715033) (lf 679955) (lf 13577312605488510992464)) (node (node (lf 4093878293) (lf 128655075131446) (lf 4093878293) (lf 4093878293)) (lf 95507501207548606221221916) (lf 51133398278171) (lf 1153060608667254972)) (node (node (lf 56628540153895) (lf 2064508) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933595480224) (lf 12986944728738600517664) (lf 3293455)) (node (lf 7449485359) (lf 58829040083011) (lf 1925227) (lf 3457353))) (node (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (lf 101717107974297) (lf 12617969311018801217558) (lf 9445818464106941382832)) (node (node (lf 2080595991) (lf 139650460008506) (lf 2080595991) (lf 2080595991)) (lf 9298023808194401632412) (lf 68725987057755) (lf 141304359002353)) (node (node (lf 57727649128485) (lf 139654889193596) (lf 57727649128485) (lf 57727649128485)) (lf 5167980613) (lf 6913024067) (lf 3277089)) (node (lf 132504104607917) (lf 7315497035) (lf 130857723322570) (lf 3424599)))) (node (node (node (node (lf 368669) (lf 3228003) (lf 368669) (lf 368669)) (lf 11363464596172608782356) (lf 1958097) (lf 1135039063399415980)) (node (node (lf 101715631349897) (lf 123156577386536) (lf 101715631349897) (lf 101715631349897)) (lf 33539064487963) (lf 6510288969) (lf 17249018073)) (node (node (lf 123158188531868) (lf 138551887888456) (lf 123158188531868) (lf 123158188531868)) (lf 140200686117047) (lf 139103322218701) (lf 9482770506746634698944)) (node (lf 32438747488291) (lf 15503777987) (lf 130857454854310) (lf 3408183))) (node (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (lf 104465954168998) (lf 14027432137) (lf 140203907735783)) (node (node (lf 120409073868947) (lf 128654940913716) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026805) (lf 136903762043033) (lf 8255266907)) (node (node (lf 1315075283132653602) (lf 139652607492186) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 141300197744829) (lf 15101321435) (lf 3227913)) (node (lf 11879686315) (lf 128106595147973) (lf 132506789404873) (lf 3440961))) (node (node (node (lf 98966516727957) (lf 3473789) (lf 98966516727957) (lf 98966516727957)) (lf 35737953542169) (lf 6107586627) (lf 13577312604388730732592)) (node (node (lf 10805813403) (lf 139650191573046) (lf 10805813403) (lf 10805813403)) (lf 139101174472891) (lf 104576584825607806998102042) (lf 1720444884832075838)) (node (node (lf 10847144912193109418018) (lf 136354877866086) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 4765294659) (lf 123709890961617) (lf 3277077)) (node (lf 4228243495) (lf 1486246156249423938) (lf 59930565173323) (lf 3260747))) (node (node (node (lf 1253401) (lf 119856968712216) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 122060287959238) (lf 1007667)) (node (node (lf 6375596055) (lf 123158187999296) (lf 6375596055) (lf 6375596055)) (lf 35738356244535) (lf 6241869853) (lf 141304358969569)) (node (lf 89464347826477860678582308) (lf 13423386818) (lf 13060772241828601151522) (lf 3227943)) (node (lf 131954281685164) (lf 6241755205) (lf 130857655943338) (lf 3178841))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25e6496848b1291 0x25ee250848f1245 0x16a44a9497992f2 0x25fe4aa897d929e) (w 0x260612782551165 0x26044648261115d 0x125424c89129303 0x248c255890e9307)) (q (w 0x9ac44949839306 0x1a4a4c3c8c9130b 0x25e434b49898b52 0x26362d486949317) (w 0x164a4c7c0750905 0xdb42fb4991870a 0x1cd639a885c9327 0x1d424cac7510061))) (q (q (w 0x14018872910aa 0x56e0ac815b132f 0x11fa4ccc3e906dd 0xb44365499b8736) (w 0x267e18786de933b 0x13a24d0c2d90569 0x185401649a38a9a 0x219c3ce46178c2e)) (q (w 0x1f8c4298724934b 0x214c3a149a7800a 0x26a600280250e4a 0x124d5c3ef0bf9) (w 0x18a42c847258e4a 0x943958744935b 0xb23a2c7510e57 0x102c016475187ce)))) (q (q (q (w 0x26be2fc85ff03a2 0xb9e17382e50059 0x1fa24d8c51b0059 0x1e4c10f49b38e7a) (w 0x1f141bc49b58e66 0x26de018874f0e4e 0x8da4dcc9b30fe5 0x2fc27549bb80ce)) (q (w 0x209e4218826937b 0x1a40ad47a38f46 0x1bdc37549bf80d6 0x13ba4e1c6431383) (w 0x1bf437549c58816 0x20b6433882c938f 0x18e42ff49c990ae 0x27360d485fe9397))) (q (q (w 0xde43ed88530f89 0x273e1b083f507ba 0x2082174c2e90059 0xb1c10e482190ce) (w 0x20e43c549d1840a 0x1f3e42787ce8f17 0xe6c2d049d38ea6 0x275e428886a93ab)) (q (w 0x1ce43ec49d98fee 0x1eae39e87aa8fb3 0x213c3bf49db854a 0x277627b86cc8eff) (w 0x21924efc54b090d 0x216c3f549e190ce 0x279640c879893c7 0x27a611089e78fde))))) (q (q (q (q (w 0xb239cc7390fdd 0x1cec3cd49eb85de 0x27b60fc835a8f37 0x12024f7c2730481) (w 0x14ac37049f18a4e 0x1cce399882293e7 0x21624fac31d1341 0x18fc376485990b6)) (q (w 0x15241f684f093ef 0x1e44433884493f3 0x1cdc3c149fb8d0e 0x1e0e16086cc8e6f) (w 0xd624fec45108d5 0xb7c15a49ff83f2 0x1db642a876c9403 0x1eea3b5c8530ed5))) (q (q (w 0x165a3cec79d10ce 0x275c36f4a038c66 0x1d9e40c876693af 0x1202502c61b0059) (w 0x12d42404a078a7a 0x1e4e42d87929413 0x26cc4324a0b8f7a 0x28364f0880e9367)) (q (w 0xe6c2ce4a0f8dba 0x284e32586ea9423 0x14bc3704a158a9e 0x286619082b4942f) (w 0x90250dc1650b3d 0x1cd43f64a1d8636 0x1cd639a8794943f 0x2812510c31f13dd)))) (q (q (q (w 0x186433c4a058c32 0x288e39a86cc8c33 0x1e123c0c8510f01 0x216c40847858e76) (w 0xb1c15347eb8fd6 0xc43988758944b 0xa1c0fc83508e63 0x289e14389ec8eb3)) (q (w 0x163a514c28713fd 0x20e43db4a2b8712 0x1ede01883190eaa 0x11ca516c8670fe5) (w 0x21443fb4a2f9372 0x27664ec84729463 0x14bc519c3090dc1 0x28de31d89c6946b))) (q (q (w 0x1b2451cc9e110ad 0x28f60a882429477 0x167251fc1510b3d 0xe5c2424a418c82) (w 0x1f5a522c5431487 0xe5c24147d79086 0x292612a8696948f 0x1a5a525c6bb1465)) (q (w 0x7e41a94a4d84c2 0x29462df859e949f 0x15c2529c3990b39 0x4640534a558986) (w 0xc7c3774a578526 0x190c222867694b3 0x109420c867694b7 0x26c628e89b094bb)))))) (q (q (q (q (q (w 0xf0624083c1090d 0x297e13180110121 0x254c48a85b91141 0x298e209838094c3) (w 0x2504532c4b71249 0xb4290862294cf 0xe8c5204a69882e 0x29b621486ea94d7)) (q (w 0x29be08b85210ad9 0x27aa538c27b047d 0x5940cb49eb85e2 0xbca53ac27b14e7) (w 0xe02179c2f5004e 0x1f6a17ac36d080e 0x202c41d47db90a6 0x18de01886370eae))) (q (q (w 0x1b3241dc051043d 0xe242394a7785a2 0x1c96393872494f3 0x11a2393c4890d25) (w 0x29f62288a7b80a2 0x15ba53fc2670d2d 0x1d0c0124a818a4e 0x2a0e2e3859c8e87)) (q (w 0x87a4fec05113f9 0xfdc1ee4a85809a 0xc21eec5f30bd6 0x215439445f38e8a) (w 0x11dc1d6808c8e53 0x8d44eb87a0875b 0x275e17f82368e8b 0xd6a543c45b0e49)))) (q (q (q (w 0x18cc2c84a8984e6 0x2a361c485929517 0x195a547c4370cbd 0x14bc36e4a91886e) (w 0x2a56319858e9527 0x168239dc73b0f81 0x59c2d247c182ce 0x2a662288468952f)) (q (w 0x1b7254dc2830485 0x14a42aa4a9d8c56 0x2a862288466953f 0x1962551c6270ce5) (w 0x1fcc23a4aa583da 0x2a9e3f480670e7a 0x155a554c06708e9 0x203c2ab4aab821a))) (q (q (w 0x11d439ec7f30e7a 0x2a623f9c067021a 0x9b434b4a2f945e 0x1fd442d8846955b) (w 0x1fec40c87a4955f 0x2ace2548aac9563 0x1a6255ac075014d 0x21444124ab78952)) (q (w 0x1e8255cc86b104b 0x2aee43587a190a2 0xc245198abd846a 0x16443998846957f) (w 0x1552399c1570d0e 0x2b0e24f8ac1886e 0x2aaa562c1570b21 0x12844c44ac78946))))) (q (q (q (q (w 0x274e4e980309593 0x1a4a54ec6b91539 0x12bc5564acb8942 0x2b3631386ec955b) (w 0x1a4a567c2030439 0x12ae2558ad18b6a 0x2b4e31485750b1d 0x1b3456ac8591021)) (q (w 0x28e436e4ad78aae 0x1b3256dc6c915b3 0x219c41e4add9472 0x6b241ec65710ca) (w 0x28b44074865826a 0x1e0e35b878295bf 0x2b8635b82c70d99 0x1b224e4c9c90bd5))) (q (q (w 0x205a571c6b30c06 0x28342ab48179032 0x2b9e1d8855495cb 0x8d23a9c7530061) (w 0x8da4dfc237137e 0x276436e4ae99562 0x1b7a4ecc62f0712 0x279410f4aeb860a)) (q (w 0x210c42047ef8fde 0x2bb6436865d13cb 0x1fe2560c4931581 0x11cc2c78aef904e) (w 0x121a579c38915e3 0x2bd600483a100f2 0x163a57bc6b90dbd 0x1f0c3d34af9904e)))) (q (q (q (w 0x21743d082368f4f 0x1f5642887d495f7 0x80c53b824915f5 0x2be657c886c95f7) (w 0x1baa3b2c8510ec9 0x21443f64afd8c8a 0x1b2450f84668fdb 0x2c060f6865e95ff)) (q (w 0x2a4a581c6b10d91 0x1bd43754b058d62 0x2c1e0408a988deb 0x29c054803f00f9) (w 0x2c2e102821c9613 0x1b43aa88390ec5 0xc7439147638062 0x11ca586c6f30dd6))) (q (q (w 0x1d3a557c687155e 0x80c463474f90a6 0xe9c2aa4b0f840a 0x211c34343a98752) (w 0x82c17f8234908f 0x122c5504b1184a2 0x16ac30186569627 0xb258ac4370c52)) (q (w 0x19ca28fc51f0a42 0x1b7a290c41b0852 0x2be633f868315f2 0x2c5e033849b08ed) (w 0x2c6618b85390dc1 0x143436680d30aad 0x1a4a58dc85d1026 0x59c1224b1d8b5e))))))) (q (q (q (q (q (q (w 0x2c8618288c8963f 0x8fa591c99f0dbe 0x214c3e64b2582ca 0x1874015861e8f9b) (w 0xacc07189ae8c3b 0x216441f461f8576 0x2c9e32c86cb135f 0x2ca638c844f0ced)) (q (w 0x1bca595c0df0239 0x6a41594b2d8a96 0x2cc631986dc965f 0x64a599c01707a1) (w 0x13dc3644b3582a2 0x4d41594b378d6a 0x2cee00b80a09673 0x17259ec1330299))) (q (q (w 0x11d259fc04101c2 0x1f1a3fbc8510fee 0x213c3e447c790aa 0x1ca639480048f93) (w 0xb25a0ca3915c5 0xd540e5841701d2 0x21643fa4b4386a6 0x8e45588478968b)) (q (w 0x2d1e1018067049a 0x210642088431029 0x20f621b883d1609 0x2d2633884110ced) (w 0x1b2a2b2c5650cf1 0x2d363598b4b8c06 0x2d3e29a845908e5 0x1d2e012880b0e95)))) (q (q (q (w 0x87a5a8c0d9043d 0x1b82026c04d05aa 0x2d5618b8b538a66 0x7860f181e10469) (w 0x2d5e28682d50d99 0x6b25acc5450ddd 0x1d3c0184b5b838a 0x1844309802c8e9f)) (q (w 0x2d7e06f835496bb 0x1e52417c85b105d 0x10a4243479590a2 0x5c0544b618856) (w 0x20c6421883096c7 0xf3a421c24d1375 0x191c2fb4b65802e 0x107c33c4b6787da))) (q (q (w 0x107433b4b698ce2 0x44c1ad4b6b8856 0x2dbe1f685f696db 0x15bc2b48119099d) (w 0x2dce1d185a496e3 0x29a5bac13102dd 0xac17d4b77802e 0x2dee076852516f3)) (q (w 0x2df6086825f0669 0x6b25bfc1bf03fd 0x2cf25c0c143028e 0x1ac436f4b3d8382) (w 0x2e16358899c9707 0x29324cfc6bd133d 0x1c445374b87892a 0x280e2ba8a0294df))))) (q (q (q (q (w 0x252255bc267156d 0x1cb40024b899316 0x1639780048e5b 0x92397c7490049) (w 0x1d3401247478e8e 0x1d263aa8030804b 0xf2018c7570061 0x1dcc06e403d8eb6)) (q (w 0x4be3bc812e81bb 0x15fa3a6c81f0afd 0x20742bf47559036 0x1d5e42586868aff) (w 0x1a1a3adc8450d0d 0x213434347739092 0x1de640c87fa8d0f 0x3723fdc819100d))) (q (q (w 0x1f0c3b440dd9032 0x1ec63e187b08ed3 0x200201ec7c30079 0x219c3ad47c390ce) (w 0x1eb642d87ac8eb7 0x211a400c85b1005 0x21443b9480390b6 0x1e1e42987868ee7)) (q (w 0x1d523dac8530f69 0x21543c4475590a6 0x1f7642a87dc8f13 0x15fa403c8551065) (w 0x213c39f457f90aa 0x1dee427877a8e7f 0x1d32396c84f0e59 0x20e43ef474d909e)))) (q (q (q (w 0x1cbe41c872e8fbf 0xc23a4c8390e91 0x1ee43a040319016 0x163dc80048e83) (w 0x2802012c7b90049 0x1e7419947b98636 0x9440ab82350f3b 0xce2128c20b05fe)) (q (w 0x17fa19cc10d04d2 0xdba405c5f7038a 0xa14441481987de 0x16dc34a481b91a6) (w 0x17dc4058624903b 0x20ce01480c0903f 0x17e241ccae11175 0x7f40e58845837e))) (q (q (w 0x1ad435b88e6908f 0x212e03b82409093 0x213643f8067119d 0x220a427c4f71269) (w 0x2542257c941095e 0x16dc4aa48518c06 0x2156558823890a7 0x216e33e867f08ea)) (q (w 0x219e35b86b111ed 0x254a500c30f0dc1 0x28cc463485190a2 0x18a42f44ab191c2) (w 0x1b845008b209717 0xc1418788c89643 0x2ac65908ab0971b 0x2c864a284f7126d)))))) (q (q (q (q (q (w 0x24da545c5751515 0x23ba5c7c6b50d66 0x16725c8c6b70d66 0x202c0d54b938b7e) (w 0x17da5cac4230bfe 0x2d742fc4b9796ba 0x9644394b998352 0x9bc43b4b9b84b6)) (q (w 0x17ca5cdcb9b1126 0x2e7e0828b9d886a 0xf3a30fc1a90c3d 0x24ea5d0c41d084e) (w 0x8d25d1c94909ee 0x14a449f4ba58416 0x24825d3c94d1262 0x248a5d4c52b0a5e))) (q (q (w 0x2e9c5d489330a6a 0x2ea61828900974f 0x2eae44b82651165 0x2eac13582611121) (w 0x2eb622c84749757 0x26525d7c7dd07bd 0x1dd40874bb18eda 0x250429489249767)) (q (w 0x143e84bb5926a 0x1f7c3bb4bb7871e 0x1dda3efc10f07be 0x2eee0878bb98e5e) (w 0x1d8a5dec80310d1 0x15e41c74bbf8622 0xde43e287cd0e4a 0x2f0634489568f9b)))) (q (q (q (w 0x2ca5e1c72d0edd 0x8144014bb19762 0xe9c1fc87cc978b 0xd9c23484670096) (w 0xde400287ca8f9b 0x9460f68250800b 0x25045e3c48b1249 0x11cc3e685549793)) (q (w 0x274c1c74bcb902e 0x2c44d44bcd8622 0xc4c18885f2979f 0x2f4e43486dc97a3) (w 0xcca5eac30f046d 0x21c25ebc1ed04ba 0x12344894bd98e76 0x2f2c3b94bdb8916))) (q (q (w 0x21ac43787ed1462 0x1d0a5e5c48b08a2 0x265a5eec3df0fb6 0x2be230845f015e) (w 0x57a545c1571515 0x6160c281830246 0x2f7e161813d0439 0xcca5f0c0750481)) (q (w 0x10c42aa4be383da 0x2f96087855c8863 0x12025f3c45f1005 0x16ec48a4be980ea) (w 0x2fb6295893497d7 0x29ea230c4610e59 0x12b42aa4a7b8946 0x115c3924bef886e))))) (q (q (q (q (w 0x1a244aa4bf188aa 0x1444f48a7a97e7 0x2fd61b1837893d3 0x1a5a5fbcbf312ad) (w 0x22841328bf98942 0x2f7e1028bde97f7 0x14143954bfd84ca 0x2fec5fb45058a12)) (q (w 0x30063d8887097ff 0x16725ffcbff1281 0x15e44cb4c038c72 0x2ffe5ff88ba980b) (w 0x1562600cc01054d 0x441dd4c07821e 0xaa401a80b48777 0x30263b687890346))) (q (q (w 0x87a605c77b027d 0x303610282c500a6 0x303e15f81070669 0x87a608c45108e9) (w 0x282e0288b7d1416 0x2df622a857b0ee5 0x5de32b81770cb5 0x304e4a9862b12a1)) (q (w 0x236a60ac62f1205 0xdd42334c1797d2 0x2ac275437588aa 0x253c4ea89149833) (w 0x30765f089789837 0x307e25e839b0905 0x1fbc54c4c2180ea 0x243417f88de9847)))) (q (q (q (w 0x309e2288930984b 0x1202505c2bf1415 0x12fc614c0750a92 0x1b8403089f09857) (w 0x27c63cf8869046e 0x6aa5dfc313177d 0x115c3944c2d826a 0x18ac4a2445588aa)) (q (w 0x14bc6084c2f928e 0x1d0c1ba87289863 0x30ce2df8a1086eb 0xdd63a783751329) (w 0xdd4484827d1839 0x1445fc88db1116 0x2f7c10f813b0096 0x8141638b0b181a))) (q (q (w 0xc44187831305fa 0x21743ca87ed060a 0x24b261ac50715c2 0x30de17e852f17c2) (w 0x1dd417c80c7021d 0xd541ac874f0392 0x30dc61cc5570206 0x242446d888b183a)) (q (w 0x30d4123826504c6 0x141c5708861102e 0xc4c17e86c50536 0x30761828311061e) (w 0x22044898c211285 0x2e2425484a50b62 0x252413286970d2a 0x2e261878c1d11a2)))))))) (q (q (q (q (q (q (q (w 0x30e42978be11135 0x1a5c53f824710e6 0x12845708861102e 0x22a444988970a0e) (w 0x1b1414d8b89113e 0xc44187831305fa 0x12fc4924b89860a 0x30a44694c1d8d5e)) (q (w 0x122c4418c29924a 0x1441ba8c358912 0x2f7c10f813b0096 0x8141638b0b181a) (w 0x1fb4188830f0626 0x141c570885d0f2a 0x30a43518c1c986f 0x11cc3e6875a983b))) (q (q (w 0x307429784510aaa 0x28c43f6830f040a 0x215c430881710ba 0x91c2838ae11106) (w 0x30a260ecc3704c6 0x307261dc8830912 0x30dc131830f186a 0x209c3ab4c1d9142)) (q (w 0x2e2460e89408eaf 0x2e2614d8bff10ce 0x307622b804b08d1 0x88c234813b08a9) (w 0x307405a8053186b 0x81416389950eda 0x2b8442e87950fda 0x12c05a4c378a0e)))) (q (q (q (w 0x30f61028c0d043e 0x1db461e824b182d 0x1284251888b132a 0xb1c61b848912f2) (w 0x2b8442e879509a6 0x14cc29388a10a0e 0x30de25f8be8982f 0x115261fc0530445)) (q (w 0x14c1118469024a 0x1d244ca8771016a 0x1e543f684d3183a 0xa940ee82a710ba) (w 0x1b7c16382050f56 0x215c4f086e10a66 0x68a620c50715c2 0x1dc43b9878b0bca))) (q (q (w 0x87c61e813b08c6 0x1e541028b0b17be 0x30dc47d478b83ba 0x1e2c1258c3a9887) (w 0x1e2e42e84d3058e 0x1abc31785c9114d 0x30f41cd82471146 0x22643a4877108fe)) (q (w 0x127c251878b1136 0x14cc60b8c410912 0x1b8450b81dd0a4e 0x278415382a50dbe) (w 0x217442b87950f56 0x814163850715c2 0x30f4153478b89a6 0x217442b87950f56))))) (q (q (q (q (w 0x276c3c84c17840a 0x14443a18bdf036a 0x305c57086cb0a1e 0xb1c3a4874f0ee2) (w 0x12c11149db840a 0x68c00f813d016a 0xa9c152812d0bca 0x215c3ca87730f56)) (q (w 0x250260bc20510ba 0xa6c4338b890f16 0x2d23c5c95917fe 0x87c39780350ee2) (w 0x26a25c4c20517be 0x2c2c5ef8c3b8276 0x310624a8696987b 0x20d63a588350c19))) (q (q (w 0x17a22f0c5e10345 0x30241eb86050af6 0x1d4c4ca872d0e56 0xc4c10282c70db6) (w 0x4f411143d78622 0x31160fb86788bd3 0x155a218c50b0861 0x132623c861102e)) (q (w 0x1d1a026cb570e6a 0x3e45c44c0b9816 0x312e08089949893 0xe607b80390169) (w 0x1dd207bc369132d 0x1564626c10f0e9e 0x178c1b48bdd07e6 0x114c36e84d90ee6)))) (q (q (q (w 0x87c02889350a56 0x278440b8c0d17be 0x215c43087950f86 0xb1c2838ae110ba) (w 0xc141888313040a 0x313e51c86e097bb 0x13dc2958c5195c2 0x77429989da98a7)) (q (w 0x278415286df0dc2 0x141c57088570f56 0x8141638bdd18a6 0x1d3c0688bb297bb) (w 0x2f7262ac5571767 0x1e2c14d8bff10ce 0x49c07b4bdd9282 0x114c025877309b2))) (q (q (w 0x1e543e18b0b043e 0xc4c188885d10ae 0x13dc2958c5315c2 0x219c5ee889f113a) (w 0x8145ff82c70536 0xfcc2ac40f78f16 0x1f843bb83df021e 0xda405687310e92)) (q (w 0x136426d86dd0bc6 0x1dcc3e189e1102e 0x2b8442e885710c2 0x24ec5d184530a56) (w 0xfce1888313040a 0x1f862938c37174d 0x30e42458be11241 0x233c47e887f0fc2)))))) (q (q (q (q (q (w 0x15541fc87de97bb 0x234a3efc4670aae 0x122c492888317c2 0x178c1b480ad0fbe) (w 0x114c3b984d909b6 0x1fb418982fd040a 0x2f7429586dd0a56 0x21843e189e1102e)) (q (w 0x141c570885d10ae 0xa6c43386c507e6 0x2ffc188831305fa 0x99412582470f16) (w 0x250407b826304ba 0x1f7e51c8ae087e7 0x1f845eec50718a1 0x314c467893b10fe))) (q (q (w 0x1f7a628c29b10ce 0x22043f086e109fa 0x314449988d11292 0x92c132826307e6) (w 0x1e2c14d8bff10ce 0x1ea413843f381ee 0x29ec61c84a10e9e 0x205c295824708a6)) (q (w 0x217443088970fda 0xc4c1878311060a 0x13dc6298ae105fa 0x3dc1f9889f113a) (w 0xa6c5ff88670d8a 0xf5426c40f78f16 0x206040855684e3 0x43a07bc0f712b1)))) (q (q (q (w 0xcd21eac77701e2 0x17ca1f9c2c1021a 0x1b242aa82c907fa 0x1b8418883130d9a) (w 0x3de07b88ba8f17 0x26523d4c20b17a9 0xa923efc3130622 0x1f8616486cb036a)) (q (w 0x282a5eacb9d17c9 0xb145424a0b840a 0x1e240d14a85840a 0x1caa5ffc99517cb) (w 0xb145a84c398806 0x1840464b51840a 0x315e626855698a3 0x136a603cb9d180d))) (q (q (w 0x10d45dc4c59815a 0x155c2aa80f1021e 0x13e627c8c58886b 0x22825dcc3a10019) (w 0x2fec4a04c5984ca 0xefc1be4bfb92aa 0xb0c2f44c5b86d6 0x30427742c3840a)) (q (w 0x317618286e08bd3 0xc145ebc2bf17ad 0x318625d899a98bf 0x1d242828777180d) (w 0x30244ca4505932a 0x3ec29586310c56 0x1b8436f80cb0276 0x87c5858bdf054e))))) (q (q (q (q (w 0x1eec3ca87ad13c2 0x7b419987bf0f7a 0x240418282bf04ba 0x814385870912a6) (w 0x114423947098d7a 0x3dc38489568e17 0x282a384c8a117f6 0x18bc4a74a0b84be)) (q (w 0x2b0448a4c0792a6 0xaa409d81a298c7 0x344064822318cb 0x2b82064c01f040a) (w 0x2b542aa40d189ee 0x182c5e84c6795c2 0x2f345df847a98d3 0x1af437083131402))) (q (q (w 0x12409d83d6979b 0x7ac30586588093 0x31b60ba865c98d7 0x3192637c45b08e5) (w 0x2b82624c9d11892 0x1e5441d4c658a0e 0x98c6328c7190ba 0x2f42639c2c7040a)) (q (w 0x254a285c50d0a16 0xc4418985058a0a 0x11543ef4c75860a 0x11b263bc49f08d2) (w 0x1f1c22a877317ea 0x4ec63b87df0fda 0x31d401080530446 0x21743ca87ed0a16)))) (q (q (q (w 0x205c35e8205058e 0x602285cc6510c2 0x7ac32a819d02be 0x4c21d82a90c5e) (w 0x1cfc3bf8559016a 0x1d4c626876d0fce 0x12c24f87df0e62 0x4f4161850718aa)) (q (w 0x814285801f0046 0xc441878313058e 0x21743ca8781060a 0x215c4f086dd0f56) (w 0x319443088170d7a 0x8c5d787de8027 0x136428283690bc6 0xc4c22984f90ee6))) (q (q (w 0x205c3e183050622 0x1b74102885d10c2 0x13dc35e885713c2 0x4e6398c650026) (w 0x274410f8bdf0091 0x215c3ca88310f56 0x141c570885d10be 0x98c026852b058e)) (q (w 0x87a00fc6bd040a 0x12c1eb40498e6a 0x87c5ef8c0d0276 0xb1c29586bd13a2) (w 0x19744a9404d840a 0x4ec22a84690aa6 0x1416111817902ea 0x23644448c371255))))))) (q (q (q (q (q (q (w 0x4b423187728a17 0x20c418283d717aa 0x2174430881710be 0xaa418887490eee) (w 0x1db4295804b016a 0xb1c18980530fbe 0x2b8442b87ab0d7a 0xd8c23343d7840a)) (q (w 0x115439685530ee6 0x182c0f5819d0cb6 0x14c05a82a907ae 0x1db402685050096) (w 0xc4c35e87df0ea6 0x27943f686db0622 0x215c3d5885f1062 0xb1c570885d0f2a))) (q (q (w 0x14ac297850b040a 0x7c283830f0a4e 0x20ea009c7150026 0x2f8447d401f84c6) (w 0x310a026c2850916 0x30d462a85270a5e 0x7c43c804d0fbe 0x21843f68795102e)) (q (w 0x2e342838ae110ba 0xc4c18883050026 0x4e163820505fa 0x30fa026c6bd17b9) (w 0x115c22a80b50276 0x26543c68771182e 0x21743ca80310e92 0x1eac15281dd054e)))) (q (q (q (w 0x1b7c018c20510ae 0x2b840cec85713c2 0xb1c02685330a0e 0x3dc00986bd18a6) (w 0x4e450870917f6 0x1364ca862b17c9 0x31a2009c0131281 0x2b84365850f0a22)) (q (w 0xb1c35e879b10c6 0xb1c1028c4881ef 0x196a0eec74b0f1a 0x182c0f585b90872) (w 0x143c2888bd118d6 0xc4c188874f0fc6 0x118e3ca821e87af 0x2562282c12d0bc1))) (q (q (w 0x205c2ac40138026 0x154e6238ae08a17 0x2fa2009c0131175 0x2bb436f45e1897a) (w 0x1c2603b800c8cab 0x7c40dc82c90d95 0x1d4c3c7877f030a 0x20460841858e9e)) (q (w 0x1fb451888171532 0x3042040c86b10de 0x7c651887ed160e 0xb2439ac60b0d95) (w 0x18c40f486548593 0x1cfe132881c8cab 0x16723a4c2bf17c5 0x2f6437047778baa))))) (q (q (q (q (w 0x1d2635e83050e92 0x1323e3c5bb0d29 0x12e45f4404d81f6 0x8141628c3e95db) (w 0x2b427d89a8858b 0x2c1e26f84d90162 0x1cfe4a9873f12a9 0x147a5d7c5751005)) (q (w 0xddc1da4bd585de 0x2f6631886de876b 0x1b7a5eec6bd0622 0x1cfc450429d853a) (w 0x2a74317895a97c7 0x2f045f14be58dba 0x1d2612e874897c7 0xddc1b180631875))) (q (q (w 0x2341108a8517be 0x1d943ca877308d6 0x14413182050fda 0x265a542c01108a2) (w 0x1f7c32a4bf58af6 0x20ea32ac6bd132a 0x4642b6483b84be 0x305e39c868697f7)) (q (w 0x136261fc7b110c5 0x2f42621c8570f86 0x15fa623c5110a1e 0x1fb43b9846d06c6) (w 0x4ec6238ae110ba 0x1af410282c30446 0x311a161c7df058e 0x312635e8ae10592)))) (q (q (q (w 0x1dcc23d83671799 0xe94624885d1462 0x12c0548bbf003a 0x2a7431782c3008e) (w 0x114435e82050dba 0x21745df87f686cf 0x18bc1618c490096 0xc3c35e86dd153a)) (q (w 0x3122161c0f708a2 0x11ee161886910b2 0x1b7a3fbc0391821 0x196a5dfc2a50bba) (w 0xaa20bdc65702f6 0x12c60480b5025a 0x81401083f908da 0x123461a40218eda))) (q (q (w 0x8145e8843900a6 0xc4c3a787e30fbe 0x5e4636465b8622 0x276a0bccbd1058a) (w 0x27841538bdd01f6 0xb1c35e82050f56 0x2e246008bdc979b 0xb1c35e820513b6)) (q (w 0x26544388bdc93b7 0x140c153872b0f62 0x2b8416484d50a02 0x14dc16386bd040a) (w 0x1ec60298bd08a07 0xc23b83890e99 0xa9c0cf80b50072 0x28c43b987ad054a)))))) (q (q (q (q (q (w 0x26545ee886b10d2 0x1cbc3a3872b0ee2 0xb24288850f0c06 0x1af41028ae10d96) (w 0xe60ce8451058e 0x2ffc09d812902fd 0xaa436e86530ca2 0x1e4439b87ab13c2)) (q (w 0x8145a880cf0f2e 0x2f4418883130d7a 0x180c3048ae10592 0x4a635e82c70d96) (w 0x1ca428080af04e1 0x32c01a872b1812 0x26543c481a30552 0x87c5ef8a9d0276))) (q (q (w 0x1eac3e189e113a2 0x4a442e88570f2a 0xc4c16386bd040a 0xd9c61440af8622) (w 0x240444189350232 0x98c123830f0e92 0x278442e8795015e 0x2542057cc4910ae)) (q (w 0x1f741ef83f1103e 0x189c1888313132a 0xda41e989e10dba 0x8143ad87c309b2) (w 0x13f422988570d7a 0x278454e86c5015e 0x2be4a98c4910ae 0x4b411184650ee5)))) (q (q (q (w 0x11aa0bfc7950276 0x195421c83a7075e 0x12c3aa85ad0b2a 0x7643b980b50006) (w 0x68c5f8802f0c62 0x1e343f284fd02fe 0x1d2c39587430ee2 0x182430180cf0e5e)) (q (w 0x1b2c16482a5054e 0x209442c87ad15c2 0x1b8443588690fda 0x8142a88953015e) (w 0x612057c2c70d7a 0xc4418285890756 0x1b74239846b0626 0x28b439c86e11402))) (q (q (w 0x1d6c42e886b0e6e 0x443cb87910f32 0x7c0288451150a 0x2224495891b04c6) (w 0x61616386bd040a 0x21f20cec7690ff9 0x1e544f0801f0586 0xb1c094885d10ae)) (q (w 0x11ec43e4129840a 0x2e22094c12904c6 0x4ec0d1802f09fa 0x33c3a5878d13a2) (w 0x13f43fb4271858e 0x1dc4138826310fa 0x182430180cf0e5e 0x1b2c16482a5054e))))) (q (q (q (q (w 0x28c442c87ad15c2 0x1b8443588690f2a 0x12dc26081850252 0x8140578489098a) (w 0x2efa057c2c70d7a 0x4a635e87af10d6 0x2fea0c2c04b1879 0x9c62798ba90e2e)) (q (w 0x143c0ee8b7d1879 0x12c5ef8c0d09fa 0x8141638795043e 0x12cc29a8c0883bb) (w 0x1ca43ff843316fa 0x1f7c3a78bd106ea 0x1fb418883130d7a 0x5dc3048bd08587))) (q (q (w 0x4ec02581dd0586 0x30344e8821f17be 0x1e544f287ab003e 0x312442e885f10ae) (w 0xb1c35e82050aa2 0x5de36d83110d22 0x196a010c0230041 0xf5c21c85b918d6)) (q (w 0xc4c3a787e3058e 0x12c39640238622 0x842368b7d0afa 0x11443b9802307f2) (w 0x1f7c3f686bd0a76 0xb1c3ca86db07ae 0x1cc44068753040a 0x119a010c3130622)))) (q (q (q (w 0x8e1fc84330966 0x31ac0ba82c50e55 0x8c21c85b9164e 0x1ffc010853508a6) (w 0x1f7c1eb874f0fc6 0xc4418986bd02f6 0x1e543f682630db6 0x149c1384023858e)) (q (w 0x220c614893482eb 0x1b6c010817882f7 0x8c30586090f2a 0x217c4f288570f56) (w 0x1a440bb8c4910ba 0x2b406e40218aa2 0x2f443c480530192 0x180c0ba80210fbe))) (q (q (w 0x220c01186090c16 0xc4434886bd0aa2 0x2794430817704c6 0x1e5442b87ab10be) (w 0x254c1638c4910ba 0x287c1ba4021815e 0x4ec0258c471892 0x30344e8821f17be)) (q (w 0xc4418982c7040a 0x1ec2064c48901ee 0x31ac0118c350c12 0x1e544f287ab07ae) (w 0x217442f88570fda 0x21ec62487df0b72 0x131426080c904c6 0x154436d80210912))))))))) (q (q (q (q (q (q (q (q (w 0x2bc34882c7040a 0x4ec026402192a6 0xa941538bdd0dbe 0x1eac4f089d117be) (w 0x8e42e88570f2a 0x1ebc3d0823702f5 0x3ec29c80ff054e 0x81400f89db0d7a)) (q (w 0x144428782c709fa 0x13f45e6404d95c2 0x1e4402640c995c2 0x1af410280230192) (w 0xe2421c4023858e 0x1d542d6865d0b2a 0x5fc0ec80b50006 0x1eb44f282a5054e))) (q (q (w 0x21a443688250ee6 0x18c40f48bdd10d6 0x5ec29c8451132a 0x1cac3a187710fce) (w 0x1444301872f004a 0x1b2c16485030a1e 0x1af4102855115c2 0x8c1258263058e)) (q (w 0x6041d9865e809b 0x7ac23384b30b72 0x57c1b1813d0c16 0x1dcc096857f0346) (w 0x114c3c487ff0efe 0x1d3c3a9853509aa 0x18ac3178031132a 0xa9c5ee86df01f6)))) (q (q (q (w 0x27943d589e1054a 0x217c42b87ed0f02 0x8142a8804d10ba 0x92c34882c70d7a) (w 0x276a011c02304c6 0x1e4400f887d0a72 0x32427e850f0a22 0x136163820515c2)) (q (w 0x21f407d85350061 0x278400f82a70dbe 0x217442b87950f56 0x81416386bd009a) (w 0x14e429a80388063 0xc4131887d10f6 0x130416384890d7a 0x8401184c5096e))) (q (q (w 0x4c39f80af12a6 0x1264349402197c6 0xc6093813e8047 0xe609281b30345) (w 0x29fa026c48f1821 0x8445040af8952 0x3760fb86748193 0x15ca07bc45309b5)) (q (w 0x14d449240fb889a 0x12c424d892c824f 0x57e34a8954825b 0x2a20bac6390b3d) (w 0x15d44d641778232 0x594141819482f3 0x116c1c3847682f7 0x8dc0ef823882ff))))) (q (q (q (q (w 0x68e32586f28303 0x279c23441b38a9e 0x77616384fd043e 0xb20efc279047d) (w 0x13ac27880ed0812 0x7ae160825083d3 0x70e15a81c30575 0x29f2138c9b50f3d)) (q (w 0x113c2b942c38922 0xd8e22783ce858b 0x124402887ef08d5 0x13d453d436788a2) (w 0xe2c4cb437588a6 0xeae2e483d0870f 0x11dc1d9caef0b25 0xa4013862287af))) (q (q (w 0x8e4034872c8867 0x29ea21cc1570aee 0x122c2288aa91372 0x12ce3ad885688f7) (w 0x135618e87010ddd 0x17da280c7eb0aad 0x2b7c56145038c1e 0x2b4a29dc45114f2)) (q (w 0x1de458b457f8712 0x15bc354856a8b13 0x10bc29384f30206 0xee453c846914be) (w 0x1f5c51687390ece 0x11443cb87910f32 0x442d380510922 0x67404646318712)))) (q (q (q (w 0x6762a389c2811b 0x2baa328c6b114ed 0xc2411a46538d7a 0xc540f086de8cab) (w 0x196e2948ac083c3 0x2a6232fc5410ddd 0x2a8236dc0db01ae 0x1baa1fdc3f907f6)) (q (w 0x123c54c47378df2 0x1af41898b528e7f 0x1d361818c0e8e93 0x1cce31485750e65) (w 0xaca3aac2d90565 0x96440e478985be 0x77602881dc8fef 0xb5e39787b305ad))) (q (q (w 0x1e920eec45303b9 0x2ba455447b38b12 0x93c5fc47ff80ce 0x7660ec874e901b) (w 0x1b220bbc4c502ed 0x123c34b49978a1e 0x26d63878a4e935b 0x136c17e80ab0569)) (q (w 0x26e629586bb0dc2 0x169239ac2d30e69 0x5a42d249db8842 0x293e02486ca93cf) (w 0x297e38a85c90d5d 0x124453e8535154d 0x1fbc53e4a8588a6 0xeb23f7c0510922)))))) (q (q (q (q (q (w 0x1e443cc8a2d0ece 0x12440288367043e 0x19f453b43ad88a2 0x1e5439c885d08d2) (w 0x141c251821f0f32 0x30ea39cc2d100a2 0x1ac11b413d827a 0x1ae1018249060e)) (q (w 0xcca3ccc1ad0571 0x14d455f4a7d85a2 0x313c3284aa78d76 0x2afe35884fd0a6a) (w 0x8d40b9c17314f9 0x1e543d0873b043a 0x80c124886b10e2 0x15b256fc2d10612))) (q (q (w 0x129434b4ae989e6 0x1ef442c8a7695d7 0x2e2635a8a7696a7 0xf25dfc5c10b3d) (w 0x6dc199403d8096 0x11a20dbc2cd043a 0x1b325e6c45309fa 0x2f8e27e8bdf8d6a)) (q (w 0x2eba554c4911551 0x40c5404bf18d66 0x2fee01989a89503 0x48e09581230439) (w 0x2ffe382831f0dd9 0x30060f682d1164d 0x281a577caef08ed 0x2872604c0750972)))) (q (q (q (w 0x121a607c27d00ea 0x3d43704c29847a 0x15343794c3581e6 0x10ac2fb4c3b8c92) (w 0x1cb2623c4e9187b 0x5ea624c5770af2 0xe241eb417b8b8a 0x1164294847487af)) (q (w 0x1aec29a86e098ab 0x1ce43428a7a98d3 0x111c3374c6b8a0e 0x31ce29a847498db) (w 0x2bda51ec0611479 0x11646394c758c66 0x1164294847298e7 0x170450d4c778712))) (q (q (w 0x31ee32286ec98f3 0x297a63ec5cb0d5d 0xc6c5924c7f8982 0x2a040454c8184f6) (w 0x16fc1e5408b88ea 0xb443674a81889e 0x320e29785548d9f 0x302642c0e90239)) (q (w 0x14d436e4c8781c6 0x39415b4c898d76 0xd7c6374c8b81da 0x42c284855698df) (w 0x80c12482348217 0x42c3f58a98991b 0x15ca3f5c48b00a6 0x2652647c44f0e32))))) (q (q (q (q (w 0x75e36f8c3503ae 0x2852648c1f90cf1 0x34c2f94c938df6 0x1d0a64ac4310aae) (w 0xb1c16983190f6a 0x1ed625286988633 0x136407c80cf1761 0x150c23f44df89be)) (q (w 0x325e1cd84b51763 0x118264cc0df0185 0x3b4016445f88be 0xb2c3a14461882e) (w 0xb2e36486cd0c12 0xb20eac1d517b1 0x17f25ecc2e105c6 0x5ac1214c9b8352))) (q (q (w 0x327e0fc8670993b 0x37c0a4818706a1 0x8fc15982b5026a 0x9c18d82730452) (w 0x328407089a09943 0x2ce40b449a18636 0x11645de8c689943 0x200c3cf89ba977b)) (q (w 0x329642c8ae29947 0x329e58a8507107e 0x2b8a654c0bf09dd 0x11445794cab8a0e) (w 0x209c4368b04995b 0x2bfe3018afe995f 0x10ea658c49915e5 0x2fc15c4cb38fca)))) (q (q (q (w 0xd9e1318366996b 0x26ea65bc3ef09d1 0xb043654cb98612 0x9c465c4cbb8d6e) (w 0x94c02882d10406 0xf4c30085f69973 0x143c1bb8466997b 0x330628886cc997f)) (q (w 0x3f637080fd08e9 0x330e22c853514f1 0x3042525c52b1495 0x30c2662c86b1462) (w 0x97c6354c318916 0x331e0a7813698d7 0xe02664cad51605 0x141c5814ccb86d6))) (q (q (w 0x333e56e86de999b 0x2942421c2031085 0xc7c5384a518c7e 0x334637d832294e3) (w 0x1c14669c31d0dd9 0x1c02e4cd58c76 0x33660b0823e99af 0x52266dc1a90bf1)) (q (w 0xc2464641338266 0x337e16386ca99bb 0x3386028824d043d 0x338e35b82c7149d) (w 0x339603a82770485 0x2a72673c321047d 0x13dc2aa4a9d8a5e 0x9245674ce98a56))))))) (q (q (q (q (q (q (w 0x33ae2838b12959f 0x27ba5d2c30f1749 0x1fc2676c6e105fa 0x10c03d4cef8ed2) (w 0x33ce021807899e3 0x16920dac1b50a09 0x1af450045058c8a 0x15fe2d5857e9403)) (q (w 0x2a5266fc6b719bd 0x10ac5ca4a958aea 0xd961b28bb6972b 0xb2227cc6c309f1) (w 0x97c39c42c98d6e 0x2ede35e8c5c8e73 0x772591c6bd1645 0x16bc65841dd840a))) (q (q (w 0x314e35b8c5298bb 0x3223f0c6b70fc1 0x12440f840c9842a 0x2bfe3598afe83e3) (w 0xc62010c6d90041 0x114c583431985aa 0x32636c80c8960f 0x1cca010c1710041)) (q (w 0xb4418c47338b5a 0x1f3634087cc8633 0x1b22583c6c3160d 0x5c0cb4cb18a0e) (w 0x33de00b819899eb 0x1a7c67cc42908fd 0x33ee2a786ef0de6 0x33e62a28cf90dd5)))) (q (q (q (w 0x17dc4284cfd896e 0x329c4a84cff8c02 0x33f637f8cfc9a03 0xf341e7840d0701) (w 0x9c613889ba9a07 0x1de423484f30115 0x1e7c3d289e30ece 0x144248824d1376)) (q (w 0x22e101845100ce 0xd52682c39708fd 0x19243754d07852e 0x17fa685c54f1a13) (w 0x5c0524d0d8336 0x48608f812101ce 0x1492687c75715a5 0x13c427480e50826))) (q (q (w 0x103c2924d1185ea 0x106427884e901ca 0x345621485f69a27 0x254c48a8ca712a2) (w 0xe5c5e0894f1282 0x13a40728525082e 0x24ca68bc68909e2 0x220a499c50709fa)) (q (w 0x250445d890118d6 0xbf467d4d198d16 0x1ad45f488d315f6 0x22ec48089351a32) (w 0x120403087010d16 0x2bee5e087ed1266 0x22ec4808b891269 0x94c17f83f29713))))) (q (q (q (q (w 0x2e2457d885c99f7 0x2f04499868b0e02 0x2e2602180c095f7 0x345a68cc0270a49) (w 0x11fc5368afb0842 0x345e07280c095f7 0x224a68dc4f109d2 0x1b2268ec24904ba)) (q (w 0x34862288d1f8966 0x2a7a4ebc24913ad 0x266c57d4a9f8916 0x22c410588ae9a47) (w 0x349e34588ba9a4b 0x34a62e484c10791 0xeac1e7836b14c5 0xa5c14a80191a57))) (q (q (w 0x113c2608a5f0ad2 0x78c31b4d2d8b92 0x34be4f086e10dba 0x348a698ca39176d) (w 0x12dc23f4d238976 0x34d60b181949a67 0x34de3298a391975 0x2b6a69cc1bf03f5)) (q (w 0x1a742b44adb8d62 0x63c00c4d3b8d46 0x18046648554831f 0x332633b8671085e) (w 0x113428f89eb0dad 0x34f6338866f03ee 0x37636980dd0a3d 0x19e269fc1f706b5)))) (q (q (q (w 0x190c3754d418b9a 0x351608c85709a87 0x291a67ac5cd19e9 0x2f415c4a4780ea) (w 0x352627e8b029a8f 0x167a4eac5c713a9 0xfac0d64d4b8b8a 0x1c5463e43eb8016)) (q (w 0x16cc2c94c7d852a 0x6ac2fe4d4d82ae 0x1ac435d893c9a9f 0x25dc35a893e9aa3) (w 0xfc03c4d519aa2 0x35560728b889aa7 0x355e27889df09d2 0x25fc3494d59884a))) (q (q (w 0x193c6aec6911ab7 0x10a42cf4d5f8912 0x12f403c4d618b42 0x626b1c47f090e) (w 0x170c1e583c9098e 0x7440e782289acb 0xbde07682f69acf 0x241a6b4c2550d29)) (q (w 0x2b426b5c9710612 0x149c3774d6d894a 0x35c60e6814c9adf 0x1a4a6b9c2611319) (w 0xa0455a4d75891e 0x35de1cc85a2956b 0xb26bcc5bf0c82 0xad40d38d7b817a)))))) (q (q (q (q (q (w 0xa4c5844d7d8566 0x243c43e80170232 0x1224252897b0952 0x360669389549aff) (w 0x24ea6c1c1bd05ad 0x253a6c2c94909ea 0x27726c3c8a10b62 0x17da4eec4d31092)) (q (w 0x6941594d898c7a 0x18de31b86de9b17 0x363644d826b11f5 0xb26c7c31b047d) (w 0x15b26c8c2dd05b6 0x151c375466b8cd6 0x365621485a09b27 0x29c26cbc85913b9))) (q (q (w 0x100c5fd4a7182ca 0x6dc10f812301b2 0x8d411b8a77133a 0x1e543d088590e76) (w 0x1b7c435886910e2 0x48e16882490406 0x6de36086bf11cd 0x2322438c11b0ae5)) (q (w 0x21da473c26d04b6 0x239e473887904aa 0x2fee14282830031 0x26fa6ccc80b1859) (w 0x26fe3d087730aee 0xcd453b810315d1 0x2ba616887bf10ba 0x6e40eb80d51871)))) (q (q (q (w 0x29f419a8b8514ee 0x1ac43df885d10d6 0x15dc09140d585a2 0x48e35883090b16) (w 0x13ac27480bd0ea1 0xba617582e883af 0x1d46336866303a5 0x2ec226ec4fd09b9)) (q (w 0x1d45224a7d872e 0x250453e8914948b 0x2b2c24484a5124a 0x291261cc6931aea) (w 0xcbc2ab4a458986 0x278440b89ad142e 0x1ac4297885710c2 0x2b9450b4d9b8a0e))) (q (q (w 0x26b4297832d0662 0x1ac42838d9b0d9a 0x5941214d9b892a 0x367e32186ec9b3b) (w 0x3176319857518b9 0x2aba1dac3fb0769 0x283c2ac4da188a2 0x283e19086f28ab3)) (q (w 0x37c08f85670dd5 0x121a2b3c0a50142 0x1c8c3754da38a9e 0x369e42c8b369b4b) (w 0x71e0ca81c703fd 0x365c3de4da9832e 0x4721f9c2c107e6 0x10341b74d9785d6))))) (q (q (q (q (w 0x36721f0c3e1085a 0x192c5b94dab84ea 0x7b45934b7382ce 0x36be13a8b249b5b) (w 0x19da6d8c77b0e8d 0x72c0fd4db3885e 0x121a6dac6770cde 0x17046b04db780ee)) (q (w 0xc6c15a4db982ca 0x36f632085a49b77 0x21ea19ac2d10669 0x36da6dfc4a9094a) (w 0x18fc5df4dc18a9e 0x35de3258d76977f 0x1cda6d1c39d1b45 0x171c6bb4dc38a8e))) (q (q (w 0x12e453684849b8b 0x30fc1534dc780ea 0x372e1638cdf1b93 0x368c6e6c23d0b49) (w 0x1b945b983a3001a 0xe8c6db4b738346 0x368c5b98a149b47 0x2dce27e8a76942b)) (q (w 0x251e44f85b7128d 0x30025f5cbeb1141 0x14443b4da38c06 0x374617a83ca9b9f) (w 0x11fa5e7c0ad179d 0x51c1144dd38746 0x14a424a84729bab 0x113c52a4dd788b2)))) (q (q (q (w 0x34d60a18d3494ab 0xdec1e5840506dd 0x119c2298920880b 0x15d46874dd99542) (w 0x3ee38c80fa9a1f 0x376e13385af0d31 0xbe26eec7191a89 0x1f217cc0290056)) (q (w 0x2f646a34ddf8086 0xb41f38b969a8f 0xff61fe8d829bc3 0x378e1f1800b0701) (w 0x13a26f2c6b312a1 0x37a62a68de785ea 0x2674364850711fd 0x379642c8de51bd7))) (q (q (w 0x236c44588431259 0x37926f6c79f0d26 0x141c57f4de590a2 0x37c628389409bdf) (w 0x37ce49184a310f9 0x37cc24584911101 0x37d622889249be7 0x27844ac86b10dc1)) (q (w 0x27f44924df78fd2 0x37b64418ded13c6 0x25646fcc52f1281 0x20f6315883c9bf7) (w 0x25e46fec69312a9 0x1a4a700c5a71bff 0x14fc7004e0392f6 0x381e2748e058a92)))))))) (q (q (q (q (q (q (q (w 0x37f26fdcdfb1249 0x14bc4a44e098b4e 0x37e44924e0b925a 0x383e23f8e009c1b) (w 0x10b26f1cde31c0d 0x384e64d8e118c9a 0x37be4b38def1291 0x25b24a6cceb1299)) (q (w 0x1acc4b54def9bde 0x25344984e158d62 0x254c4348df717ca 0x349c4ab8e151bca) (w 0x4dc0b6831b0d12 0x53a4a6c52705fa 0x13bc158894d0d16 0x253629f85491936))) (q (q (w 0x2f964a88575129d 0x170c2e7894d1c25 0xdfc015840d077e 0x2c1b8838105ea) (w 0x37fa4a6cde31bd2 0x13a46f1c5490a7e 0x257a6f2c5a705ea 0x2eac34d4df78d26)) (q (w 0x37942e4837e9757 0x25364a6800b1bff 0x384e4a88633129d 0x2eac4aa4e179706) (w 0x1ac435c89689757 0x24541c48a949c33 0x386e4a88925129e 0x1b844358e1d904a)))) (q (q (q (w 0xbd42774e1f92b2 0x388e2a684ec9c43 0x2c1c080290bd1 0x17a64a682f5000e) (w 0x36924a6cdf10d91 0x39c02e4da5863e 0x22d2073c0a5014e 0x22f445b88bf0afe)) (q (w 0x28961028a249c4b 0x247449684931291 0x38406049839306 0x38a600988ea9c4f) (w 0x37f4715c48f12a9 0x38be29e8e2d924a 0x25da718c7190ce9 0x1af447a4e339c32))) (q (q (w 0x38547194e3590ce 0x38de2d38e2c9c67 0x234c63a8ab91515 0x38e6450894f12a2) (w 0x255a71dc2ad09dd 0x81445d4e3d90a2 0x39060f689009c7f 0x22ea721c14103a5)) (q (w 0x1b2c722c90105a2 0xdfa723c86910b2 0x25021dfc3bf06d6 0x10341c14e499596) (w 0x2441943c5878a 0x2502419c37f0706 0x1a2c7144e4b8942 0x1b2e42886ca9c9b))))) (q (q (q (q (w 0x21644ab88511299 0x393e4ac86e110d2 0x25cc49684511bdd 0x37be4bc869312f2) (w 0x2e4447a86c112d1 0x394672489549723 0x3682713c0411c4d 0x173c7264da18712)) (q (w 0x20cc274853f1bc6 0xbd42d38de91c42 0xd1419d86d69067 0x3886252890e8677) (w 0x387a729c6931aea 0x16f427485490a4e 0xbd417e85a70b92 0x387e6f28de91c66))) (q (q (w 0x13bc72ac0bf0019 0x248a72cc2f51caf 0x17144f34e5b893e 0x149c29f8e4e93cf) (w 0x37a47198e1f1bce 0x38ec36b4de985fa 0x169c2e08baa9c3f 0x25d413086949757)) (q (w 0x11445784e3b921a 0x24b43198cac9c9f 0x1a4c6fb8967123a 0x169c5d58be51c76) (w 0x52c0e94bab92f2 0xdec2e6802d195b 0xab405e88bb1756 0x396427785490562)))) (q (q (q (w 0x17a4387866d0e1a 0x387c37385270d1a 0x20cc17a8de909d2 0x1b9c29f87208bd3) (w 0x1322336c4e91c3e 0x25e46f680a3078e 0x13bc59f85491bbe 0xcec388834b1176)) (q (w 0x169c2f4866d0636 0x387c34682fd06e2 0x20cc17a8de909d2 0x20cc6f48e1f0d3a) (w 0xe74006433b85ea 0x1de23f80770bd3 0x93c469466d8902 0xfc00647219176))) (q (q (w 0x237c12788c4807f 0x23161b6800c9067 0x2eae10282bf054d 0x23e4481857f120d) (w 0x32445b4de991f6 0x31726fbc8e51bdb 0x12fc6794c5d88a2 0x372a70fc48708fe)) (q (w 0x2a2c4554dcb840a 0x38ee4b488dd12c2 0x13a2654c4231951 0x31d2462c9bd118a) (w 0x96c4414e5d9572 0xfb42744e5f91a6 0xcec17a8c469cc3 0x345c2a684f08677)))))) (q (q (q (q (q (w 0x385c4ac4e638012 0x38f4364885713c2 0x399668b84f09c2f 0xcec53182f50012) (w 0x170c70b89569ccf 0x398c7338de30b92 0x13cc17e85a71722 0x104c1c18a6305ea)) (q (w 0x1a247024de38676 0x2468b8de309e2 0x345e19d82f514c6 0x378e47587831201) (w 0x385e16382c11165 0x2e5261fcc3f0549 0xcec7338a630016 0x1c1c6a24d179a2e))) (q (q (w 0x12a4247887c9a8b 0xd0c1a285709cc7 0x25842bf896e8687 0x399e4b4891f125e) (w 0x22fa712ce251181 0xb2734c8c115c6 0x4c47b4e6b8a32 0x241f78e649cdb)) (q (w 0x385c61f8ae09ccb 0x2c144724c3f8d6e 0x13862708c3c9cdf 0x30f60d383ed0bf9) (w 0x11fa738ca630675 0x210c4464e738a96 0x39d649788c311ba 0x39de2a58a6d1ce5)))) (q (q (q (w 0x169c702847f1c59 0xe0c738836b078e 0x17f2702c33b0826 0x1c8434a4e79834e) (w 0xac421584f09cf7 0x264e1b685fd1326 0xdf273ec603120d 0x1acc5c5437d8b92)) (q (w 0x20c44a88953129e 0x52a73fcbe510be 0xab401681d30d16 0x80427880e50562) (w 0x3a06005831d0a9a 0xb405e80ed0f31 0x3a1629f842c9d07 0x3a0c01386890a4a))) (q (q (w 0x173c2e18e810c9a 0x104c1c183c50b92 0xdb40058e050676 0x345c738899306d6) (w 0x257431989648677 0x18bc315895a9327 0xbfc48049939326 0x38166ba89249a2f)) (q (w 0x23aa738c41309d1 0x298c6f34ba99752 0x2374319899e9bcf 0x3a0647a896112d2) (w 0x3a0e47a830f11b9 0x222a743ce130db9 0x3a2625789490946 0x3a2e43e849910f5))))) (q (q (q (q (w 0x23aa587cb0f1a49 0x38d45494d258d6e 0x2a4e48688fb11fe 0xaa2746c63d16dd) (w 0xc244634e8f858e 0x37c44ab48c791c2 0x3a4e70b88ea9d23 0x13a274ac53d08fd)) (q (w 0x3a663798e97884a 0x14fc6f385491c01 0x35a44804de79bce 0x2b844604e0191a6) (w 0x34943664e9b91e2 0x3a7e2d386929d3b 0x22320a0c141026d 0x27f649788c313fa))) (q (q (w 0x3a864768a0111a9 0x18bc46c8a0111e1 0x10ac5b74ea19d42 0x23ac4cf88d296df) (w 0x3a964f089591d47 0x99e127826710ed 0x2282753c6c112a1 0xa4c5954e419c82)) (q (w 0x248a754c35306ae 0x38c5af4eab8a0e 0x3ab616888e096bf 0x3aae4728eab15c1) (w 0x222a747c6b71d1d 0x3abe731892d0922 0x6e632e81b90cad 0x197615280f90169)))) (q (q (q (w 0x3ac61f6853f09d1 0x311a60acc15120d 0x39bc4744c4787da 0x2a4e549865311ea) (w 0x25d2737cea10db9 0xc244704e0b9c16 0x309661288f69d43 0x22fa759c0430019)) (q (w 0x230275ac8ef0192 0x8a275bc8f10192 0x12744874eb9848e 0x3a02096ce8b025a) (w 0x1b7224ece3b1572 0x305635e8bb7182a 0x226a740c53d09d1 0x29dc4704e8b9aea))) (q (q (w 0x3aee3668e171162 0x3a2a588c1571621 0x194a745c69504d6 0x1b3275ec7831472) (w 0x34c43c14ebf90ce 0x197e37f865e9a63 0x2f6e5ed8e5b121d 0x3a4272dc50712ad)) (q (w 0x2c4c4924e918cbe 0x1adc75d885d0fda 0x1a2c475894112ae 0x472748c65f1d22) (w 0x7f41a98357052e 0x3a44380868b05f2 0xf1c2e485cf1ce6 0xdfc1df80290056))))))) (q (q (q (q (q (q (w 0x379c32f83710702 0x7ac46942f98676 0x1bb21dfc8a11202 0x1a246f34e918d56) (w 0x3b0e2e1837e9d83 0x21c217ccec105f1 0x7a355c6ab050a 0x7ac46f4ec1858e)) (q (w 0x258c4b888ad121a 0x18bc6d141eb91ee 0x23c445888e111de 0x225644a88ed11ee) (w 0x22444598251115d 0x32470b88c1117a 0x267a0f5c1eb112a 0x18bc12b830f157a))) (q (q (w 0x224443a88af02ae 0x94606488c1117a 0x13ba44ac68b1bcd 0x1aac456c2411712) (w 0x25640f5849c8d57 0x311c5c885a70d56 0xf1453182f90676 0xf1c1c0802905ea)) (q (w 0xdfc2e185cf0b92 0x22b20f5c8951bce 0x944475449d84fe 0x1274128c959161e) (w 0x7ac38b85730232 0xf1453182f90676 0xf1c1c0802905ea 0xdfc2e185cf0b92)))) (q (q (q (w 0x225471488951bce 0xbe46f3837f0b9e 0xbe606488ba83d7 0x12764ac837f91d6) (w 0x7ae6f3868903d5 0x234c355c3091201 0x24041848e38912b 0x6a415d48ad91a6)) (q (w 0x23b61688b4a91c3 0x23c6481830911a9 0x236247bc71916e1 0x80c46949719ad6) (w 0x180c4e48b4a957b 0x22b44ac49c98d66 0x2dc60d28136915b 0x2e26213842b0b49))) (q (q (w 0xc5416a82d30be5 0x101c6bd4d6b862e 0x395a6bdc4e909d6 0x264c36e4da38846) (w 0x215c4f089591bcf 0x326c27388e09c73 0x398419d81eb1cb2 0x38744358e8689cf)) (q (w 0x152471989591caf 0x149c2d385c90b7a 0x255c71c894c9cb3 0x10ac29f85a51c7a) (w 0x39646d18b39084e 0x25362a685271c66 0x25344628d8b1af5 0x37940f5833b0d12))))) (q (q (q (q (w 0x1b2c4ab48c589ce 0x264c36e886910b2 0x149c6ff8e3312b2 0x231427382bd1d86) (w 0x2b14450494d9bca 0x15344a64d8b91a6 0x368e35c8958929b 0x25366f286891299)) (q (w 0x39fc74c8e330d95 0xb941be8e3d12ae 0x35ec1e984071d86 0x231415e894d09d2) (w 0x37940f5833b09ce 0x241451988d683d7 0x1074215867485cb 0x101e6f886cc86fb))) (q (q (w 0xaca273c4a51229 0x96444b48c5837e 0x261e4c3894d84aa 0x29e26bdc50715b5) (w 0x127c3494de588a2 0x38e648a89411bff 0x249272cc4a51225 0x31764a7891518ba)) (q (w 0x28ce4808a3311a5 0x393a73fc2bd03a5 0x37f2727c389091a 0x345c4754e878912) (w 0x15ae335856a9a2f 0x19ae0fc827b06a1 0x381e0f5836d1c0d 0xb9636e863305c9)))) (q (q (q (w 0x24544928da1129d 0x245425388829b43 0x38cc2938e569d33 0x15342d3854912b2) (w 0x381c2de85c9188e 0x240272bce070d12 0x254c4a888bb11da 0x38f46f88b029d87)) (q (w 0x21a441288591c76 0x38cc2d38de710d6 0xdac00589e712b2 0x3b1631589529c77) (w 0x25446f8862b15b5 0x38f44ac895312ae 0x14fc72b8527188e 0x37a4482462b8a9a))) (q (q (w 0x238c41e88e89bd3 0x4c6fb8eb51d6e 0x255c3458e3d1cda 0x5ac0ef8e28907b) (w 0x2c71d883d0b86 0x18ac27441df8b4e 0x7ac1b68e070d12 0x38ba1b6ca6303d7)) (q (w 0x3ae40af462b8b4e 0x17340a482b51c52 0x169c71b854b0706 0xdb400584e30676) (w 0x149407680eb004e 0xdb60f584130c56 0x27845658c2f0db9 0x255c4ac86c910ae)))))) (q (q (q (q (q (w 0x152c7198e3d12aa 0x169c315836d1bde 0x7ac29384f306e2 0x169c728436d96de) (w 0xdb60f5836d0a2e 0x104c271c5c90705 0x77a315c36d03d6 0x10ac27081ad1916)) (q (w 0x149400585cf004e 0xcec29f83810706 0xdb40f585270826 0x15341b686890c56) (w 0xdb6209838283bf 0xe0a0efc54903bd 0x21646f1462b8b86 0x22fc3288904907b))) (q (q (w 0x158473948e392d6 0x2e3461248e996b2 0xf1c62d847e92d7 0x7ac20981df0706) (w 0x2dbe32888ba96b3 0x2d662d38b591c59 0x14640168e791c21 0xbd462d81df1a22)) (q (w 0x104c5ac84e3078a 0x146406043c583d6 0xbd40ef8d1109e2 0x7ac20983810012) (w 0x197c68843c5878a 0x77c19d8b59078a 0xf1c62d8e0e8677 0x77c19d85170706)))) (q (q (q (w 0xcea0efc1eb0826 0x18aa0efc1df0d12 0x77c5ac81eb0826 0x2fc0d285e883bf) (w 0x2f643cc41eb89e2 0x396219dc4f10812 0xac68c43c58942 0x138e1f4800c878f)) (q (w 0x2bca2f4c63315e1 0x12e46ee462b891a 0x2bce28a8e6a95e3 0x2dc25acc1e90569) (w 0x2d625b8c2db1672 0x10242924b598386 0xad42788af301da 0x30be05f89bd0386))) (q (q (w 0xcee05f833b1379 0x326a62dca3b0dbd 0x34541b74d1987da 0x190c33a4d1587de) (w 0x37de2a68d429bdf 0x26f2271c4e31345 0xdbc0064ca99952 0x383e5a28a769c0f)) (q (w 0xaca708c71b06b5 0x264c36f41c5838a 0xee41fc843c9c5f 0x3d404743b7876e) (w 0x9941378874811f 0xb1c10282a481eb 0x23e07f808e887b 0x3fe39887e7076d))))) (q (q (q (q (w 0x36b23f3c0710019 0x143c3a14dad8582 0x30645124e378a22 0x38ee6ba88fa9833) (w 0x395e135826d10e5 0x15a272cc2031005 0x46a735c44f096a 0xb7c36b4e6d81be)) (q (w 0x3ade08c8a549d6b 0x7040994eb98e32 0x70616a8cc08267 0x1dac39280b70079) (w 0x35d429e8924816f 0x3b1e6c88d7c9983 0x74a764c0bf13f1 0x2bcc0eb4ecb828e))) (q (q (w 0x351e6a3802c9d9b 0x1a4a767c0bd09e1 0xfbc4054ed1894a 0xa4c08c835a9da7) (w 0x3b5e25288f89dab 0xcca76cc10917a1 0x3276dc2bf04c2 0x2cc276eccd91096)) (q (w 0x1c02d46b98d72 0x3b7e3cf82349663 0x1d42770c2050eb5 0x15a23a8c1a5028a) (w 0x2502771c5150892 0x2b264a789531592 0x20242894ee592aa 0x12a44414513804a)))) (q (q (q (w 0x25542d38c389013 0x240c13088bc9dcf 0x3ba66ba88b6917b 0x35ce7748d731c75) (w 0x2f4c5e2c6bd1789 0x69c65a4bd38d7a 0x1d063a087ca9c77 0x3042774c4af0d25)) (q (w 0x15c0064435886a 0x3bb6039800c9dd7 0x1baa777cdf11bc5 0x20f44ab4ef18a96) (w 0x3bce30f800c907b 0x255a77ac1170add 0x23aa77bc8591dde 0x23aa77cc9011976))) (q (q (w 0x37944924ea79d4e 0x29dc45d4efb929e 0x8cc3ad4efd9202 0x3bec48a42338b26) (w 0x367e1908d9e9dff 0x3a32360c6c11dc1 0xb843a84ee196ba 0x10f635b843c85c3)) (q (w 0x1d4658887a31a99 0x3c0649782c31185 0x372a781c41709d1 0x1c9c23f4dcb8d6e) (w 0x35662148d588e4f 0x1bca782c3ed103d 0xfb44054da59b4a 0x2e2e2ba8b8a9e0f)))))))))) (q (q (q (q (q (w 0x11ca739c3971ce5 0x15e439483871896 0xf1c27543878aee 0x3c262b08a069897) (w 0x2962785c4b900f1 0x10947034f0d8e0e 0x9844804e078852 0x22ea788c8bb1e1f)) (q (w 0x29ec43b4f1384c2 0x24aa78ac8d1115e 0x249278bc9270c52 0x145c74b4f19935a) (w 0xbfc6e447378e6e 0x82c35b82c11976 0x34862838d209977 0x2d43058cbb00d9))) (q (q (w 0x1ca43b787470ec2 0x14c3ad85790e5a 0x1fb442b82050586 0xb0435b86cd10ba) (w 0x13c2036c03308a2 0x3c2465dc4e91aaa 0x35643754d559d02 0x1a6e247869a9b93)) (q (w 0x3b9c784c6fd1bed 0x14541f184e89e37 0x3c7e70989589e3b 0x11444118bc51a4d) (w 0x2f944ac88eb1c36 0x3b9c2e485a708e2 0x108465d4e1b9e36 0x12dc5038f2188fe)))) (q (q (q (w 0x3b9c70d8925140f 0x3c6c2e58e4c9c37 0x386e7738e1b1e37 0x3b9a791c68b1dcd) (w 0x3c842404f1b9e36 0x24047068d309e43 0x172793cdf11e4b 0x2a42b580710a32)) (q (w 0x7408c84c5014e 0x15ae13f85c90b96 0xa5c08c84c51611 0x17242e5801d1e53) (w 0x18c6318801e9e57 0x6122b5c56b1e55 0x32fc10f8c0d0aee 0x3543f687950ee6))) (q (q (w 0x15ac4808ba904ba 0x81416386311106 0x1144246868b1176 0x245447588a1124a) (w 0x281c51b8e350b96 0x3b9c2e48e1b1e36 0x18c61028ec0830b 0x28dc4ac818512ad)) (q (w 0x6164a78ee71c36 0x37c44928b411539 0x2a764a989511282 0x37c4706853b1249) (w 0x2f6c48a89531282 0x386e3808a589683 0x13a271ac7011a11 0xa92760c3e70a2a))))) (q (q (q (q (w 0x1eb43a1859503b2 0x21ac4348511104a 0x3af457c860b0c12 0x2ea41608d370ca6) (w 0x18bc47586b71202 0x11dc117859483b3 0x8be5188825137e 0xa9679086a91b91)) (q (w 0x21b45a5829d0bd5 0x208c4138859105e 0x3b9a14ec5750afe 0xefc47542a5854a) (w 0x14463178958877f 0x17ae4ab8b4112b1 0x2232329c4170c49 0x1c5c1a946a99e02))) (q (q (w 0x21b67528856905f 0x1272288c51112a5 0x7624dfc1851e46 0xe240ecc9d90a72) (w 0x25644928451091a 0x2be64338953122a 0x13ac27484211c3d 0x3a8c117886a9697)) (q (w 0xc3c246838911a6 0x2564492851108a2 0x23ac433891511a6 0x17ac3518f20845f) (w 0x3b9c4df85cf030a 0x245414e89248bd7 0x25644c9895112a6 0x255c5c888eb1c7a)))) (q (q (q (w 0xed43d886de853b 0x1fb43ea89e11532 0x2b840d8885d10ae 0xe2424684f315e6) (w 0x24544ac89250a22 0x6c6693886711d6 0x281c14e8eb112ae 0x173c0c285a70bd6)) (q (w 0x1b22f5cee7137e 0x2a641da84770aee 0x1fb43ea8a310ee6 0x81429d885d0a62) (w 0x378c22886b70712 0x25044928df11202 0x254c47589151176 0x169c4ab806d97b6))) (w 0x76b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2804229396314603143186),(9,1144037462735388731),(15,11363464594523139940377),(16,8855247873136459685929),(17,66527433515081),(18,224855228514332),(24,1315105519970877477),(28,1342130966160039973),(30,130869245478029966314749971),(31,106663500767381),(36,14056689230934203318292),(38,1540297599323136022),(53,11437373174605322559519),(54,326708294968913791801754893581136480231514),(59,8191327264456335179927),(64,115758226319839991545126937),(69,633893309865705405558735413273),(70,103668635911126749116792840),(71,84628312650745602659000328),(87,8120606745),(91,4828640829800287163985051589694806098150916118),(100,1080956278068961333),(104,14020088499305101877301),(106,126941897095516477280682037),(110,633901773564607949992860713153),(115,65288783471741156182868104),(122,810731503931039785),(123,12765696389844770185242),(125,72846082657525256110481568),(126,7748727257969705503761091743334431),(127,54500619714577705414129178074522304520),(133,12986944728738331893789),(144,554662427010565463056349143190),(145,314474552710824718271183757351),(147,117656267776091),(148,1039908020416364322709259640882),(150,9150548940841559203929),(151,129358678485806842428817443),(153,11476992165),(158,22972025781609006702493714),(160,779216205366214819),(173,3800326546998761340946),(175,16643850296),(185,6490680577825688097965428208623653),(186,1085496718383702182),(187,75263934175139728844816520),(188,13208377722364784074790),(189,9187518980837935972488),(191,12617969311018197213206),(192,11437233557518980341782),(194,76171219015830337924849850),(199,101716705083529),(206,140204713058529),(209,140203236507838),(216,2832533601332246356628637503564212081208918119),(217,140203236450494),(218,1342132618984276011),(219,119859250684011),(220,13577312605488242360365),(224,1711436586065240093),(225,104466155413658),(226,1067457577909444781),(227,594281343638898664397738393736),(234,14093884496544566485039),(235,8670969634721742938284),(236,17540093790158512424401037094557198381982415396934),(238,37782289566727783408115737),(239,129758010237125),(240,945879886451073128450752921647),(244,999919526484476058),(245,549711574064342531236320092331),(248,15532581899011788906521),(279,42207857174374745333729629898361593906),(281,68628656687123194694084257069186605079),(296,628946083992490100903961231512),(307,819738703185780789),(312,1764723158218520291320311362822164),(334,5152356033651507408390973000466535),(338,9408888938365537935546),(353,1531274456679751705),(354,77380144799410672119652512),(356,1711436585461309485),(357,960756323050554002803826057260),(363,22971952030670855738851356),(368,77682376290324982141395107),(370,945856919258847435093476958302),(371,139101912670395),(372,112163139592373),(377,1135012671898730676),(378,1663173),(379,9298154414233064259756),(380,1080962877890748475),(396,309507981736482249234144673822),(410,96718677547956825762471968),(412,96717644530287597978984473),(413,579423041849062757504434585747),(417,68010268680583499793031353),(433,72846340934460285912662152),(434,3763473600595984924690),(435,26296645604057327105024025),(438,14832697541),(442,1531277205727256601),(446,1153054011597512880),(447,1080966177231274111),(451,56826586153133057045331033298347212818),(468,106389051217826614434390085),(469,75264524574546076341141640),(470,215423631945725654379578728470),(473,12654934865557425012774),(474,343044507422535618120618689451434909163610),(475,6815701749346492776277506374811656),(477,812120101089506725772176728089),(479,58035302350045119886794855),(480,999917328803635350),(482,123158725075033),(483,138553499295917),(490,14757683507487614107671),(491,2109625644049796111800783471951894),(494,7343049353824129308331786556162090),(496,1071978770863800515),(501,111613517856939),(505,3772837700608840769767150744698905),(509,1531272257656725581),(510,32946217245302501107204124),(514,8560212598639050645640),(515,1711491012092706876),(536,106390084249006641569701961),(537,138554371817629),(538,3925396679996650583682331155767909373641457688),(540,65969227092849154427492348360124604450),(542,11585118262331840045098),(554,26374463522),(559,218259165700130),(560,130306960498860),(561,15532428756830967447572),(573,29319919527919613047644185),(590,1144046259231162536),(597,66528037576777),(599,123155503849561),(601,1715938534814793778),(618,1148554809076883643),(622,104576695632173038821785626),(623,57491585504429490480528430515842564114),(624,1062978719642788059),(625,1148538865956700306),(627,13422764121),(636,104575662488404121520398365),(640,12581116359116990382112),(641,1139543212849717450),(642,1148547113099509926),(645,15827743316089871400992),(648,139654083764327),(649,37480242601799905119141916),(655,139103322218668),(656,1085497268139253936),(669,279805582297442758076517769289),(681,309514329740872988887852949536),(684,314473646274705433077383561248),(690,633898146602654643770208157857),(691,42373970128833275217520054937903595656),(693,41377110006468055172384471738987479193),(703,13208377722364716834889),(708,129660504256473110766084121),(752,999917328266616985),(756,21103664908435791838282698514500304966),(757,628949710880827589610196910183),(761,342298863400632348),(779,139104127639708),(780,77380587593332631719747760),(782,138554573168874),(783,1071985916682657955),(789,272378244514564324466885279817),(792,11363757331797655232537),(795,7748194942241286634894014892326942),(808,14020097521897586565173),(809,1135039063399309484),(810,93696436785893249061896230),(813,106389641527147773230243913),(814,427441510614226947383157761527430594650130),(815,1148554809278423230),(821,72844901930781155238682784),(822,999917878961954978),(835,1927607717301207090),(845,66527433515064),(852,102767992790125915969388636),(853,105561639608375),(860,1720444883825385566),(864,15237492543925791449141),(869,14020606488581078204476),(871,14020088505352482988085),(877,1531272257656561693),(890,1148557009912447198),(900,968380584794800279),(901,1540282755513507910),(912,100067638714425),(914,213859441066002),(915,999917328064782440),(916,216058464321554),(917,216059135492124),(918,218257487577106),(919,220457182003228),(920,27447902238),(921,302091525688104047968703103017),(922,14020088513050473570349),(923,1148557008301703387),(924,4612122903328927924249),(925,3547457),(926,12654903335411828588576),(927,1531290399934177300),(928,2662665),(929,213310356422684),(930,314473646274547786197221392422),(931,217708402933788),(932,1720444883153936415),(933,222656205258780),(934,96717644530287048760139807),(935,26105724958),(936,255045269468908817517598138409),(937,26575487006),(938,869299194237984938),(939,1616859343012642866),(940,72844901930781155104465056),(941,1860053722890649650),(945,1992455542037775835154),(946,3449113),(947,3514649),(948,3547417),(949,3186971),(950,3219739),(953,1896082519909613618),(955,74962256325246107747139752),(956,3514711),(957,3252517),(959,3252519),(960,3449129),(961,1711436584052072507),(962,3547433),(963,3186987),(964,1139516821349032106),(965,4259959620605676836575634327325539451248533532),(969,3416373),(970,3449141),(972,8633923006041897058458),(973,3547445),(974,11474167581912007639088),(976,3449143),(977,2941239),(979,3547447),(980,11437553315291949621270),(981,3383611),(982,3416379),(985,93997192577841550112251929),(986,66527433400376),(987,2361467000100808409118),(988,1139516821147672730),(992,1044962120432017571),(993,3383643),(995,66525352886313),(996,3252549),(998,102762347536949624007352373),(999,3252551),(1002,3449161),(1003,3481929),(1004,3514697),(1005,3187019),(1006,3219787),(1007,215512802385979),(1008,114859537981652103437107245),(1011,873798943896707223),(1013,29319919527919613718732829),(1014,3449173),(1015,27808503854852064005210137),(1017,1967626492090138552566260229922841),(1019,66528037232681),(1021,3514715),(1023,1906764406487333368679663697018905),(1024,3416411),(1025,1878068121400131634),(1027,3219821),(1028,10201538649),(1029,130857655943341),(1030,66526963490869),(1035,3514721),(1036,1058466322244468931),(1037,136901613240344),(1038,66528037240873),(1039,9298240007917838893258),(1040,3383655),(1042,3449191),(1043,3481959),(1046,3383659),(1047,75263934175143029728805040),(1048,3481963),(1049,9371765743541136859193),(1050,4132561623149539852316),(1052,1711466822836650043),(1053,11363487116369768890393),(1054,1878139595965022300),(1056,3023201),(1057,11437373172956055117849),(1058,1071986469458288813),(1059,1080994768224657576),(1060,119859250700411),(1061,968378385838825619),(1062,8043600154838470156311),(1063,119855156830301),(1064,131957099831405),(1065,136347026006057),(1066,12654718666383810674710),(1068,3416445),(1069,304561662667983292341269348374),(1074,128654404575399),(1075,139650460000379),(1078,1716011108488626286),(1080,633893310309008307953239031960),(1098,105565331120191),(1110,76775423657688928290668648),(1118,8486367063999016386617),(1122,855787295844212909),(1123,7084387493899240202298),(1136,1058450378587398298),(1137,940911205280375554464889520220),(1139,864791194214801465),(1140,77077323030681707787894974),(1142,114852565098909483112341557),(1144,8486367065098930667583),(1147,5030634336814818517032617540911297),(1177,123159933067357),(1187,8855446054064213532768),(1190,864783495552507959),(1205,9371810782839703068731),(1208,9372026958920352137279),(1212,136354475982937),(1213,123159664599129),(1214,131956831363177),(1215,136355549855849),(1216,864791196093849657),(1217,1117015867253129305),(1218,6715371514092491055158),(1219,864791195288543289),(1220,66528037625944),(1221,1117015867252482104),(1222,66528037625912),(1223,972895730301067417),(1224,13208765030283403345958),(1225,1080992568865448047),(1226,26307051550),(1227,1711436586065690701),(1228,120409812402371),(1229,1040453574210543817),(1230,14020088513050138124341),(1231,1720444884026351671),(1232,7121289991998452179101),(1233,140202498285770),(1234,3383607),(1235,185272138743826),(1236,2804202360970796040210),(1237,1062978719374139562),(1238,8120885304),(1239,3121521),(1240,139103053766828),(1241,3137877),(1242,76473450290568017609162921),(1243,2804229396314603241502),(1244,7748737179928536761279703933476946),(1245,93694961032856553415655449),(1246,999920078253678739),(1248,1148557009375576286),(1249,140204713058526),(1250,1067474072664383642),(1251,1148554810352320734),(1252,37783101322572609528234026),(1253,1085496718316355754),(1254,1071985917487964323),(1255,49483057004613),(1256,11363757331797856657444),(1257,21944975390),(1258,1040449724912836774),(1259,93694149362605961423241238),(1260,2576168111189302633407583976308809),(1261,130857387516070),(1262,14020363234275937181756),(1263,1148538315932745878),(1264,3383679),(1265,3416405),(1266,3481969),(1267,75264413970655471931408546),(1268,240188175940733168609361428505),(1269,139101912703165),(1270,77380144655277889710006432),(1271,869299193969549462),(1272,8438017250200515007395096481423410),(1273,14093884496543493087294),(1274,1148524020402397338),(1275,1153061708514517182),(1276,129207314866330),(1277,1391679361644118066),(1278,841875396936711503621231673412),(1279,77380144655278989221634208),(1280,1720444882952609847),(1281,13208440772759499882534),(1282,139104396091548),(1283,9187491980684004352186),(1284,1013431976379097238),(1285,3578961118364252413977),(1286,3137889),(1287,1148548761762881719),(1288,1071984270166909129),(1289,140754603008222),(1290,1148544913472413879),(1291,14093884496543493054526),(1292,1148521271623344282),(1293,1071984270166646953),(1294,869297544769233046),(1295,3121493),(1296,1148524020133961878),(1297,1391681012522254396),(1298,94905289075240060961857562),(1299,77380144655277889508679840),(1300,77380144655278989020307616),(1301,108202919607636519910301769),(1302,3383639),(1303,28413151358217949631004692),(1304,3449175),(1305,14094177263506634522718),(1306,115457101795684295102701623),(1307,1148554810352296158),(1308,3137917),(1309,1724947384947802204),(1310,101167350997015),(1311,130857454854183),(1312,132506722296006),(1313,999917878962102422),(1314,1013428127148728473),(1315,972895730502394009),(1316,66526359593015),(1317,14093884482799194873911),(1318,66526359593013),(1319,309521886043610281603397730324),(1320,1148550411634417830),(1321,130857454854345),(1322,77380144799411770624311449),(1323,68010047216050380687458440),(1324,1153061707239137463),(1325,9445881516150991954096),(1326,1153054011328913584),(1327,9187564034978299257016),(1328,131954818482281),(1329,14832672962),(1330,136904298930262),(1331,136903761068118),(1332,1067481769648562348),(1333,132506722296023),(1334,140754602934471),(1335,9335065933273479258269),(1336,1148544911525994665),(1337,70126220762173494508462216),(1338,70126220802705891154796680),(1339,14020088513049064382517),(1340,103366958029716727928602697),(1341,12544222869869388275737),(1342,123709555400905),(1343,66526359494681),(1344,72846304040963891955007624),(1345,1071983718397690025),(1346,38386789383549437392363545),(1347,1751948089373245458),(1348,77378373745326066475860128),(1349,108203546810446375008264233),(1350,108202698242201286250930214),(1351,111225344855152483302449200),(1352,111225344864161882050404425),(1353,7748509418305486816070044488818798),(1354,13208440772759567261766),(1355,1071983718196240547),(1356,1531274456747139092),(1357,1121496923871953046),(1358,8855491120853054120061),(1359,12986944727639021772880),(1360,1531274456747139140),(1361,8892393620597372223599),(1362,111225344864161882050142249),(1363,314464276250909056229360156710),(1364,12617996332616565317657),(1365,106389051217826615440973849),(1366,66526963572761),(1367,302086991736597595949030228018),(1368,115459500160690985425125470),(1369,8120705049),(1370,65289927183393321821347976),(1371,66527433236505),(1372,3137895),(1373,3137847),(1374,12214247475),(1375,38388006868658302893932597),(1376,106389641527148872808980553),(1377,12987016787982040137801),(1378,108202919607636519910039593),(1379,12986944728738600329241),(1380,131956832206969),(1381,8121024609),(1382,140754602672239),(1383,11363487116369903132708),(1384,66528037503049),(1385,13208377722364784074822),(1386,3121505),(1387,309521885637935054162676383776),(1388,1715941285204705374),(1389,4686036005156035477596),(1390,1724947384947671100),(1391,115759333264081156944863273),(1392,1711436584052023349),(1393,1711436585461702748),(1394,14130642861308592717856),(1395,871541525538764336792886386759),(1396,571716916287133607412077311224781967130677),(1397,8120770616),(1398,1013431976378949785),(1399,13245158609524925972502),(1400,72846082666531905810735257),(1401,123709890977964),(1402,8523395679381676802200),(1403,1720444884026744894),(1404,5152326315231292182020089499680871),(1405,631424684523288057319761051863),(1406,1153061708111864030),(1407,37783101309053563638005828),(1408,111225344855152482161532969),(1409,1711437685778645084),(1410,14093884498193632993367),(1411,856682920299884818091206869026),(1412,65289890294415920855195784),(1413,11363464597822077575204),(1414,631425591512845717163984273595),(1415,102266796671027),(1416,11437445232199628939305),(1417,1531277205794644036),(1418,111225787599529900138831945),(1419,103366367679854926216224793),(1420,14093884496542821703711),(1421,126941823295046977894154269),(1422,66527366414409),(1423,1040435979809480854),(1424,8634085152667758051421),(1425,14094177263506634424379),(1426,1040435979876753577),(1427,309521886228302930912586727472),(1428,72846562326919315621159088),(1429,123156108107928),(1430,1148548761561784510),(1431,1058450378654703779),(1432,89620667891861),(1433,70125667467947571225632921),(1434,8560118009301034106919),(1435,1711436585126076507),(1436,855787295844130979),(1437,60755311598650549368701076),(1438,12080996517),(1439,12080865429),(1440,72543814282103052305408103),(1441,77379997207428838781845688),(1442,3121495),(1443,232759326963731764562383650841),(1444,9445818464106941358256),(1445,9187478468785610612918),(1446,1711436585461702716),(1447,12618144953603694714950),(1448,11363613216609780801565),(1449,11843372712351337291829),(1450,14093884496543492792351),(1451,14020088513049399828509),(1452,999919526551707802),(1453,130307832766626),(1454,132507057873052),(1455,9445602264933326889115),(1456,16040779926),(1457,65289410679062857581273236),(1458,70125667467947571359850649),(1459,129758144553179),(1460,1153054011597586608),(1461,1153054011329077424),(1462,77378373745326615895974041),(1463,14020336213779563642945),(1464,7121298999197035692195),(1465,14020088513048997273653),(1466,126456052375717),(1467,65289410679062857581273238),(1468,9298082356639026282652),(1469,9298167940975066325172),(1470,1896082520513470514),(1471,131954281685163),(1472,1053941830084010149),(1473,1720444885033402430),(1474,14020097521898660306997),(1475,544988887064780853),(1476,15503974566),(1477,109412288189644064143761482),(1478,864791192536604731),(1479,128657491206267),(1480,138554170097787),(1481,1085498367583789254),(1482,129207583064226),(1483,1085498367852232860),(1484,8892402629444485013660),(1485,819747501359702073),(1486,34155733437280435375947804),(1487,279803768318201326599965736985),(1488,1044957723593613448),(1489,9150593986731625611357),(1490,11437553315291949621286),(1491,1144037465285902431),(1492,105565599555647),(1493,94905178138070439944429594),(1494,12617996334815991488534),(1495,15385134055459090219058),(1496,123709555400902),(1497,2361390425161636970517),(1498,123159933796447),(1499,1720444882952659003),(1500,1040449724778561682),(1501,22971951954095916701679640),(1502,38387896219721258527866930),(1503,1148550411634155686),(1504,2039932),(1505,155585324793874),(1506,15385156568508015271989),(1507,14362091609),(1508,15034138713),(1509,948298945909191276010557317170),(1510,1531292598890332180),(1511,27505866598602031528951835),(1512,4685815302932482326556),(1513,38387453497865138430500917),(1514,1139534415615500477),(1515,96718234826099056934559785),(1516,112162871140533),(1517,123159665246297),(1518,1720444884227678255),(1519,1711436584052285500),(1520,968378385838825625),(1521,208915598630972),(1522,15705358435),(1523,15385134050510482464818),(1524,999917878961954969),(1525,109962438058089),(1526,119855291048031),(1527,106389641527148872808865817),(1528,15385147566257972330546),(1529,2072696),(1530,3948049113428003110930),(1531,1015928),(1532,8120967224),(1533,136901614297225),(1534,11363739317399145783337),(1535,1148550412104114359),(1536,2535603291982257610035910807035945),(1537,1085496718383702214),(1538,3800475171834248282130),(1539,131956831412335),(1540,1013430327111508121),(1541,2804103279580172009500),(1542,1387141124581662749),(1543,968380035307593881),(1544,1540282755513507862),(1545,131957099847791),(1546,115461271246285942704291899),(1547,1535794549719973938),(1548,6369226327423067537687409299251253),(1549,1044953322190848072),(1550,1531274456746860563),(1551,1040449724912705686),(1552,1040449724912951449),(1553,227807566806545208016269361172),(1554,9371810782839703584831),(1555,139652339056723),(1556,8191322751511396016295),(1557,1121516718168400025),(1558,102266125508775),(1559,9298158932676165722259),(1560,1540300898059345942),(1561,1085498367583903945),(1562,1720444884831445023),(1563,1121518367435841689),(1564,991336),(1565,140203504918718),(1566,1062978719374074029),(1567,3894668340097589801419176245870634),(1568,66526963753016),(1569,115154685747236362636640330),(1570,77380144848956864553558189),(1571,129758144463067),(1572,218259971137554),(1573,9298167941526633947290),(1574,2361390425161637003288),(1575,1715941285204574270),(1576,84630378686081857726087176),(1577,38388006895682099480059957),(1578,12618009845614873600022),(1579,58487999441028388546216474327577231384),(1580,92367097372725),(1581,38388007008282538612064318),(1582,69521130735094477817208926),(1583,96718751551107552183230505),(1584,1121523315708190921),(1585,106392851332676941710590039),(1586,1711436584387567669),(1587,309514329740872988889262284853),(1588,1720444882751512638),(1589,12544348973406592868377),(1590,9445818464107210014945),(1591,12617996333166656790595),(1592,14056689230934203318297),(1593,12618144953603694714902),(1594,1720444883825385534),(1595,103366958043229176145305673),(1596,1085498367583641769),(1597,1153061708111863998),(1598,1121528812863496361),(1599,9187564039926101582008),(1600,1040437629345521833),(1601,106390158035981836896362576),(1602,123160134688920),(1603,103916332343442),(1604,1720444884026613847),(1605,995399983804268701),(1606,11437274093764252966950),(1607,72846082657525255842046112),(1608,77380144848956864553558185),(1609,1148557008704299201),(1610,479138343779741987957084058753565821599774),(1611,127008694264009),(1612,119857573224594),(1613,1062978718233223331),(1614,8486331036854419472534),(1615,77380144857966264442167465),(1616,7010609527556127654055),(1617,2474696634190365848155684715511833),(1618,1878069771674411100),(1619,4612194984016065863753),(1620,120960977428627),(1621,1711436585461702753),(1622,584364524697841972512619298978),(1623,13245334270802993619031),(1624,1711436586065690721),(1625,1765472632016830536),(1626,986391685037899923),(1627,1058467972988494019),(1628,38388006850631809085382681),(1629,999919527357005975),(1630,130857655181387),(1631,12544348968459931590729),(1632,1013432526402691176),(1633,103367843513966311968006217),(1634,1724930340235698198),(1635,6641602579141110317219),(1636,348489191548201950221914901586512551051352),(1637,13691838661),(1638,1711437685778645089),(1639,38388007008282537538076732),(1640,9482775010892729237686),(1641,1153061708312879291),(1642,1148550411902787771),(1643,98966986522773),(1644,855785096552456355),(1645,1071986469458370723),(1646,11437553318590417379366),(1647,1711436585125765173),(1648,11363464595622852968473),(1649,37782916625420250870333460),(1650,968374537346662553),(1651,1148520721666203814),(1652,106390158162085375443140688),(1653,1531292599292977220),(1654,945844527437150500862756339806),(1655,2793753),(1656,117658147291287),(1657,100065961246871),(1658,72845197051658138817970329),(1659,70125113957525223174865049),(1660,1153061707440652503),(1661,96718677692073663307112473),(1662,140204444491991),(1663,1080994766009639021),(1664,8633639238578811445321),(1665,8560262138234951712904),(1666,122060287959241),(1667,77380439803184168842821785),(1668,140754603040990),(1669,140754603040983),(1670,130857655943211),(1671,302091525688108563115014668338),(1672,1135030266299637957),(1673,1135030266299637969),(1674,1062978719374147779),(1675,105565599031351),(1676,1062978719374074019),(1677,999919527357005970),(1678,819747495520706613),(1679,37783433354953788840624178),(1680,37783433354953789176209458),(1681,77078208559968388015382729),(1682,12483272827),(1683,2039860),(1684,75264524615078472987492548),(1685,616566985905035822787636830344),(1686,77380440019376194692128961),(1687,1022576860346006886967331766302),(1688,4686035996358868475963),(1689,1121520017173307590),(1690,70126220762172394527023240),(1691,4686036005156035239995),(1692,105564995936424),(1693,9187528011130492125392),(1694,633901773564607956040913002689),(1695,77380144655277889710039200),(1696,77380144848943669944123561),(1697,140754603090142),(1698,77077323035183657678020761),(1699,8080592741425252499626),(1700,1711437685778645083),(1701,1121527164602491046),(1702,108202661326181395658629161),(1703,8707921659766498492578),(1704,139654889947259),(1705,100065759912085),(1706,77681785944992622002651322),(1707,77077212341207866380173498),(1708,9408915959963302158522),(1709,1117024664419246168),(1710,131956831363160),(1711,126458400809073),(1712,15571148966),(1713,8191322753161133211794),(1714,75264155603631956639121576),(1715,1067454278904684692),(1716,66527433334839),(1717,38388006801091114075349045),(1718,8121098313),(1719,140754602672223),(1720,103915929772194),(1721,64684615709821426278924391),(1722,8121024599),(1723,1148545463832092838),(1724,132506654941350),(1725,4686036005156035502174),(1726,8670956115124821655739),(1727,64684652612343161768583254),(1728,983092),(1729,32946032777861764011687964),(1730,1117015867520909405),(1731,126455112474729),(1732,132506990764234),(1733,108205576227017358930927714),(1734,7896071247043240837177),(1735,869297544769233062),(1736,112163139592379),(1737,140754603065569),(1738,131407210668198),(1739,8265010643665958477976),(1740,8781708636061336690855),(1741,4686036011202611175489),(1742,1040432681274646678),(1743,1153061708514156727),(1744,569517102981871431635182485554),(1745,17046659179),(1746,631425591512845717163984273591),(1747,1878069771338784859),(1748,72544109330920246581969032),(1749,1040432131384615062),(1750,2535603291982257610035910807085097),(1751,1040435979809628329),(1752,161083554103324),(1753,9445818464106941120593),(1754,77380144857964063808290984),(1755,999917328065290387),(1756,132506654793897),(1757,869298094726373530),(1758,132506654916774),(1759,109961364316249),(1760,1148536115768516755),(1761,140204713033953),(1762,1148544912062750886),(1763,77380661308245835431469209),(1764,9445881505704759189690),(1765,4612172441275964235802),(1766,8781690619464139595927),(1767,819738698689454101),(1768,8560226110537645736072),(1769,127008492945623),(1770,6936804533563641110676),(1771,12618117935304666701894),(1772,12544767872495180775492),(1773,4464575984982741655577),(1774,72846082666532455566549145),(1775,117659959255191),(1776,8892402629446632571036),(1777,1711473424000327772),(1778,12618036868861905264713),(1779,115461271264321231934931038),(1780,886437612311621326649788203072),(1781,114856217869494649596248117),(1782,72543445194081598597414971),(1783,9445881516151260446896),(1784,15033409629),(1785,123159664853081),(1786,1753171),(1787,140754603090139),(1788,123153825914967),(1789,139653010866271),(1790,16643850328),(1791,66527433597001),(1792,105565331071080),(1793,123159664599144),(1794,14362288232),(1795,131404794183826),(1796,16644907096),(1797,9372063005311704694879),(1798,123159664648287),(1799,12655029451594557562933),(1800,42208100647482002485378846088077115552),(1801,128658296529007),(1802,139653681225851),(1803,864790092890742843),(1804,138554169614459),(1805,1148554809076883639),(1806,127248076626611792170180712),(1807,9187478466035421986971),(1808,963880279540965462),(1809,1148538865957027994),(1810,886437612311621326649788104756),(1811,12483518613),(1812,1144037463138140328),(1813,16643727447),(1814,16644751464),(1815,115461271264321231934931006),(1816,72846562344933714600403120),(1817,139654890078331),(1818,1148554809949536449),(1819,213313645158444),(1820,123158725075048),(1821,8670956106328527184019),(1822,138554573144173),(1823,12080078899),(1824,105564391481393),(1825,71333560125763489681973411),(1826,105565196886077),(1827,14131070750554407780460),(1828,15033376872),(1829,15033376857),(1830,1144051209583673512),(1831,33249297426094277889024073),(1832,16644833384),(1833,117661166936168),(1834,986394983572717723),(1835,756688308402659385),(1836,15385134050509878386741),(1837,16912228445),(1838,1616862092395864126),(1839,100065759666233),(1840,129207516233947),(1841,117657945710681),(1842,8670969635271498817722),(1843,886441239310459122617369034876),(1844,114856808354486429422420020),(1845,77380144799411771899830473),(1846,105563922063512),(1847,945858734049547451274579886174),(1848,999919527558463685),(1849,1148538315999994057),(1850,767598994579597709721581092926),(1851,1153061707037999319),(1852,1062978718233223341),(1853,100067638714472),(1854,8855301915235832389696),(1855,8707655931444491223101),(1856,1013430877136019658),(1857,9297996782744386895935),(1858,8781663609412388470982),(1859,16644776040),(1860,136354475475033),(1861,963862687355043905),(1862,132506990764251),(1863,94905288791508336031121434),(1864,9408961004756608204985),(1865,864793395117137981),(1866,1013430327178879174),(1867,131406539489499),(1868,13423018073),(1869,114856808138313647308800092),(1870,1711470121371533372),(1871,15637356632),(1872,7084387463658375430199),(1873,1720477324451766382),(1875,15704998011),(1876,633893007081312119729128022171),(1877,114856217968607376704192565),(1878,7084387462558729584693),(1879,136353804386393),(1880,129207717560539),(1881,106663500800151),(1882,9445872506202152771771),(1883,77380144799411770624581785),(1884,8892344075503443386521),(1885,114855037250882571191926876),(1886,4686036005154961498171),(1887,14020669512587582079036),(1888,1058469622390153421),(1889,114856808354493030183444602),(1890,131949919068267),(1891,8670956115125022998715),(1892,1058466323385245843),(1893,71333560148283137287602345),(1894,8670983146620136677548),(1895,999919527357014173),(1896,8121024585),(1897,1071985918628880557),(1898,77379554359467530467483801),(1899,900825486711267392),(1900,314466089233801103000786444313),(1901,96718529974004236287385648),(1902,7932973754488771240105),(1903,15347970323293260890150),(1904,132506923524252),(1905,77379554490088964776108233),(1906,136355549855968),(1907,2031849),(1908,123155503849576),(1909,873797844385079445),(1910,968380583385440407),(1911,1711491016589525117),(1912,1153061708313092311),(1913,8781708631663558746258),(1914,77379554490089513994952861),(1915,1878139598112555194),(1916,1711473424000327788),(1917,12618608891985681645641),(1918,14020390286112150470748),(1919,12618608891992795234392),(1921,1067475172176011466),(1922,9298240007917839016140),(1923,130857656082605),(1924,140204444623067),(1925,8302012232498152661138),(1926,1148541614937350327),(1927,105561236906037),(1928,105565196853305),(1929,98964167204921),(1930,841866933275382580497449893942),(1931,8855473100950074122326),(1932,14362288184),(1934,123709958086861),(1935,139653682085999),(1936,999919528296767674),(1937,1908917),(1938,67707741969643737304498235),(1939,8265105220903776526395),(1940,75263934269720270768119944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f5c3a68301070d 0x28c439d804b0603 0x217443187731846 0x814245845104ba) (w 0x24046f18e170d6e 0x22ec4a089251be2 0x173c4a988eb1142 0x34121c3c3b512ae)) (q (w 0x19244a843b58976 0xe2410284511a1e 0x245445d89250d6e 0x14c64ab895311d6) (w 0x1adc6d68d0910a1 0x254c47588a11202 0x173c4ab86270b4e 0xe1c37f86eb0a62))) (q (q (w 0x169c2698e1b054a 0x17ac7738f23030a 0x1b4191865e870f 0x114468789511c6a) (w 0x245449286b70712 0x169c269895311d6 0x3c8c58785eb1dce 0x1d364ab8185070e)) (q (w 0x1ccc4a88e35077d 0x2284469892508a2 0x2c3c47586b712a6 0x1d344ab8ee70b9e) (w 0x3c8c1c385eb030a 0x28aa0c2c5eb054a 0x1e7464642a58eae 0x92c1318876870f)))) (q (q (q (w 0x6160c2894e8bd7 0x282a3a6c0c912b1 0x25644a08883060a 0x1d5e48088eb1176) (w 0x6123cec42509e1 0x22820c2cee70d12 0x26fe48a87b18b66 0x19e2505cb3f0141)) (q (w 0x3a41ad4bd7881e 0x105c5eb4c2381da 0x2f5c611852497af 0x308e14a8e2897af) (w 0x3a964ab8f2512b1 0x7e47264f0191d6 0x1a2c0c28c2317ae 0x39362798f009847))) (q (q (w 0x1d5a78dca1f18d5 0x1a2c7268f23897e 0x4c14c87569c9b 0x39340c286af11d6) (w 0x3a923abcc230d16 0x81439c4c2389e6 0x1d5c38a8c229c9b 0x1a7c7904c2391d6)) (q (w 0x16a3abc7571846 0x2972020c04101c2 0x1c54475801303f2 0x6143ab868b09d2) (w 0x3863138b0480b7 0x255c02d85071e01 0x16c7918f208eaf 0x27c202dc7570d16))))) (q (q (q (q (w 0x16c4a047578492 0x14423180d480b7 0x1dcc06a446384be 0x38340408b049847) (w 0x141c28889251106 0x344c1e840819be6 0x3a9626380171a22 0x2064ac8b410102)) (q (w 0x15740dc83771db1 0x16ac02886df08de 0x27944f08817086e 0x220c74c88bb0fda) (w 0x217c42b8861122a 0x254c317883910ba 0x23ac4338c37076a 0x3c820dcc05b0a0e))) (q (q (w 0x9346384377897e 0x23644448e9b058e 0x20e2444cb0f1182 0x6e4444862f10da) (w 0x256402d88eb0a0e 0x38a40c2808106ee 0x253c4ab805b0d16 0x206784805b9282)) (q (w 0x3aec42e8df50ee5 0x38fc47541b98a0e 0x16ac48a41b98372 0x254c2698ea500da) (w 0x228412e830080db 0x122c4418c1d00da 0x254c47589250e72 0x1a0434188bb1202)))) (q (q (q (w 0x1fb4518873b0372 0x141c75d885d10c6 0x253c6928081030a 0x3934441406d9282) (w 0x250447589011176 0x1a2c0368f21097e 0x2ac3ce406d92ae 0xbf437587ab144a)) (q (w 0x1adc3808d270dde 0x215c6f88e9c8103 0x1b469382c70102 0x16e4ab88eb00b6) (w 0x1b6124824d10f1 0x118a040c7131bed 0x24044418959060a 0x349c102868b1c2e))) (q (q (w 0x1c4c35784c50102 0x1592040c05b030a 0x35c40a6835b039e 0x7e40cb81990262) (w 0xedc2bc89a68373 0xeb43eb875b00c6 0x98c3cb879106e6 0x16cc008801f06ce)) (q (w 0x245445084510712 0x12243278a671106 0x349c16382050d6e 0x154434581b9129e) (w 0x20426284c10036 0x16c0c287130d5e 0x3a408d408191d6 0x113c180c5710ad2)))))) (q (q (q (q (q (w 0x27c69543678e26 0x1c4c2278a550ad2 0xe243d989ba86ef 0x130426289151106) (w 0xe241b38914876f 0x26ec3d2877908ee 0xedc441849100ce 0x1596123892508a2)) (q (w 0x3545f28a3712b1 0x2c441c487a10ea2 0xddc45d88a1122a 0xedc2b282910532) (w 0x249417f820b08a2 0x91c0c2890111a6 0x23ac4a7805b0102 0x25645d48462876f))) (q (q (w 0x1e443ad8be5146e 0x22842288205003e 0x240440d89251176 0x385c35b82830456) (w 0x23ac04083b704f2 0xeb21dbc05b140e 0x220c48a8067058e 0x23ac46989251176)) (q (w 0xa2c14b8a07161e 0x91c1db827f1a5a 0x20602d87130102 0xede1c2842f0791) (w 0x9e614182790939 0x1596160820508c5 0x2be434585310dd5 0x1e8457445318102)))) (q (q (q (w 0xa3c44188bb1376 0xefc1058d170532 0x240447586b711a6 0x1e54574428f848e) (w 0x197c102801f05fa 0x9e440d88bb1142 0xa3c115868b0506 0x16c0c286af048e)) (q (w 0x2044a986b7129e 0x9e647589010582 0x13cc3d68c191a4d 0x2ea436f8ebd10d2) (w 0x9e437f89590a22 0x240404086b700b6 0x256213cc94f11d6 0xe2429886ff03b2))) (q (q (w 0x122426089150b56 0x249435b845104f2 0x16c4a7895311d6 0x110c1a141d98102) (w 0x1c5c26086af0cbe 0x131414b86ae84f3 0xa5417c428f8e2e 0x9e435789590516)) (q (w 0x254213cc7170982 0x82c1178d0f1c6a 0x114447586b711a6 0x24541c489530b56) (w 0x6c4758422f924a 0x16ac1178e1b053a 0x254c4758279122a 0x16c0c281d9129e))))) (q (q (q (q (w 0x1bfc53641b18102 0x3ac442841d99a66 0x144475e8d3709e6 0x23ac4a7890112b2) (w 0x16c0d881d90102 0x9fc14a8250845f 0x1c5c147868b0d5e 0x6c425b81d9045e)) (q (w 0x16e02d81850102 0x1304357837706cd 0x16c4ab40818e26 0x6c619186f280b7) (w 0x1b6036825310e9 0x1aba117c3050ac9 0x39b427642518532 0x131412842798ade))) (q (q (w 0x14412682708517 0x278c65f874284e3 0x15e43fa87fd016e 0x2c5c16982d50aee) (w 0xe241d682a50a72 0x18bc22885ab13b2 0x2de033824d0922 0xb0a14ec3ff0a25)) (q (w 0xd0e57082c3943e 0x22621b3c45d150d 0x229a1bbc91b0b5a 0xdde1bb85b30b56) (w 0x16a1d6c421090d 0x3a4276405b8d12 0x1840508567023e 0xf2c1c2842108ee)))) (q (q (q (w 0x11762598eba877f 0x155a289c52f0d71 0xa4c67b4531820e 0x1adc2598ae08acb) (w 0x11822b3c2050a0e 0x1a44096446183a2 0x76629e81d8825b 0x25aa036c32b00d9)) (q (w 0x113c69445b38536 0x1d4625e8a468d07 0x371a3cbc49318ed 0x1adc512479d8a8a) (w 0x1f5e7328cb68f67 0x379241cc2051d1d 0x115c01e486d891a 0x115e10189d6807b))) (q (q (w 0x34f2444c20519c5 0x152c6ab48c18e32 0x269e27a8a9e92d7 0x13724ddccfd1a45) (w 0x1aec4f944dd8d6a 0x27662588dda93af 0x1faa010c2150041 0x123c6bf47eb8a12)) (q (w 0x281e67e8afa93e7 0x372512c7151a59 0x1acc47640dd8e32 0x14ee24f853a91db) (w 0x30fa51bc68d1175 0x1adc6d64a47840a 0xe1e1248386950f 0x6e2549c6d91525))))))) (q (q (q (q (q (q (w 0x1adc16541b98e32 0x2a7e35d8d2e8597 0x364a21ac48b0869 0x131c1284ae98dfe) (w 0xb8c4d04af98b9e 0xf6104803c85c7 0x9c2104c45309b9 0x1aec5de42718406)) (q (w 0x268610a8a4689bb 0xb2a1f9c29b07e5 0x15e421c42cb8592 0x118e16884628873) (w 0x11a2523c05308d1 0x1862284c0530a12 0x97409f46198896 0x1dec025821f0446))) (q (q (w 0x1dee3a187470e4a 0x2bee261844f16c9 0x1baa588c05b12a9 0xe2c5574b41883e) (w 0x159c4a04aaf88b6 0x2d965e088eb1bea 0x87a5dec25f10ed 0x173c5d04c1988ca)) (q (w 0x297a61fc4c7002e 0x256252fc297098e 0x153434489571e4e 0xd0c4414c7191d6) (w 0x2daa1a1c9571be2 0x3afa63bc71503f2 0x37c477f82c7168a 0x149c5a2cbdb12ae)))) (q (q (q (w 0x31dc0094ce38d12 0x338e10a8ce30b92 0x149c1a18c3f1689 0xd0e2a682150026) (w 0x24bc3178ad91d55 0x149c1a189311256 0x15346388ce30cf6 0x2d944a7868911d6)) (q (w 0x20ec44143439622 0x6e463e4b459202 0x14fc1a141b9852a 0x130416243439622) (w 0x9462e58250858b 0x1aba091c1230ca9 0x2552588c2950b9e 0x1d7402a4b658686))) (q (q (w 0x42c2ab8725021a 0x2a6463782130422 0x28c43b9881719d6 0x1e0c42e88610fda) (w 0x122c28384510d6e 0x84e34588c28423 0x125b2cb651a4d 0x30442aa803307f6)) (q (w 0x205c6758a9910da 0x217443087ed1462 0x19ec16085070d9a 0xce24585790aee) (w 0x25521fdc4c70d5d 0x5bc0ca4b6596ca 0x1adc35e8976987f 0x1ae451c865098e3))))) (q (q (q (q (w 0x24047068df112a2 0x33de5fb894f19c7 0x3b82687c2031a3d 0x349a68bc3ed1d9e) (w 0x25645fb894f19c6 0x3c243488b651a2e 0x1ac46278dea99c7 0x2dec15a82fd17ee)) (q (w 0x3a3405e860109de 0x1a445b28cf71dc2 0x338c4ac84230a4e 0x313e3448d271e12) (w 0x80c18482491845 0x189c30f4c238d62 0x187e37086dd05fa 0x2e2a671c3c70ca5))) (q (q (w 0x25444288b15139e 0x2b6432849cf92a6 0x253c4808e0d0a22 0x25044ac86b10a0e) (w 0x194c15885fa962b 0x19244d184f1078e 0x2e2e2a68c3b07da 0x279441889cf129d)) (q (w 0x254435988ed10be 0x2e2c4a88aff12a6 0x37c44a984510916 0x134c49289011282) (w 0x255c627869116ca 0x273c58a8956939f 0x273e34488bb189e 0x80c12481231845)))) (q (q (q (w 0x543a083788247 0x70e0e181ac802b 0xada3a0c06908ed 0x13846884b1589ca) (w 0x2712270cc471a2a 0x2562329c6250ca6 0x1a2c4e749c58d62 0x28be2288a2e939f)) (q (w 0x21a442c8ccd12ad 0x38f44c9852f0dba 0x313e4a08e3312b2 0x25044ab8d011229) (w 0x2c9a67bc953129e 0x16b40f686b30c52 0x2404450895712a2 0x161458245ad929e))) (q (q (w 0x331666286b89a03 0x14bc37089b31531 0xc6254cc6b10a0e 0x285c6c18c3503c6) (w 0x33343668557160a 0x2164409886b1636 0x14bc61887f51462 0x2564283848b0d62)) (q (w 0x2874763806107e2 0xa6c115831b04fe 0x2f2a18cc9410656 0x18bc58288bb0406) (w 0x254c29786b10a0e 0xc644ac894f11a6 0x25044ab869116ca 0x1a245c589cf0d12)))))) (q (q (q (q (q (w 0x313a18cc69116ca 0x1bba18cc3190d12 0xc64380831d0a9a 0x1a2c4e7869116ca) (w 0xac31e8de08633 0x2d9418d8ec70052 0x10e2618c9cf0d22 0x3bfc6d087fd0f4e)) (q (w 0x220c31a875314be 0x2f2c23d8b051632 0x80c358852f0496 0x22ec46989591142) (w 0x332221cc5070916 0x7e42e58bcb01c2 0x10e410186b10a5e 0x122c38a88d312b2))) (q (q (w 0x38669389570a0e 0xc643448c31129e 0x331221cc941139e 0x122c4a889590a5e) (w 0x9fc12080610872 0x1a445b289cf0636 0x3844a044399282 0x273c18c86890872)) (q (w 0x38618c8f09129e 0x38218ccb810265 0x12436640e18d16 0x38607089248093) (w 0x3221ccb151cf1 0x10541c147a79d92 0x338c2a48cb68ffb 0x74417d44e189c2)))) (q (q (q (w 0x138636284e085f7 0x13a24e7c5491a09 0x382582c47f0842 0x338c7304b159d92) (w 0x1524618cd191703 0x3842708b15001a 0x53a270cbc10d8a 0x33cc27841cd839a)) (q (w 0x156c50686b8962b 0x2a5455c8af68ab7 0x2a52506c94f12a2 0x273c67b4ab99cba) (w 0x273e270868901c2 0x257445185b9122d 0x12ec67b437786ee 0x3842708689139e))) (q (q (w 0x273e2a4805a89c3 0x3a82270c0e109c2 0x1ce23d4c2370f52 0x80c2314c4f8406) (w 0x234444088b90612 0x2c52231c8ff1296 0x22e623f84810842 0x331624f84a310f5)) (q (w 0x333601287cb06f1 0xb9617288f10dc1 0x21743f68c6b1175 0x255c283888316de) (w 0x1a2c61589411202 0x22ea478c0e10d12 0x30ae4698883189e 0x2402627cf1b0ca1))))) (q (q (q (q (w 0x118c4ab8c2b9856 0x31ae2a48d1688c7 0x2dbc4804d1981c2 0x200c60c86cc96df) (w 0x9244f888590f26 0x306610182d10612 0x2f945fb88d31202 0x38cc23184bf1a4e)) (q (w 0x1a2407086911a32 0x13c2231c8f109c2 0x278417244e19c3e 0x1a2c23148f190ae) (w 0x313c43b446392b2 0x313a43bc507115e 0x7ec33c4c4f8a0e 0x2dbe2838b6e9a33))) (q (q (w 0x273a691cef710d1 0x19e2231c0e108c6 0x193438a81f90b96 0x104c20b842d1032) (w 0x2f43448525081e 0xfa41ce84f109d2 0x212c2a48cd9001a 0x384231827f0636)) (q (w 0x105c64d816a9033 0x3b1c01583e703ae 0x11fc2d389909097 0x26fc2c849918d5e) (w 0x264423e842d0c4e 0x110442e8825129e 0xaf46c8840707c6 0x54467b871506aa)))) (q (q (q (w 0x2f947198b591656 0xed44ab823f1096 0x9fc0708be1143a 0x2064231831b0d12) (w 0x1e9a23ec0e10a92 0x11f45a58ce31a2a 0x2f5a2c8c0e11a22 0x1e9e38a81f90b96)) (q (w 0x30c42c8481999ee 0x11f45a587a70b23 0x3842318689052a 0x212e1da80e08f4f) (w 0x212c5a587a71031 0x118c344829508fa 0x1e9e070854901c2 0x20664ac89931419))) (q (q (w 0x3842a486890b21 0x33dc2c8c0e118d6 0x55c452484b8d12 0x21744128593152a) (w 0x38cc4ac840711a6 0x2ae44a848a597ca 0x7a465a499192b2 0xe7427049bf817e)) (q (w 0x6b44df800d07d2 0x11f45a583c70b22 0x26424dfc68901c2 0x256446988a51ad6) (w 0x105c33785a7129e 0xe14214841b07e2 0x2d6405e8e1f0a4a 0x212c38a80e11696)))))))) (q (q (q (q (q (q (q (w 0x1a244ab8d2708c6 0xfc62c887a708fa 0x108403c84bf08fd 0x4dc15884f1075a) (w 0x26fc00383f102da 0x2d2c1e3868b029e 0x1a243d3847d01c2 0x3841da80e10a92)) (q (w 0x18920a7c0e10a92 0x88a0b6c029004e 0x53c4e743b580a2 0x1094270414f81c2) (w 0x3bc437783210852 0xfc62a58a070d3e 0xfc2231c31d0ddd 0x53c2a5805b1e12))) (q (q (w 0x16b44a940e181c2 0x92402443f19c7a 0x2e14712447d8406 0x209442c8de91cce) (w 0x264c36f886b10d2 0x1ac472386de8b23 0xe0c703881e8b5b 0x341f78cb70a2a)) (q (w 0x1e9e1018ce08c4b 0x2bcc71d8b2f0c49 0x212e3588c5a8c4b 0x3c14300862712b2) (w 0x1894452c2fd187a 0x13cc28a8af31b22 0xe242c4499192ae 0x22d443a88b71052)))) (q (q (q (w 0x114446645899c4a 0x254c10180b6937f 0x220c2288589122a 0x134c05bc94f124a) (w 0x234c4ac8e330536 0x17440c883588b13 0x4642628b0906b3 0x273e38b828f052e)) (q (w 0x281e2b78e6d09d5 0x24bc46182711119 0x2cbe0e7814c941b 0x15a457984610389) (w 0xaca0e2c44716d2 0x7260fd81bf0392 0x15a25a5c6b1199d 0x2172503ca07098a))) (q (q (w 0x1ec44a74c319c3a 0x6e4145801a8f63 0xa920dcc7130b96 0x253c45d84510406) (w 0x24545f288d3124a 0x31ae71989591c26 0x15ba3d8c7b11229 0x19dc0fb834715e6)) (q (w 0x31aa667c4470a7e 0x11445544c6b8f62 0x23ec46488791553 0xacc15e83f099c3) (w 0xe4c1f48e8499ef 0xc245064d158886 0x16b44ac4a0d9216 0x264c2d689569a4b))))) (q (q (q (q (w 0x27f22d6c9591c7a 0x1e7c4f186a9053a 0x210c24882cf059a 0x2374461888d141a) (w 0xa7649789771216 0x2c0c7348a771cf9 0x38bc434885911c6 0x220c1618b02859b)) (q (w 0xb0e4ab8959124a 0x22ea167cd150019 0x30f471e42c38586 0xb32161c2c30c02) (w 0x234c4ab89590d56 0x2d742fd42cd9c66 0xbec2fe46a98c7a 0x13cc45283ed0c4a))) (q (q (w 0x2bcc0d385190a2a 0x1a244ab868b1d62 0xe0c1b7462581c2 0x336400683e907c2) (w 0x123448b48a58506 0x1840a884770b2e 0x2294120823f070a 0x28c441283f10506)) (q (w 0x267461788d310ba 0x240417e830905a2 0x24944c9859108a2 0x25647198be51c7a) (w 0x1a2c69386250c9a 0x38429f868912ae 0x35f417d8e788b23 0x3ac41f6851515e6)))) (q (q (q (w 0x1a2c312cb59017a 0x3492452c0e10d12 0x207c61e86270c02 0x3ac41f6851515e6) (w 0x1a2c5e088a505fa 0x39a452c0e10d12 0x75a471c0170532 0x18920ebc02b0a2a)) (q (w 0x33641674993864e 0x34ec1e442cf8506 0x130474282f509ca 0x69467b499d8886) (w 0x267421084e915e6 0x30bc1678d15001a 0x2294326859116b2 0x16b2167c0e10d12))) (q (q (w 0x1a2434582cf05fa 0x21ac71742cf914a 0x11443b986ab0b23 0x234c5f28e33124a) (w 0xb3c469820312b2 0x14fc3448d27114a 0x172c14542cf81c2 0x345c16745ad8e26)) (q (w 0x1aae67882408c9b 0x7d452e48a596b2 0x267627584f115e6 0xe0c0fa8e070ced) (w 0x2a6c28a8af302c2 0x2fc7368cf10ade 0x16b40408447133a 0x38416787130b96)))))) (q (q (q (q (q (w 0x114424683d6933b 0x1ec45f28925129e 0x2062e4808087af 0x8fc0a883d71229) (w 0xf5e0308cf1050a 0x1c4c35286a70389 0x19341eb8b58838b 0x26740e481c50482)) (q (w 0x71607082cf0102 0xf5e7228f1f1695 0x13a469d84251b69 0x25624fec4470e26) (w 0x2f044fe84f307ae 0x1a2c4ce81c505fa 0x71607082cf0c9a 0x7d40cc81cf16d1))) (q (q (w 0x281c2b88af30d4e 0x1c4c5ac8e6d088e 0x6c19385ad0b96 0x38416780810b5a) (w 0x1ec445641cf838a 0x2040e281cf07af 0x14fc16780e10c9a 0xd64054408181c2)) (q (w 0xa3c08c84c50ad6 0x1a2c5ac88a5167e 0x9fc18d80e10e2e 0x3b8c6c88354838b) (w 0x22940e281190986 0x9fc18d80e10e2e 0x16220e2c0e10a7e 0x7cc41741cf83ae)))) (q (q (q (w 0x273c0e78d91005a 0xa540e28b59017a 0x1a2434581b912ae 0x3ac20e7c0e10102) (w 0x1dcc2c841d79322 0x2f944ac892508a2 0x73c17e81d71c66 0x3840dc88d30406)) (q (w 0x7143458d270d12 0x75c05b41cf8102 0x234c79489590d62 0x255c00e80e109a6) (w 0x7143458689039e 0x31aa05bc29b0102 0x1a240e780b71a2e 0x2de04081c50d16))) (q (q (w 0x13cc57981190585 0x289422185690ae2 0x1a2c34480b70982 0x14fc04080e10e2e) (w 0xe7476e408181c2 0x189415e83f10506 0x2bcc0f5868b0566 0x34cc21084b7160a)) (q (w 0x206205bc6890a7a 0x19b440581410f62 0x2dc17e8429047a 0x2bcc0f583850902) (w 0x34cc21084b7160a 0x2de07080810a7a 0x2dc38984470ae1 0x2c1428c8c370236))))) (q (q (q (q (w 0x384040853d096e 0x46e4c982cc816f 0x46c2d686a907ad 0x2bcc0f580b71172) (w 0x2c1421084f30a32 0x34cc25b868b0d12 0x341404080e10a7a 0x20407084b70a7a)) (q (w 0x46420d8570816f 0x7ac159831b1172 0x108428a8af31b22 0x2dc38b853d160a) (w 0x20429e84b71a66 0x14f402d408181c2 0x1a4469380810686 0x373c112408181c2))) (q (q (w 0x7940e98139159e 0x1b45de40b78666 0xac415680b680db 0x14444140b785fa) (w 0x13c20a0c4690237 0x1e5439d806d016e 0xb44367885d10c6 0x255c2798af31176)) (q (w 0x38f430e82791202 0x1bac3248425083e 0x390a05bc3210a82 0xcd419b8d1d03ca) (w 0x381c36788630e76 0xab408182d10706 0x145457980bf0562 0x13c42b8890109e6)))) (q (q (q (w 0x131471e861d09d2 0x2dc3248425083e 0x197c19082fd09aa 0x150437f86eb00b6) (w 0x1a2c693868901c2 0xfc205bc0811782 0x39b4471890105a2 0x15c427880bf1bbe)) (q (w 0x13042218649084a 0xc8426a81d9016e 0x16c32f86ff0dd6 0x349c34480e10a82) (w 0x3c240408bc10d16 0x10842ce405b8102 0x38343854081884a 0x10e205bc92512b2))) (q (q (w 0x26c428e8617034e 0x2562070c51b05ce 0x255a0e2c9511d8a 0x3bca0e7c959153a) (w 0x75e4de8647196e 0x13a20eccabd1175 0x75c0e741eb87d2 0x38467141d780b6)) (q (w 0x1a240eb422596ce 0x75c11281ce83af 0x320ebc05b0d12 0x7ac2128e1f152e) (w 0x26f427484eb0746 0x14940d68c8a844b 0x345dc836f0812 0x1a8c3e04279878e))))))) (q (q (q (q (q (q (w 0x121c13c84bf00f2 0x34441d18b6708fe 0x8943448c2f19c6 0x26620ebc05b03ae) (w 0x346888225873e 0xe646b2427980b6 0xb3634e83528587 0xbea167ca31016d)) (q (w 0x16f40e485210d16 0x3644781866e8393 0xaec05e81c90e2a 0x340b181351672) (w 0x2042ce839f0836 0x16c2de86411ac2 0x7260eb8689185e 0x1e620ebcb8116cd))) (q (q (w 0x2fc4de83c716f6 0x1a2434581d704f2 0x75c02d42e780b6 0x13c405f827883af) (w 0x10844f342798d12 0x9e42128081066f 0x72402d82e70636 0x10942108a9684f3)) (q (w 0xf1c1588cc685cf 0xd0e34584e909e2 0xd0a1acc6471399 0x59c1738d610b8a) (w 0x9e40e4805b064e 0xe8c70f43d78d12 0x16c04084f1039e 0x166c2cc842c87e3)))) (q (q (q (w 0xd0e02d85c50686 0xd0c210847f1539 0xfc4351895912ae 0x1a2413c8d1303ae) (w 0x75e0e483d70636 0x32d213cc3ed06b1 0xf1c29281ad01da 0x13c41cf8e548687)) (q (w 0x16f432080810b3a 0x1b7a1acc05b03ae 0xa45bc43d795be 0xae450584ca87e3) (w 0xd1c1a0833d0d5e 0x1f434587150cee 0x4d420d801d064e 0x294c2ce816302ce))) (q (q (w 0x1c3208a6b1ac2 0x75c2de81c906b2 0x1ac41eb41c980b6 0x24044ac88d31142) (w 0x390459341d79176 0x2fdc0ebc1d712e2 0x7145308e3d1c66 0xa721acc2bd068f)) (q (w 0x25dc46e890b0612 0x34ca1ebce45053b 0x184c2fc44399772 0x2bcc27444d5834e) (w 0xfb43238f070a43 0x1e540ec8b448ad7 0x5c14e86cd10ba 0x1cb214ece3302ca))))) (q (q (q (q (w 0x1d4c12e817d0276 0xc2c4a988a11c82 0x2d2c480830d0f02 0x18401ec03d12b2) (w 0x1b34120885d10c6 0x640b48bf7050a 0x13041e7800f053a 0xaf41568d270706)) (q (w 0x1a2c71985510d22 0x167431380ab02a2 0x238c1eb829c82fb 0x349c1c184c1079e) (w 0x59403e81650aa2 0xb4401e429d89e6 0x2fec120890100c2 0x217443182b1001e))) (q (q (w 0x1b240e984c1079e 0x38f430e83830296 0x8040b48d2717ee 0x189c20f817d053a) (w 0xd741cf836f0b3a 0x2ac05f800d0872 0x13c4279851515e6 0x3584040815109d2)) (q (w 0x15ac719869109a6 0x724344805b0d16 0x278436f8958801f 0x2fdc01ec6c910ae) (w 0x52e0e28e3d1c66 0x30bc4de82fd09e6 0x89400686890d22 0x1a24007861d03be)))) (q (q (q (w 0x3e02d81c90ad6 0x13041e78b110031 0xe0c0bec28f0e2e 0xe7c1b7859d083e) (w 0x13c428a80bf001a 0xa7602d808109d2 0x13c418d8425066d 0x89400680bf185e)) (q (w 0x3c14e861d03be 0x16c0e4856b0d12 0xa7622182c2801f 0xd62161c3a31a65) (w 0xc9c5318b39053a 0x2040b1816709d2 0x15ac34486911ac2 0x724007868b0016))) (q (q (w 0x39fc1a3429d80b6 0xcde30e81670262 0x73415982fd0295 0x2bcc0d28337026e) (w 0x1a2c2b5869109e6 0x170c0e48689001e 0x16c14e85c50402 0x13a420c8d3a8297)) (q (w 0x72414e814b039b 0x237c045888e8297 0x71462d429d9262 0xd04357855f053a) (w 0x2dc40e982fd12ae 0x13cc28a8af31b22 0x59c098813509d2 0x38cc6b08081051e)))))) (q (q (q (q (q (w 0x3c30e8e3d1a4e 0x16c16186890ad6 0x74e0e4814b0e2e 0xbf44ab81c50079) (w 0x2bcc6c881a50566 0x38f471984f30a2a 0x7242b58689001e 0x74c0e6805b0296)) (q (w 0x7140eb400f8392 0xaf471e8e3312ae 0x220a01ecb3914c2 0x52e49288d31086) (w 0x14820a2c1451a8d 0x20433b866f0396 0x16f43898641088e 0x3e0e4805b001e))) (q (q (w 0xf1c5bd81ad1969 0x77c112800d1952 0x320d2c53f0c3a 0x338c20a8ca9044a) (w 0x14fc0d28b67103e 0x109c215859d0846 0x69602d868b001e 0x9e40b383270079)) (q (w 0x17145c4868b034a 0x10ac213859d0b86 0xf6344805b001e 0x16720d2c1c30575) (w 0x16f40e1c4270856 0x3c02d803d0393 0x73629f800e807b 0x3c0e68549039d)))) (q (q (q (w 0xabc16641cd8d12 0x211c329831b04fe 0x2d9c78381690bfe 0x17145c484230856) (w 0xf40e681c30d12 0x16c13c805b001e 0x6fc0d6403d839a 0x74e167886a839b)) (q (w 0x75e3588add0db9 0x16c00781c90079 0xf64d88b7a801f 0x16c2a086ff1425) (w 0x16720efc00f0393 0x16c006864b073e 0x1e840a5429d801e 0x254435986c910ba))) (q (q (w 0x13a407384f312ae 0x74693869f0d42 0x9e40408a131c7a 0x294c37982fd0dea) (w 0xe8c03e8d6102c6 0x16c007864b0b3a 0xd0a073c68b053a 0x192c1f683e30dea)) (q (w 0x1c05f89bd09e2 0x34420a5c05b001e 0x192c00682250dea 0x77c0a5800f00b6) (w 0x39c34e8a1284f3 0x77c007805b0296 0x9e2073c00f0a9a 0x167a0a5c00f0a9a))))) (q (q (q (q (w 0x59c3258ce71d22 0x16c073814b0642 0x39e0078f09001e 0x17140b28d951a95) (w 0x77e0b28d608297 0x13c213cc6471e09 0x284a14ec1c30102 0xb4423e42af8a9a)) (q (w 0xfa4173800c859b 0x6bc65642cf9a36 0xd0631f89c6866f 0x276a0d8c64b0361) (w 0xfa400681630c96 0x23d45d5890a8687 0xd6612c88d2868f 0x3be44ab43839142))) (q (q (w 0x1a5a1ebce3d10b2 0x10842d144398e42 0x11f6379832302ca 0x254c2afc5b51229) (w 0x19ec2f6456b9bfa 0x16461d1859c8b13 0xe8c0d88db7059d 0x15fc4a842cf8a96)) (q (w 0x152e4a78953122a 0x16664a78b1d1229 0x24522cdc629129d 0xd1c46145ed8b5e) (w 0x189638286ee868f 0x1892326c643141d 0x10bc5514625863a 0x7d40a381988ca7)))) (q (q (q (w 0x16a42d7891a83eb 0x2592336c6930cbf 0x15dc557467b9312 0x19b6336894e8d43) (w 0x99e45d82670d2d 0xfe61ff83f90aa9 0x2dda1ffc5890bdd 0xfb468d45898526)) (q (w 0x390419c89008bdf 0x254c4a088831142 0x1aa66c386948673 0x361c34946cf92aa) (w 0x220a3ccc9550f03 0x108427847c194fe 0x20660b28d769017 0x19ca417c7c11175))) (q (q (w 0x1c143754843888a 0x245c2da895c908f 0x1c2c492465f8cbe 0x22b64bc8d5a914b) (w 0x253a461caad1105 0x216477748e38bda 0x25964bf8d7492bb 0xce0198b870421)) (q (w 0x25c6469825517f1 0x26124bbc4191ba1 0x2924469498584aa 0x24024c9c9011323) (w 0x358a4cec8d304aa 0x2fe44a04395872a 0xe5600483949363 0x157e4a9855f12a9))))))))) (q (q (q (q (q (q (q (q (w 0x254c429c8531141 0x7ac1b68224938f 0x273e36884e883d7 0x340b185a50842) (w 0x35820f5c6eb03d6 0x16dc44c49db82c6 0xbfc46b45b58b6a 0x95446942ff91de)) (q (w 0x371246bc9011316 0x98451b49e782ca 0x262e4aa89011316 0x262c4fec6fb1425) (w 0x262e32788ad0a9a 0x262c2a689c312a5 0x2924480498b92aa 0x1bbc3218722940f))) (q (q (w 0x262c2a68a0f0642 0x11f44d14a0b91ae 0x268e4c5895688fb 0x2282506c7231425) (w 0x286c53fc90104d6 0x3a7c506863f0d2e 0x262c46b89790a9a 0x11c1b883be91af)) (q (w 0x1fd43f6873f1542 0x190c42e8445002e 0x17b46f8888312ba 0x6144bf8eef1b0e) (w 0x24021dfc4510a9a 0x91c4a783bf1566 0x235c4bc86970d26 0x255449289a31416)))) (q (q (q (w 0x1cfe31f8846877f 0x602154c0b50551 0x1d0c396874f00d2 0x192c52948478e8e) (w 0x245412c88a10b8e 0x250446984ab0d2e 0xefc39f895312f2 0x29c442944ab8a9a)) (q (w 0xefc25589790d26 0xefc2a6873f12a6 0x214e0ec88028957 0xefc25586251ab5) (w 0x17b2312c54d12f2 0x1a4c6c381f914b6 0x159246bc94f0e0a 0x235c456495d96ea))) (q (q (w 0x18940c283bf12f2 0xefe4aa84ab0a9a 0xb261648e370595 0x17bc27880bb172d) (w 0x1a5a165c3ed0c92 0x134479044ab917a 0x12f40f587768bdf 0x277c32589c300e6)) (q (w 0x26f20f5c3a308fe 0x6c40f580790da2 0xe8c4ef82af0df6 0x277c6e683bf0a9a) (w 0xefc0d983a30c96 0x18964bf8e3883d7 0x1dde2a689c303d6 0xefc3bb84bd1ce5))))) (q (q (q (q (w 0x22b626888b88eef 0x13c436884251de1 0x277c6b18cf3137a 0x15343bb88ad072e) (w 0x334459646d1877e 0x15343688d591b92 0x10944e746d1877e 0x1b441908a0f0dde)) (q (w 0x108439346d18a9a 0x25fc3688dc9139e 0xefc2a689c303d6 0xe5c1d1862483d7) (w 0x35641918b2c8c4b 0xcec01e8cb48da3 0x344de83c7035a 0xab40f4403d8a9a))) (q (q (w 0x26404a82e10452 0x4c403c859d0d1e 0x2c3401e80071b7a 0x89418e89df08fe) (w 0x6cc1d1864b055e 0xefc0f5854d1a22 0xab61e2859883d3 0x7a60f483bf072e)) (q (w 0x2f6411483190289 0x10b4321856a828b 0x5141f184e9081e 0x1e46b18099012a) (w 0x1a3c4cc803d000e 0x12244ef81eb1a22 0xefc2a681e908fe 0x190c6b1856a807b)))) (q (q (q (w 0xf418e8b2d185e 0x15340f4847f0912 0x26aa01ec1eb077e 0x2fc158800d16ba) (w 0x30ec5c589cd017a 0xf432483ed13f2 0x356a01ec1eb077e 0x190c214847f0912)) (q (w 0xf41908a0f0366 0xefa01ec3bf0a9a 0x58c2ea40798c4a 0x1cc2d2800d0b3a) (w 0x1ce23f89df09a2 0x99c1148a830291 0x354c00384eb078e 0x1cc25e8d6319e6))) (q (q (w 0x2cb419f834503d6 0xfa423f848913be 0x1b44382807912d6 0xf42a68d590dd6) (w 0x11fc2448d5b077e 0x1bac368870500f2 0x15341df803d1ab2 0x2840c4816a80e7)) (q (w 0x47c67282770452 0xbdc71380bb0d1e 0x13c465d8007078e 0x10842f78d1b09d2) (w 0x2cb418f82cf072e 0x3bbc1a340799ab2 0x20ba04cc8590f5a 0x286339818d0452)))))) (q (q (q (q (q (w 0x389c64380c10866 0x3ac05040c18032 0xf1c17b85250c46 0xf2c00c80c109d6) (w 0x12241f184190bde 0x25ac6e080750476 0x344403c89df08fe 0x369416582cf030a)) (q (w 0x2cb4039831f03d6 0xf42a683bf1ab2 0x1ce344803d92aa 0xf402d854d0345) (w 0x349c6e5895680f3 0x202c0558073007a 0x153471e807905fa 0x39c03986fd11d6))) (q (q (w 0x80419b40a1807a 0x16c2e2847c8183 0xbcc060411f81ce 0x2ec016811f0d16) (w 0x13ac274800d07c6 0xce205dc61d01ce 0x20f44ab87bd1c2e 0x8f403885a30b8a)) (q (w 0x1494075868b008a 0x10b400683e309ca 0x23ac0508a970176 0x1e438083230dca) (w 0x89437e8d1301ce 0x16c039854d1a22 0xb9c05d40a1807a 0x89405084f309d2)))) (q (q (q (w 0x1cc02d854d1a22 0x1c0419186e50dfa 0x1e601e80e700f2 0x16a050c5c314a5) (w 0x1e603c803d055e 0xfb45b38f0304f1 0x1e403983410177 0xf601e854d00b6)) (q (w 0x264c039c48f1249 0x249c24784aa80f3 0x3042d48d728183 0x277c785847e8183) (w 0x11fa08fc03d0a82 0x1504275880b0ac2 0x28fc11a4145807a 0xafc606877a8293))) (q (q (w 0x10a44748e80831b 0x68e1908a0f084a 0x255c01e85410e6d 0xd0c1588e2283d3) (w 0x1bcc0b18143026e 0x138c325803d0a82 0x1a5c4c089871952 0x15043258a0f0e0e)) (q (w 0x2b444654137807a 0x9544c288d9002e 0x253400b88f883d7 0x7ac48388c915a2) (w 0x1a5c12388e71612 0x1c0c09b85630ac2 0x15043258a0f0e0e 0x235209bc073007a))))) (q (q (q (q (w 0x4dc4b241eb9312 0x240a09bc03d0e06 0x4dc49242019312 0x8963048996826f) (w 0x35d42d38a1b1141 0x1c1c2a0864b0362 0x3c641358965007a 0x4de09b803d0e06)) (q (w 0xf43838a071191 0x225c13788788363 0x16dc50d889684cf 0x6c43258d750b4e) (w 0x1c1c2478703120e 0x123c1008137007a 0x1c1c3818137120e 0x47a09bc925007a))) (q (q (w 0x6c61d181b30642 0x35b448b85a915a5 0x13cc571885d104a 0xe1421083971d02) (w 0x68a0d9c03d023e 0x356a0d1c03d0a82 0x1c0c0d9891b094a 0x47c1cb81b103d2)) (q (w 0xf40a280bf0346 0x1c1c167411f826e 0x15047904145807a 0xddc34941a3807a) (w 0x277c11d823d1b52 0x158400d8e810842 0x30240d18489096a 0x6146ac86d1165a)))) (q (q (q (w 0x1c1c3818541028a 0x254409b811f007a 0xf42a08e96823f 0x26b44c68926826f) (w 0x233424781ea828b 0x1bba0a2c14504aa 0xabc0a281a38642 0x26220a2c03d0a82)) (q (w 0x118c47d8903091e 0xabc01e8541028a 0x18143038746828b 0x5146fb89528363) (w 0x12e458a4145823e 0x10a473b842513be 0x15040d181450dd6 0x25920a2c11f007a))) (q (q (w 0x6ce08f82af1bee 0x7ae3218ccf0de1 0x91c0a38b3502f1 0x1a5444d81e5104a) (w 0x2bcc5438b2710ba 0x180c06085a9169a 0x1bac4958f17026e 0x2e4447d82c11bee)) (q (w 0x15040c281e90d8a 0x249c0a288e5007a 0x30608f82af0366 0x1fdc44d89f31ab5) (w 0x233408f82af1256 0xf42a080c11e1a 0x61406081eb0366 0xf42a0811f055e))))))) (q (q (q (q (q (q (w 0x37dc33d40c1828a 0x123c08f82af12b6 0x5146e480c11252 0x255401e8541023e) (w 0x47e5f88ede8183 0x395209bc98d12c1 0x273476684f11da6 0xfb4324803d0a82)) (q (w 0xf42a080ba828b 0x1c0c37c894f0177 0x2cca0d9c0c1007a 0x398c1c08e530886) (w 0x3c744c48d5f1d16 0xf42a081850fae 0x2ec0d985a9028a 0x30401e86f90e06))) (q (q (w 0xf42a08d54830b 0x123c05d82008367 0x1c1c381818511f6 0x51401e81b30df2) (w 0x356a0c2c0c107da 0x614495848f0176 0x1be41f681450366 0x2ee060803d0e06)) (q (w 0x51630988450ce1 0xf42a080bb1a11 0x222a05dc9550182 0x72401e40c184a6) (w 0x123c47d403d8176 0x61601e89588177 0x6ce49287211359 0x3ce07980f1046d)))) (q (q (q (w 0x19520e4c7a101a9 0x1e8439d821d02e6 0x194406a88630f2a 0xcca06ac2d10612) (w 0x5ce16881ed16a6 0x7a620f842b0ae1 0x38b20f5c93312ad 0x105433c820192fe)) (q (w 0x50c0b081948477 0xac6006807d055f 0xb0634581f90401 0x5bc03883930561) (w 0xb040cb85650262 0xb061cb8293002e 0xb2e1748dd50059 0xf3c1e68113081a))) (q (q (w 0xb3e149801716c6 0x65c1a8823d02dd 0x24cc27a893c85c3 0x7e40b7819685cf) (w 0x17340a182f38402 0xa4c00b80710402 0xf2a17bc4bd098e 0x5c2e6844b0582)) (q (w 0xbdc006837b0402 0xba40a184bd098e 0x33d42b2813105c2 0xa4c00b81f90b9a) (w 0x131c25e8201012e 0xb064998e9c8403 0xd6c1a886e514a5 0xa4c04b8d77030e))))) (q (q (q (q (w 0x249217bc2010b8e 0x24d44a0831998aa 0x255c160885d1462 0xb6401e80610583) (w 0x122417b82bd05da 0xb0217bc4bd0986 0x8a415e82ed05b2 0x184149803d05ee)) (q (w 0x12f404a84c30912 0x18427782c085db 0xbd424482bd05b2 0x61c3208e108583) (w 0xb041148d610b3a 0x104c00680430d1a 0x130c263837b077a 0x5c69a8097097a))) (q (q (w 0x80417685c70526 0x10fc1e542c1812a 0x1682199c39905ef 0xb041994337830e) (w 0xb0610085c7002e 0xd6c1e584450e35 0x1f4004868d0702 0xba42e3839914ea)) (q (w 0xcec19b82288677 0x131c1cc82c105d2 0x25404b84bd0986 0xa4c10085c705da) (w 0x284403e4095802e 0xf3c02b841f1436 0x5c2e38399059e 0x7cc170407d812a)))) (q (q (q (w 0xfc1bd82e9005a 0xac41cb8d02812f 0xe4c1e642018016 0x24c100803f012e) (w 0xa4c00b805700b2 0xbca049c07d012a 0xe4c158800700e2 0x24c167868b072e)) (q (w 0x1f404a8293002e 0x114c228892080e3 0x1f4173846880fb 0x257c0bc89668127) (w 0x44c5b1409592da 0x3b9a04bc29300b2 0x24d2038c0710b9e 0x173c728417988a6))) (q (q (w 0x5c52b8ba10b4e 0x14a4280420180e2 0x24ec4968d850126 0x2504049c69312f2) (w 0x24a158c9790b4e 0x24e4bc894112fe 0xf3c09883930019 0x7e422281970aca)) (q (w 0xac40498293002e 0x29402b804714ae 0x162408180170526 0x854693868d00e2) (w 0x51c0f985648127 0xf3c21f802d0563 0x25c00b85c70732 0xe4c202802c8583)))))) (q (q (q (q (q (w 0x1594098800d028e 0x3b9c02b8097032e 0xa4c052803d029e 0xb04038801714ae) (w 0xf8c73883d0828f 0x51c0f9802d087e 0x24c01e814f1dce 0x5c038809714ae)) (q (w 0x1c452182c10402 0xdec00640938402 0xb400b844b0796 0x25e149801703ea) (w 0xa4c00b895d032d 0x53e0fc8ee4828f 0xa4c02c81131675 0xd2c11d420180e2))) (q (q (w 0x10fc0a383cb13de 0xb2c59d8ee7029e 0x131c0388293002e 0x80404984bd0986) (w 0x25c38d8a888477 0x15940988a21044e 0x3b9c0a78197028e 0x131c0388293002e)) (q (w 0x27402b82010986 0x11a202bc0930476 0x2dc3fa89e31cb6 0x25e492894108a2) (w 0x25c04eca21028d 0xe141e18ee503f2 0x131c244807100ae 0x15e04984bd0986)))) (q (q (q (w 0x2cec114834d0ac9 0x27204bc0710526 0xe4c17b409d80e2 0x25c0a1800d06f6) (w 0x11c10082cb002e 0x1224704829300ae 0x3a1a04bc093098e 0x53e04984c712fe)) (q (w 0x28c44f08d01016d 0x37c42ab8813101e 0x2504492894f12b2 0x3c0c33942278d26) (w 0x34441e583e30852 0x2fc5b282270a4e 0x28740a340bf8896 0x1144ab80bf018a))) (q (q (w 0x38240a781f9013a 0xb2c59d8103012e 0xa4c00b8057008e 0x804261848900e2) (w 0x1a3404984c7097a 0x1142e382b0808b 0x38f46bd895680af 0x191c4a08959174e)) (q (w 0x167427486270c96 0x25dc34684bd0386 0x104c04984c30732 0x5c02285c70666) (w 0x1c61008057005a 0xccc32084150ce5 0xb403881f90896 0x80402285c700ae))))) (q (q (q (q (w 0x1fd405b4045802e 0x6540f9814c80af 0xc1c74071832e 0x114460884730ec6) (w 0x200a049c7310fa2 0x25e103860d0afa 0x2fa204ec57b0c19 0x129c44040bf8a86)) (q (w 0x2752062ccc51226 0x125c62a414f82ca 0x231c36f419580ce 0x3ab452741979646) (w 0x33bc04842019112 0x89e27e890a8123 0x21f44918aab11f5 0xac63208db48477))) (q (q (w 0x49c467830911f9 0x255a160c6df0dba 0x213449042cf979a 0x30942d988c685c3) (w 0xac620d82b085cf 0xbb6613803d00f9 0x292a179c4511245 0xf449a42f793c2)) (q (w 0x28aa19bc9590667 0xf4467433b995e 0xcfe297852911be 0x100460e80970e49) (w 0x82204bc9e308ce 0xdc01a88030bbe 0xdcc306809700aa 0x119c20086b51002)))) (q (q (q (w 0xde2104c9e308a6 0x27440140038006 0xc02a8219012e 0x1d7c3e588370412) (w 0x10043a1872f004a 0x1b2423381bd01ae 0x278c35a845317c6 0x1304588400390b2)) (q (w 0x190461940258e2e 0x2760e1847e812f 0x35e25d839b0b86 0x82622d857b1005) (w 0xd8a10cccbd09b1 0x11ea1a1c4c10b92 0x1fca1a2c4f50a52 0x1de423a43478a52))) (q (q (w 0x7e42e68b2886c7 0x113c2e683ce86ef 0x13d422989e886f7 0x72e0e581fe871f) (w 0x2e920ffc6bf175d 0x3fa1dec25902ae 0x12b42ae43bf8022 0x1f0c4dc43c3821a)) (q (w 0x10ac37743cd93c2 0x101619184018dda 0x1aba15fc2bf1689 0x14d42f4440d8e2e) (w 0x114c29a862a881f 0x116e2a38d08887f 0x12542ab447d8dfe 0x134614989fe8957)))))))) (q (q (q (q (q (q (q (w 0x138e2de85c50191 0x139636e81e30dc1 0x5c03a81211569 0x14063e188568243) (w 0x1506486803d11f9 0xef654587a30779 0xdea2a6c4531a3d 0x137a1bdc4c3002e)) (q (w 0x834107872d07b6 0x2d542728c9489bf 0x9dc5f045618a56 0x16260df81fc8acb) (w 0x2e4a2d2c5c102d1 0x36644e545a98732 0x2bf466a84231712 0x121a2d9c6410e0a))) (q (q (w 0x109c24045b78a86 0x12fc2eac0750906 0x17be25f86ae8bd3 0x17d42ce4625852e) (w 0x18ae09686928beb 0x64e2e081f90325 0x12bc33dce5f0d2d 0x223c12d88de8da3)) (q (w 0xd4c0c38d608de3 0x13f449a41878652 0x25645f689408e4f 0x17d621085f48e63) (w 0x36fc44584a71239 0x1a5239bceaf0736 0x12245d8475f8b4e 0x1cde7448eaf0e6e)))) (q (q (q (w 0x24b4445849b1239 0x15dc5f3412d825a 0x1dde38c8ef48ec7 0x1dee27b8c43166d) (w 0x1e8e31a83110dbd 0x35243deca1f1799 0x1f467198de68f97 0x236248808d1821)) (q (w 0xf0a3ebc52b15b5 0x21042aa43c3886e 0x232423d88788fe7 0x32223fbc8fb1166) (w 0xc9c159480b8c5e 0x20de5618914905f 0x20f64a9886f102e 0xe242bf806715dd))) (q (q (w 0x253c441895111a6 0x28722bfc953122a 0x14a4426484184f6 0x17f2422c47308ee) (w 0x1b22426c5f9084a 0x2b5432d48799886 0x156e295855a9103 0x14ea0fdc1fb0ce5)) (q (w 0x1c4436b453b8a52 0x155c5cf8554911f 0x4642618572912f 0x22e62a38a58915b) (w 0xbbe28f82ef1a7d 0x7f61a888c503f9 0x136c15e80ab056d 0x1ad442c88010d9a))))) (q (q (q (q (w 0x46438c835a856f 0x23163808cd2917b 0x24d2463c42b18c1 0xe041e44127824e) (w 0x23bc361893691ab 0x39415a41b7836e 0x2f940db88028d87 0x233422c88ce836f)) (q (w 0xe241d98a7891af 0x2e542138a968767 0x10163228afd080a 0x22fa46cc42b15e9) (w 0x221e443893706ea 0x22fe1ba8453182d 0x247a443c8871289 0x242c446894b0786))) (q (q (w 0x1afc49e43c392de 0x506062814091bf 0x350a474c8491d75 0x29ec44148ef8a9e) (w 0x24361878c52920f 0x24cc3dec7bd14ed 0x35612e80d4923b 0x1afc49a49338406)) (q (w 0x257635f8950929b 0x25364ae894d126d 0x237e5c788df12d1 0x253401e8da312a1) (w 0xe861d0859c929b 0x16c2e289db0019 0x257e01e81ce92bb 0x59446c49618d12)))) (q (q (q (w 0x17145dc83a10b42 0x52c02d400b8016 0x3c29f8d1a8743 0x16c2e28081007a) (w 0x16c4ae800b12c2 0x14860f985208017 0x14820c3cd71030d 0x17140e185c50102)) (q (w 0xe8c04084e08a43 0x62c1e544e18a92 0x344468983991ac2 0x148427084cb0386) (w 0x171434486af0296 0x73a0c5c29500b6 0xf4344814b09c2 0x62c38b805b0b8a))) (q (q (w 0x664625814c8317 0xb0c6db8e1f0036 0x1a242a483a318c2 0x1c345805b0b8a) (w 0x5360c582950016 0x6c0a581870331 0xa542e28717004a 0x61c0a68960830f)) (q (w 0x16c01e800f0316 0x2e00580070d16 0x24040e28d3711d5 0xf4007895712b2) (w 0x2e00586891c7a 0x1e54494812911c9 0x14441d8cb90402 0x1b444188d305a2)))))) (q (q (q (q (q (w 0x25644ab8b0f1202 0x25340ef88bb05ce 0x171401e800f0d12 0x16a036c68b00b6) (w 0x1b400585c514d6 0x14f4161406d80b6 0x16c2e28a6a8253 0x31f40dc84ca829b)) (q (w 0x2f5c52e84e8830f 0x61c012818b98ee 0xa5438a81f9029a 0x1a24345800b00da) (w 0x62a005c05b0b8a 0xa3c14c871503f2 0x257a036c05b0b8a 0x1b402d85c5051e))) (q (q (w 0x2842036c6890016 0x52c270414d918e 0x1b602d85c500da 0x1a2438f85ef039d) (w 0xf5c4344187807a 0x62e344894d032e 0x1b401e800f12b2 0x65a0e7c05b0296)) (q (w 0x73a100c9591a46 0x73e02d86270c82 0x15e173809900ad 0x32ec71385630145) (w 0x14fc040829d09d2 0x171414c84c50516 0xe1405580568133 0x29ac2ce829d17b6)))) (q (q (q (w 0x73c344894d007a 0x1b404c81870d16 0x16c2e2800b0532 0x73c50d803d001e) (w 0x294a02bc05b0b8a 0x16b40c540998b8a 0x3c344894d0402 0xf44ac814b00da)) (q (w 0x262007c05b0016 0x16c02b800f0c4e 0x234419f88cc801f 0x17f4210897680af) (w 0x1b60cc8b7f0396 0x263a04cc2eb06a1 0x8720c3c4bf0746 0x170c357418b9446))) (q (q (w 0x139462b4199898e 0x27844088b1b1632 0x14bc3f489e30fda 0x32c1b089a88397) (w 0x1bba0e7c4db09b2 0xc84100c6ff0a8e 0x7260e48c8c843b 0x1c04145c31f0801)) (q (w 0xa7627b87d6852b 0x34e06980db0955 0x311a06dc6bd19d9 0x6b464c861501c2) (w 0xb450e8cd90086 0xd545af8589037e 0x1e243dc82df06a6 0x128423440438636))))) (q (q (q (q (w 0x191c52940e18d0a 0x1b842798a3a867f 0x219c47a44cb8d62 0x212436444e198e2) (w 0xd1e24b83468a43 0x158e44f8c0111fd 0x16865488aa511f1 0xd8a2f7c9af151d)) (q (w 0x1e9403384910a6a 0x237473a888d125e 0x24ba1b1c07d127a 0x17f649e894b0a52) (w 0x24c443e80510f95 0x22e230ac8b71242 0xa1c04c47a58e0e 0x14c627a85308133))) (q (q (w 0x12161cb84bd0909 0x1ea113c22711f9 0x1c061407b800e 0x30e00480c2800f) (w 0x32004c00900b9 0x19142fb400d8172 0x2e610a8d2680bb 0x1e8a1dec5b10779)) (q (w 0x9740b947a38d7a 0x15ae348856a82e7 0x1f42207c575081d 0x386420345758db2) (w 0xafe19582be880f 0x6320e4c2490391 0x1ac43c5418d840a 0x137e33f84de8f17)))) (q (q (q (w 0x119a048c09108d1 0x2fd21d3c3a7075e 0xebe1ff85f10c5a 0xa04090c4bd0241) (w 0x278c0018bcc87ff 0x18d418586de8007 0x29a421587768617 0x17c6307861b140a)) (q (w 0x113c2e683770cf2 0x9ec1a9463583f2 0x365c51447d1863e 0x7e4382831f0fa2) (w 0x1f5e2a18aec8fa3 0x284a424c48f11c9 0x19407f48678a8e 0x11643e987f508ee))) (q (q (w 0x1e5a032c49b0712 0x3fe27b85290e7a 0x209423c8a3d1405 0x11de35c886b1462) (w 0x3a5224dc4f50a75 0x16e4580453b8736 0xd1e22c83468e7b 0x1012206c27f0819)) (q (w 0x24723e9cc7b063e 0x1904529489f80a2 0x231e3838866916f 0x2366508842b1335) (w 0x134247ac2d117c5 0x1b82268c1190e32 0x19ca29bc537061a 0x24a62e081f90832))))))) (w 0x18e40ba81451859 0x28b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,126035128885297260759023640),(2,2804229396314603143186),(3,119857707450523),(4,107214464581781),(5,1121524964773929112),(6,873801142919995547),(7,136904902926505),(9,1144037462735388731),(10,2804229396314603192329),(15,11363464594523139940377),(16,1080933733517140009),(17,66527433515081),(18,1121520015763841193),(24,1315105519970877477),(25,309521583627854591288223998011),(28,1342130966160039973),(30,2089179),(31,106663500767381),(32,10403119253),(33,77380587588807590206177463),(34,905329640121639065),(36,309521885453314471244692078612),(38,1540297599323136022),(43,1008923976489754678),(45,16711991515),(46,1148547663124029642),(50,566248469858008235470719882518267756224520),(53,11437373174605322559519),(54,4868360206819979024034961137369224),(56,574462515688425413388788842632),(57,14362288217),(59,8191327264456335179927),(60,117660630564985),(61,117658684162199),(62,14631485523),(64,15571149003),(69,633893309865705405558735413273),(70,28412966746627935572230152),(71,84628312650745602659000328),(72,227807566622059739684645535752),(73,56826565858344053000761765658028654616),(74,886440030384639507981885308966),(75,132506655056073),(76,58337681374402168229200029),(78,1044962121640239302),(80,136905171460297),(87,8120606745),(91,12618716983882349740102),(92,2039989),(93,963875881494454336),(95,1013428677844066457),(96,9150269673678358126647),(97,119859854934171),(98,123158725328985),(100,1080956278068961333),(104,14020088499305101877301),(105,106389936675054051826049053),(106,314474552304843220764550643753),(107,136904701567177),(109,945844527437150500862756110395),(110,76473450493249244509110465),(112,12544330959009895309332),(115,16711901371),(121,11437233557518980227103),(122,810731503931039785),(123,12765696389844770185242),(125,72846082657525256110481568),(126,7748727257969705503761091743334431),(127,309516143240278371676124160032),(133,12986944728738331893789),(141,10200981525),(143,2535566150757731274730991352430630),(144,554662124779110559399995056281),(145,767561212363858469187100270645),(147,119861129764959),(148,1121523315909550295),(150,1117010368755073113),(151,129358678485806842428817443),(153,11476992165),(155,9298194909241751248952),(158,22972025781609006702493714),(160,102766959709391996261646389),(162,77380144844453266469634219),(163,574473698879504701157432172697),(164,767594764003532456677125578802),(165,136904701305001),(166,1121523866067984585),(167,1040449724912951465),(173,3800326546998761340946),(175,16643850296),(182,138554573168797),(185,309521886228221842476975431721),(186,1085496718383702182),(187,75263934175139728844816520),(188,1785939),(189,9187518980837935972488),(190,75264192573685146215563457),(191,12617969311018197213206),(192,11437233557518980341782),(194,1794174),(195,1121523315238166681),(197,309521885453314471244692078628),(198,6247170344760360234491669584904226),(199,101716705083529),(201,72846303896839356083912868),(202,12618009845614806229017),(203,115459500160690985425125486),(204,9445854489053589078169),(206,140204713058529),(209,1153061707239088311),(210,1053946778960019610),(216,1783494179231195164),(217,117659959459961),(218,1342132618984276011),(219,126039150806999361078837298),(220,75264524615074074403963049),(224,1711436586065240093),(225,15571149023),(226,139654084771951),(227,594281343638898664397738393736),(228,38388006751550968015790118),(229,464166252510196436849415471183415891910680),(230,128654740119714),(231,3858194992761150378942019781732511048234344466),(233,14131349997926532972614),(234,14093884496544566485039),(235,4686036005155095937084),(236,12215287859),(238,37782289566727783408115737),(239,127558852468905),(240,945879886451073128450752921647),(244,1153052911347630240),(245,138553499271261),(248,15532581899011788906521),(250,72846340749793457857699976),(253,596759038729728515203826811048),(254,594269556538388465365521072288),(255,15385066499264851099698),(256,140204444491966),(260,15385134055458016354354),(264,309514632083017363637305565236),(265,138555176222772),(268,7018303053351071206554092677324882),(270,1148554809278161079),(274,1711436586065731661),(275,1135026965750456384),(279,4686035980413735182361),(281,68628656687123194694084257069186605079),(285,7139962842307603423298379156488278),(296,9445854494552153727129),(307,7084306412612870471737),(312,3210012724991399206937),(316,9298240006268303139020),(325,140754602696887),(327,1121523865665151129),(330,140204444229815),(334,4686036005156035502171),(338,2474726349890018356042182915858482),(340,427441510614226947383157761527430728876050),(342,126458871218297),(343,70124486763725866201800840),(344,77380144830941915684274344),(347,8458235278461229534261077261115474),(351,11363878932286531870770),(352,945852084367270782053177573486),(353,1121523315909574871),(354,77380440019376194557911200),(356,1747605571018563643),(357,61662338072320388378099860),(358,37783433282878050377572372),(359,1531362417878695956),(363,22971952030670855738851356),(368,8043744286523381202967),(369,869297544702107805),(370,945856920660845050928582049886),(371,1144019870952112191),(372,112163139592373),(374,14362329171),(375,633901773564549400996802396320),(377,123159664394323),(378,1663173),(379,15237582615369187074103),(380,1080962877890748475),(381,9298226471827102138524),(383,8633913996089433268287),(384,77379554490087314971689112),(389,14093884496543895527471),(396,12618536770070012166166),(409,2089050),(410,96718677547956825762471968),(411,1032282),(412,96722921015237595484061756),(413,2576175537922880915004303784730697),(415,129208187412681),(416,1148554810352263390),(417,9187564039926101622920),(418,3579078225698190958617),(419,29319845736439719253172249),(428,100063678767145),(433,5111707026661596147591558800048190),(434,3763473600595984924690),(435,213860850753570),(438,14832697541),(442,1531277205727256601),(443,8892402623947866644649),(445,8892344063958369771673),(446,1153054011597512880),(447,1080966177231274111),(449,100066833408057),(451,19647332235249081842532390),(455,29319808685306892171640857),(458,999917328266715318),(464,136903895998633),(467,12544200346373626339399),(468,106389051217826614434390085),(469,75264524574546076341141640),(470,122060220752022),(471,60150041543046182576251049395557220370),(473,2109625644050017477236016997277734),(474,11363464594523139899417),(475,8560262138234816569415),(477,812120101089506725772176728089),(478,38387859366772102945759273),(479,446469076701820562752546226786487457005593),(480,999917328803635350),(481,7140032174809002039936242764709980),(482,123158725075033),(483,138553499295917),(486,1022595298862900288690424864850),(490,14757683507487614107671),(491,15385719596536963793082),(494,7343049353824129308331786556162090),(496,1071978770863800515),(501,111613517856939),(504,1135019818925662388),(505,309514329630070912962005499929),(508,12986944728738331992133),(509,9445854489603344892057),(510,32946217245302501107204124),(511,67707778903700019390783641),(512,17181958334),(514,9445881512852389888186),(515,114857251076368387841957948),(518,9187523507530461880503),(519,2576130970268040964355622477381702),(536,106390084249006641569701961),(537,138554371817629),(538,479174399413653635703409560396829521313816),(540,100067638714456),(542,11585118262331840045098),(543,314470019275912684102065250377),(554,26374463522),(555,11437274092114985525270),(557,140754603040993),(558,3894683212002009001029911754457138),(559,218259165700130),(560,15906611389),(561,1153061707239137467),(571,3732416491513628647105602029019206),(573,29319919527919613047644185),(574,140204444573921),(578,999917328266371222),(589,4169428084752399392841),(590,1144046259231162536),(597,106389936675054052161806368),(599,123155503849561),(601,1715938534814793778),(613,8154032906459023130686),(616,8892344059559786389657),(618,1085498367852109997),(622,4685914397519326462002),(623,540425889951718565415544299130610111635502),(624,139654889685115),(625,9187528014422650347573),(626,1720444884831944751),(627,13422764121),(636,104575662488404121520398365),(640,3121499),(641,1139543212849717450),(642,1148547113099509926),(644,12544222867670365020189),(645,15827743316089871400992),(648,139654083764327),(649,14093884488297558581335),(655,139103322218668),(656,14020507383000996872284),(664,106389051217826065685159967),(667,14093884496543090221087),(669,8523409192380991725769),(672,105561572720704),(677,13208949749344905003095),(678,37783433354953788840697906),(681,309514329740872988887852949536),(684,314473646274705433077383561248),(685,314469112544627459536508813344),(687,136355549610089),(688,34897276695314462619750924239202376176250294558764),(689,304924905640814036543842273782361848807477),(690,968378385771700377),(691,4612127424522687569973),(693,131954818097240),(698,115461714013202804663902302),(703,4868357730335400604925355436466258),(708,131953275003048),(712,130857454854359),(716,126457259958360),(717,126451421405291),(720,7464421968192137669240746486276137),(722,8892380109246989394082),(724,132507124949193),(726,1121528813467279513),(729,1148550411903099073),(730,900812292571930729),(731,123709488152726),(746,118761685704857),(752,999917328266616985),(756,136903627563161),(757,819738698890780713),(758,109959283810407),(759,115154353768900028120244272),(760,76473450497759441474683073),(761,342298863400632348),(762,1067482319874220235),(766,9298167939327274745951),(778,5152271845868825575347524215701590),(779,139104127639708),(780,77380587593332631518388400),(782,138554573168874),(783,115461086585174478713471070),(786,9445854489604284489881),(789,963880281621602408),(792,11363757331797655232537),(794,77380587593328782959190185),(795,7748194942241286634894014892326942),(806,1148550411030323383),(808,14020097521897586565173),(809,8892393620595224207441),(810,93696436785893249061896230),(813,106389641527147773230243913),(814,427441510614226947383157761527430594650130),(815,1080990367828877417),(821,72844901930781155238682784),(822,1080990367828877400),(829,100065759666264),(833,9187564039926101622980),(835,1927607717301207090),(845,66527433515064),(848,36876037950912123319640114),(852,126455112474680),(853,7896062248644240433304),(860,1720444883825385566),(864,15237492543925791449141),(865,995399983871516829),(869,14020606488581078204476),(871,136354878259256),(872,123157517369465),(877,1531272257656561693),(888,9371765728147974070329),(890,1148557009912447198),(900,968380584794800279),(901,1540282755513507910),(912,100067638714425),(914,213859441066002),(915,14630756445),(916,216058464321554),(917,216059135492124),(918,218257487577106),(919,220457182003228),(920,139653010899039),(921,302091525688104047968703103017),(922,14020088513050473570349),(923,136354945237081),(924,4612122903328927924249),(925,3547457),(926,111225344855139287552237609),(927,1148550411634589889),(928,103366404595866019574505491),(929,213310356422684),(930,314473646274547786197221392422),(931,217708402933788),(932,1720444883153936415),(933,222656205258780),(934,1144046258022211637),(935,26105724958),(936,118210990366873),(937,26575487006),(938,869299194237984938),(939,69124237313642618940594144473237594162),(940,72844901930781155104465056),(941,1860053722890649650),(943,15637356600),(945,15385134053259261534258),(946,3449113),(947,3514649),(948,3547417),(949,3186971),(950,3219739),(953,1896082519909613618),(955,72846082666534654589804701),(956,3514711),(957,309521886043776935682881765450),(959,3252519),(960,126455112474712),(961,1711436584052072507),(962,3547433),(963,3186987),(964,1139516821349032106),(965,520014602124716410713876761506771750051868),(969,3416373),(970,3449141),(971,12618036870511374032969),(972,136354878259288),(973,3547445),(974,9445881507353757933721),(976,3449143),(977,1720444883556589615),(978,140202833617079),(979,1387141674270367769),(980,767580859659038056000489144342),(981,3383611),(982,3416379),(984,126457260343401),(985,11585118262331840045082),(986,66527433400376),(987,2361467000100808409118),(988,1139516821147672730),(990,309521885453454100426131939348),(992,83571004604469),(993,3383643),(995,66525352886313),(996,3252549),(997,4686036004055382949908),(998,102762347536949624007352373),(999,3252551),(1000,631422266081186361973753061528),(1001,9445881512852389839031),(1002,3449161),(1003,123709488029849),(1004,3514697),(1005,3187019),(1006,3219787),(1007,215512802385979),(1008,114859537981652103437107245),(1011,873798943896707223),(1013,3579091736497744158749),(1014,3449173),(1015,27808503854852064005210137),(1017,13614134027244725272656),(1019,4340911079169309361682911909871680),(1021,3514715),(1022,15906439365),(1023,1906764406487333368679663697018905),(1024,3416411),(1025,1878068121400131634),(1027,3219821),(1028,10201538649),(1029,14093884491596093415511),(1030,66526963490869),(1035,3514721),(1036,9408884439712504668329),(1037,136901613240344),(1038,66528037240873),(1039,9298240007917838893258),(1040,3383655),(1042,3449191),(1043,3481959),(1046,3383659),(1047,9371810783939551215786),(1048,3481963),(1049,9371765743541136859193),(1050,4132561623149539852316),(1051,12987408609945915736156),(1052,11585118260682169860122),(1053,11363487116369768890393),(1054,14131286934329758564444),(1056,869297544702009494),(1057,8892402629997261037744),(1058,6937123881317732750351399316504646),(1059,421964591878044410544405806190540315934748),(1060,963872582959571002),(1061,4686036005156035461182),(1062,15839617194),(1063,119855156830301),(1064,131957099831405),(1065,15385404311570182062162),(1066,12654718666383810674710),(1068,3416445),(1069,304561662667983292341269348374),(1074,128654404575399),(1075,140754603008225),(1078,1540287703718486089),(1080,633893310309008307953239031960),(1083,450664581570143302662509568054),(1084,309521886043763423784488026186),(1088,115154353719353834746863689),(1091,102767328752396151299440746),(1092,4612172439626495467540),(1095,9335115474518916210876),(1098,105565331120191),(1099,58488323967010291819247385429252735001),(1103,4543799530858535879151136111239193),(1106,1540348726613835846),(1110,77379554481075717200683161),(1115,132506722296009),(1116,1153061707440464055),(1118,72846082535912671599263897),(1119,36875853496983832091836441),(1120,76473450493255292561400001),(1121,83571004678209),(1122,1148554810150625467),(1123,140203236532417),(1130,70125667467949220828856514),(1131,981902378725433398),(1132,1044962121640239305),(1135,138554170359931),(1136,1058450378587398298),(1137,126457259958377),(1139,864791194214801465),(1140,114855996508599304078729308),(1142,14020088508102268690485),(1143,140754603090135),(1144,943381040582274290378783801438),(1146,1711436583984963637),(1147,5030634336814818517032617540911297),(1155,12544470570598344048693),(1158,38388006895682099278700597),(1166,4543799530858535879151136111239188),(1172,72846562344937012799742121),(1177,38388006873149807222235177),(1187,8855446054064213532768),(1190,1917051),(1208,100063679094849),(1212,136354475982937),(1213,123159664599129),(1214,131956831363177),(1215,136355549855849),(1217,1117015867253129305),(1219,864791195288543289),(1220,66528037625944),(1222,66528037625912),(1223,972895730301067417),(1224,100063679021121),(1225,105565331071064),(1226,26307051550),(1230,105565331071033),(1231,1720444884026351671),(1232,58033051441885882312204330),(1234,3383607),(1235,1585320401255981136),(1238,8120885304),(1240,15033376824),(1241,3137877),(1242,76473450290568017609162921),(1243,2804229396314603241502),(1244,7748737179928536761279703933476946),(1245,9408961005855381840073),(1247,117659958665270),(1248,1148557009375576286),(1250,17046675579),(1251,136355549347945),(1252,37783101322572609528234026),(1253,1085496718316355754),(1254,1071985917487964323),(1256,11363757331797856657444),(1257,21944975390),(1259,1720444883154198590),(1260,544992184660041753),(1262,14020363234275937181756),(1264,3383679),(1265,3416405),(1266,3481969),(1267,1148544912062865577),(1269,139101912703165),(1270,77380144655277889710006432),(1271,869299193969549462),(1272,8438017250200515007395096481423410),(1274,1148524020402397338),(1275,1153061708514517182),(1277,1391679361644118066),(1278,1148557008704356545),(1280,1720444882952609847),(1282,139104396091548),(1284,1013431976379097238),(1287,1148548761762881719),(1289,140754603008222),(1290,1148544913472413879),(1291,14093884496543493054526),(1292,1148521271623344282),(1293,1071984270166646953),(1294,869297544769233046),(1296,1148524020133961878),(1298,9187564039927510933697),(1299,77380144655277889508679840),(1302,3383639),(1303,3468402265407464456212),(1304,3449175),(1305,14094177263506634522718),(1306,115457101795684295102701623),(1307,2072628),(1308,3137917),(1312,132506722296006),(1314,1013428127148728473),(1315,12544200349672228167709),(1316,66526359593015),(1317,14093884482799194873911),(1318,66526359593013),(1319,309521886043610281603397730324),(1320,1148550411634417830),(1321,130857454854345),(1322,77380144799411770624311449),(1326,1153054011328913584),(1327,1121528811856863385),(1328,131954818482281),(1329,14832672962),(1330,136904298930262),(1331,136903761068118),(1333,132506722296023),(1334,140754602934471),(1335,9335065933273479258269),(1336,1148544911525994665),(1337,70126220762173494508462216),(1339,14020088513049064382517),(1341,12544222869869388275737),(1342,123709555400905),(1343,105564391546937),(1344,72846304040963891955007624),(1346,38386789383549437392363545),(1347,309519166034519324153791078441),(1350,108202698242201286250930214),(1352,111225344864161882050404425),(1353,945862360605771472568673362030),(1354,13208440772759567261766),(1355,1071983718196240547),(1356,38388006895680451890364436),(1358,8855491120853054120061),(1359,1022576859977044981695816359966),(1363,314464276250909056229360156710),(1364,1540282755446136857),(1366,66526963572761),(1368,115459500160690985425125470),(1369,8120705049),(1371,66527433236505),(1372,4685954937063872184382),(1373,3137847),(1375,38388006868658302893932597),(1376,106389641527148872808980553),(1377,12987016787982040137801),(1378,108202919607636519910039593),(1379,12986944728738600329241),(1380,131956832206969),(1381,8121024609),(1382,140754602672239),(1387,309521885637935054162676383776),(1388,1715941285204705374),(1389,4686036005156035477596),(1391,115759333264081156944863273),(1392,1711436584052023349),(1393,1711436585461702748),(1394,14130642861308592717856),(1395,871541525538764336792886386759),(1396,140204444598497),(1397,8120770616),(1398,1013431976378949785),(1400,72846082666531905810735257),(1403,1720444884026744894),(1404,1153058407294771353),(1405,72846340934452039373889689),(1406,1153061708111864030),(1407,37783101309053563638005828),(1409,1711437685778645084),(1411,856682920299884818091206869026),(1412,65289890294415920855195784),(1413,11363464597822077575204),(1415,102266796671027),(1416,9445854480807251943593),(1417,1531277205794644036),(1419,103366367679854926216224793),(1420,14093884496542821703711),(1421,126941823295046977894154269),(1423,1040435979809480854),(1424,8634085152667758051421),(1426,1040435979876753577),(1428,72846562326919315621159088),(1429,123156108107928),(1431,130304208838818),(1432,89620667891861),(1435,1711436585126076507),(1436,855787295844130979),(1438,12080996517),(1439,12080865429),(1440,140754602934481),(1441,77379997207428838781845688),(1443,232759326963731764562383650841),(1444,9445818464106941358256),(1445,4686036005154961473596),(1446,1711436585461702716),(1447,12618144953603694714950),(1448,11363613216609780801565),(1450,14093884496543492792351),(1451,14020088513049399828509),(1453,130307832766626),(1454,132507057873052),(1455,9445602264933326889115),(1456,16040779926),(1457,65289410679062857581273236),(1459,129758144553179),(1460,1153054011597586608),(1461,1153054011329077424),(1462,77378373745326615895974041),(1463,14020390286112284713057),(1465,14020088513048997273653),(1470,1896082520513470514),(1473,1720444885033402430),(1474,14020097521898660306997),(1478,864791192536604731),(1481,1085498367583789254),(1482,129207583064226),(1484,8892402629444485013660),(1485,819747501359702073),(1486,34155733437280435375947804),(1488,1044957723593613448),(1489,9150593986731625611357),(1491,1144037465285902431),(1492,105565599555647),(1494,12617996334815991488534),(1496,123709555400902),(1497,2361390425161636970517),(1498,123159933796447),(1499,1720444882952659003),(1501,22971951954095916701679640),(1503,1148550411634155686),(1504,2039932),(1505,155585324793874),(1506,15385156568508015271989),(1507,14362091609),(1508,15034138713),(1509,948298945909191276010557317170),(1510,1531292598890332180),(1511,27505866598602031528951835),(1512,4685815302932482326556),(1513,38387453497865138430500917),(1514,1139534415615500477),(1516,112162871140533),(1517,123159665246297),(1518,1720444884227678255),(1519,1711436584052285500),(1520,968378385838825625),(1521,208915598630972),(1522,15705358435),(1524,999917878961954969),(1525,109962438058089),(1527,106389641527148872808865817),(1528,15385147566257972330546),(1529,2072696),(1531,1015928),(1532,8120967224),(1533,136901614297225),(1534,11363739317399145783337),(1535,1148550412104114359),(1537,1085496718383702214),(1538,3800475171834248282130),(1539,131956831412335),(1541,2804103279580172009500),(1543,968380035307593881),(1545,131957099847791),(1546,115461271246285942704291899),(1548,4381532826993660533366751557509173),(1549,1044953322190848072),(1550,1531274456746860563),(1551,1040449724912705686),(1552,1040449724912951449),(1553,38388006900180751506399285),(1556,8191322751511396016295),(1557,7084369478402897322081),(1558,102266125508775),(1560,115158818430465500423118952),(1562,1720444884831445023),(1564,991336),(1567,574473698252265855907775398024),(1568,66526963753016),(1570,77380144848956864553558189),(1572,218259971137554),(1574,2361390425161637003288),(1575,4686035998006323879961),(1576,84630378686081857726087176),(1578,12618009845614873600022),(1579,58487999441028388546216474327577231384),(1580,92367097372725),(1582,69521130735094477817208926),(1583,96718751551107552183230505),(1585,106392851332676941710590039),(1586,1711436584387567669),(1587,309514329740872988889262284853),(1588,1720444882751512638),(1590,9445818464107210014945),(1591,12617996333166656790595),(1593,12618144953603694714902),(1594,1720444883825385534),(1596,1085498367583641769),(1597,1153061708111863998),(1598,1121528812863496361),(1599,9187564039926101582008),(1600,1040437629345521833),(1601,106390158035981836896362576),(1602,123160134688920),(1604,1720444884026613847),(1606,11437274093764252966950),(1607,72846082657525255842046112),(1608,77380144848956864553558185),(1609,1148557008704299201),(1611,127008694264009),(1613,1062978718233223331),(1614,8486331036854419472534),(1615,77380144857966264442167465),(1616,7010609527556127654055),(1617,2474696634190365848155684715511833),(1618,1878069771674411100),(1619,4612194984016065863753),(1621,1711436585461702753),(1624,1711436586065690721),(1625,1765472632016830536),(1630,130857655181387),(1631,12544348968459931590729),(1632,1013432526402691176),(1633,103367843513966311968006217),(1636,348489191548201950221914901586512551051352),(1637,13691838661),(1638,2804229396314603225116),(1641,1153061708312879291),(1642,1148550411902787771),(1643,98966986522773),(1644,855785096552456355),(1645,1071986469458370723),(1646,11437553318590417379366),(1647,1711436585125765173),(1648,103371053648305536340049984),(1650,968374537346662553),(1651,1148520721666203814),(1652,106390158162085375443140688),(1653,1531292599292977220),(1656,117658147291287),(1657,100065961246871),(1660,1153061707440652503),(1661,96718677692073663307112473),(1662,140204444491991),(1663,1080994766009639021),(1667,77380439803184168842821785),(1669,140754603040983),(1670,130857655943211),(1671,309521886043781438182393307189),(1676,633898146602654634422681567400),(1679,37783433354953788840624178),(1680,37783433354953789176209458),(1683,2039860),(1688,4686035996358868475963),(1692,105564995936424),(1696,77380144848943669944123561),(1697,140754603090142),(1698,77077323035183657678020761),(1700,1711437685778645083),(1701,1121527164602491046),(1702,108202661326181395658629161),(1703,8707921659766498492578),(1704,139654889947259),(1705,100065759912085),(1710,131956831363160),(1712,15571148966),(1714,75264155603631956639121576),(1715,1067454278904684692),(1716,66527433334839),(1718,8121098313),(1719,140754602672223),(1720,103915929772194),(1722,8121024599),(1724,132506654941350),(1728,983092),(1729,32946032777861764011687964),(1731,126455112474729),(1732,132506990764234),(1733,108205576227017358930927714),(1734,7896071247043240837177),(1735,869297544769233062),(1737,140754603065569),(1741,4686036011202611175489),(1742,1040432681274646678),(1743,1153061708514156727),(1747,1878069771338784859),(1749,1040432131384615062),(1751,1040435979809628329),(1752,161083554103324),(1753,9445818464106941120593),(1754,77380144857964063808290984),(1756,132506654793897),(1757,869298094726373530),(1761,140204713033953),(1766,8781690619464139595927),(1769,127008492945623),(1771,12618117935304666701894),(1772,12544767872495180775492),(1774,72846082666532455566549145),(1775,117659959255191),(1777,1711473424000327772),(1782,72543445194081598597414971),(1783,9445881516151260446896),(1784,15033409629),(1785,123159664853081),(1788,123153825914967),(1789,139653010866271),(1791,66527433597001),(1792,105565331071080),(1793,123159664599144),(1794,14362288232),(1797,9372063005311704694879),(1798,123159664648287),(1799,12655029451594557562933),(1801,128658296529007),(1802,139653681225851),(1805,1148554809076883639),(1808,963880279540965462),(1812,1144037463138140328),(1813,16643727447),(1816,72846562344933714600403120),(1818,1148554809949536449),(1820,123158725075048),(1822,138554573144173),(1826,105565196886077),(1828,15033376872),(1829,15033376857),(1831,33249297426094277889024073),(1833,117661166936168),(1834,986394983572717723),(1835,756688308402659385),(1836,15385134050509878386741),(1839,100065759666233),(1845,77380144799411771899830473),(1847,945858734049547451274579886174),(1853,100067638714472),(1857,9297996782744386895935),(1860,136354475475033),(1865,864793395117137981),(1867,131406539489499),(1868,13423018073),(1871,15637356632),(1873,1720477324451766382),(1875,15704998011),(1876,633893007081312119729128022171),(1879,136353804386393),(1881,106663500800151),(1882,9445872506202152771771),(1883,77380144799411770624581785),(1884,8892344075503443386521),(1888,1058469622390153421),(1889,114856808354493030183444602),(1893,71333560148283137287602345),(1896,8121024585),(1898,77379554359467530467483801),(1899,900825486711267392),(1901,96718529974004236287385648),(1902,7932973754488771240105),(1907,2031849),(1908,123155503849576),(1909,873797844385079445),(1910,968380583385440407),(1911,1711491016589525117),(1917,12618608891985681645641),(1918,14020390286112150470748),(1919,12618608891992795234392),(1927,105561236906037),(1928,105565196853305),(1929,98964167204921),(1930,841866933275382580497449893942),(1932,14362288184),(1935,139653682085999),(1940,75263934269720270768119944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3aca4aec5471bb9 0x334a4afc0070186 0x19ba4b0c7050c7e 0x1cfa4b2c5bf088a) (w 0x1c1431f866f083a 0x45c0fb802c8e7f 0x1c64174835506a6 0x98c1378d8092cf)) (q (w 0x36024b4c8831142 0x2284480826b04ba 0x25b65da8efe92d7 0xe24207829512b1) (w 0x2544492894f091a 0x1ec402d893500fa 0x234c52f89150bd2 0x22ec13289550496))) (q (q (w 0x25a44b58e3d1142 0x19bc20d859c881f 0x103c2de864112ef 0x22ec13289550e2a) (w 0x22844b58e3d0c02 0x1a1c3bc896c881f 0x103a343cbdb00fa 0x14e407e49818172)) (q (w 0x14e62618c8e81fb 0x1e624c2c9811c55 0x1e6649289851302 0x2da41be84850ba5) (w 0x11045b0866e930b 0x1643a8802d0ba6 0x26140fb833d0452 0x15940b5813100ea)))) (q (q (q (w 0x1d4471c413199ca 0x361c3cc81310e32 0x25a41238e3d0c02 0x255412c88d312d6) (w 0x4c620788a11302 0x122448a85bb0d25 0x1d41d18483183e 0x255412c88d30262)) (q (w 0xcf64b488a11302 0x2a40238a991281 0x24944bc801d0992 0x11c2df8842808f) (w 0x1c641a58349067a 0x25a432082470c02 0x256409882fd1c7a 0x255412c88d3063e))) (q (q (w 0x25ac4ab88a11302 0x24542dd8ed0808f 0x1904300804712ca 0x4c4450898112aa) (w 0x169c01140479c7a 0x16a448a839f0b3a 0x27bc11f81670fce 0x25ac09882470c82)) (q (w 0x11c2b289251c7a 0x9644698969081e 0x11e450898112aa 0x2544098c6070be5) (w 0xcf624c869684b3 0x86c10b815d025d 0xc5c07e877f06ce 0x6c43a18bd105ae))))) (q (q (q (q (w 0x11c0b886b104b2 0x181419681bd0d8a 0x25442ee85d90db6 0x216401186cd0bda) (w 0x204440b87ed1462 0x139419e83a51026 0x12646fc86dd0dc2 0x7e4339412f8d62)) (q (w 0xcbc01185a71202 0x4bc2aa84ab085e 0x180437086dd0c4e 0x37e44a086b110a2) (w 0x1b1419e80470932 0x1cbc04283d4825f 0x6f419880d308f2 0x10c42aa84ab0762))) (q (q (w 0x216440b80230d9a 0x21ac434886f1462 0x37e44a086b1025e 0x141c011c33d0932) (w 0x1d46ce40859282 0x50c0c9412f8502 0x5761d1809c8287 0x64e38c864118d9)) (q (w 0x85e29781851769 0x1a2c073800f1c51 0x24cc6c0421b807a 0x16c49a84fd1202) (w 0x96645088d312aa 0x2b14411868b10a5 0x384c12c8a5f0f62 0x22844a886b310a2)))) (q (q (q (w 0x255402d817917ca 0x362a12cc94f11a6 0x47c41182fd159a 0x1abc0ec85a717e2) (w 0x1ec41d9411f8d16 0x131c5da8925122a 0x47c24484c5097e 0x55c12c89590dfa)) (q (w 0x11c4a8885111a6 0x5e44a78be51142 0x47e362895500b6 0x2ed449283b31229) (w 0x122426284bf098e 0x208c546892484b3 0x8144a08bf119fa 0x367c48a88eb0ace))) (q (q (w 0x1a2c35788bb0b92 0x253c5f2895104b2 0x214437e805b02f2 0x634246817e84b3) (w 0x2fc43c889250fea 0x1b0448a806100ea 0x22ec2e48243040a 0xa5434586af1202)) (q (w 0x2f944a886050c0e 0x1bf402d8179129e 0x5fe67388eb10a2 0x393c40085db09b1) (w 0x25b449289150fea 0x131425f84c7176a 0x5440a9817f0912 0x11c4a886b304b2)))))) (q (q (q (q (q (w 0x5e44a78be51142 0x1b1402d893509fa 0x169c1fd87b082a7 0x54e42886fd02a6) (w 0x73c2ed812b0b2d 0x20044138ceb09b2 0x1fd43fc803713c6 0x24d44b68687145e)) (q (w 0x245410b84510712 0x25046f8892500b6 0x122426284bf098e 0x254430286070d66) (w 0xa01bc94f17ca 0x22540e4412b89fa 0x2dca0bfc90111a6 0x24d40bc875b10ae))) (q (q (w 0x7640bf8959007a 0xa5c14889011176 0x1acc469811f02ae 0x25544a78be512a2) (w 0x2fa4093411f9142 0x256478f81d70a4e 0x1bf412881528393 0x54e142803710a2)) (q (w 0x24542f4843f1249 0x214463e8a5f0f62 0x24d401b894f17ca 0x54c78f895900b6) (w 0x7241688d80839f 0x13f40a981cf1202 0xdc348805b126a 0x25646118d2682a7)))) (q (q (q (w 0x240437e805b02f2 0x234c08f8c7d04a2 0x21445f2803702a6 0x189c6a540378d22) (w 0x225445081511696 0x2404722893302fe 0x1c4c38a89591be2 0x234c2de86af0dfa)) (q (w 0x47e428868b1176 0x1dcc035857d108d 0x1fac42e87a116fa 0x1144359824914ee) (w 0x72c31f895882a7 0x15541c283a70b3a 0xc3fa88110e16 0x1acc327821b126a))) (q (q (w 0x250442885bd12a2 0x85c0a984511be2 0x25046f88925122a 0x122426284bf098e) (w 0x1a2c45d81d9023e 0x1fc4a886050c0e 0x361a08fc8d3006e 0x22e20a9c5a71922)) (q (w 0x31420bfc8510e2a 0x23ac3f88a1d0ed2 0x1440ee801108d2 0x31f445d80471142) (w 0x3c7c21f8a670d16 0x245474c817f12b2 0x1544428827f18fe 0xdc441894f17ca))))) (q (q (q (q (w 0x16c49a84fd02f2 0x6e43d8417f8d8a 0x214413f817f18fe 0x641d5417f8d16) (w 0x3a641b88c7d089e 0x1fa45e6846d0912 0x1440bf81d90eb6 0x5e427e868b1176)) (q (w 0xdc441805b126a 0x2544359885117ca 0x5fc2de819282ff 0x11ea0bfc8510c02) (w 0x35c4418925042e 0x1a2c45d894114be 0x7260bf8df110a2 0x24d20e5c21b02f1))) (q (q (w 0x258407389590ac2 0x204410f82c711d6 0x1fc44f189e10f36 0x1441268a7b0fd2) (w 0x22ec4a886070d66 0x1a2c0ec81cb1be2 0x72448a849f10a2 0x7260bf894111a6)) (q (w 0x7244418297023d 0xd0420e866e8393 0x16f437e863f039f 0x2f94753845c84b3) (w 0x1e5c0ff87f48523 0x81422c8951129e 0x297c3f7888285af 0x116414882d7122a)))) (q (q (q (w 0xb1c10288510536 0xa464a084f71176 0x1b1416bc0470d51 0x220c25181dc865b) (w 0x2562197c85114be 0x1bf44698be51832 0x220c57c85e911b2 0xcbc480804900a2)) (q (w 0x81414d8ea70976 0x21442e584f7058e 0x1bf44868958867b 0x12fc2f4825111a6) (w 0x12b40ee425190a2 0x245412888830697 0x1c5464f433d867a 0x75c69886271202))) (q (q (w 0x21442e582c70c02 0xd9e2a88df91be2 0x79446982ff070d 0x2efc3388c7902a2) (w 0x13645f285df0c7e 0x3a9c22c85290ee6 0x217427b88510c02 0x24d44ee88570f86)) (q (w 0x97c44142ff807a 0x2492128c251067a 0x81414d825105fe 0x214437e85cb058e) (w 0x159a17fc03d126a 0x327c31f8be508a6 0x172c30082ff1202 0xf449a88510dfa))))))) (q (q (q (q (q (q (w 0x24d42958c6685ff 0x1224217800b0a0e 0x1c5463e86250cf2 0x21442e5860103f2) (w 0xbfc4ac8367124a 0x94400789348017 0xd9c492800b1202 0x4a005c2ff12b2)) (q (w 0x94600582150aa2 0x8542a8803d0025 0xdc15f42ff8016 0xd0439842bf840a) (w 0x6341ed84d90a4e 0x254430282bf0396 0x6ec09d87950f86 0x27740c5885d10ae))) (q (q (w 0x3a9c17f893509ee 0x8142a888510536 0x2c02388a1058e 0x1cfc148413b8d8a) (w 0x2494300803d126a 0x4c42887150c4a 0x24520c5c6c5008e 0xf449a832f0696)) (q (w 0x15440c5888304a2 0x1b140058047042a 0x220a09dc13b1202 0x127c0ee818b806e) (w 0x2454362800b008e 0x214409d85bd0b92 0x4ec2de805b126a 0x1524243400b90a2)))) (q (q (q (w 0xf04471413b8852 0x19cc21785550a4e 0x1d477386930276 0x249449a881703f2) (w 0x114422988611202 0x293419688d31106 0x2034057856715c2 0x214430085070942)) (q (w 0x6365f2800b12aa 0x38e20e5c7051bdd 0x19cc71885a70b9a 0x94642881f90c02) (w 0x2502148cc7910a1 0xbfe49282bf9882 0x116427b8e0f08e5 0xcbe32085a8865b))) (q (q (w 0x11a19ec851122a 0x214432086c518f2 0xd9e32088508697 0x168a1cfc7c712a9) (w 0xcf21d8c5c102ca 0xec402388a10f8e 0xec6362885106ce 0xec44aa85bd0b39)) (q (w 0x24d21d8c85106ce 0xe8c1d843b397c6 0x12641a586968763 0x2144300825912aa) (w 0x9661d88925067a 0x24d2148c3670521 0xf06475834b81ce 0x37e40098493065a))))) (q (q (q (q (w 0xe1415887131282 0x9644ac8e15067a 0xa4448083b1124a 0x214434588bb0b7a) (w 0x21442de83670b3a 0xec6249832c84b3 0xe7a1eac60512a1 0xa44450804704b2)) (q (w 0x25da12cc6c5067a 0x214430085bd0e2a 0x11c1cf825906ce 0xcf41b38c791142) (w 0x1d7a12cc8510d8a 0x214436285c1008e 0xcf602386948523 0x93e469824f057d))) (q (q (w 0x11c12d80451105 0x21434b88bb122a 0x25044698495049e 0x2142042c6c512b2) (w 0xf4042892514d6 0x2144148819304b2 0xf1467440858c02 0x220c3398045085e)) (q (w 0x1b14023825b03f2 0x5244a088510c02 0x21ac43787a1102e 0xc3c4868a011176) (w 0x21449a86410a56 0x214414881931282 0x964469820b0c02 0x21441488a6a8293)))) (q (q (q (w 0x9441a48ca084b7 0x11144b28d790ce6 0x8c45d891505b2 0x23ac12d8925049e) (w 0x13dc39f89590292 0x64c4a08085126a 0x96442886010c82 0x57449240238522)) (q (w 0x2924042c4890932 0x9644698d690b4e 0x29020a4c0231202 0x169c48a80730736) (w 0x21445248d690292 0x8c480825911a6 0x5263818d928047 0x73a0c9c00b1a4d))) (q (q (w 0x25542de86010dfa 0x25520e7c8510046 0x24d20c9c0230326 0x93449281dd0252) (w 0x9644698271094e 0x255434588bb058e 0x5441c341298046 0xa3c480859f049f)) (q (w 0x245416381291106 0x2504345844f1176 0x73c4ac830f0326 0x794337825911a6) (w 0x25542de86010ce2 0x93a094c8510046 0x240444a859f05a2 0x73c4ac85bd051e)))))) (q (q (q (q (q (w 0x1a2c45d825911a6 0x64e011895510a2 0x2174328817f1201 0x129c0288bcd0fda) (w 0x24d427e81931106 0x113c07388bb122a 0x19bc0e789590d16 0x16f4300867103ca)) (q (w 0x255409488eb10a2 0x1fb41ba41938046 0x11ea127cce91026 0x249410d81eb1bf2) (w 0x234c011895501ae 0x9464a086c504b2 0x2454256824f0695 0x2504011895504a2))) (q (q (w 0x8c4aa8d271106 0x1a9c08f424f92b2 0x47e011895504b2 0x240444a82d1070d) (w 0x54408f86af052e 0x93c34588bb0b3e 0x10bc09488eb0326 0x1804338866f03ca)) (q (w 0x214401189550b7a 0x96446981cf12b2 0x24d417b8856823f 0x2564345821b16de) (w 0x240412c88d3039e 0x47c38989410e2a 0x47e011895510a2 0x4a6011868b12a9)))) (q (q (q (w 0x216409488f51175 0x253418486df10d2 0x47c31f89590c4e 0x64e12c88d310a2) (w 0x64c0e4c1c91201 0x9640118955126a 0x267c07388ea8327 0x2564313802312aa)) (q (w 0x234c428811f0c7e 0x22ea0e7c19304b2 0x964469812915be 0x214408f863f12b2) (w 0x25540c9800f1142 0x25540e481cf0046 0x1e9a011c2590046 0x166208fc20313f6))) (q (q (w 0x4a648a84a50046 0x3adc48a88e31da1 0x64e42887190046 0x1b7431383770679) (w 0x72642886c513c2 0xaf412389ed008d 0x72442b8be30d2a 0x113c261895d12b2)) (q (w 0x330446f89350252 0x46442887190d8a 0x327a094c1930a4e 0x169c6c38153083e) (w 0x1c6401186010252 0x8c4a7412990a2 0x220c25886928327 0x113c6a041298252))))) (q (q (q (q (w 0x24542f681288393 0x64c30081f90392 0x1b1416b88510e32 0x7e40e441298046) (w 0x1c1447741cf8e32 0x54a127c8510437 0x249424a8693088a 0x21443008705049e)) (q (w 0x54e09489410046 0x3a5a127c44510a1 0x24d412786730856 0x180436684f309ee) (w 0x21440fc85a71c2a 0x254435c886910b2 0x54c4ac89411bf2 0x8c0948d870326))) (q (q (w 0x320c3958cb2849f 0x205c12786c701a6 0x254430386b910de 0x64c1ea88510c9e) (w 0x37e44a08495074a 0x1a4c094815312b2 0x34e0948941092a 0x392a127c1291c91)) (q (w 0x2e845f442518252 0x156a12cc4bd002e 0x31c49a872b1966 0x2cac642811d09da) (w 0x1e8c6c140c78206 0x21644f0825b880e 0x14cc408880f0e9e 0x250419585590aba)))) (q (q (q (w 0x3c7c70a86c512b2 0x4a46f881530046 0x1cac3f2843b0e86 0x193c0c989510c0e) (w 0x9c61d283d510a2 0x3842378b7d06f1 0x21ac12d42918fda 0x4143a7829110ba)) (q (w 0x1d0c3e48271010e 0x250419583d50362 0x38543628959074a 0x37c44a8860702a6) (w 0x1d62043c1290326 0x101c63a82bd05fa 0x2144362885d10d6 0x18404441058326))) (q (q (w 0x24d45be80150276 0x1d945e680e108de 0x42402781050fda 0x10946f880c7010e) (w 0x180422286730856 0x4a44a083d50c9e 0x54c70a8959074a 0x16c42d380d3124a)) (q (w 0x21440118d8703f2 0x64c12789510c0e 0x9643e088bb1106 0x34c49282510d2e) (w 0x8c1278d870b4e 0x540a386d0802b 0x361c0fc85a70252 0x56011824f10a2)))))))) (q (q (q (q (q (q (q (w 0x5448a85ed1bfd 0x560c981291282 0x2492027c023006d 0x255438a852911de) (w 0xf449a8851002a 0x2260bf8940810f 0x21e00a8955010e 0x31e00a817f12a9)) (q (w 0x16c49a852b0111 0x2554011808712b2 0x26cc4834087802a 0x25044a880370d72) (w 0x13f40438193018e 0x8c02d893508a6 0x21e45d801512aa 0x63447586431189))) (q (q (w 0x256445d802310a2 0x22600a8955010e 0x31e38a854708c5 0x23ac57082050965) (w 0x25640448941018e 0x2f9442888bb010e 0x24d422984fd129a 0x544aa802300b6)) (q (w 0x5600a89550d16 0x164c414877910d9 0x8c1d287b117ca 0x29da043c1930712) (w 0x79c09883bf0a1a 0x44047818312a2 0x24041ea88510c9e 0x1d9c4118859002a)))) (q (q (q (w 0x20ac3c288290fb2 0x64c1c48be50b26 0x1ec436280471142 0x21c0c58023074a) (w 0x21e011848d129a 0x256478f833b1281 0x2f9442886fd0e26 0xcea044c1930046)) (q (w 0x24d401e89591e3e 0x8c5f2810d01fe 0x23e00a89010326 0x20a418687d9077d) (w 0x31e1c48a951572 0x81447585470345 0x24d422c80651006 0x25040638959007a))) (q (q (w 0x444a88089011e 0x21c0aa804f1106 0x214432788a10f62 0x54480802317ca) (w 0x12340c9894d074a 0x21e10e895880cb 0xc8449a8d6f0761 0x2404428803d0dfa)) (q (w 0x64c1c4894d002a 0x2562005c00b11d6 0x1544005821708ee 0xa0c246838908e2) (w 0x2e0c9895100ca 0x28bc4758535010d 0x24d402884fd03ba 0x97c0058941001e))))) (q (q (q (q (w 0x8c03280371106 0x64c1c480151202 0x14a419b400b891a 0x2c69340378a5e) (w 0xdc1d88d268017 0xe244a680151202 0x396445d40658326 0x2c5c3fa80878d16)) (q (w 0x2f9442885ad1106 0x64c1c4894d0046 0x250422c800b11a6 0x21c411406580ca) (w 0x116403288a11a9a 0xe244a6802317ca 0x2e00588d30326 0x24d4032c02300b5))) (q (q (w 0x129c3de400b8016 0x2404441805109fa 0x19449a894d002a 0x263a043c68b1176) (w 0x17540434089884e 0x349a043c00b124a 0x12fc25b8883113e 0x253400a89010912)) (q (w 0x19449a800b124a 0x113420988708017 0x2c04340298052 0x21e37e88ee8017) (w 0x25340118be5023d 0x5448082d11106 0x1a2c22988d31176 0x19449a800b009e)))) (q (q (q (w 0x2c2cc89548017 0x255425283a50046 0x1f9c052400b8016 0x2bec1e8836b1dd6) (w 0x5c157844f0986 0x366c090892480cb 0x234c45d80651282 0x169c6c3824704c2)) (q (w 0x214434986971492 0x220c00589150046 0x23e00a89011566 0x123c492839715f5) (w 0x544808ab31106 0x214404784a11282 0xb5c2e6800b122a 0x245401188510d8a))) (q (q (w 0x190c337408f8016 0x1734381844f0c02 0x2564428800b122a 0x2ab448040c7811e) (w 0x193447540d3802a 0xdc524821111a6 0x8c5f284bd124a 0x2934428800b122a)) (q (w 0x23c4ac80c71282 0x13201bc0151202 0x90400180610fea 0x19bc52486e711a6) (w 0x2494293842b088a 0x193c30084bd006e 0x2c48a88510b9a 0x22ec0698883051a)))))) (q (q (q (q (q (w 0x31c4a084f7149a 0x23c4ac803d126a 0xf3a001c0151202 0x90422287e70726) (w 0xa3400b85cd055e 0x13600a8992806f 0xe5c070cdd71249 0x21741e78a31070a)) (q (w 0x1341908de3088a 0x245400b88510b9a 0x13dc06988830016 0xf449a80c71282) (w 0xc00a808f12b2 0x13401b8990809b 0x22ec06988830006 0x2c48a8851149a))) (q (q (w 0x31c4a080151202 0xb5c06389410942 0x3604001c0230d8a 0xdc02887bc806f) (w 0x13f44a680151202 0x2554011805b126a 0x10a41a140378006 0x113c357866f17f6)) (q (w 0x180425189410e26 0x214400189550b92 0xdc244800b122a 0x249460c8d268017) (w 0x25340118be50922 0xdc244800312aa 0x2c46980151202 0x250467e89248017)))) (q (q (q (w 0x2c4ac84a30922 0x2e0018955006e 0x2554005804f1105 0x178c68f40038006) (w 0x2e27b84590ef6 0x219a00ac5c51435 0x95c45740238dfe 0x299a01bc5eb10ea)) (q (w 0xbb419084890afe 0x11f42a884c50db2 0x1bfc2a386eb0c86 0x130401184b70402) (w 0x1fd423e81b6809b 0x220c1c4820b162e 0xf448a894f11a6 0x1b6417684c1098a))) (q (q (w 0x13e25b804d11d6 0x152a047c4fd0f05 0x13046a183d71046 0x1bfc22d831f009a) (w 0x1a24100804f0a8e 0x934651404d94ca 0x136011804c809f 0x1b2c42e81790ee5)) (q (w 0x764011847d17ca 0x1a2c01e89350d6a 0x31e01e81788047 0x8e3458e450045) (w 0x2f02069c47d1299 0x190c0a440238046 0x347a011c02301ff 0x13cc34489571c7a))))) (q (q (q (q (w 0x107c0638be50ad2 0x34c02686430c96 0x23ac10286ff08b6 0x151c34588bb043a) (w 0x1bfc2a386eb0046 0x220c02789248047 0x31c08c847f17ca 0x2ba40f484290c96)) (q (w 0x2c3c2a388d31c6a 0x1bfc17e831d063e 0x34c34588bb009a 0x23aa011c2010046) (w 0x13615e82c70566 0x882027c02312b1 0x14bc2a040c7827a 0x12942b540d38a52))) (q (q (w 0x171c5394105874a 0x47e31c85f88213 0x17fa090c2c70f4d 0x121421581298846) (w 0x4c603a8c9d0352 0x71209dc97d0d29 0x170c2cd413d807a 0x25420a4c95312a2)) (q (w 0x54e4a9894f0c52 0x2b8a0aac52d13a5 0x255c48a817f8bde 0x255a0c1c90103da) (w 0x25044508183109e 0x17140a485a712a6 0x60e4a881531c7a 0x60e0c180230389)))) (q (q (q (w 0x2fbc1af81550721 0x205c1dc83bb0cb6 0x2b8c42e88610faa 0x2504008843709ee) (w 0x55601185810b4e 0x55401184ad1281 0x5564a9862d126a 0x1574167852d1765)) (q (w 0x127c3f688170aaa 0x13dc658885d10c2 0x250449a832b086e 0x25340aa89530c5a) (w 0x71401181531c7a 0x22840a489150306 0x25444ab81530b8a 0x36ea09ec689027a))) (q (q (w 0x31ca0a4ca1d19e2 0x20420aac7e9145a 0x4f42c84183994a 0x23b4590418b8c4e) (w 0x62c0a9418d94ee 0x217436483c28317 0x64e4f187ed1022 0x6c62ce842714d9)) (q (w 0x79e4ac81b78e02 0x54a100c4270de9 0x304c313813d03ce 0x205c29889b683cf) (w 0x21e443083db07b2 0x2bfc29486031956 0x243c488891f0c5a 0x180c0bf42119232))))))) (q (q (q (q (q (q (w 0x13642ed873c82ff 0x204440a880113ca 0x24bc49e85fd0cb6 0x10dc0f685b902fe) (w 0x22ac4408caa82ff 0x7ac0bf889b113a 0x2f6c4a6821112a2 0x60c560417f83d6)) (q (w 0x23ec47c890b01a6 0x25040f5817f120a 0xbb40e2803d12a6 0x62c0f3814b1826) (w 0x11ca069c68902a6 0x83c1068a3106ca 0x2cdc005877b10ba 0xe143a0417f8a52))) (q (q (w 0x1794035859d075e 0x28c4418857d0bc6 0x217442f87730f42 0x180c313818d0406) (w 0x232a035c937119e 0x1ac32d891902fe 0x1b2443088171282 0x249448089570b02)) (q (w 0xbb45ed81eb1c7a 0xf406986891a4e 0x4f44a681e7038a 0x62c0a989531826) (w 0x4f43138a5280d7 0x304c027806b02a6 0x23b451c8af6809f 0xa41c0406b8612)))) (q (q (q (w 0x641a183d106d6 0x113c38985c90982 0x27c21385708053 0x1abc22786830756) (w 0xa426085c90e26 0x27c0f48db481a7 0x113c531836b0686 0x172438986af0052)) (q (w 0xd0a0a9c0d30982 0x54c162809f1996 0x13042e487130d5e 0x3462014c0d30052) (w 0x34c014802b082a 0xa62e48713089e 0x23f204fc74d11d5 0xedc38540d38a6a))) (q (q (w 0x2c4c24583710aaa 0x5fe51c8d4882a7 0x60e6a880e709c1 0x220c4698aa91249) (w 0x62e4358a31024e 0x34e47d80d319c1 0x14220c6c4c702a5 0x278c42c81c10cfa)) (q (w 0x243f38240838b 0x18f46c9400980be 0x9740928c0a80bf 0x200a0f3c21f0446) (w 0x119405a802f036a 0x1d0c3c6876b011e 0xb1c0f380350e96 0x8143f087930d6e))))) (q (q (q (q (w 0x33c5c28403087a 0x19443d683050f66 0xb1c5f1408f90b2 0x7ac57040cf90b2) (w 0x7b6067893483cf 0x87a047c08f1201 0x81412382970236 0x5ec450411b858e)) (q (w 0x7c00d88d30272 0x220c2608121076a 0xb1c102828f0d5e 0x171417c401f8e2e) (w 0x46c10a801f0b7a 0x23c0f6805b0f26 0x7c6328940803f 0xbc05a401f90b2))) (q (q (w 0x224c1268872811f 0x61201bc215006e 0x8c0f3411b803e 0x48608d88590d8a) (w 0xb1c0908be3127d 0x7e08d801f10b2 0x46e0dd8db10061 0x21644a080d11269)) (q (w 0x1c0c02f40d1807a 0x337c00180d100bf 0x2164365812190b2 0x116a09cc2c70d6e) (w 0x4e606881390e0e 0xe20bdc01f12a9 0x814153883903b6 0xc20c2c6b7058e)))) (q (q (q (w 0xc626b8803103a 0x10f20edcbe31271 0xbe01783030072 0xd401780310169) (w 0x89c0ed8b4d030a 0x1d2c3b8877d0f1a 0x87c5a881bb0e5e 0x100c0bd8f0f13a2)) (q (w 0x48409c8cdf0d9a 0xb1c3628205007a 0x1eb43c988590d6e 0x1ecc04781b4805f) (w 0x6d41544031887a 0x258a01cc3110626 0xe44198b251892 0x12c401803105fa))) (q (q (w 0x1d1c3b8878d08ca 0x364450872f0e96 0x2c2c111824704ca 0x1eb43c98205042a) (w 0x1b3466f84030e6a 0x216435b82c7005e 0x2d407c8030811f 0x814232804b1006)) (q (w 0xb1c3668cdf0f5a 0xc642c86b70382 0x405ac1250cb9 0xc410f8265027e) (w 0x1dac3c3877d030a 0x8140e082c90e96 0x1cd45a687ad0f26 0x1adc16386cd0806)))))) (q (q (q (q (q (w 0x6047885919be 0x4fc0c2803b0169 0x1dc43be878d1006 0x814397874b0236) (w 0x100c39a8b4d0f5a 0x337c35b82c70d9a 0x33c000403b90b2 0x200c01c82a68003)) (q (w 0x88c232804b0062 0x1e4c10280210076 0xb1c3668cdf0f5a 0x1adc0e08975019e) (w 0x193c16487870ed6 0x216400f8001005e 0x8625a853a8003 0x7ba017c2891179))) (q (q (w 0x1064337403183aa 0xe631c860f0bee 0x72a01dcb5f12bd 0x1c642a3856f082e) (w 0x34016408f889a 0x2d63218376801b 0x33e2238b6b0ad1 0x374a036c01700d9)) (q (w 0x19142c840d98a9e 0x125c42a88448237 0x248417088cf10fe 0x19fc33e86b51282) (w 0x49624b8b468243 0x49209cc2010b39 0x94c42d41258a52 0x17f446e8067092e)))) (q (q (q (w 0x4fe497894b1216 0x48447e8253119d 0x2232090c13f0d6a 0x486090887f0d6a) (w 0x46c27b83471249 0x250209fc8830b8a 0x6dc480813f0046 0x17209fc5c50c8a)) (q (w 0x13641e98b370c02 0x155c40888591002 0x233427b810d092e 0x235c02b88c911a2) (w 0x4e401e8121027e 0xe142cf81510236 0x19140db80150b3a 0x24d444180230b8a))) (q (q (w 0x494109410d807a 0x24bc4a5893d11ba 0x8c01e8883021a 0x46c0a8859d070a) (w 0x191409c80150b3e 0x1bf40d840158b8a 0x240416883b2821b 0x2ed423987f510b2)) (q (w 0x25044098c628243 0x2492092c4731462 0x8c5ed89570242 0x48636c82ed007a) (w 0x1b459e8b2f0bf1 0x434693868b0242 0x46c09c80150532 0x16742cf838502c6))))) (q (q (q (q (w 0x562e28645036e 0x1b616080e7032d 0x2a9a086c7271df9 0x237449782030492) (w 0x46e086893d1216 0x1e7c4808c8d11a5 0x23ac1738bf7003e 0x349c348811b01ce)) (q (w 0x46e34481830d16 0x1e844698cdd1201 0x25641d1811b10ba 0x191c2cf81511a4e) (w 0x46e0a580150b8a 0x46c090c6470b39 0x1714090411b8b8a 0x7ac0bc81408243))) (q (q (w 0x4861d181208273 0x1b3416984351249 0x1fc4a9894100a6 0x205c09c846912ae) (w 0x21bc3f68a3110b2 0x7ac36e886b10d2 0x2f6c0c1807d174e 0x267c02b86dc827f)) (q (w 0x21a400f8bf680af 0x4fc07388eb00ae 0x1a240c18d270d22 0x2f6c00a81d280af) (w 0x494492413f8242 0x1f40f58953024b 0x3a0a0a0cbdb01ce 0x349c0a088eb003e)))) (q (q (q (w 0x16741c2813f0dc2 0x46c19580570c4e 0x60c0a581210b8a 0x4fe344801512b2) (w 0x2f6c09f87f51149 0x15c313859d070a 0x52c08d832b0242 0x38342e2801512b2)) (q (w 0x15e090801512b2 0x220a09fcec104f1 0x13f40a0c8d3150a 0x255c0bdc925126a) (w 0x1a24693895901ce 0x15c14780150296 0x61608d81210b8a 0x5ee0bd8e8306c5))) (q (q (w 0x6140bd853f027d 0x1a243458d2712b2 0xa3c00a814b0242 0x562e2811b00ae) (w 0x300c0fc841b0ced 0x171400a86390e2a 0x562e2833f0236 0x15e60e806902a9)) (q (w 0x388208dc5cd193d 0x12e46a24121891e 0x55624788cc827f 0x171c1cd84bd0139) (w 0xe6c25a83ce82f7 0x6d602288a0830b 0xca20dbc1190a71 0x1c646ee83550a8e))))))))) (q (q (q (q (q (q (q (q (w 0x6d20e5c4c30232 0x207449541b586b2 0x1140e9c9ad1136 0x377c15c41db836a) (w 0x79e11480a30266 0x76e29f8eb903b5 0x72c291805903cd 0xa240e9844f191e)) (q (w 0x76c08c81b5008a 0x19ba0e5c4c305d2 0x105c0da842b0ebe 0x4642618571115a) (w 0x74c34681cb0892 0x74a0e5c1b5008a 0x6d402281cb0e32 0x139458d8c568397))) (q (q (w 0x72c0da82fe83a7 0x285c11884748397 0x1aa20edc6850a5e 0x1aa20f3c1b5008a) (w 0x2fe44a341ed812e 0x6d402281ed0d2a 0x79c0e58c970396 0x72e35e8e6e836b)) (q (w 0x90a0f3c5cd0791 0x139c34b407b80f6 0x228406a895683db 0x22ec46981d91202) (w 0x16b452f802881ab 0x80639380d483df 0x2044434819503a5 0x200c3b983170fea)))) (q (q (q (w 0x1d4a0cac45909ba 0x2f2c3968b1909ca 0x80c35081950af2 0xfdc3a3405780ae) (w 0x136439682d505a6 0x1d8c2bc86c90d9a 0x21a43b988591002 0xf449d419590d6)) (q (w 0x25244968e0b0a52 0x83600186c883a7 0x83e5258abb0ca9 0x2a42108c03d1769) (w 0x7ea109c4370fe6 0x55c10741fb8c86 0x85e3248324841f 0x87629384ed174d))) (q (q (w 0x1bba10fc9eb111d 0x17da110c6eb042e 0x68c11042238846 0x89e4f08a348443) (w 0x8c638b81191a0d 0x287418d803b1b75 0x111c718403b84fe 0x1962e680648487)) (q (w 0x9361cc8445079d 0x93e2d08a911131 0x257a108c2111bf5 0x93c2b140e381c6) (w 0x22ca000c001107e 0x60008891150e 0x6c2127c6fd13ed 0x94637e85bd0c7e))))) (q (q (q (q (w 0x16a129c64514a5 0x116449240218042 0x97648e893484b7 0x2314380842b0345) (w 0x97e27288968347 0x21dc42b822710f9 0x8443fb8a77189e 0x60c4ac89410a0e)) (q (w 0x2332113c2150d8a 0x28044df8f15031a 0x8542e785070422 0x7c43488110fea) (w 0x2564632885d0fda 0x72a0c6c9411a4e 0x72e475895901ae 0x25640e58c7d1561))) (q (q (w 0x35c02d41cb8976 0x6340e5852b126a 0x60c475801f10d2 0x349c4a089590d8a) (w 0x12ec2e788d8831b 0x15d463e82e48397 0x12ec63e8a3284c3 0x1b144ac81830a56)) (q (w 0x5bc3178c1a84cb 0x98430f826512a6 0xe9436281830dba 0x39c49a852b0b9e) (w 0x12ec4a08959031a 0x5bc03842618396 0x220c4808299002e 0x18041e98c9b0b9e)))) (q (q (q (w 0x29dc581820d09b2 0x1fb442c880106ea 0x72c130886b10d2 0x85436281830a0e) (w 0x24d429584531a4e 0x25044ac818d01ce 0x35c459e882e82df 0xc9c15b41cb987e)) (q (w 0x72c30f81a910d2 0x23c410641cb88a6 0x89c14c80170396 0x173c36281830a0e) (w 0x24d42958d27042a 0x25044ac818d01ce 0x62c36e41cb82de 0x297c2448cc90c4e))) (q (q (w 0x141c63e81f90e2a 0x14ac2e786c50306 0x25640c680e7126a 0x253a0c5c16f1282) (w 0x234c492848b00ae 0x60c28381cb0656 0x24d42958d270d8a 0x25044ac818d01ce)) (q (w 0x5454e405782de 0x15c0b789590316 0x2be4126871e8317 0x62c11384c7002e) (w 0x173c693816f00ae 0x1a2c06a40578d8a 0x25044ac86c50a0e 0x76c005416f80ae)))))) (q (q (q (q (q (w 0x278478a88870dba 0x217442b87ed1462 0x300c001820d0c2a 0x39c49a807d0732) (w 0x297c0098df311d6 0x1b140c185070d16 0x170c02b894112b2 0x2a72005c21102de)) (q (w 0x170c4ac800b067e 0x254a005c5c3029a 0xb544f0881104be 0x1243f489e30376) (w 0x14453d838f0f96 0x141c44180370946 0x234c101852b08a6 0x2eec5ce850a806f))) (q (q (w 0xb544378315062e 0x1b743a2860b0c12 0x55c1078adb03ae 0x2284125894f0c5e) (w 0x80c01b807f12a6 0x141c34588d31176 0x24d429586c50306 0x80201bc95900b6)) (q (w 0x16c3628a5f0d16 0xf3201bc03712b2 0x29ec02487e9057a 0x76445d88eb00a2) (w 0x220c12b868b0026 0x141c01b88d31142 0x114c4ac86c50306 0x15c005805b126a)))) (q (q (q (w 0x2b0c41a400b9282 0xfdc0668037922a 0x114c29584d909b6 0x6f443788171002) (w 0x8342eb86cd1606 0x141c4ac886910b2 0x378a024c6c50306 0x12449a405781ce)) (q (w 0x141c434885900ae 0x60c2958a328093 0x1f602489590d8a 0x12fc4f882491a4d) (w 0x24941058cfb1106 0x285c39d88d31202 0x23ac173886310b2 0x1f449a80e700ae))) (q (q (w 0x1b140c185070092 0x126005894112b2 0x4c007c015001d 0x39c475805b0d16) (w 0x13c56c820c80af 0x205c41b895280fb 0x5be283883c829b 0x14ac283814d10c1)) (q (w 0x2d5c2f9414d92b2 0x89446988bb16aa 0x141c3668b03037a 0x5bc272814d12a6) (w 0x256429586c50306 0x4d42fd414d8d16 0x5d4337841902d2 0x83430080150c72))))) (q (q (q (q (w 0x5be38a85bd1606 0x5d40b489cd1c51 0x62e2de80150c72 0x178c3a984df0ee5) (w 0xa7437084e5153e 0xc4698b551402 0x1f0c26c83d30316 0x5bc42e885713c2)) (q (w 0x1604345814d0c9e 0x2c36281830a0e 0x24d429584530092 0x1264a0895900ae) (w 0x183443081bd0d99 0xf7c26c877b0ff6 0x26541b987dd100e 0x245424f8cbf08ce))) (q (q (w 0x2d5427284530c9e 0x60c36e8e130bae 0x141c4ac852b0d8a 0x60c36e8c071282) (w 0x25644a0852b0d8a 0x2c0c65e820c829b 0x1fb43e1885d09b2 0x1b74313814d0fd2)) (q (w 0x114c36281830a0e 0x5364a089590a56 0x175c06681bd006d 0x1b3426c84db07ee) (w 0x200440b8b03041a 0x534434886f10b2 0x114c36281830a0e 0x234c4a089590a56)))) (q (q (q (w 0x2c02b89350092 0xd406580b28017 0x3bf40558dba8093 0x24d4229852b09b6) (w 0x1b3447582bd01ce 0x21a442c8801003e 0x2d8c44140578a0e 0x20442c48375006e)) (q (w 0x201440083510fda 0x257c34f80f701be 0xec02680ab167e 0x9fc50e831b1b76) (w 0x2c0c3458efd044a 0x1b3416982bd16ae 0x14ac283820d0bae 0x319447580e7126a))) (q (q (w 0x1b140c189531a4e 0x26e449a403792b2 0xfc2026c95901ce 0x189c40f87b70656) (w 0x1b8436e84e501f2 0x136c1e9804d00fa 0x24d4229852b09b2 0x8ac283829b01ce)) (q (w 0x60c3458d2700ae 0x215c3e189590d8a 0x1364a0800b006e 0x3134492848b15ad) (w 0x24d45db84f90bd2 0x1d241d087311106 0x1a2c02b8bdd0026 0x1f0c4ac86c50306))))))) (q (q (q (q (q (q (w 0x13447582c710ae 0x21743f68a7b12a6 0x141c693800b006e 0xe8449a40379282) (w 0xdc02bc4530026 0x2c345804d11d6 0x1363458056806f 0x13941b480b11809)) (q (w 0x14ac26c84db153e 0xe845f289350bae 0x4c3a4875b0296 0x814345818312b2) (w 0x215c02687c31a4e 0x1b1400f8c6510d2 0x193c00589410a0e 0x1eda026cd27006e))) (q (q (w 0x1b8427284db01f2 0x2f8c42b89e10f86 0xcac38a803b057a 0x39c49a84530456) (w 0xfd41bc405791d6 0x2474236849f06c2 0x26543e2876d0092 0x14dc26c84db0e9e)) (q (w 0x1fb44f087c309ca 0x141c328885d10ae 0x15c480852b08a6 0x23ac07389350a56) (w 0x60c2838d27009a 0x2c4a089590d8a 0xd402a400b806e 0x11a426d8ac70216)))) (q (q (q (w 0x21843f687c3102e 0xde229885d10ae 0x2fa2026c6fd1b3d 0x15600584bf0a9e) (w 0x240202bc54f0015 0x4e43f6885d14ee 0x11fc53686fd1376 0x141c36280571c36)) (q (w 0xf449a86b51282 0x64a02bcd270016 0x81447581a3009a 0x2f9400187e90eb6) (w 0x1a7c25d8d0b120e 0x141c3628d2700ae 0x24d435a84531282 0x15602a800b007a))) (q (q (w 0x1fc439d8e450671 0x114c4a08507120e 0x22ec005803d126a 0x2c635a8efc80af) (w 0x1fd41088bdb1dfd 0x2ce00588eb01a2 0xa146f981dd1035 0x2cc2e486af048e)) (q (w 0x8ac01e89351a4e 0x13447586fd00aa 0x85c09440b38016 0x26845f2819b0442) (w 0xbf419088eb0ace 0x24d422989410a0e 0x2c6938295007a 0xa1414180568197))))) (q (q (q (q (w 0x1a2c00582950166 0x2c065840080af 0x217451883188167 0x9040308bc717c6) (w 0x10f46868be48197 0xc8437288eb0ace 0x13641e980cb05fa 0x2f8c42b87ab0f86)) (q (w 0x349c02b80b31c8a 0x114c4a085070d16 0x84401e89350d6a 0x15e0058055052a) (w 0x122c38587cd134d 0x2722066c9250197 0x1241ef862d033e 0x1f143b587db0e9e))) (q (q (w 0xd840778379000a 0x136c1fc8ac3006a 0x205c234846709b2 0x215c43087ed0f86) (w 0x141c5f18ad710ba 0x24d2002c6b508a6 0x349a01ac03d17be 0x13602688eb058e)) (q (w 0x2b0c4098a311df5 0x2504283804d12a6 0x122402a82110016 0x216401a404d80ae) (w 0x141c0268eff0fea 0x154108800b1282 0x245402b84c70912 0x2a01ac057098e)))) (q (q (q (w 0x1aac50c404d8802 0x2f8c47482bd0642 0x2504283868b007a 0xd414a803d126a) (w 0x2cc356800b00aa 0x7c444140b380ae 0x218440b85570476 0xd414a80b310ba)) (q (w 0x15410880570912 0xd600589410a0e 0xe142e188191ac9 0x28c40f8870b10f6) (w 0x114c3f6846706e2 0xd421b803d126a 0x10bc2ab800b10ba 0x37cc108823b0aaa))) (q (q (w 0x25042838861102e 0x154128895280ab 0x2c14a80350016 0x24d47228be280ab) (w 0x2c14a8055007a 0x373424340558172 0xd450a805480af 0x2c02a854f0016)) (q (w 0x2ce379800a80ab 0x22640b9868b1169 0x24d435a80a111f2 0x2b0c18f82fd007a) (w 0xd40c382110a0e 0x2c37e89531282 0x378c430881700aa 0xd44a085070296)))))) (q (q (q (q (q (w 0x2c059831f141e 0x192c01a800b1426 0x1002050c0350016 0x70a059c6e30dd2) (w 0x28401a804d0d3a 0x4f40008952809b 0x6c40a585a70b7a 0xf449a86b50d16)) (q (w 0x1f4c14280030332 0xc8418f86e711d6 0x15405080b3009a 0x2452000c00b006a) (w 0x49201ac0030426 0x16741c2804d97b6 0x205c0a9892480ab 0x217443087ed1462))) (q (q (w 0x94c10880031962 0x141c2e184c701ae 0xf449a86b51282 0x298401a40a18016) (w 0xd0457e862712a6 0x2402059c1c30362 0x2b5c47582d1118a 0x2c2432581030aa6)) (q (w 0x7405986a50d46 0x24d435a89410a0e 0x349c000800b007a 0x2ce0508bdb0422) (w 0x2cc2e2864b0361 0x1544a940b38016 0x2cc37e86e50d3a 0x114c4a085070422)))) (q (q (q (w 0x284005803d126a 0x2ce25f80d880ab 0x2a02ac00b00aa 0x205c06540b38166) (w 0x217443087ed1462 0x1914001820d1a42 0x234c1c282030b3a 0x114c283804d124a)) (q (w 0x2b3401a404d8d6a 0x1342d3869d18f6 0x8445ed824f12a6 0x25042838d270166) (w 0x4005803d126a 0x30aa01ac0a100aa 0x401a89410d16 0x153c38086ea809b))) (q (q (w 0x136005804d0c96 0x234c441847b1175 0x44a08507124a 0xd402680558422) (w 0x15e439240358d16 0x43c1698775000a 0xe2c029804b086a 0x1fd462a80f10e16)) (q (w 0x122c28388110aae 0x2c6c39a8434800b 0x1423487ed10ba 0x114c28387f51022) (w 0x3332002c48b0d6a 0x1cd411284d906c2 0x216440081c508ce 0x114c283800513c6))))) (q (q (q (q (w 0x122002c48b0d6a 0x10ec2b387e30ed6 0x269c1d483f9019a 0x205c0838ceb09b6) (w 0x2b5c3f68a310f86 0xcb442e885710c2 0x141c53b82d104ba 0xf449a86b508a6)) (q (w 0x250424582110016 0x2402026c9251a4e 0x2542029c91514be 0x3440ff88eb19aa) (w 0x1e5c3fa81d91202 0x250445d8053129e 0x2c01e893508a6 0x1544a98001006a))) (q (q (w 0x12026c925009a 0x141c53b894f0936 0x81c5e140058d6a 0x3c43b985670092) (w 0x136c2ab8c6f0196 0x11a46758c1d18aa 0x1fb451887c3102e 0x1442e885710c2)) (q (w 0x122c35a84530a0e 0x1fc02689251176 0x24d44a0821100aa 0x1601a800b007a) (w 0x13600280870015 0x2542029c035129d 0x254c39980559a16 0x114c46981d91142)))) (q (q (q (w 0x2c01e89350d6a 0x14c002804d0002 0x2863e180f6810f 0x12ec5888af91855) (w 0x21c00280011282 0x254c6538054810f 0x25040298087122a 0x13602680050016)) (q (w 0x14b44ca806f0301 0x115c02440538ec2 0xc1c19a404980de 0x14c26d804901e6) (w 0x1ca439687610ede 0x1f0c39d85770af2 0x218c02587a10ee6 0xb3439c885d10ae))) (q (q (w 0x76448080b10492 0x114c283894f11a6 0x22ec02687010d6a 0x401a800508e2) (w 0x2504005803d126a 0x343c46940018d16 0xaea002cbe50006 0xb6c16e895f10ca)) (q (w 0xc6c01d8241047e 0x60c002800b84fe 0x13f422986c50046 0x1c5c69380e7126a) (w 0x23840b540058002 0x90411f82dd12be 0xd613f831b0076 0x12600084c114f9)))))))) (q (q (q (q (w 0x13610183090ead 0x113c512842702f9 0x63c5d040538b92 0x1abc227830116d6) (w 0x13040f787130b92 0x1b1406a405580a6 0x5b417d406f89fa 0xf4c05585f7056a)) (q (w 0x136426d82fd0c4e 0x14d46348c8900fa 0x215c4f087c3124a 0x114c36281831dfa) (w 0x2564073893509fa 0x1a2c03ec0010046 0x21e000804900aa 0x52c00a804f00d9))) (q (q (w 0x1a40ca404f92b2 0x92c0ab87a10472 0x202c469886b03b2 0x2284002894f006a) (w 0x170c45d8127124a 0x60c4ac828f12a6 0x39c49a84fd08a6 0x8c02480550d16)) (q (w 0x21c01287170d8a 0x50449240058002 0x8c49a84fd12b2 0x170c01a40558002) (w 0x1c5c260840d0016 0x1445d8055004a 0x39c024868b010e 0x9424e40058002)))) (q (w 0x4011868b000a 0x16c0938c148017 0x7c04f8869009e 0x2c4ac88eb0306) (w 0x1b140008023000a 0x5c68b1176 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711942269),(1,15704498285),(2,136902688071805),(3,119857707450523),(4,57430765657771709641752725),(5,1121528262973530237),(6,7527145383217088184475),(7,136904701599913),(9,1144037462735388731),(10,136904970133673),(15,1878137942200246325),(16,1121520016971981001),(17,17114800353),(18,1121520015763841193),(20,9187564039926101573800),(23,72846082535912671397937305),(24,7748633174526719900415395639951400),(25,309521583627854591288223998011),(27,63310081546393915813241529576878252084),(28,9445872508951938793703),(29,77380439915775808794747063),(30,2089179),(31,106663500767381),(32,10403119253),(33,77380587588807590206177463),(34,905329640121639065),(35,1135035760232996921),(36,136903627710589),(38,1030031402612367554613860556853),(41,1121528813467541697),(43,71939609662749817773220023),(45,16711991515),(46,1148547663124029642),(47,140203907703009),(50,596755108429326495972593049753),(53,314474553079809162431691153461),(54,945861453542372795429281546350),(55,58035154767085331089956955),(56,574462515688425413388788842632),(57,14362288217),(59,8191327264456335179927),(60,117660630564985),(61,7896035226495579611288),(62,75264487672041932634620029),(64,15571149003),(66,1044962115263864905),(68,1004421478589325465),(69,633893309865705405558735413273),(70,28412966746627935572230152),(71,77077913344498766945058976),(72,227807566622059739684645535752),(73,56826565858344053000761765658028654616),(74,886440030384639507981885308966),(75,132506655056073),(76,58337681374402168229200029),(78,1044962121640239302),(79,1144046259231064117),(80,15237560095721850101786),(87,8120606745),(90,9408924968810616201385),(91,12618716983882349740102),(93,963875881494454336),(95,1013428677844066457),(96,9150269673678358126647),(97,119859854934171),(98,123158725328985),(99,51176819464274150736473667243469864978),(100,1080956278068961333),(103,77380144830938618558873776),(105,846816881224440360062925398080),(109,945844527437150500862756110395),(110,76473450493249244509110465),(112,12618536783264554377286),(113,119859452272791),(115,16711901371),(122,810731503931039785),(125,72846082657525256110481568),(126,945889557857630063078484361247),(127,17114734817),(130,16107118665),(132,69822882502625414641688712),(134,14020507386303222882426),(141,77380144857966262361792681),(143,1085497268340842666),(144,117661166936153),(145,767561212363858469187100270645),(149,15385147569005946142744),(150,1117010368755073113),(151,1040449723704877209),(152,4766935774263393062232304699900057),(153,11476992165),(155,9298194909241751248952),(157,131956831363128),(159,77077323035183107922206873),(161,596756921522908011636685324451),(162,77380144844453266469634219),(163,574473698879504701157432172697),(164,64684652639374659366084760),(165,136904701305001),(167,1040449724912951465),(169,58492969240490099660547452736063111255),(170,963870383936315446),(173,3800326546998761340946),(174,127558852739287),(175,16643850296),(185,309521886228221842476975431721),(186,1085496718383702182),(187,75263934175139728844816520),(188,1785939),(189,1040449724912836761),(191,1724948484660756571),(193,139654890201211),(194,70126220946838673564442760),(203,115459500160690985425125486),(206,140204713058529),(210,1053946778960019610),(217,117659959459961),(218,7416460412427028340857),(219,8892344074403931758745),(220,75264524615074074403963049),(224,1711436586065240093),(227,594281343638898664397738393736),(228,77380144848953015792959657),(230,128654740119714),(231,8892393616748611903657),(233,1117015867252473951),(234,14093884496544566485039),(235,4686036005155095937084),(236,12215287859),(239,127558852468905),(240,945879886451073128450752921647),(243,72845750562080487003160745),(244,1153052911347630240),(245,138553499271261),(246,13422764088),(247,1121528813467541657),(250,72846340749793457857699976),(253,631422266524083873872883318952),(254,594269556538388465365521072288),(260,15385134055458016354354),(262,1711496509650845788),(268,7018303053351071206554092677324882),(269,140203907539137),(270,76775054677783553795899487),(271,9335115474518916300993),(273,130857723322591),(279,4686035980413735182361),(280,9187491964739139371161),(281,68628656687123194694084257069186605079),(289,8892402629996791210160),(300,8560257634634317504665),(301,14362042451),(307,7084306412612870471737),(325,140754602696887),(327,1121523865665151129),(338,2474726349890018356042182915858482),(342,126458871218297),(344,77380144830941915684274344),(353,1121523315909574871),(357,61662338072320388378099860),(359,1531362417878695956),(369,869297544702107805),(371,1144019870952112191),(372,112163139592373),(374,14362329171),(375,633901773564549400996802396320),(377,123159664394323),(378,1663173),(380,1080962877890748475),(383,123159664599096),(384,77379554490087314971689112),(389,14093884496543895527471),(407,16175128777),(409,2089050),(411,1032282),(418,3579078225698190958617),(438,14832697541),(443,8892402623947866644649),(445,8892344063958369771673),(446,1153054011597512880),(447,1080966177231274111),(449,100066833408057),(458,999917328266715318),(467,12544200346373626339399),(470,122060220752022),(478,38387859366772102945759273),(480,16710844474),(482,123158725075033),(483,138553499295917),(486,1022595298862900288690424864850),(494,7343049353824129308331786556162090),(496,1071978770863800515),(501,111613517856939),(505,309514329630070912962005499929),(508,12986944728738331992133),(510,32946217245302501107204124),(511,67707778903700019390783641),(514,9445881512852389888186),(537,138554371817629),(540,100067638714456),(543,314470019275912684102065250377),(554,26374463522),(559,218259165700130),(560,15906611389),(578,999917328266371222),(599,123155503849561),(613,8154032906459023130686),(616,8892344059559786389657),(618,1085498367852109997),(625,9187528014422650347573),(627,13422764121),(640,3121499),(641,1139543212849717450),(642,1148547113099509926),(648,139654083764327),(649,14093884488297558581335),(655,139103322218668),(656,14020507383000996872284),(667,14093884496543090221087),(678,37783433354953788840697906),(687,136355549610089),(690,968378385771700377),(693,131954818097240),(708,131953275003048),(716,126457259958360),(722,8892380109246989394082),(726,1121528813467279513),(729,1148550411903099073),(730,900812292571930729),(731,123709488152726),(752,999917328266616985),(758,109959283810407),(760,76473450497759441474683073),(762,1067482319874220235),(779,139104127639708),(780,77380587593332631518388400),(782,138554573168874),(789,963880281621602408),(792,11363757331797655232537),(794,77380587593328782959190185),(795,7748194942241286634894014892326942),(808,14020097521897586565173),(809,8892393620595224207441),(815,1080990367828877417),(821,72844901930781155238682784),(822,1080990367828877400),(829,100065759666264),(845,66527433515064),(852,126455112474680),(864,15237492543925791449141),(865,995399983871516829),(871,136354878259256),(872,123157517369465),(888,9371765728147974070329),(900,968380584794800279),(912,100067638714425),(915,14630756445),(917,216059135492124),(923,136354945237081),(932,1720444883153936415),(935,26105724958),(936,118210990366873),(937,26575487006),(938,869299194237984938),(940,72844901930781155104465056),(941,1860053722890649650),(953,1896082519909613618),(955,72846082666534654589804701),(960,126455112474712),(961,1711436584052072507),(964,1139516821349032106),(965,520014602124716410713876761506771750051868),(969,3416373),(970,3449141),(973,3547445),(974,9445881507353757933721),(976,3449143),(978,140202833617079),(980,767580859659038056000489144342),(982,3416379),(984,126457260343401),(986,66527433400376),(988,1139516821147672730),(993,3383643),(995,66525352886313),(997,4686036004055382949908),(999,3252551),(1000,631422266081186361973753061528),(1003,123709488029849),(1005,3187019),(1006,3219787),(1007,215512802385979),(1008,114859537981652103437107245),(1011,873798943896707223),(1014,3449173),(1022,15906439365),(1023,1906764406487333368679663697018905),(1024,3416411),(1025,1878068121400131634),(1028,10201538649),(1029,14093884491596093415511),(1035,3514721),(1037,136901613240344),(1040,3383655),(1042,3449191),(1046,3383659),(1050,4132561623149539852316),(1053,11363487116369768890393),(1056,869297544702009494),(1060,963872582959571002),(1061,4686036005156035461182),(1062,15839617194),(1068,3416445),(1084,309521886043763423784488026186),(1092,4612172439626495467540),(1110,77379554481075717200683161),(1115,132506722296009),(1116,1153061707440464055),(1118,72846082535912671599263897),(1119,36875853496983832091836441),(1120,76473450493255292561400001),(1121,83571004678209),(1123,140203236532417),(1130,70125667467949220828856514),(1137,126457259958377),(1139,864791194214801465),(1143,140754603090135),(1146,1711436583984963637),(1147,5030634336814818517032617540911297),(1172,72846562344937012799742121),(1199,119857237680279),(1203,72846082585455016682127541),(1208,100063679094849),(1212,136354475982937),(1213,123159664599129),(1215,136355549855849),(1217,1117015867253129305),(1219,864791195288543289),(1220,66528037625944),(1222,66528037625912),(1224,100063679021121),(1225,105565331071064),(1230,105565331071033),(1234,3383607),(1238,8120885304),(1240,15033376824),(1242,76473450290568017609162921),(1248,1148557009375576286),(1250,17046675579),(1251,136355549347945),(1253,1085496718316355754),(1259,1720444883154198590),(1260,544992184660041753),(1262,14020363234275937181756),(1264,3383679),(1265,3416405),(1266,3481969),(1267,1148544912062865577),(1269,139101912703165),(1272,8438017250200515007395096481423410),(1274,1148524020402397338),(1278,1148557008704356545),(1280,1720444882952609847),(1282,139104396091548),(1284,1013431976379097238),(1287,1148548761762881719),(1292,1148521271623344282),(1296,1148524020133961878),(1299,77380144655277889508679840),(1302,3383639),(1304,3449175),(1307,2072628),(1314,1013428127148728473),(1315,12544200349672228167709),(1318,66526359593013),(1319,309521886043610281603397730324),(1320,1148550411634417830),(1322,77380144799411770624311449),(1326,1153054011328913584),(1331,136903761068118),(1333,132506722296023),(1335,9335065933273479258269),(1336,1148544911525994665),(1337,70126220762173494508462216),(1342,123709555400905),(1343,105564391546937),(1344,72846304040963891955007624),(1346,38386789383549437392363545),(1353,945862360605771472568673362030),(1355,1071983718196240547),(1366,66526963572761),(1369,8120705049),(1371,66527433236505),(1375,38388006868658302893932597),(1380,131956832206969),(1381,8121024609),(1392,1711436584052023349),(1394,14130642861308592717856),(1395,871541525538764336792886386759),(1397,8120770616),(1398,1013431976378949785),(1400,72846082666531905810735257),(1409,1711437685778645084),(1411,856682920299884818091206869026),(1412,65289890294415920855195784),(1415,102266796671027),(1421,126941823295046977894154269),(1423,1040435979809480854),(1426,1040435979876753577),(1428,72846562326919315621159088),(1429,123156108107928),(1432,89620667891861),(1435,1711436585126076507),(1436,855787295844130979),(1440,140754602934481),(1441,77379997207428838781845688),(1444,9445818464106941358256),(1447,12618144953603694714950),(1453,130307832766626),(1454,132507057873052),(1459,129758144553179),(1460,1153054011597586608),(1461,1153054011329077424),(1462,77378373745326615895974041),(1473,1720444885033402430),(1474,14020097521898660306997),(1478,864791192536604731),(1481,1085498367583789254),(1482,129207583064226),(1484,8892402629444485013660),(1485,819747501359702073),(1489,9150593986731625611357),(1492,105565599555647),(1494,12617996334815991488534),(1496,123709555400902),(1498,123159933796447),(1506,15385156568508015271989),(1508,15034138713),(1510,1531292598890332180),(1511,27505866598602031528951835),(1513,38387453497865138430500917),(1514,1139534415615500477),(1516,112162871140533),(1520,968378385838825625),(1521,208915598630972),(1522,15705358435),(1524,999917878961954969),(1525,109962438058089),(1529,2072696),(1532,8120967224),(1534,11363739317399145783337),(1535,1148550412104114359),(1537,1085496718383702214),(1543,968380035307593881),(1545,131957099847791),(1552,1040449724912951449),(1556,8191322751511396016295),(1558,102266125508775),(1560,115158818430465500423118952),(1562,1720444884831445023),(1564,991336),(1570,77380144848956864553558189),(1578,12618009845614873600022),(1580,92367097372725),(1582,69521130735094477817208926),(1583,96718751551107552183230505),(1588,1720444882751512638),(1593,12618144953603694714902),(1596,1085498367583641769),(1600,1040437629345521833),(1604,1720444884026613847),(1607,72846082657525255842046112),(1609,1148557008704299201),(1611,127008694264009),(1613,1062978718233223331),(1633,103367843513966311968006217),(1642,1148550411902787771),(1643,98966986522773),(1644,855785096552456355),(1645,1071986469458370723),(1650,968374537346662553),(1651,1148520721666203814),(1656,117658147291287),(1657,100065961246871),(1660,1153061707440652503),(1663,1080994766009639021),(1669,140754603040983),(1683,2039860),(1692,105564995936424),(1700,1711437685778645083),(1703,8707921659766498492578),(1705,100065759912085),(1710,131956831363160),(1712,15571148966),(1715,1067454278904684692),(1716,66527433334839),(1718,8121098313),(1722,8121024599),(1724,132506654941350),(1731,126455112474729),(1732,132506990764234),(1734,7896071247043240837177),(1735,869297544769233062),(1741,4686036011202611175489),(1747,1878069771338784859),(1749,1040432131384615062),(1751,1040435979809628329),(1753,9445818464106941120593),(1756,132506654793897),(1757,869298094726373530),(1761,140204713033953),(1772,12544767872495180775492),(1774,72846082666532455566549145),(1775,117659959255191),(1782,72543445194081598597414971),(1784,15033409629),(1792,105565331071080),(1793,123159664599144),(1794,14362288232),(1798,123159664648287),(1812,1144037463138140328),(1820,123158725075048),(1826,105565196886077),(1829,15033376857),(1833,117661166936168),(1834,986394983572717723),(1835,756688308402659385),(1839,100065759666233),(1845,77380144799411771899830473),(1853,100067638714472),(1860,136354475475033),(1865,864793395117137981),(1868,13423018073),(1871,15637356632),(1873,1720477324451766382),(1875,15704998011),(1876,633893007081312119729128022171),(1879,136353804386393),(1882,9445872506202152771771),(1889,114856808354493030183444602),(1893,71333560148283137287602345),(1898,77379554359467530467483801),(1899,900825486711267392),(1901,96718529974004236287385648),(1902,7932973754488771240105),(1908,123155503849576),(1909,873797844385079445),(1910,968380583385440407),(1911,1711491016589525117),(1918,14020390286112150470748),(1928,105565196853305),(1929,98964167204921),(1932,14362288184),(1935,139653682085999),(1940,75263934269720270768119944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220c02680bf11a5 0x21640c189011076 0x25645f1885d0f2a 0x8c260868b1d26) (w 0x2c01089350d8a 0x23ac69382050002 0x9417c400b800a 0x8c4ac868b0016)) (q (w 0x2e00288eb0002 0x21f2007c00f00b5 0x24d40698abf045e 0xa0c5c68049001e) (w 0x7c3fa80530052 0x1c4c2e486af1a4e 0x14475800b03de 0x4260802312b2))) (q (q (w 0xaf4073803a800b 0x60c57086cd11d6 0x349c36280010046 0x18045b380028017) (w 0x16c07388eb1112 0x349c028800b0e4e 0x317c3f088348043 0x175c4758ba9040a)) (q (w 0x24d4287800301ce 0x240447a8651170a 0x7043df87af12b2 0x8c0c18d2710ba) (w 0x47a012c6c50002 0x3243008003028a 0x39c47584e31112 0x4011895900b6)))) (q (q (q (w 0x349c441826300a2 0xc543a740299142 0x299c08889f10eea 0x2a144f18c35124a) (w 0x5e439382cf0122 0x7644698029126a 0x9419587170042 0x154442e886b0382)) (q (w 0x4011818312b2 0x24540088e990d8a 0x220c1318051000a 0x23aa010c8a11a4e) (w 0x2f3449a80e70c62 0x14401087ed0f2a 0x144418e991142 0x108467f40219a4e))) (q (q (w 0x150c23f8429004b 0x39144928a670372 0x21744a786cd1986 0x1fa43f68015145a) (w 0x1443e584690006 0x13f448a88831d32 0x84007893508a6 0x8c0c189590aa2)) (q (w 0x349c00286c50002 0x7a4012847e8043 0x2c0c88f290a86 0x1c5c14781191daa) (w 0x60c3668efd057a 0x16b426286c50046 0x24d427e80210002 0x326c776400b801e))))) (q (q (q (q (w 0x12047518421073a 0x249429380bf08fe 0x215c4f0880b0dba 0x544a785110016) (w 0x60c4ac86010006 0x24d426286c50046 0x42d68953001e 0xb4c527400b8042)) (q (w 0x56c11680310096 0x234c2bb878f0246 0x163c2ca874f03b2 0x4041d381d5017e) (w 0x1b7432b8659124a 0x14442d5880b1096 0x1e843f684fd08a6 0x217c4f2885d104a))) (q (q (w 0x966a4885713c2 0x234c147806b1201 0x52c2e28c1312a2 0x2c012894f002a) (w 0x8c0c18959122a 0x131469380050d8a 0x254c007893502e2 0x2e01080010b5a)) (q (w 0x234c4058be11249 0x206c4a789e105fa 0x240442b81730612 0x24d414784fd021a) (w 0x256402d85d11142 0x1b1400080230306 0x2c03f8d27000a 0x22007c02112a6)))) (q (q (q (w 0x8c40bb816705ba 0xdfc03e8d8f0636 0x8c4ac8285017e 0x2c00e8001098a) (w 0x260078021000a 0x8c04f8f2900f9 0x2c00e80011a4e 0x260048021000a)) (q (w 0x3c00485430585 0x16f453540098002 0x150c240400f8012 0x560008021098a) (w 0x96223854315e1 0x24d400a807500de 0x8c4ac800f00b6 0x4004800b0042))) (q (q (w 0xdbc66b87e6801f 0x108c213836d01d6 0x111c7948ddd0ae6 0xa5c05381770e26) (w 0x83200ac4c50232 0x19d2014c7b11862 0x15ca018c5f91a72 0x2d7408a80a901d6)) (q (w 0xa431e84470062 0x24d427e806f050a 0x8c0c1895900b6 0x5438984c50d8a) (w 0x2c00e8009001e 0xa600080050042 0xf02018c2b10b39 0x21a442c801f1a92)))))) (q (q (q (q (q (w 0x189c31c806d0006 0x349c362818312b2 0x14005801d002a 0xa42de86af050a) (w 0x840048713098a 0xc40008023001e 0x3c00a80290b7a 0x2c00e80090e26)) (q (w 0x600280010042 0x31a2002c5430601 0x1a2c000400982fe 0xd4433483548003) (w 0x3e0fc8ed48017 0x5622780dd191d 0x136200ec29316d9 0x7f200fc3d909f6))) (q (q (w 0xb6418d83550e32 0x99a010c11904ee 0x86429040239cae 0xa634088591002) (w 0x1b24366878b07f9 0x21744358b1b0aaa 0x3582018c6b11026 0x38c1594035847a)) (q (w 0x12652281b48077 0x22f2025c5470e45 0x2cac335404f83f2 0x15604782e880a7) (w 0x16e0fc828706a5 0x69c1f283eb0019 0x1b5c3bb8a04801b 0x17c2034c71901ba)))) (q (q (q (w 0x38c15d406b8cc2 0x1be2a78a0e80db 0x3bb203ec273047d 0x17045b54087872a) (w 0x153c242408f83f2 0x44ab409180ea 0x1b459c40018d12 0x369c434406d826a)) (q (w 0x3a42098522813f 0x151c2b8856907a2 0x173401e844f0986 0x27144ab40a7802e) (w 0x1ad44ab40a9807a 0x1bca054c0a9126a 0x12e00086ed0096 0x2ae2fc800d0bed))) (q (q (w 0x190c325813712dd 0x25cc1908241048e 0x9c4af40b18002 0x2552013c1a5035a) (w 0x12bc34b40b38002 0x90414082470166 0xea05cc0ff0642 0x252013c1a5004e)) (q (w 0xee00088250d2a 0x2c401d885d1d85 0x2e413a804b12fe 0x544054816b1082) (w 0xc841208247048a 0x584367403b8002 0x90412382450076 0x1a5201dc0010642))))) (q (q (q (q (w 0x5941208247138e 0xec19082450166 0x153c17f404b8002 0x12c07f863f141e) (w 0x904123803b0166 0xbfc4aa403b8642 0x91c07f8a0f0a9e 0xec013806d19ce)) (q (w 0x190c000803d0642 0x9d44e3815e8097 0x1b467382470096 0xf4190803b004e) (w 0x9e000868f0002 0x2a44b98ba309b1 0x24d4496845903a6 0x242201dc001007a))) (q (q (w 0x447388db0182 0x1b624486988097 0xa44ee829f1005 0xa640084db10b2) (w 0x361c2aa81f91b65 0xa434988110b4e 0x2a401e893509ee 0x86c4bd863b0e0a)) (q (w 0x255c5da85b300be 0x96c02f821b007a 0x23ac10d803d126a 0x335402f89411202) (w 0x88c4e040299202 0x255204ac60f0c76 0xa600080950052 0x2c605481eb0d91)))) (q (q (q (w 0x249205cc09512ad 0x91c1208061175a 0x2c442e8a310d2e 0x283c19085270172) (w 0x25431d803d126a 0x2cc02f897b0c02 0x17c4bd80291322 0xe5446a40b18166)) (q (w 0x153c24483c5072e 0x1bc33186671322 0x18ec05980b111de 0x1be308802900be) (w 0x25cc47983f31115 0x2552058c0011292 0x17c01489411186 0xeb42ff40b98002))) (q (q (w 0x159467286e7185a 0x1a3a05fc0751a16 0x264405f80c18002 0x18ec05c89551c96) (w 0x184c04a805f0052 0x250205cc00100de 0x253c4758bb50066 0x2e44aa8957124a)) (q (w 0x17c04a802900de 0x272a019c001007a 0x198c2fa8175185a 0x184c0378033080a) (w 0x2552019c0290656 0x29440ba85a71c72 0x1bca037c00100be 0x1e0a05cc54f1852))))))) (q (q (q (q (q (q (w 0x23cc5d1803b0a02 0x1a4c000803d12e6 0x17040b480b91306 0x10846018b930b4e) (w 0x17c014806f026a 0xf4c31d85f9012a 0x1be000803300ba 0xcc02e8e9f0101)) (q (w 0x1b3205cc05f12f6 0x25cc5d1803b0a02 0x5a450c82bd0172 0x20421085c10a0a) (w 0x25402f80a9007a 0x336c055805d07a6 0x4019863b00de 0x283c2d285048077))) (q (q (w 0xec2a783a314d6 0xcc31d806f19b6 0x122434980b28077 0x1762d3854f08fe) (w 0x22a444582690161 0x395c34a406f8002 0xbf403a806f1b0e 0x20620c81fa80df)) (q (w 0xf449a806f090d 0xec04a805f0052 0xcac191863b0de6 0x18ec2a786f30052) (w 0x17dc26a808080df 0xcc014832b0c76 0x7ea02ec05d00de 0x174c2fd8673037e)))) (q (q (q (w 0x18ec1cb84210836 0xec01980290656 0x1aa2019c05d0002 0xffc1e2405d930e) (w 0x220a037c0011d12 0x2b2c2f68aad07fe 0x2061958941129e 0x2cc0408e4b1321)) (q (w 0x17c014803b0066 0xee78986968067 0x1f6c1fc836107bd 0x1f0c3ae8dd909b2) (w 0x217442b80370fda 0x155c34b83310d9a 0x2934556812b1022 0x44bc8941176a))) (q (q (w 0x2a449a864f12ae 0x1b64176803d03d6 0x254014803312aa 0xa600085d700be) (w 0x133a019c00112fd 0x438e40378002 0x17e000871a807b 0x1332040c00111b5)) (q (w 0x448440958002 0x2c600084c88157 0x23da05cc0011d5d 0x474440bf8002) (w 0x32e00087368193 0x157a066c0010259 0x44e340d18002 0x34e1e2856a8003))))) (q (q (q (q (w 0x422053c703014d 0x24d206ac165038e 0x35e406a40d789e2 0x171c06a40d98b8e) (w 0x5c06c40d5802e 0x1c8405940d982ca 0x2ae05d80aa81bb 0x20205dc02912b1)) (q (w 0x6a4006408182aa 0x37e25a8a7c801b 0x22e2071c2870595 0x1c4431a40e78e0a) (w 0x3ae2308b4281d3 0xbba077c5c703bd 0x39c3e840f18e22 0x3ce2e6825881cf))) (q (q (w 0x14da032c27700c9 0x114c00f40f78d76 0x1be0378bc8803f 0x2ca076c0ed0d85) (w 0x2f2405b40f998ba 0x40635a8878816f 0x24d2083c8210465 0xfbc49a410987ce)) (q (w 0x4361f189348217 0x24d2087c5491269 0x145449a411187da 0x47e28b8934822b) (w 0x24d2091c5191269 0x14fc49a41258a7a 0x4a628d8934824f 0x24d205ec0bd1269)))) (q (q (q (w 0xfa449a412d8a3a 0x4e672a8934826f 0x24d209ec4eb1269 0x13bc49a414189d2) (w 0x30e26980c2828b 0x148a003c4d3000d 0x1afc00f414b89a6 0x5360b38d60803f)) (q (w 0x246a03bc54f00ed 0x5562da88a70b76 0x2f220abc70f1d69 0x3baa0adc48917d2) (w 0xb2061c0c3000e 0x2ce40e641298252 0xc6c1598d8f06a6 0x28605087e882bf))) (q (q (w 0x21e5f480870901 0x2bc2094c12d0251 0x2da2096c2e9089a 0xb7c36b851f03ee) (w 0x49c2b741678e22 0x48c0164169888e 0x47c0a0416b822a 0x2b4050846682db)) (q (w 0x147c2b940a189fe 0x19040a340ad8e22 0x5020a3c5cd03f2 0xb7c194416f89e6) (w 0x5ce08885f682e3 0x3b5200ec2f10039 0x2b20bac1f303a2 0x1c440ba86210822)))))) (q (q (q (q (q (w 0x2c22056c1190c3a 0x46430b8a6f0a86 0x2814387801c82eb 0x1704535401d83f2) (w 0x1b74329855482ef 0x1c4408f86d682f3 0x51e0a3811a82fb 0x3b5436b81f30a3d)) (q (w 0x11244f541818e22 0x1c440c08bd5115a 0x5c60b884d08303 0x17da085c10b0bed) (w 0x2e6409c41839252 0x1532085c0bd0216 0xa8c26d413989fa 0x58403d41878d0a))) (q (q (w 0x2404136888280f7 0x275c634892282c3 0x14a429589308317 0x23fc6b488d0831b) (w 0x3861c280e0831f 0x322436e852b1245 0x44f380328323 0x5362d3814c8327)) (q (w 0x42a06ac28101a9 0x4240a2810b8c7a 0x6660688e52832b 0x66e4a98d6d1229) (w 0x2ca0b6c12502d9 0x1f5c469419f8336 0x68e13682551106 0x95444180d511a5)))) (q (q (q (w 0x2acc4d680330002 0x67c48089251aea 0xe6c5d841a58166 0x1a540d3c4b50066) (w 0x6a60d2819f833e 0x6920d8c12508fd 0x2cc48081a90346 0x69634681b28347)) (q (w 0x37434a85a714d5 0x6a60d1868d034a 0x6c424384b919e5 0x4940b6813d0842) (w 0x200c02641b3823e 0x122422988bb0406 0x1aec5f280dd0d2e 0x6a40d9890111a6))) (q (q (w 0x6e64ac868d034a 0x269407b81e10c6d 0x21c44241bb93c2 0x189c2c18cdb122e) (w 0x8dc3d0886b0dbe 0x134240880300c2 0x114c45d84890406 0x1a5434b8aeb1566)) (q (w 0x1aec34680dd0612 0x234c30785430366 0x161c22f8106809b 0x1d4c0ac858d0b16) (w 0x3dc18587a9046a 0x27844d281bb032e 0x17b448b40878d76 0x23ac76d81e50392))))) (q (q (q (q (w 0x1aa434a8aeb1176 0x234a07bc0dd0f76 0xb9c58780f7010e 0x175c386864f009a) (w 0x6e434680dd0c1e 0x68c0d281a90366 0x13605989591202 0x291a043cd870d31)) (q (w 0x220a07bc45309fe 0x123c25489250fae 0x2404026868d0076 0x2404346803a809b) (w 0x250402680b28077 0x1a347888bf8809b 0x240a026c0b3009a 0x41e47f88fb0a26))) (q (q (w 0x1a4a0acc4a11289 0x65e2b581938326 0x120d1c64b1b85 0x1be43ce8e990886) (w 0x23ba002c489009a 0x2fac34c41a58dee 0x3c4401986988367 0x6a4346804d01fe)) (q (w 0x122467c80728353 0x6a602686f90352 0xcc34c800500e5 0x3c440d4819d0346) (w 0x16059804d0d1a 0x2cc0028e4b0075 0xee3468438800b 0x3164026c0ef0ad5)))) (q (q (q (w 0xec34686971176 0x2b605681808347 0x3420d1c1a31ab9 0x1f7c15541a7834e) (w 0x2c1c3958bcf0bce 0x3dc5fe801f0afa 0x1eb44008bc50412 0x81429a89e30f26)) (q (w 0x48405680b881ef 0x6c2056c489000a 0x24520b6c16d0842 0x12a4252888302f6) (w 0x5d2056c1a3015a 0x2e400b81810526 0x67c00284890242 0x68c34680dd015a))) (q (q (w 0x5d63468e7a815b 0x37b2056c0ad0002 0x5d20bdc8eb091e 0x15ca056c0ad0066) (w 0x14388856d083a 0x3d607a88a082eb 0x9f4346804302f5 0x68c00287110172)) (q (w 0x5ee06f8e988087 0x1b4c0ba419f8172 0x4643eb81210302 0x5d60028489033e) (w 0x5d402187d702f5 0x10e4ac80ad0346 0x1a3402180c90871 0x5d602189b0815b)))))))) (q (q (q (q (q (q (q (w 0x140bdc1b501a5 0x5d2056c043015a 0x22ea056c0ad01ba 0x2502057c883015e) (w 0x4bc70141758086 0x320400086928303 0x303c4bd8989129e 0x5c0a68070833f)) (q (w 0x5940c085a701a2 0xcc565407184fa 0x67c475801300e2 0x10c00280af02ea) (w 0xc6c3c44043815a 0x1a340214071800a 0x1aec0c8404392a6 0x231c64982fe815b))) (q (q (w 0x2be06e8043000a 0x2be05780dd0275 0x2bc00286fb0515 0x10e059868d0086) (w 0x9ec097801b14e5 0x2be0bb80428037 0x220c45d89d91229 0xb7c0af413b929e)) (q (w 0x3a409d414d800a 0x2bc02180050166 0x3c407d821e82bf 0x46400e82930972) (w 0x57e021815f000a 0x4ee057813b17e5 0x1c3c307863d0235 0x76445f411b800a)))) (q (q (q (w 0x2f9445d89411106 0x2b944eb41758d76 0xbf44a0852b09ea 0x9ec1ad89b50206) (w 0x140fc870f02ea 0x324057815f0086 0x1c3c30c89eb02be 0x46c00281f90b9a)) (q (w 0x2da208dc0430276 0x140fc85cd0e1e 0x43c595813c82eb 0x2ca0c8c27b06b6) (w 0x46c09481910da2 0x1734387861913d6 0x5d430d800503f2 0x2564021815f0276))) (q (q (w 0x51a08dc043034a 0x2bc2cc413b8ea2 0x7409d80b3078a 0x14021870f0236) (w 0x1ffa057c68d02be 0x5c4007411b861e 0x22ec5e988ea801f 0x1b6478f853508b2)) (q (w 0x26d209dc92517ca 0x1413d82df0636 0x19d420c850282bf 0x183c00281f90e1e) (w 0x35a0b8c0430c7a 0xd6c5958b6b14ba 0x18645b489eb003a 0x9ec0fc870f0b9a))))) (q (q (q (q (w 0x3e44a84175800a 0x244a07cc5810a5e 0x81407c82f3054a 0x16044718be51176) (w 0x1a344758175124a 0x3e6057815f1d4e 0x2bc34685810275 0x3e40b8804302be)) (q (w 0x3c7c05981710086 0x10c0b88db90db2 0x3e60218db9129e 0x47c2238127017d) (w 0x2fe00280e9015e 0x238c5f2843f1229 0x1407c80e9017e 0x2cc0b880431b72))) (q (q (w 0x1b6478f80af124a 0x253c0b880431b72 0x1a6205fc0431b72 0x2fc01d40f991c6) (w 0xee05980af12f6 0x3a09dc12101f1 0x33a007c0050e1e 0x37401b813b0b82)) (q (w 0x1c3c057868d023e 0x1407480b303f2 0x1b6405f803b001e 0x46c441413b8086) (w 0x2c3c06e88eb11a6 0x1b6405f800f019a 0x1401d80e9015e 0x4ec29a84590086)))) (q (q (q (w 0x46e34680af124a 0x33606e80cd01f1 0x17040b386d3019d 0x33400281f90e1e) (w 0x3c346811b006e 0x2cc05f803b01d2 0x10c05780050db2 0x14387828a801f)) (q (w 0xde007804312b2 0x256201dc00f066d 0x740a340bf801e 0x220a00ec0050e1e) (w 0x744a088d3068a 0x10c01b803b1176 0x3e404789fc803b 0x2cc4bd80bf003a))) (q (q (w 0x1438780af01ba 0x1a344928043006e 0x6744ac401d815e 0x3e021801d001e) (w 0x55c1ab81f70251 0x2f413e8a05023a 0xb7c18d87b9029a 0x26b200ec0050e1e)) (q (w 0x4c45888e518b2 0x18f42814013801e 0x363dc8071001a 0x1402180290026) (w 0x3c71440138166 0xee3218bfe806f 0xde0028043006e 0xd5c09a81f70359)))))) (q (q (q (q (q (w 0x9f46788b2b048a 0xc6c3dc8071029a 0x1c3c009803705be 0x56a009c0050086) (w 0x22624480c90112 0x10c002800d006d 0x19945358086801b 0x6b400380ed02ae)) (q (w 0x32407a835703ee 0x1c4607801d1656 0xdc16f831b0f72 0x3c0598013001a) (w 0x1a3400280430e1e 0x2cc4a084a10872 0x3240da83c4800f 0x1e3468006801b))) (q (q (w 0x4e0078beb156d 0x325c5ad8cf1163d 0x2adc2d38d8702ce 0x1ee403888bb0026) (w 0x234c00780050636 0x15ec06340139106 0x1f0c360879b003e 0x11ac05087e90fe2)) (q (w 0xe140318a8106e2 0x3dc3fa8b4f175a 0x2fac64b89250a6a 0x1441028087156e) (w 0x22ec47584530952 0x3c07a80190d76 0x254444180070026 0x2452009c00f1142)))) (q (q (q (w 0x9f407881b70f8e 0x3c45d88d318b2 0x1c00280130232 0x3112009c00f1142) (w 0x16fc00a851f00d6 0x46438881b7089e 0x7a40344015800a 0x1c4425c8543088e)) (q (w 0x249200ec0050232 0x2fac227808b030a 0x644418ab70b4e 0x140038711001e) (w 0x5626180148033 0x545f587b51229 0xc3c1de894f0032 0x23200cc007001e))) (q (q (w 0x149c2a1892500ce 0x190448a80690022 0x1440438447065e 0x37400788830952) (w 0x1416f822b1176 0x540d94011800e 0x74492848f010e 0x6447582df0022)) (q (w 0x1c00788bb12a2 0x4c11580dd000a 0x21a008c00f1142 0x6944638925091e) (w 0x3164003800512b2 0x4600780111176 0x5b405c81b70241 0x4e08f80050912))))) (q (q (q (q (w 0x560078c59146d 0x5f4502811702d1 0x361c32088c08033 0x1436a86990b4e) (w 0x1c4400c8007001e 0x54009811f000a 0x4605980070022 0x3ec2b4834d06f9)) (q (w 0x1c4436b821f089a 0x361a009c60f000a 0x2fcc00785a70072 0x2fcc0368012801f) (w 0x140038711001e 0x7434d89248027 0x4c5ea8ab71106 0x3c5f980151176))) (q (q (w 0x1400387110022 0x2a4002c68d0086 0x3e0028956800f 0x42a008c0050181) (w 0x5ca009c0bd16ba 0x3cc5e440158c72 0x107437540198192 0x18fc38281f90cee)) (q (w 0x14c6dd401d8b82 0x180400a8002803f 0xde04b82fe802b 0x245434b85c10109) (w 0x10e00386c88073 0x1492028c0050c45 0x1401e4053800a 0x17e002805e807b)))) (q (q (q (w 0x1b72031c0070dc1 0x1c3ad4067800e 0x1ae003877280d3 0x2a4a036c0050865) (w 0x141e34071800a 0x21e00383dc810b 0x11a045c00701f9 0x1c1064047800a)) (q (w 0x9e0028026811b 0x29a047c0050295 0x1c0bc4005800a 0x29e00381388143) (w 0xaca003c007030d 0x18f412140a98636 0x2f60838904815f 0x7e18d8c0f003d))) (q (q (w 0x2fe5e480970789 0x2262060c71902d1 0x19a063c5b10b5e 0x494576406782fe) (w 0x33627e80428193 0x212a067c4a51195 0x85400840dd85fa 0x3b6088842c81d3)) (q (w 0xcc47180190d2d 0x19d200cc6a90d2a 0x3c630080030c7a 0x238a079c4470e32) (w 0x12a434b40f581be 0x6600c87d71106 0x12a447181b51105 0x6400886970d2a))))))) (q (q (q (q (q (q (w 0x3e61cb837a81ef 0x220a07dc9711201 0x3ec4a08ab301f2 0x1a544a98d8711c6) (w 0x3dc4a78901131a 0x49450440198032 0x6600c8f1881ef 0x228a07dc0410279)) (q (w 0x31e06389170b76 0x1c6408b812302d1 0x46402a804e81fb 0x15600881f9050e) (w 0x1c1c2a28b41027d 0x2fe05f8696820f 0x35e2085c63f17fd 0x43c2f0411b82ca))) (q (q (w 0x48e6f8808c823f 0xd659280351b55 0x1a5424485a70139 0x3c6400c839b0d2e) (w 0x27631c81828033 0x7b202bc3a300ad 0xe8c24340198032 0x3a6408381208253)) (q (w 0x2240068010820f 0x3b631e80ec8113 0x4dc0718b31007d 0x19cc216806d0816) (w 0xfe00880ed03f2 0xa840d0845500d1 0xe342cb895b010e 0x1f741ae81510f9e)))) (q (q (q (w 0x1f7c76e807d0ea6 0x1d245c182fd0622 0x20b441089e108e2 0x25045f289590022) (w 0x215c0b7808c80d3 0xfc313842500d2 0x43c243844501da 0xe5c2e683a5048e)) (q (w 0x40c005403f8ea2 0x275c29582fd0aae 0xbac430881712b2 0x443008b5d166e) (w 0x111431e867280d3 0x180404f806880fb 0x1c053406980fa 0x1f0c4ac89d70a56))) (q (q (w 0xc046885713c2 0x13f44a0806917ca 0x7e412385cd007e 0x22447580190b32) (w 0xfc0448780807f 0x1a60da8598807f 0x397c0088089007e 0x166201fc03f0032)) (q (w 0x1f6008897b008a 0x6ac06b842b0bfd 0x21e042805301ca 0x1ec0438b950281) (w 0x149c06d40878222 0x440a2814119e2 0x35c29380a08113 0x21402980e500a2))))) (q (q (q (q (w 0x14e0fc808909e6 0x108417a844503cd 0x21844f0881700a6 0x25ec043812310ae) (w 0x6412388eb012a 0x14e2e6803f00fa 0xac308807b1a9d 0x205c28381528057)) (q (w 0x217443087ed1462 0xaa03dc52f0246 0x14c492807b0212 0x6412380950b9a) (w 0x25ec2cc803f00fa 0xae4a08959007e 0xfc029c97b0f01 0x9bc450402b8056))) (q (q (w 0x20c5e6407b9106 0x220c3f68a3118e6 0x63427b8031124a 0x25ec19580191282) (w 0x3a401f802b00fa 0xae01f805312b2 0x1a2018ce5f0031 0xfc018801112f6)) (q (w 0x3d4349402b8056 0xac3eb80df1d32 0x4407d80e28063 0xfc0868140807f) (w 0x4b4027403f81fa 0x359c0b540698022 0x3dc73581cf1aa6 0x4409280690e32)))) (q (q (q (w 0x20e74c859880fb 0x91c092806900fa 0x1a6018802b0032 0x39aa03ec32909a1) (w 0x212c29382fd01d6 0x73c078862700ce 0x7e438c844f06ee 0x1f4378808309fa)) (q (w 0x64123803100d2 0x945cd40698056 0xac00c80690062 0x30408a82e88063) (w 0x1a60088119009e 0xfe0348127007d 0xfc27980dd01d5 0x1c641bb81cf0c4e))) (q (q (w 0xfc471862a807f 0x91c03481f901e6 0xac01889590032 0x1a64718e52807f) (w 0x1f60088031008a 0x189c492853500cd 0x1a4c2d388e31652 0x25640fc80f30172)) (q (w 0xc4015803f00fa 0xba40fb802e807f 0x49c2b7811502d6 0x4422387190232) (w 0x6401f802b00f6 0x19e0638e52805f 0x16442681330451 0x1f600882e9011e)))))) (q (q (q (q (q (w 0xaf40eb86270bed 0x1f42048d888107 0x11e1238601008e 0x3ac035808317c9) (w 0x18c17e800706aa 0x215c1e989e10f86 0x2c0c080884910ba 0x91c22980470d26)) (q (w 0x1c6452a85270032 0x6dc2798d870232 0xc4015803f12b2 0xfc0188067005e) (w 0xfc03d8018800f 0x62003c00f000e 0x161405b402b82c2 0x249c6cd8902805f))) (q (q (w 0x2564038802f1286 0x217442b8a3113c2 0x582018c6931dde 0x6434988e307fe) (w 0xc201fc00700de 0x3c003803f12f6 0x8c19285648063 0xc402980110032)) (q (w 0x1f5c0b04031800e 0xfe00c80070062 0xfc018806500d1 0xc6003802b0022) (w 0x6201fc48f1b19 0x9ac481404794fe 0xc402340639146 0x267400c4031800e)))) (q (q (q (w 0x3b5c12a80ce808f 0x12e025898701f2 0x19e04082550155 0x1e0038031008d) (w 0x17040a781f90035 0xc65f586928037 0x6c1978047878a 0xcbc018401b800e)) (q (w 0x6c6dc897b00d7 0xf844b3401b800e 0x2a5c09480570e12 0x4432083a30a86) (w 0x1c65f58e5280af 0x6c02b8db9065e 0x6e0038019048e 0x15e00883251b5d))) (q (q (w 0x15c011832517c1 0x6c0038019048e 0x442e0803480af 0xd401f806a806b) (w 0x6c123800700ae 0x58c0a1401b8032 0x5dc00340358022 0x1904220867280af)) (q (w 0x2fac006869280d7 0x15c5cd807d836a 0x9400880190036 0x6c00c80571736) (w 0x6400d8e5e80af 0x206008801b036a 0x2d7408983290131 0x20e00881f9013a))))) (q (q (q (q (w 0x1d640898ecb0059 0xba40fc8329035e 0xca4005402d8022 0x14407181f50136) (w 0x1704174802d00da 0x641238083006a 0x2e00880070036 0x48c42e8a31016d)) (q (w 0xb6007836f070a 0x7e400385c100d5 0x6242cf40518016 0x28c052834f0452) (w 0x2804466406b8022 0x23ac51889e118aa 0x33442e88571282 0x1846ef821d028a))) (q (q (w 0x25ec01a8eeb00d6 0x102c0fc85c11692 0xc4ac8051082e 0x15c0588083001e) (w 0x20400c82470036 0xb4008800b000e 0x20c028840b0ffa 0x1c040801b00ae)) (q (w 0x397c00386410016 0x19da005c0190036 0x2c38c84470c82 0x1e00385c103f2) (w 0x1c5cd81b500e1 0x4402b801b0032 0x1e00c801b133a 0x1c022865f1c71)))) (q (q (q (w 0xcc774400b8022 0x602005c00b000e 0x1c00580ef01a2 0x6c06286928037) (w 0x2c00380ef01a2 0x6d4006867a8017 0x1c06980110016 0x1143eb81988017)) (q (w 0x12a46ae400d8022 0x2c003800d1106 0x6e022819a801b 0x3400380191cbe) (w 0x1c0cc400d8022 0x2c02287d7005b 0x32c026400b8022 0x2e005800d000e))) (q (q (w 0x397c00880070035 0x6d2005c0190016 0x1c06980110ea2 0xd60008e02801b) (w 0x1ec00680070016 0x35d2006c00b0032 0x1240cd404d8002 0x2c003804d124a)) (q (w 0x6403d8011001a 0x1c564400b8016 0x24942478d5c801b 0x36003800d0fae) (w 0x3409780d50059 0x2c4ce800b000e 0x6400581610032 0x1e00c800b14fe))))))))) (q (q (q (q (q (q (w 0x25ec53880450cd9 0x4451080750f4a 0x3572005c0070076 0x29c4005800d81ce) (w 0xc7c66c80770912 0x1c5108019048e 0x29c4006402d8022 0x2c01680b9000e)) (q (w 0x154156400b8022 0x440228007003a 0x34c0838d5c801b 0x44022800d000e) (w 0x7446380d2803b 0x44022800d000e 0x2e00c800b1cbe 0x1d4085897b0f02))) (q (q (w 0x65c00880071442 0x1c510807512f6 0x44005807d0022 0x343d28382801b) (w 0x1ec00580070032 0xf2a005c0190016 0x5c2e6844501c2 0x1fb423383711462)) (q (w 0x13f40058eef10ba 0x2444bd833308a6 0x64c0078941000e 0x36003809112f6) (w 0x166400ec63f18f1 0x34005800700de 0x1ca006c00d01a6 0xcc349800d0fae)))) (q (q (q (w 0x1c006800513ce 0x1c00e8068800b 0x15ac00687d7000a 0x343eb80050242) (w 0x1600c800b133a 0x361a006c04b00cd 0x35d400ec5a7116e 0x1c4c380911b1a)) (q (w 0xb600c800b000a 0xc201dc005008e 0x1c0c3ce803f005a 0x144c380070076) (w 0x2262016c0190016 0xfc0488ed704d6 0x261c0168197020a 0x2c0038019000a))) (q (q (w 0x1600c800b02c2 0x27d418e87051d51 0x1e00881f905b2 0x2e1e280250241) (w 0x383448a8ae7016d 0x28c440b895914d6 0x54021885d10c2 0x25046f885a7078a)) (q (w 0x13c0038e3911c6 0x1416c80450512 0x215c6a440158022 0x2ec04e83cd0c02) (w 0x44229800505b2 0x25641e688568033 0x542298019011a 0x38e46f8894111c6))))) (q (q (q (q (w 0xa240278007008a 0x3c008800505b2 0xcbc0108052802b 0x1400a81b5181e) (w 0x2c34940198022 0x2e00a801917d6 0x2a200ac0110036 0xb6418d83530b12)) (q (w 0x17c0bd80110512 0x440058015000a 0x840da84e68033 0x15ac0088005002a) (w 0x6401081b50016 0x2e0088015000a 0x4cc11480590185 0xccc4fa831d0eaa))) (q (q (w 0x2c008828905b2 0x75a005c005002a 0x35c27986270a4e 0x184408481950cde) (w 0x2f6422580050026 0x560088005057a 0x51430085270995 0x1114088866f01ae)) (q (w 0x5415a82fd0c7a 0x2f2009c0050026 0x215c4f089411b36 0x256401e8013011a) (w 0xffc08d89251be2 0x264a009c00b0b9a 0x6600580159c96 0x77c47140138026)))) (q (q (q (w 0x8671c801b8b4e 0xf144c940258026 0x4e0058013004a 0x194012c01b1ca5) (w 0xb600880130192 0x502018c0f900e5 0xf440b582f5084e 0x130c227837b03ea)) (q (w 0x4c14680170b9a 0x3434a40178022 0x238a006c00b0d26 0x2c006899d0072) (w 0x3c009802d002e 0x78c0178092801b 0x62c05685350116 0x1fd4434895908a6))) (q (q (w 0xffc349812b124a 0x193c03f822b00de 0x64006800b074a 0x264a006c0190042) (w 0x44032800b0062 0x139c349400d801a 0x12240ae81208027 0x238c00d899d0d2e)) (q (w 0x3400580130b4e 0x47c4bd400d801e 0x63a009c01d0d26 0x2fc4c38d8717f2) (w 0x2c0068013130e 0x1aa431980628027 0xbf400181591096 0x144bd8be10262)))))) (q (q (q (q (q (w 0x1a4c00882770016 0x5e19784fd1b0e 0xdc00ec00b00b9 0x340098017130e) (w 0x3402389590016 0x1a4c01f86a88027 0x291400bcd870016 0x86009800d065e)) (q (w 0x261c00e80971e31 0x7600680210016 0x5a010c3a30b6d 0x1d401040178fae) (w 0x2fac00b86930242 0x4e00e8013001a 0x2fac00589870d29 0x3c006801d0026))) (q (q (w 0x140138014801b 0x3fc00680290016 0xa34008400d801a 0x5616c80108027) (w 0x4200bc2290021 0x289c008401d84e6 0x9e3ac80108043 0x42014c2e30021)) (q (w 0x34564401180b6 0x35400d8692805b 0xb4005800d00de 0x30840aa8e388037) (w 0x3401a402f801a 0x64016801b005e 0x380200dc7d70033 0x6400681a70016)))) (q (q (q (w 0x6e70280198036 0x24946ba800d0065 0x364012402d8032 0xb400980190016) (w 0x2e00c800b00f2 0x3400580010035 0x45c5ae80ae8003 0x2022005c02103f2)) (q (w 0x740a4400d8002 0x4e00280150002 0x740208133002d 0x40028dbb0152) (w 0x1c6400a800a802f 0x6600081608017 0x2c00a801f0da1 0x1461c8d870066))) (q (q (w 0x4c368401b8002 0x4002800b0036 0x2e61c8d870066 0xc6c07a811d004d) (w 0x5401980010052 0x6e61c8d87000a 0x37c00ec0010da1 0x6e61c88e30036)) (q (w 0x2564004816f1095 0x189c17e842b084a 0x7438c8b290022 0xc00d89250026) (w 0x3c47185a70016 0xcc0fc8005002a 0x1a001cc391b0e 0xcc0028003016a))))) (q (q (w 0xe61c88e31b0e 0x3400180190d2d 0x1a5c0008e5e8007 0xc06580051902) (w 0x401540078002 0x2e6c34b4007800e 0x2e01186968013 0x240028015002d)) (q (w 0x1c00080030196 0xc00080cb0016 0xb3000e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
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
  intro h50 h58 h59 h64 h103 h106 h114 h122 h123 h125 h188
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u103 (R u71 Z303 71) 103)
  have u67 := (R u103 (R u71 Z310 71) 103)
  have u79 := (R u103 (R u71 Z312 71) 103)
  have u87 := (R u103 (R u71 Z313 71) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1214 u72 72) u87 87),(R u6 Z1924 6),Z2753⟩,⟨⟨Z528,Z4024,Z528,Z528⟩,Z1409,(R (R Z2219 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z706 7),(R (R Z4095 u50 50) u114 114),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1536,Z2337,Z3297⟩,⟨Z974,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2594,Z3510⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3784,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1293 u58 58),(R u103 (R u71 Z1997 71) 103),(R Z2802 u114 114)⟩,⟨⟨Z574,(R (R Z4041 u50 50) u114 114),Z574,Z574⟩,Z1439,(R u42 Z2235 42),(R u122 Z3091 122)⟩,⟨⟨(R (R Z790 u72 72) u79 79),Z4123,(R (R Z790 u72 72) u79 79),(R (R Z790 u72 72) u79 79)⟩,Z1573,Z2371,Z3315⟩,⟨Z1022,Z1786,(R (R Z2644 u113 113) u123 123),Z3575⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3829,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1371 u89 89) u123 123),(R u103 Z2040 103),(R u103 Z2838 103)⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z4059,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,Z1485,Z2266,(R u57 Z3123 57)⟩,⟨⟨Z872,(R (R Z4140 u50 50) u114 114),Z872,Z872⟩,Z1618,Z2411,Z3359⟩,⟨(R u70 Z1089 70),Z1830,Z2680,Z3619⟩⟩,⟨⟨⟨Z474,Z3878,Z474,Z474⟩,Z1388,(R u57 Z2083 57),Z2888⟩,⟨⟨(R u70 Z664 70),Z4077,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,Z2304,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z926,Z4156,Z926,Z926⟩,(R u1 Z1647 1),Z2473,Z3424⟩,⟨(R u7 Z1129 7),(R u103 Z1879 103),Z2707,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3749,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1226 57),(R u70 Z1940 70),Z2767⟩,⟨⟨Z549,Z4028,Z549,Z549⟩,Z1413,Z2223,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z752,Z4099,Z752,Z752⟩,Z1541,(R u42 Z2342 42),Z3301⟩,⟨Z980,Z1754,Z2606,Z3519⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3791,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1316 u89 89),(R u103 (R u71 Z2003 71) 103),Z2807⟩,⟨⟨Z579,Z4045,Z579,Z579⟩,Z1453,(R u42 Z2239 42),Z3095⟩,⟨⟨(R u1 Z804 1),Z4127,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1586 u79 79) u87 87),Z2383,Z3319⟩,⟨Z1048,Z1801,Z2652,Z3581⟩⟩,⟨⟨⟨Z424,Z3837,Z424,Z424⟩,Z1376,Z2048,(R u103 Z2846 103)⟩,⟨⟨(R u6 Z635 6),Z4064,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1490,(R Z2270 u106 106),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4144,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1622,(R u103 Z2419 103),Z3376⟩,⟨(R u70 Z1097 70),Z1846,Z2690,Z3635⟩⟩,⟨⟨⟨Z490,Z3882,Z490,Z490⟩,Z1392,(R (R u42 Z2140 42) u58 58),Z2900⟩,⟨⟨(R u70 Z674 70),Z4082,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1518,(R (R Z2323 u105 105) u125 125),Z3257⟩,⟨⟨(R (R Z945 u67 67) u87 87),Z4160,(R (R Z945 u67 67) u87 87),(R (R Z945 u67 67) u87 87)⟩,(R u1 Z1659 1),Z2482,Z3439⟩,⟨Z1170,(R u103 Z1889 103),Z2721,Z3707⟩⟩⟩,⟨⟨⟨⟨Z161,Z3759,Z161,Z161⟩,(R u57 Z1234 57),(R u70 Z1947 70),Z2782⟩,⟨⟨Z553,Z4032,Z553,Z553⟩,Z1417,(R u42 Z2227 42),Z3052⟩,⟨⟨(R Z763 u8 8),Z4104,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1549,(R u42 Z2348 42),Z3306⟩,⟨Z996,(R (R Z1772 u3 3) u39 39),(R Z2616 u59 59),Z3563⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),Z3806,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39)⟩,Z1334,Z2022,Z2815⟩,⟨⟨Z599,Z4049,Z599,Z599⟩,Z1468,Z2243,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z821 65),Z4131,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1599,Z2389,Z3328⟩,⟨Z1057,Z1805,Z2656,Z3596⟩⟩,⟨⟨⟨(R u42 Z437 42),Z3861,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1380,(R u57 (R u42 Z2067 42) 57),Z2860⟩,⟨⟨(R u6 Z644 6),Z4069,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1494,(R Z2275 u106 106),(R u122 Z3196 122)⟩,⟨⟨Z898,(R (R Z4148 u50 50) u114 114),Z898,Z898⟩,Z1634,Z2435,Z3384⟩,⟨(R u70 Z1103 70),Z1851,(R Z2696 u114 114),Z3651⟩⟩,⟨⟨⟨Z503,Z3886,Z503,Z503⟩,Z1400,Z2170,Z2907⟩,⟨⟨(R u7 Z691 7),Z4086,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1523,(R (R Z2328 u105 105) u125 125),(R Z3261 u125 125)⟩,⟨⟨Z951,Z4164,Z951,Z951⟩,Z1693,Z2486,Z3446⟩,⟨(R Z1187 u8 8),Z1905,Z2725,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3763,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1275,(R u103 (R u71 Z1988 71) 103),Z2793⟩,⟨⟨Z563,Z4036,Z563,Z563⟩,Z1421,Z2231,(R (R (R Z3076 u58 58) u59 59) u188 188)⟩,⟨⟨Z784,Z4108,Z784,Z784⟩,Z1555,Z2359,Z3310⟩,⟨Z1003,(R u103 Z1778 103),Z2627,Z3569⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1346 u59 59),(R (R Z2033 u8 8) u39 39),Z2833⟩,⟨⟨Z612,Z4055,Z612,Z612⟩,(R (R Z1479 u89 89) u125 125),Z2256,(R u57 Z3116 57)⟩,⟨⟨Z845,Z4136,Z845,Z845⟩,(R Z1613 u64 64),Z2401,Z3337⟩,⟨(R u6 Z1073 6),Z1824,Z2666,Z3613⟩⟩,⟨⟨⟨Z459,Z3874,Z459,Z459⟩,Z1384,(R u57 Z2076 57),(R Z2881 u64 64)⟩,⟨⟨(R u6 Z651 6),Z4073,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1508,Z2297,Z3211⟩,⟨⟨Z913,(R (R Z4152 u50 50) u114 114),Z913,Z913⟩,Z1638,(R Z2459 u64 64),Z3390⟩,⟨(R u7 Z1122 7),Z1860,Z2701,Z3658⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u79 79),Z4019,(R (R Z521 u67 67) u79 79),(R (R Z521 u67 67) u79 79)⟩,Z1405,(R Z2195 u59 59),Z2911⟩,⟨⟨(R u7 Z700 7),Z4090,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1532,Z2333,Z3293⟩,⟨Z966,(R (R Z1716 u2 2) u50 50),(R u57 Z2503 57),Z3485⟩,⟨Z1207,(R u6 Z1918 6),(R (R Z2748 u113 113) u125 125),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1220 57),(R u6 Z1925 6),Z2755⟩,⟨⟨Z530,(R (R Z4025 u50 50) u114 114),Z530,Z530⟩,Z1410,(R (R Z2220 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨Z739,Z4096,Z739,Z739⟩,Z1537,Z2339,Z3298⟩,⟨Z976,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2595,Z3512⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3786,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1294 u58 58),(R u103 (R u71 Z1999 71) 103),(R Z2804 u114 114)⟩,⟨⟨Z576,Z4042,Z576,Z576⟩,Z1440,(R u42 Z2236 42),(R u122 Z3092 122)⟩,⟨⟨(R u1 Z795 1),Z4124,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1581 u79 79) u87 87),(R Z2380 u106 106),Z3316⟩,⟨(R Z1027 u5 5),(R u103 Z1789 103),(R Z2645 u123 123),Z3577⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3830,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1372 u89 89) u123 123),(R u103 Z2042 103),(R u103 Z2840 103)⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z4061,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,Z1486,Z2267,(R u57 Z3124 57)⟩,⟨⟨Z873,Z4141,Z873,Z873⟩,Z1619,(R u103 Z2413 103),Z3372⟩,⟨(R u70 Z1091 70),Z1833,Z2681,Z3620⟩⟩,⟨⟨⟨Z478,Z3879,Z478,Z478⟩,Z1389,(R u42 Z2121 42),Z2896⟩,⟨⟨(R u70 Z667 70),Z4078,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1513,Z2306,Z3245⟩,⟨⟨Z928,Z4157,Z928,Z928⟩,(R u1 Z1650 1),Z2477,Z3427⟩,⟨(R u7 Z1130 7),(R u103 Z1880 103),Z2712,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1229 57),(R u70 Z1941 70),Z2768⟩,⟨⟨Z550,Z4029,Z550,Z550⟩,Z1414,(R u42 Z2224 42),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z755,Z4100,Z755,Z755⟩,Z1543,Z2343,Z3303⟩,⟨Z983,Z1760,Z2607,Z3522⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3792,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1322,(R u103 (R u71 Z2004 71) 103),Z2808⟩,⟨⟨Z580,Z4046,Z580,Z580⟩,Z1454,Z2240,Z3096⟩,⟨⟨(R u1 Z806 1),Z4128,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1587,Z2385,Z3320⟩,⟨(R (R Z1051 u69 69) u87 87),Z1802,Z2653,Z3589⟩⟩,⟨⟨⟨(R u42 Z431 42),Z3839,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1377,Z2049,(R u103 Z2849 103)⟩,⟨⟨(R u6 Z638 6),Z4065,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1491,(R Z2271 u106 106),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4145,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1623,Z2420,Z3378⟩,⟨(R u70 Z1099 70),Z1848,Z2691,Z3641⟩⟩,⟨⟨⟨Z493,Z3883,Z493,Z493⟩,Z1393,(R (R u42 Z2141 42) u58 58),Z2902⟩,⟨⟨(R u70 Z677 70),(R (R Z4083 u50 50) u114 114),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1519,(R (R Z2325 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z947 u67 67) u87 87),Z4161,(R (R Z947 u67 67) u87 87),(R (R Z947 u67 67) u87 87)⟩,(R u65 Z1670 65),Z2483,Z3441⟩,⟨Z1176,(R u103 Z1890 103),Z2722,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3760,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u57 Z1235 57),(R u70 Z1949 70),Z2783⟩,⟨⟨Z554,Z4033,Z554,Z554⟩,Z1418,Z2228,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z777,Z4105,Z777,Z777⟩,Z1550,Z2353,Z3307⟩,⟨Z999,(R u103 Z1773 103),(R Z2618 u59 59),Z3564⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3811,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1336,Z2023,Z2817⟩,⟨⟨(R Z601 u5 5),Z4050,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1476 u89 89) u125 125),Z2248,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z824 65),Z4132,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1609 u64 64),Z2392,Z3331⟩,⟨(R u6 Z1063 6),Z1817,Z2657,Z3602⟩⟩,⟨⟨⟨(R u42 Z440 42),Z3866,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1381,(R u57 (R u42 Z2070 42) 57),Z2863⟩,⟨⟨(R u6 Z647 6),(R (R Z4070 u50 50) u114 114),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1499,Z2276,(R u122 Z3201 122)⟩,⟨⟨Z902,(R (R Z4149 u50 50) u114 114),Z902,Z902⟩,Z1635,Z2440,Z3385⟩,⟨Z1105,Z1852,(R Z2697 u114 114),Z3653⟩⟩,⟨⟨⟨Z504,Z4015,Z504,Z504⟩,Z1402,(R Z2191 u59 59),Z2908⟩,⟨⟨(R u7 Z694 7),Z4087,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1529,Z2329,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z952,Z4165,Z952,Z952⟩,(R u42 Z1695 42),Z2487,Z3456⟩,⟨Z1200,(R u6 Z1909 6),Z2726,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3765,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1280,(R u103 (R u71 Z1991 71) 103),Z2794⟩,⟨⟨Z564,Z4038,Z564,Z564⟩,Z1428,Z2232,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z786 u72 72) u79 79),Z4109,(R (R Z786 u72 72) u79 79),(R (R Z786 u72 72) u79 79)⟩,Z1561,Z2363,Z3311⟩,⟨Z1004,Z1780,Z2630,Z3570⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3824,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1354,(R (R Z2034 u8 8) u39 39),Z2834⟩,⟨⟨Z613,(R (R Z4056 u50 50) u114 114),Z613,Z613⟩,(R (R Z1480 u89 89) u125 125),Z2257,(R u57 Z3117 57)⟩,⟨⟨Z847,Z4137,Z847,Z847⟩,Z1614,(R Z2404 u39 39),Z3339⟩,⟨(R u6 Z1076 6),Z1825,Z2667,Z3614⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3875,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,Z1385,(R u57 Z2078 57),(R Z2883 u64 64)⟩,⟨⟨(R u6 Z653 6),Z4074,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1509,Z2299,Z3231⟩,⟨⟨Z916,Z4153,Z916,Z916⟩,Z1639,(R Z2460 u64 64),Z3410⟩,⟨(R u7 Z1124 7),Z1869,Z2703,Z3661⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u79 79),Z4020,(R (R Z522 u67 67) u79 79),(R (R Z522 u67 67) u79 79)⟩,Z1406,(R Z2196 u59 59),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z701 7),Z4092,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1533,(R u42 Z2334 42),Z3294⟩,⟨Z969,Z1720,(R u57 Z2505 57),Z3491⟩,⟨(R (R Z1210 u72 72) u87 87),(R u6 Z1920 6),(R Z2750 u125 125),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3737,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u57 Z1223 57),(R u70 Z1935 70),Z2761⟩,⟨⟨Z533,Z4026,Z533,Z533⟩,Z1411,(R Z2221 u123 123),(R u57 Z2928 57)⟩,⟨⟨Z746,Z4097,Z746,Z746⟩,Z1538,(R u42 Z2340 42),Z3299⟩,⟨Z977,Z1746,Z2600,Z3515⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3787,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1295 u58 58),(R u103 (R u71 Z2000 71) 103),(R Z2805 u114 114)⟩,⟨⟨Z577,Z4043,Z577,Z577⟩,Z1450,(R u42 Z2237 42),(R u122 Z3093 122)⟩,⟨⟨(R u1 Z798 1),(R (R Z4125 u50 50) u114 114),(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1584 u79 79) u87 87),(R Z2381 u106 106),Z3317⟩,⟨Z1035,Z1799,(R (R Z2646 u113 113) u123 123),Z3578⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3833,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1374 u89 89) u123 123),(R u103 Z2043 103),Z2843⟩,⟨⟨(R (R Z630 u69 69) u79 79),Z4062,(R (R Z630 u69 69) u79 79),(R (R Z630 u69 69) u79 79)⟩,Z1487,Z2268,Z3158⟩,⟨⟨Z876,Z4142,Z876,Z876⟩,Z1620,Z2414,Z3373⟩,⟨(R u70 Z1093 70),Z1837,Z2682,Z3632⟩⟩,⟨⟨⟨Z481,Z3880,Z481,Z481⟩,Z1390,(R u42 Z2124 42),Z2898⟩,⟨⟨(R u70 Z668 70),Z4080,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1516,Z2311,Z3246⟩,⟨⟨Z933,Z4158,Z933,Z933⟩,(R u1 Z1653 1),Z2479,Z3434⟩,⟨Z1163,(R u103 Z1881 103),Z2713,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3757,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 Z1231 57),(R u70 Z1944 70),(R Z2776 u50 50)⟩,⟨⟨Z551,Z4030,Z551,Z551⟩,Z1415,(R u42 Z2225 42),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z758,Z4101,Z758,Z758⟩,Z1544,Z2345,Z3304⟩,⟨Z989,(R (R Z1768 u3 3) u39 39),Z2613,Z3524⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3801,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1327,(R u103 Z2005 103),Z2810⟩,⟨⟨Z590,Z4047,Z590,Z590⟩,Z1457,Z2241,Z3097⟩,⟨⟨(R u1 Z811 1),Z4129,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1588,Z2386,Z3321⟩,⟨(R (R Z1053 u69 69) u87 87),Z1803,Z2654,Z3591⟩⟩,⟨⟨⟨Z433,Z3840,Z433,Z433⟩,Z1378,Z2051,(R Z2854 u87 87)⟩,⟨⟨(R u6 Z641 6),Z4067,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1492,(R Z2272 u106 106),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4146,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1627,(R u103 Z2422 103),Z3380⟩,⟨(R u70 Z1100 70),Z1849,Z2692,Z3642⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3884,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1394,(R (R u42 Z2142 42) u58 58),Z2903⟩,⟨⟨(R u70 Z679 70),Z4084,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1520,(R Z2326 u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z949 u67 67) u87 87),Z4162,(R (R Z949 u67 67) u87 87),(R (R Z949 u67 67) u87 87)⟩,(R u65 Z1673 65),Z2484,Z3443⟩,⟨Z1181,(R u103 Z1892 103),Z2723,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3761,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1269,(R u70 Z1950 70),Z2787⟩,⟨⟨Z557,Z4034,Z557,Z557⟩,Z1419,Z2229,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z778,(R (R Z4106 u50 50) u114 114),Z778,Z778⟩,Z1552,Z2357,Z3308⟩,⟨Z1001,Z1774,(R Z2619 u59 59),Z3566⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3816,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1344 u59 59),Z2025,Z2824⟩,⟨⟨(R Z602 u5 5),Z4051,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1477 u89 89) u125 125),Z2254,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z830 65),(R (R Z4133 u50 50) u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1610 u64 64),Z2394,Z3333⟩,⟨(R u6 Z1067 6),Z1820,Z2664,Z3606⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3868,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1382,(R u57 (R u42 Z2072 42) 57),Z2865⟩,⟨⟨(R u6 Z648 6),Z4071,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1500,Z2280,(R u122 Z3202 122)⟩,⟨⟨Z905,(R (R Z4150 u50 50) u114 114),Z905,Z905⟩,Z1636,(R Z2456 u64 64),Z3386⟩,⟨(R u7 Z1118 7),Z1857,(R Z2699 u114 114),Z3654⟩⟩,⟨⟨⟨Z510,Z4016,Z510,Z510⟩,Z1403,(R Z2193 u59 59),Z2909⟩,⟨⟨(R u7 Z695 7),Z4088,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1530,(R u42 Z2330 42),Z3291⟩,⟨⟨Z962,Z4166,Z962,Z962⟩,(R u42 Z1698 42),(R u57 Z2499 57),Z3469⟩,⟨Z1202,(R u6 Z1912 6),Z2729,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3767,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1291 u58 58),(R u103 (R u71 Z1993 71) 103),(R Z2800 u114 114)⟩,⟨⟨Z566,Z4039,Z566,Z566⟩,Z1430,Z2233,(R u122 Z3089 122)⟩,⟨⟨(R (R Z787 u72 72) u79 79),Z4110,(R (R Z787 u72 72) u79 79),(R (R Z787 u72 72) u79 79)⟩,Z1564,Z2365,Z3313⟩,⟨Z1009,(R u103 Z1783 103),(R (R Z2641 u113 113) u123 123),Z3572⟩⟩,⟨⟨⟨Z391,Z3826,Z391,Z391⟩,Z1365,(R (R Z2035 u8 8) u39 39),(R u103 Z2835 103)⟩,⟨⟨Z616,Z4057,Z616,Z616⟩,Z1481,Z2258,(R u57 Z3118 57)⟩,⟨⟨Z856,Z4138,Z856,Z856⟩,Z1615,Z2409,Z3341⟩,⟨(R u6 Z1077 6),Z1827,Z2678,Z3615⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3876,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1386,(R u57 Z2080 57),(R Z2884 u64 64)⟩,⟨⟨Z656,Z4075,Z656,Z656⟩,Z1510,Z2301,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z923 u3 3),Z4154,(R Z923 u3 3),(R Z923 u3 3)⟩,Z1640,(R Z2461 u64 64),Z3412⟩,⟨(R u7 Z1126 7),(R (R Z1874 u5 5) u39 39),Z2704,Z3663⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u79 79),Z4022,(R (R Z526 u67 67) u79 79),(R (R Z526 u67 67) u79 79)⟩,Z1407,Z2205,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z703 7),Z4093,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1534,(R u42 Z2335 42),Z3295⟩,⟨Z972,(R (R Z1742 u66 66) u114 114),(R u57 Z2506 57),Z3495⟩,⟨(R (R Z1212 u72 72) u87 87),(R u6 Z1921 6),(R (R Z2751 u113 113) u125 125),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1225 57),(R u70 Z1938 70),Z2762⟩,⟨⟨Z539,Z4027,Z539,Z539⟩,Z1412,(R (R Z2222 u105 105) u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z749,Z4098,Z749,Z749⟩,Z1540,(R u42 Z2341 42),Z3300⟩,⟨Z978,Z1748,Z2601,Z3517⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3789,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1312,(R u103 (R u71 Z2002 71) 103),Z2806⟩,⟨⟨Z578,Z4044,Z578,Z578⟩,Z1451,(R u42 Z2238 42),(R u122 Z3094 122)⟩,⟨⟨(R u1 Z802 1),Z4126,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1585 u79 79) u87 87),Z2382,Z3318⟩,⟨Z1039,Z1800,Z2647,Z3579⟩⟩,⟨⟨⟨Z421,Z3835,Z421,Z421⟩,Z1375,(R u103 Z2045 103),(R u103 Z2844 103)⟩,⟨⟨Z633,Z4063,Z633,Z633⟩,Z1488,Z2269,Z3178⟩,⟨⟨Z882,Z4143,Z882,Z882⟩,Z1621,(R u103 Z2416 103),Z3375⟩,⟨(R u70 Z1095 70),Z1839,Z2683,Z3633⟩⟩,⟨⟨⟨Z484,Z3881,Z484,Z484⟩,Z1391,(R (R u42 Z2138 42) u58 58),Z2899⟩,⟨⟨(R u70 Z670 70),Z4081,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1517,Z2317,Z3247⟩,⟨⟨Z939,Z4159,Z939,Z939⟩,(R u1 Z1656 1),Z2480,Z3437⟩,⟨Z1168,Z1886,Z2719,Z3696⟩⟩⟩,⟨⟨⟨⟨Z141,Z3758,Z141,Z141⟩,(R u57 Z1232 57),(R u70 Z1946 70),Z2781⟩,⟨⟨Z552,Z4031,Z552,Z552⟩,Z1416,(R u42 Z2226 42),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨(R Z760 u8 8),Z4103,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1547,(R u42 Z2346 42),Z3305⟩,⟨Z994,(R (R Z1769 u3 3) u39 39),(R Z2615 u59 59),Z3545⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3803,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1330,Z2011,Z2811⟩,⟨⟨Z596,Z4048,Z596,Z596⟩,Z1462,Z2242,(R Z3103 u123 123)⟩,⟨⟨Z814,Z4130,Z814,Z814⟩,Z1593,Z2388,Z3327⟩,⟨(R (R Z1056 u69 69) u87 87),Z1804,Z2655,Z3593⟩⟩,⟨⟨⟨(R u42 Z434 42),Z3854,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1379,Z2054,Z2859⟩,⟨⟨(R u6 Z642 6),Z4068,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1493,(R Z2273 u106 106),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z897 u66 66) u114 114),(R (R Z4147 u50 50) u114 114),(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1629,(R u103 Z2425 103),Z3382⟩,⟨(R u70 Z1102 70),Z1850,Z2693,Z3645⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3885,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1395,(R (R u42 Z2143 42) u58 58),Z2906⟩,⟨⟨(R u7 Z688 7),Z4085,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1522,(R (R Z2327 u105 105) u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z950 u67 67) u87 87),Z4163,(R (R Z950 u67 67) u87 87),(R (R Z950 u67 67) u87 87)⟩,(R (R Z1687 u105 105) u113 113),Z2485,Z3445⟩,⟨(R Z1184 u8 8),Z1895,Z2724,Z3713⟩⟩⟩,⟨⟨⟨⟨Z187,Z3762,Z187,Z187⟩,Z1270,(R u70 Z1951 70),Z2788⟩,⟨⟨Z560,Z4035,Z560,Z560⟩,Z1420,Z2230,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z781,Z4107,Z781,Z781⟩,Z1553,Z2358,Z3309⟩,⟨Z1002,(R u103 Z1777 103),(R Z2620 u59 59),Z3568⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3817,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1345 u59 59),Z2028,(R Z2829 u39 39)⟩,⟨⟨(R Z604 u5 5),Z4053,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1478 u125 125),Z2255,(R u57 Z3112 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4135,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1611 u64 64),Z2398,Z3335⟩,⟨(R u6 Z1069 6),Z1823,Z2665,Z3610⟩⟩,⟨⟨⟨Z450,Z3873,Z450,Z450⟩,Z1383,(R u57 (R u42 Z2074 42) 57),(R Z2880 u64 64)⟩,⟨⟨(R u6 Z650 6),Z4072,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1502,Z2283,(R Z3208 u125 125)⟩,⟨⟨Z907,(R (R Z4151 u50 50) u114 114),Z907,Z907⟩,Z1637,(R Z2458 u64 64),Z3388⟩,⟨(R u7 Z1120 7),Z1858,Z2700,Z3656⟩⟩,⟨⟨⟨Z516,Z4017,Z516,Z516⟩,Z1404,(R Z2194 u59 59),Z2910⟩,⟨⟨(R u7 Z697 7),Z4089,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1531,Z2332,Z3292⟩,⟨⟨Z964,Z4167,Z964,Z964⟩,(R u42 Z1704 42),(R u57 Z2502 57),Z3472⟩,⟨Z1204,(R u6 Z1915 6),(R (R Z2747 u113 113) u125 125),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3769,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1292 u58 58),(R u103 (R u71 Z1994 71) 103),(R Z2801 u114 114)⟩,⟨⟨Z570,Z4040,Z570,Z570⟩,Z1434,(R u42 Z2234 42),(R u122 Z3090 122)⟩,⟨⟨(R (R Z789 u72 72) u79 79),Z4111,(R (R Z789 u72 72) u79 79),(R (R Z789 u72 72) u79 79)⟩,Z1567,Z2369,Z3314⟩,⟨Z1015,(R u103 Z1784 103),(R (R Z2642 u113 113) u123 123),Z3574⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3827,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1370 u89 89) u123 123),(R u103 Z2038 103),Z2837⟩,⟨⟨Z625,Z4058,Z625,Z625⟩,Z1482,Z2259,(R u57 Z3122 57)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4139,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1617,(R u103 Z2410 103),Z3353⟩,⟨(R u70 Z1086 70),Z1828,Z2679,Z3616⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3877,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,Z1387,(R u57 Z2081 57),(R Z2885 u64 64)⟩,⟨⟨(R u70 Z661 70),Z4076,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1511,Z2302,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z924 u3 3),Z4155,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u1 Z1644 1),Z2472,Z3417⟩,⟨(R u7 Z1127 7),(R (R Z1875 u5 5) u39 39),Z2706,Z3666⟩⟩,⟨⟨⟨Z527,Z4023,Z527,Z527⟩,Z1408,(R (R Z2217 u105 105) u123 123),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z704 7),Z4094,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1535,(R u42 Z2336 42),Z3296⟩,⟨Z973,(R (R (R Z1743 u66 66) u106 106) u114 114),(R Z2511 u50 50),Z3501⟩,⟨(R (R Z1213 u72 72) u87 87),(R u6 Z1923 6),(R (R Z2752 u113 113) u125 125),Z3725⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
