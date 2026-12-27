import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1866953 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 125357211287616) (lf 17314136068) (lf 17314136068)) (lf 93696104703966975552176150) (lf 69825498701911) (lf 3178785)) (node (lf 99516339658901) (lf 139100905971885) (lf 1062975421309026468) (lf 3375445)) (node (lf 8265006124671624773776) (lf 1477229060987322376) (lf 8523735143) (lf 3506557)) (node (lf 90673421238059478307651620) (lf 103367511432038939215151126) (lf 14093889002893308969054) (lf 12215001142))) (node (node (node (lf 1613957) (lf 126458199326806) (lf 1613957) (lf 1613957)) (lf 35737953558553) (lf 53332690051105) (lf 3162411)) (node (lf 7896026205551422750854) (lf 140200551833759) (lf 16711999657) (lf 3375457)) (node (lf 99517145063587) (lf 6241755205) (lf 7449747505) (lf 10201636888)) (node (lf 12819226795) (lf 999917878962077846) (lf 70927023841377) (lf 98966247473176))) (node (node (node (lf 368645) (lf 128658296356966) (lf 368645) (lf 368645)) (lf 136901614297241) (lf 1013431976714764496) (lf 3506487)) (node (lf 6789122479188201341064) (lf 869299194305118368) (lf 8781713157805590528170) (lf 3424615)) (node (lf 100617059377319) (lf 16040730831) (lf 2056403) (lf 15436128358)) (node (lf 450611) (lf 136904298930329) (lf 3285391) (lf 117659019165736))) (node (node (lf 663569) (lf 1548349) (lf 15504007331) (lf 3162439)) (node (lf 14966579351) (lf 112163408068740) (lf 8389501005) (lf 3539313)) (node (lf 11342766217) (lf 5839167571) (lf 17114816747) (lf 1106004)) (node (lf 103916265447573) (lf 6241820749) (lf 3211535) (lf 16644472884)))) (node (node (node (node (lf 1335443) (lf 138551351017536) (lf 1335443) (lf 1335443)) (lf 105015642841255) (lf 123710025162911) (lf 3227941)) (node (lf 47832447000599) (lf 1135011022027194524) (lf 13208400242012121219142) (lf 3490133)) (node (lf 11476983971) (lf 7181279307) (lf 131407411994831) (lf 3408255)) (node (lf 15906218155) (lf 122610110882003) (lf 115457138711701987074490430) (lf 14362001425))) (node (node (node (lf 319495) (lf 139652339056726) (lf 319495) (lf 319495)) (lf 31339638497305) (lf 53332287299617) (lf 3522861)) (node (lf 18143619768329) (lf 35738356162593) (lf 1925227) (lf 3490145)) (node (lf 125906229502117) (lf 14832738507) (lf 1657385143260282928) (lf 12214255621)) (node (lf 16040583343) (lf 5973401685) (lf 70927023611969) (lf 117657945423896))) (node (node (node (lf 1679533) (lf 138554169589866) (lf 1679533) (lf 1679533)) (lf 136901614280873) (lf 1013430876934635680) (lf 3391803)) (node (lf 7969822190145161576584) (lf 13356277955) (lf 1941613) (lf 3359083)) (node (lf 127005875298467) (lf 16040714439) (lf 1728691) (lf 16912449541)) (node (lf 12282388643) (lf 778333) (lf 3449251) (lf 128654135607336))) (node (node (lf 1712273) (lf 4094074925) (lf 1876069) (lf 3375433)) (node (lf 1297071879269580816) (lf 1468229559387742214) (lf 139104127639781) (lf 3473779)) (node (lf 1400875) (lf 14430134419) (lf 1711438235534458940) (lf 15301640199)) (node (lf 828761849185206420) (lf 68725987057749) (lf 3326223) (lf 12214501430)))) (node (node (node (node (lf 1089541) (lf 15301640276) (lf 1089541) (lf 1089541)) (lf 828762948696850582) (lf 140202699579551) (lf 3227943)) (node (lf 100615582834835) (lf 69823350956087) (lf 13208400242012120989734) (lf 3424599)) (node (lf 8338730055520019054755) (lf 113263389532354) (lf 140203773452495) (lf 3539327)) (node (lf 12684992677) (lf 119311441649815) (lf 140204578693311) (lf 15301640209))) (node (node (node (lf 1368199) (lf 16644833376) (lf 1368199) (lf 1368199)) (lf 101717107974313) (lf 106390194929471084095471648) (lf 3424565)) (node (lf 84628054252200188107210772) (lf 96718788228421268288241696) (lf 61030076801099) (lf 3375461)) (node (lf 8412526040113757855876) (lf 15906513101) (lf 974947) (lf 1089620)) (node (lf 4362477609) (lf 5973401625) (lf 8657838145) (lf 128653061865496))) (node (node (node (lf 1433759) (lf 139654889193596) (lf 1433759) (lf 1433759)) (lf 136902151184537) (lf 7181492323) (lf 3408193)) (node (lf 14832378013) (lf 14161633475) (lf 7315742765) (lf 3285391)) (node (lf 8486322024707362447494) (lf 6510223437) (lf 8523800631) (lf 1187847)) (node (lf 33538661834789) (lf 778323) (lf 3383707) (lf 100067638165556))) (node (node (lf 12013723795) (lf 68723839311925) (lf 1603336999258325028) (lf 3490121)) (node (lf 123705863954585) (lf 127008023109831) (lf 139104127639725) (lf 3449251)) (node (lf 129204361715875) (lf 12544200349672429731860) (lf 14020102025498287898684) (lf 16912449543)) (node (lf 34638441930775) (lf 139103322218653) (lf 3227927) (lf 126456051843126)))) (node (node (node (node (lf 565253) (lf 16912449620) (lf 565253) (lf 565253)) (lf 35737953558581) (lf 1144037465621381278) (lf 3424553)) (node (lf 118209782145171) (lf 140200686117047) (lf 16040911015) (lf 3359067)) (node (lf 55528894308389) (lf 5167996997) (lf 8657952877) (lf 139269)) (node (lf 11879702695) (lf 122609976533143) (lf 140204511576254) (lf 2031761))) (node (node (node (lf 684626317392527492) (lf 128658162139236) (lf 684626317392527492) (lf 684626317392527492)) (lf 106115288719513) (lf 123710025212065) (lf 3359031)) (node (lf 119307280507029) (lf 106115691421857) (lf 131407546245323) (lf 3506533)) (node (lf 1324114368224616454) (lf 8707854109071898132676) (lf 811059) (lf 15033475168)) (node (lf 864788446912544912) (lf 6510288921) (lf 3219847) (lf 98967321215016))) (node (node (lf 1187857) (lf 499763) (lf 15369789635) (lf 3522881)) (node (lf 10805829783) (lf 6778626117) (lf 68726792478765) (lf 3441009)) (node (lf 10920724719606218145800) (lf 123709085573325) (lf 16711884985) (lf 12080021511)) (node (lf 11363446580124630417428) (lf 1810525) (lf 3244301) (lf 123157382692916))) (node (node (lf 1243022086067363844) (lf 106115557138589) (lf 15369789605) (lf 3244363)) (node (lf 123708011454621) (lf 5436399685) (lf 1135037413930401964) (lf 3391869)) (node (lf 4094042157) (lf 1761367) (lf 139104060407996) (lf 11274616849)) (node (lf 34638307581975) (lf 138553297830044) (lf 3424537) (lf 139650191573046))))) (node (node (node (node (node (lf 1204359) (lf 126456722931776) (lf 1204359) (lf 1204359)) (lf 93696104730989123407757334) (lf 8523604055) (lf 3211553)) (node (lf 702645114753925252) (lf 139100905971869) (lf 1892455) (lf 3391829)) (node (lf 8265006124671490523280) (lf 1477229061658427400) (lf 69826438324327) (lf 3539325)) (node (lf 11879686315) (lf 103367511405016791359471638) (lf 14093889002893308969022) (lf 12885426193))) (node (node (node (lf 1105927) (lf 128657222615126) (lf 1105927) (lf 1105927)) (lf 31339772715033) (lf 53332689952801) (lf 3195179)) (node (lf 1253401) (lf 864796144030826654) (lf 16711983273) (lf 3408225)) (node (lf 125906229436579) (lf 7315497029) (lf 7315529777) (lf 11274616837)) (node (lf 16040452267) (lf 999917328870719638) (lf 70927023841345) (lf 100065759117336))) (node (node (node (lf 1207006484530069508) (lf 138553901154406) (lf 1207006484530069508) (lf 1207006484530069508)) (lf 106115288703129) (lf 1013431976714764448) (lf 3522871)) (node (lf 7969714099905612644488) (lf 869299194305052832) (lf 9224444023324234301610) (lf 3457383)) (node (lf 127005875314855) (lf 13893198023) (lf 2056371) (lf 15704342533)) (node (lf 12282405043) (lf 123159866687640) (lf 3326211) (lf 123156577386536))) (node (node (lf 1187977) (lf 4362575925) (lf 15772442819) (lf 3211591)) (node (lf 14966841503) (lf 125358017388676) (lf 8389500973) (lf 3359091)) (node (lf 11879653541) (lf 696403) (lf 139654890217706) (lf 14362001415)) (node (lf 101716973625493) (lf 8389369941) (lf 3244303) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 139650862661696) (lf 1597587) (lf 1597587)) (lf 105015642742935) (lf 140202833862863) (lf 3309861)) (node (lf 1252030384833748998) (lf 1564735) (lf 13208400242012121219110) (lf 3539285)) (node (lf 12013854883) (lf 181426532745291) (lf 131407411994799) (lf 3441023)) (node (lf 11879686309) (lf 119311441748119) (lf 14093884494345342271550) (lf 14362484822))) (node (node (node (lf 581639) (lf 125359358771296) (lf 581639) (lf 581639)) (lf 35737953443865) (lf 106390194929471084095537232) (lf 3211569)) (node (lf 31338296188951) (lf 35738221944865) (lf 61030211084363) (lf 3514795)) (node (lf 6641602578041397330052) (lf 15906480331) (lf 13577380159482921353264) (lf 12214902838)) (node (lf 1450033) (lf 48934106603545) (lf 8658067553) (lf 123155503644696))) (node (node (node (lf 918828892453732484) (lf 139653681234026) (lf 918828892453732484) (lf 918828892453732484)) (lf 136901614280857) (lf 1859683) (lf 3440955)) (node (lf 7969822190145161560200) (lf 13624713411) (lf 7315742821) (lf 3391851)) (node (lf 127005875364007) (lf 16040845519) (lf 137454121795762) (lf 17046683653)) (node (lf 12282388627) (lf 6241804363) (lf 3482023) (lf 16644374568))) (node (node (lf 10134659219) (lf 8389107765) (lf 59930162274341) (lf 3408201)) (node (lf 1297089471455625232) (lf 118211393151171) (lf 130307900350669) (lf 3506547)) (node (lf 7181017131) (lf 117661905731730) (lf 1711438235534327868) (lf 15435874311)) (node (lf 846776247694688404) (lf 68725987057741) (lf 3178773) (lf 117659958689846)))) (node (node (node (node (lf 73733) (lf 15435874388) (lf 73733) (lf 73733)) (lf 855785096552431766) (lf 1144037465621446862) (lf 3260711)) (node (lf 100615985504407) (lf 8523341879) (lf 16040911075) (lf 3473751)) (node (lf 1351717) (lf 128656686547147) (lf 140203773452463) (lf 57349)) (node (lf 15906218149) (lf 122609976631495) (lf 140203773386943) (lf 15435874321))) (node (node (node (lf 1630343) (lf 138553498501216) (lf 1630343) (lf 1630343)) (lf 101717107974297) (lf 106390194929471083827036192) (lf 3473717)) (node (lf 84628054252196339615170568) (lf 96718788228421268019740704) (lf 61030076801067) (lf 3391845)) (node (lf 1368103) (lf 14832738501) (lf 974931) (lf 14362001413)) (node (lf 11215908654132547092496) (lf 6510288981) (lf 3162371) (lf 16644243480))) (node (node (lf 1695903) (lf 136901614182553) (lf 1594332549051351139) (lf 3440961)) (node (lf 12684861589) (lf 8338874188302428700867) (lf 68726792478821) (lf 3342703)) (node (lf 1384489) (lf 663629) (lf 7986798679) (lf 1105937)) (node (lf 93089501971846011145191444) (lf 778315) (lf 3227913) (lf 105565196386356))) (node (node (lf 14161207443) (lf 68723839311917) (lf 1603340847750348836) (lf 3539273)) (node (lf 123708011454623) (lf 963883583311200390) (lf 139104127590605) (lf 3187075)) (node (lf 95669055742114) (lf 12544182333624451366932) (lf 139105000063196) (lf 17046683655)) (node (lf 31339772698647) (lf 138553499295948) (lf 3277079) (lf 128655075131446)))) (node (node (node (node (lf 1122437) (lf 17046683732) (lf 1122437) (lf 1122437)) (lf 31339772813353) (lf 1144036915261587614) (lf 3457321)) (node (lf 118209782210711) (lf 140200686117039) (lf 131407143297191) (lf 3391835)) (node (lf 55528894341157) (lf 7315497035) (lf 7449976913) (lf 1187845)) (node (lf 12819243183) (lf 999917878962176198) (lf 140203706269886) (lf 16912449553))) (node (node (node (lf 756683911430455428) (lf 16644866148) (lf 756683911430455428) (lf 756683911430455428)) (lf 136902151184567) (lf 123710025179297) (lf 3408183)) (node (lf 101715631349911) (lf 106115691389089) (lf 131407546245291) (lf 3539301)) (node (lf 1324114369164140550) (lf 14027448523) (lf 679987) (lf 15301640197)) (node (lf 1466419) (lf 136904298930391) (lf 3227907) (lf 100066832859176))) (node (node (lf 139273) (lf 499755) (lf 15369789603) (lf 3547567)) (node (lf 12819112095) (lf 6778691653) (lf 8389501029) (lf 3457393)) (node (lf 10920724719606218129416) (lf 114912791199888) (lf 16711876792) (lf 12214255623)) (node (lf 11363464594523139899412) (lf 6510321749) (lf 3293453) (lf 125356405981236))) (node (node (lf 1243039680132456452) (lf 139101174472885) (lf 15906676933) (lf 3260747)) (node (lf 123708011454617) (lf 4765294601) (lf 1957999) (lf 3416479)) (node (lf 7315267629) (lf 52232641372183) (lf 2089087) (lf 11275477032)) (node (lf 65424633159703) (lf 1826911) (lf 3473689) (lf 12885590080))))) (node (node (node (node (node (lf 1335431) (lf 128655746220096) (lf 1335431) (lf 1335431)) (lf 105015777091735) (lf 123710025162959) (lf 3277089)) (node (lf 810733704834072708) (lf 864795044384964764) (lf 61029808365639) (lf 3424597)) (node (lf 11208532131) (lf 1477229061658411016) (lf 1648386740300103782) (lf 3359103)) (node (lf 11611234469) (lf 103367511432038939215052822) (lf 14093889002893308837950) (lf 688145))) (node (node (node (lf 73735) (lf 16644751446) (lf 73735) (lf 73735)) (lf 35737953542185) (lf 70925010329633) (lf 3244331)) (node (lf 18143619768341) (lf 1144019871287591070) (lf 15436906664) (lf 3440993)) (node (lf 99517413531813) (lf 100344827939109294114947140) (lf 1657395038999380048) (lf 11275378728)) (node (lf 12819226791) (lf 1777753) (lf 8658083937) (lf 105563317338136))) (node (node (node (lf 1417373) (lf 139653412798566) (lf 1417373) (lf 1417373)) (lf 136902151184565) (lf 1013431976714698912) (lf 3178809)) (node (lf 7969822190145161576596) (lf 869299194036617376) (lf 9224435015574619766954) (lf 3506535)) (node (lf 100617059360931) (lf 14966972619) (lf 1859795) (lf 2031621)) (node (lf 12148170915) (lf 136354476007576) (lf 3350935) (lf 125355600674856))) (node (node (lf 1319057) (lf 4362575917) (lf 15772442787) (lf 3227975)) (node (lf 1318945) (lf 1630279) (lf 68726792429645) (lf 3391859)) (node (lf 12416524453) (lf 712787) (lf 2072701) (lf 14362402902)) (node (lf 846777897163571364) (lf 8389369933) (lf 3260687) (lf 139650057355316)))) (node (node (node (node (lf 1597603) (lf 14362001492) (lf 1597603) (lf 1597603)) (lf 855785096552530086) (lf 140202833862815) (lf 3162407)) (node (lf 1252047977019793414) (lf 4362592311) (lf 13208364209366475784230) (lf 3359063)) (node (lf 15235080355) (lf 113813212455107) (lf 140203773485263) (lf 3473791)) (node (lf 12685025453) (lf 122610110881991) (lf 140204578824415) (lf 15033171985))) (node (node (node (lf 1122439) (lf 126458870415456) (lf 1122439) (lf 1122439)) (lf 11511056563710617518104) (lf 106389051217826615441096736) (lf 3375413)) (node (lf 48930482233367) (lf 96716463925156082222497824) (lf 61030211084331) (lf 3539297)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 1657395038999150640) (lf 12885426181)) (node (lf 3288703017) (lf 6510288983) (lf 8658067521) (lf 125354526933016))) (node (node (node (lf 18119524358) (lf 16913465468) (lf 18119524358) (lf 18119524358)) (lf 106115288604825) (lf 6913040483) (lf 3350935)) (node (lf 10805813397) (lf 13624729795) (lf 8389501035) (lf 3441003)) (node (lf 6715398561535624495238) (lf 8781650092566125297862) (lf 8523800679) (lf 17046741118)) (node (lf 819754100241744018) (lf 761931) (lf 3514795) (lf 138549740404776))) (node (node (lf 12013707411) (lf 8389107757) (lf 1603340847750594628) (lf 3424585)) (node (lf 1297089473536073744) (lf 127007486173379) (lf 130307900350637) (lf 3539315)) (node (lf 163834346438699) (lf 12544200349672429731908) (lf 14020102025498287898684) (lf 15704342535)) (node (lf 846777897163456660) (lf 68725718556749) (lf 3162391) (lf 123157516910646)))) (node (node (node (node (lf 172037) (lf 15704342612) (lf 172037) (lf 172037)) (lf 855784546461073558) (lf 1008928926440472734) (lf 3375401)) (node (lf 118208171548823) (lf 106115691372719) (lf 15504007367) (lf 3490135)) (node (lf 29140078370853) (lf 1679437) (lf 1076488969238724782) (lf 1105925)) (node (lf 15906349229) (lf 122609976631447) (lf 140204511707358) (lf 15704342545))) (node (node (node (lf 2751668233) (lf 139653010145376) (lf 2751668233) (lf 2751668233)) (lf 136901614297269) (lf 106390194929469984315408416) (lf 3506485)) (node (lf 84628054252200188107210760) (lf 96718788228420168508112928) (lf 13355938164705535475786) (lf 3424613)) (node (lf 56628540153895) (lf 15906480325) (lf 974899) (lf 14362386518)) (node (lf 106114751783081) (lf 53332287332377) (lf 3187075) (lf 138548666662936))) (node (node (lf 1695919) (lf 7084382990303170461848) (lf 15504023779) (lf 3473729)) (node (lf 14832345237) (lf 1613893) (lf 59930565189677) (lf 3375473)) (node (lf 10920688686960707141640) (lf 6510223437) (lf 7986798647) (lf 10200743943)) (node (lf 11363464596172608782372) (lf 680011) (lf 3178765) (lf 12080283700))) (node (node (lf 1220629) (lf 68723570810925) (lf 15906676963) (lf 3162443)) (node (lf 106113677893785) (lf 1035941177349128326) (lf 139104127590573) (lf 3219847)) (node (lf 3020251173) (lf 12544200348022960848916) (lf 139105000063164) (lf 17046757502)) (node (lf 65424767508503) (lf 123160135041180) (lf 3375385) (lf 16644489270)))) (node (node (node (node (lf 1220741) (lf 123159664394326) (lf 1220741) (lf 1220741)) (lf 31339772813337) (lf 1843297) (lf 3506473)) (node (lf 6715326495144419672198) (lf 140200686117023) (lf 1071983720075411622) (lf 3440987)) (node (lf 10773348923201055662084) (lf 5436448837) (lf 7449976881) (lf 1089553)) (node (lf 16040468655) (lf 999917878962176150) (lf 1148555359906676926) (lf 17046683665))) (node (node (node (lf 368657) (lf 138553766936676) (lf 368657) (lf 368657)) (lf 101717107875993) (lf 123710025113761) (lf 3424567)) (node (lf 119307817394325) (lf 106115557171361) (lf 9224444023324234498250) (lf 3359079)) (node (lf 96218610196643) (lf 14027448519) (lf 1666396739890462770) (lf 15301910628)) (node (lf 3691421747) (lf 123709622509721) (lf 3252619) (lf 105564391079976))) (node (node (lf 270353) (lf 417835) (lf 15772475619) (lf 3178821)) (node (lf 14966595743) (lf 55531042086981) (lf 7315693645) (lf 3482023)) (node (lf 11342766245) (lf 123159329751184) (lf 17114833147) (lf 12885426183)) (node (lf 11363464596172608667668) (lf 6510321741) (lf 3326221) (lf 126455917625396))) (node (node (lf 99516071190675) (lf 139101174472877) (lf 15906676901) (lf 3342667)) (node (lf 7084274890716363292816) (lf 5973352517) (lf 7449960551) (lf 3441021)) (node (lf 4094009381) (lf 103367511432038939215151174) (lf 70927023792239) (lf 12080021521)) (node (lf 93696104730989123407855654) (lf 6510338135) (lf 3490073) (lf 117660629778496))))) (node (node (node (node (node (lf 1597575) (lf 16644571200) (lf 1597575) (lf 1597575)) (lf 101717107859607) (lf 140202833862871) (lf 3178789)) (node (lf 1237015) (lf 1135012671898615964) (lf 61029808136231) (lf 3473749)) (node (lf 11476967587) (lf 1663051) (lf 140203773485287) (lf 3383707)) (node (lf 12684992683) (lf 103367511432038389123694614) (lf 14093889002892771967038) (lf 1187924))) (node (node (node (lf 188423) (lf 138552827412566) (lf 188423) (lf 188423)) (lf 35737953542169) (lf 53332555735073) (lf 3309867)) (node (lf 13745439023113) (lf 1581121) (lf 16644882600) (lf 3473761)) (node (lf 125906229469349) (lf 14027432139) (lf 1657395038999380016) (lf 12080021509)) (node (lf 16040452263) (lf 53332287348821) (lf 8658083905) (lf 10201235480))) (node (node (node (lf 1679517) (lf 16644915306) (lf 1679517) (lf 1679517)) (lf 101716973658265) (lf 1013431976446263456) (lf 3359035)) (node (lf 7969822186296669536392) (lf 869298094524989600) (lf 9224444022773874507946) (lf 3539303)) (node (lf 127005338427555) (lf 14966972615) (lf 1859763) (lf 2031749)) (node (lf 12148170899) (lf 6376104011) (lf 3416479) (lf 126455112319016))) (node (node (lf 1450129) (lf 8389140541) (lf 8634112179769926238370) (lf 3342663)) (node (lf 53330676293657) (lf 6912925767) (lf 68726792429613) (lf 3424627)) (node (lf 6789194545579406164104) (lf 14430134467) (lf 1711438235534458972) (lf 15033171975)) (node (lf 846777897163571348) (lf 53332555767885) (lf 3293455) (lf 105565330604086)))) (node (node (node (node (lf 873787397950718084) (lf 15033172052) (lf 873787397950718084) (lf 873787397950718084)) (lf 855785096552530070) (lf 140202699579599) (lf 3211559)) (node (lf 1252047979033059334) (lf 8523358271) (lf 13208400238163494748198) (lf 3408215)) (node (lf 12013887651) (lf 129206509461699) (lf 140203773485231) (lf 3506559)) (node (lf 15906250925) (lf 122610110881943) (lf 140204578824383) (lf 15033573472))) (node (node (node (lf 1237127) (lf 128657893703776) (lf 1237127) (lf 1237127)) (lf 106115288719541) (lf 106390194929471084095537184) (lf 3391797)) (node (lf 48932092846103) (lf 96718788228421268288241712) (lf 59930565173323) (lf 3195235)) (node (lf 8412526040113556504708) (lf 14832771277) (lf 1657395038864932912) (lf 688133)) (node (lf 4362477613) (lf 53332287348761) (lf 70926889394241) (lf 126454038577176))) (node (node (node (lf 1302663) (lf 17047683198) (lf 1302663) (lf 1302663)) (lf 136902151184553) (lf 7181475939) (lf 3375425)) (node (lf 12684894365) (lf 15235342531) (lf 7315742797) (lf 3457387)) (node (lf 8486285992611741450374) (lf 1712209) (lf 8523800663) (lf 139271)) (node (lf 1482805) (lf 6376022091) (lf 3547567) (lf 139649252048936))) (node (node (lf 14161191059) (lf 35738221977645) (lf 1603340847750594596) (lf 3457353)) (node (lf 106113677910169) (lf 127008023044291) (lf 139104127639757) (lf 3252619)) (node (lf 96218878664867) (lf 102762089264516544363790356) (lf 1711436585126035516) (lf 2031623)) (node (lf 1499191) (lf 139103322218701) (lf 3211543) (lf 125356540198966)))) (node (node (node (node (lf 303109) (lf 2031700) (lf 303109) (lf 303109)) (lf 1515577) (lf 1144037465621446814) (lf 3408169)) (node (lf 118209782161559) (lf 106115691372703) (lf 16040911047) (lf 3539287)) (node (lf 55528357437477) (lf 5436448843) (lf 1144045712428351662) (lf 1089543)) (node (lf 11879702699) (lf 118211661586583) (lf 140204511707326) (lf 2031633))) (node (node (node (lf 79790579942186610048679940) (lf 126459138850916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106115288719529) (lf 123710025212121) (lf 3522869)) (node (lf 84628054252200188107194376) (lf 106115691421881) (lf 13355938164705535475754) (lf 3457381)) (node (lf 1324087979945549830) (lf 15906611405) (lf 811091) (lf 15033171973)) (node (lf 797232803100295312) (lf 5973385241) (lf 3195139) (lf 139648178307096))) (node (node (lf 927837191354318982) (lf 516157) (lf 15772459235) (lf 3506497)) (node (lf 14832607389) (lf 5704884293) (lf 68726792478797) (lf 3408241)) (node (lf 10920724715757726105608) (lf 794705) (lf 7986667575) (lf 11274616839)) (node (lf 11363464596172608782356) (lf 1558297154291384394) (lf 3195149) (lf 117659824472116))) (node (node (lf 46732801155093) (lf 106115557138605) (lf 15369789637) (lf 3195211)) (node (lf 123705863938201) (lf 1035945575865442438) (lf 1067481769849749676) (lf 3375485)) (node (lf 3288703013) (lf 12544200349672429617172) (lf 139104999932092) (lf 10200743953)) (node (lf 30239992635415) (lf 138553499295900) (lf 3408153) (lf 138550679928886)))) (node (node (node (node (lf 1351813) (lf 125358687682646) (lf 1351813) (lf 1351813)) (lf 35737953558569) (lf 70925010329693) (lf 3522857)) (node (lf 7895918115861830975622) (lf 140200551833775) (lf 16711999717) (lf 3318163)) (node (lf 10773348927599370608644) (lf 6241787981) (lf 8657952849) (lf 10200743941)) (node (lf 11745452199) (lf 972895731106496662) (lf 8658083965) (lf 92369177608216))) (node (node (node (lf 630801) (lf 139653278580836) (lf 630801) (lf 630801)) (lf 136901614297257) (lf 123709890961569) (lf 3473719)) (node (lf 119309428007061) (lf 869299194305118384) (lf 9224444023324234498218) (lf 3408231)) (node (lf 100616656707747) (lf 14966989007) (lf 2056419) (lf 15435874309)) (node (lf 434227) (lf 136903762043033) (lf 3260675) (lf 11274977320))) (node (node (lf 401425) (lf 1414164371881738282) (lf 15504007363) (lf 3227973)) (node (lf 12819095703) (lf 11953940565911115702276) (lf 7315693613) (lf 3506545)) (node (lf 11879653543) (lf 1728595) (lf 16980599019) (lf 688135)) (node (lf 101716973740181) (lf 8389402717) (lf 3162383) (lf 128654940913716))) (node (node (lf 99516339626131) (lf 139101174472861) (lf 15369543845) (lf 3391821)) (node (lf 8264866511433774596240) (lf 1477229061658427460) (lf 8523735147) (lf 3473789)) (node (lf 7315365933) (lf 103366625961301253300994070) (lf 69826975227999) (lf 12214255633)) (node (lf 93696104730989123407855638) (lf 8523620447) (lf 3522841) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c41283a71061 0x215604b839e90a7 0x13242bc5c90df9 0x1bd42f048598bc2) (w 0x122242dc04d0b6e 0x9c42b4485d8aa6 0x160a430c4db10bf 0x12a431c5510526)) (q (w 0x18e2278c4f109de 0x1bcc2ea48658e0e 0x219e00080430b66 0x21a62da85b30001) (w 0x175a435c4fd0915 0x21b602185d78b72 0x21be287850d00ad 0x21c624084a30255))) (q (q (w 0x2439c5d10d01 0x152a43ac5b90b6e 0x21cc346487788ba 0x21ee09a81fc90f3) (w 0x1ada43ec08903fd 0x1d41b8487f8b96 0x216e42d80009103 0x18fc361c6dd0d85)) (q (w 0x1eac03b87d89107 0x221e22d854a910b 0x1852444c32b0ae5 0x13f4416488b8e0e) (w 0x223e0d48056911b 0x1bdc448c7070d91 0x113c26584b69127 0x223e1a4888e912b)))) (q (q (q (w 0x75c15880a503fd 0x1724316864f0c7a 0x6f4382870b0ba2 0x22261948888912f) (w 0x156a44cc3630a79 0x1134237489b8782 0x227e16d8470913b 0x1af2450c3330095)) (q (w 0x9ac0ea48a38e0e 0x9ec3a448a5837e 0x22a62d588a7858e 0x22ae0e182350421) (w 0x91421583df114d 0xdbc39748a79152 0x6400a842107a2 0x3b41228357114e))) (q (q (w 0x74c39381b10e5a 0x172431786830d4a 0xc04335866d0b8e 0x16f4300866505d2) (w 0x1342ef85e30b6a 0x5c00a80130e26 0x97407287190032 0xdca1b7c1ab04b6)) (q (w 0xdbc3a243d186c6 0x2b40558089026a 0x10862f1804c86df 0x229e2f885b58b7a) (w 0x1c643898379011e 0x16d62da86109153 0x1c64389813b8276 0x1c9c45587448c23))))) (q (q (q (q (w 0x5431681d383a6 0xb9c18048ad802e 0x5b4228853c915f 0x1342f085b90c46) (w 0x154c45685d10dc6 0x22a439983650c22 0x1c64389836f0e52 0x4cc05580870082)) (q (w 0x1992020c25b04ba 0xba41b7c5e30dde 0x19c418085b9809a 0x1c4c0ad861d0b9a) (w 0x1c6400c80170026 0x2b405580890bc3 0x22a6378870a8c23 0x22ce2c588b18d22))) (q (q (w 0x1c6438986110275 0x18bc0e9413b8082 0x4c0ad86170b8e 0x2ac0438017002a) (w 0x4d4394825b04ba 0x10609980410276 0x13a409dc55f0ae9 0x96e2e6867083a7)) (q (w 0x914163425d8602 0x19c60ec87268c23 0x984155872d0c22 0x171c323862f04be) (w 0xc04334866b0ba2 0x178c2de866505d2 0x540098713009a 0x39438c8019002e)))) (q (q (q (w 0x4d42f087450356 0x2b405581f703f2 0x8ec16345e18082 0x39413082ab0e5a) (w 0x8ec39642ab8356 0x184614582a90426 0x199638c87130099 0x199245ac23b0ab5)) (q (w 0x23c2f885bd0bc6 0x178638985e10b7b 0x97c2f1c5d10c8d 0x1c9c0df82ab115a) (w 0x4cc39486111156 0x18460df81d88557 0x22ac3938017002a 0x56c30b85c70c5e))) (q (q (w 0x22439487450556 0x21c00b80130bc2 0x10602081330156 0xdca155c2450ce1) (w 0x5439785e186ca 0x173434486478032 0x113423846658c6a 0x22de1ef856a915b)) (q (w 0x18ca45cc7070e09 0x22e433448bb90fe 0x22fe37d8682917b 0x1aac31a48c18cd6) (w 0x764462c6891187 0x1a1a464c373118f 0xdcc35bc6b70dba 0x2336172839e9197)))))) (q (q (q (q (q (w 0x19ac29e830106be 0x1acc2e885c70dc6 0x5c00984710d62 0x23461dd88cf8032) (w 0x171c359889f0e5d 0x4c1ab83050cd6 0x1a22469c019002e 0x235e1b988d58b9a)) (q (w 0x113446988d10e6d 0x128c250873b0e7e 0x21c0fb81fb0e8a 0x1ccc0208723015a) (w 0x1704309813691a3 0x1c4c468808f0be6 0x9f402545c18082 0x18de2e786368c27))) (q (q (w 0x1c6438985b5026d 0x10602085c10112 0x83a09bc4070739 0xe722dac1c3045e) (w 0xffc2c245c187f6 0xcf41b382f491a3 0x101c223839d0742 0x113446748d98776)) (q (w 0x1afa467c4a30e76 0x1acc24588db8b8e 0x128c39d84710a02 0x23643a588cf0a72) (w 0x1c5400c80170776 0xdda467c48301ca 0x1cbc34088dd87b6 0x540fe86390ba2)))) (q (q (q (w 0x70446787370032 0x237e432862c919f 0x233e46784a10e7d 0x14ec470c3730e5d) (w 0x18e434188e383fa 0x185c472c5d10b8e 0x5400981570c2a 0x7f2473c019002e)) (q (w 0x18540ab48e98382 0x2382475c6390ba2 0x185c476c5c70d06 0x5c00a801302ae) (w 0x239c39148ef8032 0xcbc1ad48cf919e 0x111c1d08443067a 0x1c8a473c3bb080e))) (q (q (w 0x155439f84a111de 0xf42467c8cf0a66 0x1c12477c019002a 0x233c2de488b9116) (w 0x2b405580870e26 0x233e39987450082 0x1be2478c8b90c59 0x239c3a548f38df6)) (q (w 0x1c6c0738737051e 0x239e39980e5010e 0x128c39d844d11a5 0x23bc2e7868a91a7) (w 0x4c0ab872f0c3e 0x234c47ac723002e 0x39438a88d90e6e 0xa4c3a548d38906))))) (q (q (q (q (w 0x23bc39748d391a6 0x76431a85cd0d12 0x1cfc25088f48b9b 0x2b4055808711a6) (w 0x6ec2e648d38082 0x8ec2da820f0e4e 0x239c39688d30e52 0x21c00b80150e8a)) (q (w 0xa2c39980ad0156 0x13d402545cd919e 0x18b438386e2919f 0x172c30d48d38a7a) (w 0x239e319815711b3 0x83a47ac2670ad5 0x161247bc1c3046a 0x50c39f48f98806))) (q (q (w 0x55c180872305ce 0x171c30b866b11f7 0x1cbc1b083730d06 0x5c00a80131156) (w 0x184439348fd8032 0x5c00a866511fa 0x542f04611810e 0x55c39145e18032)) (q (w 0x2ac30887448ccb 0x2243948041015a 0x8d42ad40418b9a 0x9ec11782c08157) (w 0x5740c581b6815b 0x70c45581e5058e 0x173611d871b04f6 0x148c308c3cd0969)))) (q (q (q (w 0x16c41598433085e 0x1d0c289873f08a2 0x103c39b886f00ae 0x13ec1fd84070822) (w 0x1c542ae85970b32 0x6c40ad486f8e36 0x23fe00b801311fb 0x23fc39182490ce1)) (q (w 0x18bc00b80150ab6 0x172c30d85f70b8e 0x16a446846718bf6 0x1d1433883bb0e6e) (w 0x1c14364886f0e96 0x1a9432985f50ba2 0xac2480c5f90b92 0x17e42e4865304ce))) (q (q (w 0x24162a0839c9207 0x1cdc20383bb0b32 0x16bc3a2874b120f 0x24043a489030b46) (w 0x21c0fb81fb03f2 0x21be146886e83f7 0x1d2c2a8829111d1 0xa34158486f90de)) (q (w 0x16bc48387449203 0x172432982671202 0xa4447149018bf2 0x1d24480874b0aa2) (w 0x6400a81fb10de 0x17443648639010e 0x17dc2e386830bea 0x17e42e486a50ca6))))))) (q (q (q (q (q (q (w 0x1cdc46e872e83f7 0x543a286710776 0x17dc2e386830032 0xa2c474467183ee) (w 0x21bc29988e090df 0x7ec3388019002a 0x17442e386390d06 0x4c05b85f50bee)) (q (w 0x1ca41108041002a 0x19c613182b083f7 0x7ec437c3b70e5d 0x1c1c32741fb8e66) (w 0x18f447448dd8c72 0x17da2e4c70b0b92 0x4c05b85f511ca 0x17f2470c019002a))) (q (q (w 0x219430a45fd8d56 0x1c8c0de815703fa 0x156c122824f0e4e 0x2bc3a280170026) (w 0x1bec35940af874a 0x11c4472c66b11c7 0x1cdc1ab844d060a 0x128c1dd873f0e76)) (q (w 0x1c8c3a2855b0942 0x2bc47082170446 0x10400c80170026 0x2dc47685f6815f) (w 0x4c29981f510de 0x160a0fac019002a 0xb9418048e19172 0x1cdc1fd83bb0742)))) (q (q (q (w 0x6400988d10b0a 0x54155855a91db 0x169439b42ab802e 0x1d1447682ab0776) (w 0x23b61ab83048557 0xe82480c0190026 0x1cdc17284070776 0x6400989010602)) (q (w 0x19bc155874b0e8a 0x171c2e587050c5e 0x17d42fb85fb0ba2 0x7cc0fb886f016e) (w 0x5400981f5015e 0x18ba057c041010e 0x9142ad41f38df6 0x156c127866483eb))) (q (q (w 0x7de1d280170026 0x171c317825703b9 0x7d439381f70c2e 0x1cb400b8015074a) (w 0xeec1ab873683ef 0x1c8c182824f0ab6 0x172c30d866f02ae 0x4c0fb80b70bf6)) (q (w 0x1cb400c8017002a 0x2bc0f881f90e8a 0x10439481fb0e5a 0x7cc32840af8e66) (w 0x2bc0f785bc83e3 0x21cc38240af8e26 0x7ee0d2805683ef 0x774155c1f30bed))))) (q (q (q (q (w 0x5c00a8013016e 0x199645c86a08b7b 0x14442ca47138b02 0x23e2481c40f10df) (w 0x153c2c249078a9e 0x4cc47d49098802 0x6400b80131156 0x5c12c81d891f7)) (q (w 0x16f42fb85c70c5e 0x186c33788fb0e4e 0x5405b85fb0b96 0x22f42c142598026) (w 0xb9c2d385010602 0x1c8c45581430e7e 0x4c113822b0e4e 0x1cfa2e5c54f0032))) (q (q (w 0x6400984a1115e 0x7a413c80828bf7 0x53c004810503ca 0x186e38a80110906) (w 0x1cec182852308e5 0x55430d873f093e 0x4cc14a85fb0e46 0x4c0e188ab11ee)) (q (w 0x19a430a8019002e 0x17ec39145238d62 0x19a429187270452 0x123a291c2170146) (w 0x1cfc39d82e7089a 0x185609981430946 0x7942bc81930259 0x1d242e6827b087e)))) (q (q (q (w 0x241c2d2859f0e6e 0x186c39f849f0292 0x23dc05582950c2a 0x21c00881c31156) (w 0x113424445cd8a9e 0x1cec173861b8a02 0x153c25084a30e7e 0x173439382290e46)) (q (w 0x148c2e886bd0e0a 0x85c05185cb0e5a 0x22439483b104b2 0x172e0438041015e) (w 0xdf22e6c8570d09 0x97436248af87fa 0x1cfc2a9861505ce 0x1c9c39188ab0286))) (q (q (w 0x6400982270456 0x18542a9873e84bb 0x8a439184a10c2b 0x84c2e887270d7a) (w 0x1cb414c852311ee 0x85c2e5874b04ba 0x1041d8808704b2 0x96605780890e52)) (q (w 0x97611382570b79 0x18522e5c8570c61 0x1c8c2e881430d7a 0x95c2de82290a46) (w 0x974396823b0426 0x96414588f70e4e 0xec40448729010e 0x16d2020c041015e)))))) (q (q (q (q (q (w 0x5c45640af8532 0x1043a241438032 0x966465889e8083 0x1ac212ec5cb0ad5) (w 0x1bc430c45239172 0x18562e7861e8b7b 0x10aa30cc27b0aed 0xfa41bb461f87be)) (q (w 0x22f616482f4915b 0x1a8a47dc66b1201 0x19a2480c6830df6 0x1602485c6bd0e0e) (w 0x1acc23845238a46 0x1cfc39d85c7089a 0x17ec25084a30cd6 0x17a22fdc019002e))) (q (q (w 0x22b22e2c04d0b8a 0x18022f4c019002a 0x1222359c5ed0de6 0x228c35848ad85ce) (w 0x243e1df855a921b 0x10438f89118496 0x1c1446849138e66 0x92c2ad49158ba2)) (q (w 0x10438f83a5122f 0x1a0c2e388fa9233 0x226c39b872f0bc2 0x10438f824b1232) (w 0x1c1c34648fb9226 0x246643c837c9227 0x1a4248dc3a50ab5 0x22c41be46918de2)))) (q (q (q (w 0x15441488584923b 0x248637d8616923f 0x18bc2e3861711fd 0x1cb439181bd03b2) (w 0x90412882530e52 0x1c9c47fc017002a 0x156c020871f11f6 0x248e020871f077e)) (q (w 0x23b2492c3a50c8d 0x171e34185c70cd6 0xe941e089250e6e 0x23fc00c80130ab6) (w 0x23ec39389230e66 0x1a0e3a280410e3e 0x159c476c8b90ded 0x1ccc2e385e091f7))) (q (q (w 0xf041df872f0e6e 0x171e00c8013074a 0x156a47fc1330421 0x1c7c2e38923842e) (w 0x1063a286830082 0x8422e3c2931211 0x1b7433746838292 0x24962a4820e8cdf)) (q (w 0x83a493c13f0421 0x248431749298386 0x24ae13d81e68c5f 0x24b614c855d0b31) (w 0x1b8c25a83cf0a79 0x2da364c5d10d92 0x111a497c229006a 0x1a43c5878f0776))))) (q (q (q (q (w 0xeec40f493180ca 0xccc17049339056 0x166414e888e926b 0xfc430949378b2a) (w 0x110a49cc5730aea 0x24e249dc0f907e2 0x13cc2b94939919e 0x24e649c893d87de)) (q (w 0x272309c27f0c25 0x1bcc33a493f80e2 0x46411481d88ceb 0x250e29a894180ee) (w 0x219a4a2c8bb08dd 0x5ac1eb89478612 0x11b435b836c9293 0x75a4a6c2db1297))) (q (q (w 0xb9c1be494f80ee 0x254e465846c92a3 0xdc24aac2db08d9 0x25661b0895780ee) (w 0x122a2eac5d50085 0x16442d495b8266 0x80202cc7510e36 0x1bd42db471b8112)) (q (w 0x2ca2dbc0010c1e 0x14f217dc38305f6 0xff41c0460f8382 0x18e438385f48ea3) (w 0x257626985688c73 0x122a4afc2d908d9 0xd5c29749618a06 0xd5c29249638b62)))) (q (q (q (w 0x8d40e181e492cb 0x215e42b86b492cf 0x14ba4b4c1c103fd 0x1b8a4b5c3570b56) (w 0xa340fe487390e6 0x25be200858092db 0x12224b8c4ff0a9e 0x173c32c49738a06)) (q (w 0x119e233854a8b9f 0x234232cc55d0ae5 0x252444a48d1851e 0x25de0a4849c92eb) (w 0xdc24bcc3df0acd 0x8fc108497b86c2 0x1e0611d878092fb 0x13fc2d2852308dd))) (q (q (w 0x1602291c44f0996 0x244c316497f89fe 0x237e46f81fe9303 0x25e24c1c36106d9) (w 0xb6c1b649858b56 0x26260d88526930f 0xe024c0c98103ad 0x155c04485d10d1a)) (q (w 0x6fc0eb468d8d02 0x263604483809317 0x26324c7c1b102b1 0x24644bd498d8aae) (w 0xdf443c836c9233 0x154c1b082e705b6 0x1a3c37d86e49323 0x1a5435586409327)))))))) (q (q (q (q (q (q (q (w 0x25c11c80c8932b 0x1c3c46a836c932f 0x75445d889e9333 0x1bc4360499b8232) (w 0x18f24cec70b0d83 0x267e385863d8de2 0xa4448f89a183fa 0x236c37249a38b4e)) (q (w 0x236e09a853d0916 0xecc4d2c3570855 0x26a609a848a934f 0x10ba4d5c07703b1) (w 0x1324d6c3b501ce 0x1324236436f86de 0x26c608c889c935f 0xe7a4d9c4fb0b2d))) (q (q (w 0xb944dac0b3010e 0xa2c4d98526936f 0x26e60df81d49367 0x23324ddc1bd03a9) (w 0x114424448cd810e 0x3224dfc4fd137b 0x23cc35149c18482 0x271614785849387)) (q (w 0x271e37b85d10e0a 0x1c144e4c7070da9 0x16024e5c5250e0b 0x1bdc2b349cd8a02) (w 0x1a822e8c6bd0ba2 0x9ac2b549cf9226 0x274e11d82c493a3 0x1be24eac9cf085d)))) (q (q (q (w 0x9740ea46f99242 0x2486266856684bb 0x7fa354c6ab0d51 0x199421749d7933e) (w 0x276e227846e93b3 0xdaa4eec8650d01 0x16021b5c009001a 0x247628082e7123a)) (q (w 0x160a4efc4cb13b5 0x230c0eb49e1851e 0xd5c17f46898d12 0x278e36e86da9187) (w 0x25424f2c55d0b29 0x9c42b549e786ca 0x27ae145820c93d3 0x1b9a4f6c3ad1349))) (q (q (w 0x22a629e85811152 0xa2c14987810589 0x19523c0c06700ca 0x1b0c34949ef93c6) (w 0x27ce1be848913e3 0x27d622684db12a9 0x11544fbc1c30a95 0x190e32d864293f3)) (q (w 0x186a4fdc6f10cd9 0x17e22e8c4db0ba2 0x1bc435a45f98de2 0x159c42b846e8d6b) (w 0x141c2ca49fd8b56 0x1a16378868493ff 0x28062b385cd06d9 0x14ba501c4db05b6))))) (q (q (q (q (w 0x134c2b34a058362 0x28260de887c940f 0x282e13586fd0add 0xbfc506c8c106d9) (w 0x27c41be4a0f85b6 0x27ce2a989f29423 0x284e1b686b708e1 0x22c2f286d10be5)) (q (w 0x264c1be45f3809a 0x24342364a158a7a 0x22ec0ea490d8912 0x177e37985de942f) (w 0x155c30789931319 0x113422788409327 0x1d7c397885a9433 0x37c1d14a1b8f0a))) (q (q (w 0x26c250fc599143b 0x216a4d8c119142e 0x285e39987630f12 0x288615084110b31) (w 0x2264236887f0dd1 0xb6c509489985b6 0x261a511c1191427 0x289e1d98a2586c6)) (q (w 0x7ea514c36306d9 0x230418041fb8062 0x183e439860e9457 0x252a372c6e50a79) (w 0x21ce16d83630766 0x252e10f81c112d9 0x25324b6c27b0545 0x16bc4f4494d889a)))) (q (q (q (w 0x28be1338804945b 0x7a40f280d30105 0x28ce1d389829463 0xd5c27e84cd0a49) (w 0x28de120855a946b 0x28e602380490509 0x28ee1f783f10095 0x2c407380350f85)) (q (w 0xa3c1574a3d8166 0x1f0c41a8a3f8362 0x2241d883829483 0x272e4e588629487) (w 0x2916023804509ed 0x2082523c1490429 0x1fe2524c8450a9e 0x20a2525c7eb0a9e))) (q (q (w 0x292e52585510aae 0x160c526c28f0fcd 0x1bcc3304a4f90c6 0x294647986d68cc3) (w 0x29562938a538ad2 0x205235ec9c90d79 0x140c2c049c9899a 0x2966280881294af)) (q (w 0x4ba52dc0890f4d 0x132c40a412f820e 0x197e377865e94bb 0x6cc02185d70c55) (w 0x21c17283a08367 0x18ae22688108baf 0x149252fc0870401 0x19b41814a5394a6)))))) (q (q (q (q (q (w 0x23cc347466d8de2 0x1b6c36e86a694c3 0x298e26685688db7 0xdf2532c53708d9) (w 0x176a533c40306ca 0xc122edc0430d3e 0xb9c4de4a6985be 0x29ae2038598937b)) (q (w 0x1b2a2efc5df0099 0x1bc431846cb8df6 0x29b606883f48c63 0x1492367c6dd0d9d) (w 0x1c142c146dd85f2 0x39c11382b094df 0x29ce1fe89ec94e3 0x181a0c1c1830371))) (q (q (w 0x408e85b30de6 0x7c095411d889a 0x4b600f812c8257 0x53a0dcc02105c5) (w 0x194080414f8062 0x4c600f81308203 0x282170c02105c1 0xc40a640a1805e)) (q (w 0x5460188150829b 0x27204fc02f013d 0xcc447409d805e 0x3fe03280fe85c7) (w 0x40a01cc02d0071 0x19407e410380ca 0x3f603381b680cb 0x20a042c01d0109)))) (q (q (q (w 0x1a41ad401d803a 0xb6016803a8107 0xbda01dc03305e9 0xcc17941b78066) (w 0x1a6034835c85e7 0x24d217ac02f127d 0xcc45e42f78042 0x19e033818286b7)) (q (w 0x1e2097c185025d 0x4c01b4079802a 0x60e00c82de806f 0x4e216fc02b05d1) (w 0x9c04541398052 0x23e013808e8117 0x1ea08fc017023d 0x174075407b802a))) (q (q (w 0x3b602e80ec81d7 0x232074c05d01d1 0x724523408d804e 0xd762a6861a85d3) (w 0x28d22d9c5571485 0x5c08e46078b56 0x186e0198936823b 0x216a447c02910b5)) (q (w 0x113448648bd804e 0x24d62a889a2921b 0x225a49bc4db13f9 0x113c44c4897843a) (w 0x16ee2dd8000927f 0x22dfc5bf0001 0x176402140018b86 0x10e2ee80428b87))))) (q (q (q (q (w 0x1322ecc5e50099 0x18a40c0404d8bce 0xc9633f83248303 0x14f2229c6af08a5) (w 0x1b8c29e45dd8dd2 0x179e373853c8bcb 0x14f2314c6eb0a79 0x1aac34a453d8dda)) (q (w 0x17fe32d85fe8cff 0x1a620c0c65b0301 0x1c1c2f2465b8e0e 0x192637d86488bcb) (w 0xc9234ac6fb0d35 0x1bec37243258df6 0x179e37885e68d33 0x18322f6c6f30bd9))) (q (q (w 0x1bcc310460d8de6 0x188e37a86228c43 0x114a33bc6f50ced 0x1bbc2e944538dea) (w 0x17c637785f08ba7 0x16ea304c6ef0c11 0x1b4433d45bb8dde 0x16fe36885be8cf7)) (q (w 0x1322ecc6d10bb1 0x1934000404d8d3e 0x10e32680428003 0x3a017c02f001d) (w 0x8c007464d8e2a 0xc6018800e8047 0x3a019c033001d 0x1d4c007404f809e)))) (q (q (q (w 0x1a7e3ba800e8d37 0x3a355c761001d 0xc02b400f8eca 0x1600280568007) (w 0xda003c00700ad 0xe201bc05b004a 0x6c01640398036 0xb60cb80668037)) (q (w 0x193202bc01f025d 0x1c5c01140678022 0x4be38e869a8047 0x1aaa0cbc74d0d3d) (w 0x1cd4007464d8e62 0x1a6e2d68860801f 0x234234fc3a91321 0x167c2e846ab8b52))) (q (q (w 0x7f446e82ae8ba3 0x704146821f026a 0x4ae0c2812a8d5f 0x1b46073822b0569) (w 0x131a357c5550d5d 0xaba0c4c4bd0312 0x752371c28d043e 0x1b960df82250232)) (q (w 0x7a40f381910259 0x1fbc12087ac8dcf 0x1bae08c88a48dd3 0x1272095c1070255) (w 0x84a376c0330062 0x7360e6802f0062 0x136c37585cb0ad1 0x136c3ed46ef84d6))))))) (q (q (q (q (q (q (w 0x83a378c9d10ace 0x136c41c46f38132 0x87c3d146f5899a 0x8843cf46fb8456) (w 0x6a37dc6fb0f76 0x714096406380c6 0x20ba383c1e703da 0x3840504715911a)) (q (w 0x1d4e070809e8e9b 0x104e20b80530825 0x105e23281c50a95 0x1d861ab80350605) (w 0x1edc41a87cf0772 0x154414985848ecb 0x2186227846c8eeb 0x12d2446c84b107e))) (q (q (w 0x25fc3f948d189fa 0x134c41f49918eea 0x2932446c88d1096 0x1f9a4d1c5850eea) (w 0x1fc24fec28f0526 0x28d64d187750a9a 0x2582521c3df105d 0x1e8a4b0c4510a9a)) (q (w 0x181c3d74a478eea 0x131c0c48172949b 0x29d602a83450313 0x29de3fa8775109d) (w 0x44253cc1470939 0x3fa53dc1a3034e 0xf7c41a4a7d81ba 0x1fcc26987ee94ff)))) (q (q (q (w 0x291e52387b69503 0xaba1aac35510cd 0x1a541c28d04ce 0x20c2542c40f0822) (w 0xff44144a8787be 0x100c40e4a89906a 0x1b92544ca8907fe 0x23c42c246e584c6)) (q (w 0xc2a545c28f0dca 0x196c2f283d7089e 0x184c4dc83150c5a 0x2164160867704c2) (w 0x2a360df842f01ca 0x1a9431882571371 0x3a2546c585151a 0x10bc547c5d90c0a))) (q (q (w 0x3a2549c3db1523 0x219a54ac8690c02 0x2a4c3d54a9784d2 0x216a54cc7550eee) (w 0x1e5c54dc76f0e8a 0x208c2838820953b 0x20b4283882e953f 0x113c54f83fd1543)) (q (w 0xff44064aa3889a 0xff43eb4aa5901e 0x16ec33c4aa78fb2 0xb741b64aa98616) (w 0x21a42ea83e71557 0x22fc0f989b904d2 0x2ab645f898687cf 0x8ec54982291519))))) (q (q (q (q (w 0x1a8c38487750fd6 0x2a2c1ed87fd155a 0x1e2c3c48763103a 0xd8c39a8829104e) (w 0x19ec302478b8232 0x2ab233dc0e90616 0x2a5a557c3db06c6 0x18dc1eb89b9062e)) (q (w 0x261c340868b0cb6 0x184015811906c6 0x3a4359808a952f 0x2a5c10d82250452) (w 0xe04215842f0082 0x2abc34786a306fa 0x2aaa045c36307b6 0x16ec2bb85c307b2))) (q (q (w 0x1ace4dc826104d2 0x11cc1ec84c90ae5 0x20bc2af82db06da 0x238c45f8699089e) (w 0xccc2b94a97837e 0xcd644482d3066a 0x184c2bb8a6d0581 0x7240e581cd066a)) (q (w 0x83c2a385490a86 0xb9404387ed0476 0x1c241be83810eea 0x2a2c3ff8a970d1e) (w 0x20d441987390f1e 0xd8c544878b0116 0x1a6438441cd8232 0x156a536c7750f17)))) (q (q (q (w 0x2a2c3ff8aab84a2 0xeac1d387ab106a 0x2aac3d44aaf874a 0x2a2c1da87fd1563) (w 0xe945578829103a 0x156a0e6ca89039a 0x1ef411d80a30786 0x1dd414787bb1526)) (q (w 0x1de435187090b0a 0x1f0c3e083a70eae 0x1f041ed83a7155a 0xd8c0e687c30f9e) (w 0x4cc0ac41cd9512 0x2a410981ab1567 0x2a4c11d82c50452 0x39414787ef1002))) (q (q (w 0x10bc2c28775010e 0x1a3c35187090702 0xf6c3c887690c2e 0x17ca054c3a706ca) (w 0x10ac35088b90eea 0x2ad61be838105f2 0x1a842c2828f1525 0x2ad433f89130e1e)) (q (w 0x22fc1b6897b00ee 0xf6c1b283a70152 0x1e44415883f103e 0x2a240e687c50ed2) (w 0x15dc13f84f08153 0x11ca0e6c55f0ae6 0xc6e18582d90636 0x216a054c0a91435)))))) (q (q (q (q (q (w 0x2ade39387590efa 0x177c30040a98152 0x22fc3518a909573 0x1a2c31b86e51286) (w 0x1e743e783db130e 0x14cc2a788350ee6 0x4641ed8a129287 0x14c44a187c1103a)) (q (w 0x153c40f49438a66 0xe9c41a4abb907e 0xecc40e4abd8a9e 0x250e4a18abd157f) (w 0x2af640d854f1019 0x250c3f2854f0fad 0x2a240548abb157a 0x22444a484b68153))) (q (q (w 0x2b0635889438cb6 0x46422784cb08de 0x21241b183db07fa 0x1d2441387cd107a) (w 0x20cc3f187710f36 0x13ec2ae85611032 0x2a74054859b0b32 0x1f0c08c8a968153)) (q (w 0xf6c4c34a979066 0x1c243428a971587 0x1f3a562c3610e16 0x2b142c288350116) (w 0x2b1e3428986958b 0x1f642c283db0e16 0x2b161b08ac50fca 0xe9c3e18aaf0fb1)))) (q (q (q (w 0xbe42154aaf958a 0x1a44354836d06fa 0x2b16385870f0d0a 0x20fc1ed83a70b0a) (w 0x2abe1b08aaf1056 0x2ab41d283b51561 0xd8c1ed87090ffa 0x1f5c40e85851516)) (q (w 0x2abc40f88290f82 0x19e418d4aad9512 0x7341ec83d70b76 0x179c34a844f102a) (w 0x1c2c38487fb0d6a 0x4645458365037e 0x20343ea88190b0a 0x20443df872f0ebe))) (q (q (w 0x2ab43c3881b0e62 0x6fc34c431b9512 0xd945618816955b 0x1a14418883b104a) (w 0x214c42785850e16 0x2a8218dca890636 0x1aca550c44d089e 0x1ffc14c87ed0436)) (q (w 0x14f446a86370dca 0x6fc359caa10c52 0x1f642ae89e50232 0x20cc39b878d0f86) (w 0x216a550c3610ece 0x2abe3ab87230ef2 0x21a42f54ab18116 0x2a845588ab69593))))) (q (q (q (q (w 0x11342278a9e9543 0xf6c4c386810bca 0x20744f28363037e 0x2a7e55088270fae) (w 0x113c40985071029 0xf645394aa1889a 0x86c4dc82610aee 0x1b943fd82990fd2)) (q (w 0x2a842f286a10c5a 0xd940df855d13ca 0x20343ea88190232 0x2a7e54f87bf101e) (w 0x2aa2558c2f906d9 0xf6c4d34aa988a2 0x1492566c6a31597 0x20dc2838839095e))) (q (q (w 0x1a9c4f18aa909f6 0x1da439d8acb1562 0x12be1ed836d0632 0x2aa648986a1134d) (w 0x1a641eb84af06fa 0xd8456688bf0d2a 0x207c4f283db037e 0x204441e882b0fb6)) (q (w 0x6c435744af953e 0x2afa566c263153f 0x18b43724acf8752 0x2a8412885e50ff6) (w 0x6fc4f287a70ab6 0x1f5440c83af06ca 0x2b3c3df880f101a 0xe9c40f4aa1874a)))) (q (q (q (w 0x12bc55088111056 0x1f8404587ca895f 0x214c40b88251062 0x2a86558842a8117) (w 0x22e257808b1075 0x15744f281190d65 0x20cc39b878d0f86 0xd841fe81bf0ece)) (q (w 0x17943408986895f 0xd8c1ed8aa30d67 0x12bc413881d13ca 0x12be55381bf159e) (w 0x2a8e41583fd103d 0x2ac641883fd1049 0x22c55284af1545 0x22e054828b0636))) (q (q (w 0x2a6030805d0865 0x219a18dc3570605 0x18940b644af862e 0x9043d246258b76) (w 0x22a567c55b0476 0x1cec42d408b8826 0x21b2568c7910ed2 0x140c4544ad389a2)) (q (w 0xa4c0ff48a988a2 0x6c411282ae95ab 0x2b6617389f295af 0x2b6e24f82e70fb9) (w 0x15ca0bcc17910cd 0x27b42af84e907b2 0x244c22886a11096 0x2114173837d142a))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c42d4add893e 0x210a56fc79d0ee6 0x1722570c49f123a 0xa4c10d8ae3826a) (w 0x173c3884ae58eea 0xdb403b8ab495cf 0x1a94342869106e2 0x1e4c3b583db134e)) (q (w 0x2ad61b2849f1026 0x1dc574c3db06e1 0xd9448e8ab495d7 0x2ad448e882c956b) (w 0x1602576c49f06ca 0xea44074aef9162 0x273c4f64af1875a 0xd841ed837d15e7))) (q (q (w 0x2bb43ea87d915b6 0x2bac3fd4adb95e2 0x35c1fa4aeb8f4a 0x2b6e5448ada95db) (w 0x1c4e2808713134d 0x20741ed849f1042 0x2b6e5448adb101a 0x192c34e894904bd)) (q (w 0xd840df8adc95eb 0x20a440d87e5074e 0x2b6e5448adb106a 0x15cc2ba888915d9) (w 0x115c2af84e9097a 0x2bde4bf881495bb 0x13ec56e84ff108d 0xf6c5504af98b02)))) (q (q (q (w 0x1a44354837d102e 0xd94385870f0d0a 0x211e56e88469543 0x2a864188aa115f1) (w 0xdb257cc6a90855 0x214c5504afb9202 0x2b6c4128a8915b6 0x2b12550cadb109e)) (q (w 0x2132562c3a706c2 0x209c42883a7156a 0x2a8440c88330fc6 0x762045ca890116) (w 0x1752550c015002e 0x290233ac30b0cea 0x202a55ac7ff04c6 0x258256dc7f9159a))) (q (q (w 0x6c43684961826a 0x2bfe04b820e95fb 0x10aa580c1b1055d 0xe72581c3dd06a2) (w 0x1dac4334b05812e 0x13fc2924b078f26 0xed44ab4b0986ae 0x2c3604b80c49617)) (q (w 0x2052291c1190a45 0x11bc1b184c90276 0x1c2c35a87090d32 0xd5c1dc842a8277) (w 0x7343d383d9161f 0x1cc43fd881504a2 0xecc1f34b118f0e 0x14dc3c1875d1627))))) (q (q (q (q (w 0x1ddc3aa8b12962b 0x2c4403b8b1504a2 0x1c3c35487090ab6 0x18c40df81d91542) (w 0x170a588c5370e16 0xf642dd842b06a2 0x1cc43af8815039a 0xf9a1a8c0a90f0e)) (q (w 0x2bac1a880770eaa 0x2c441d283bf0152 0x1aa434287090a6e 0x6fc0ec8aa10e1e) (w 0x1c2c31889b904d2 0x6fc4dc82610276 0x4ee08c870b0c62 0xefc3d383631585))) (q (q (w 0x85c114855b074a 0x1a1454585230276 0x98c56b413b8e16 0x173c1f3c28f06a3) (w 0x2b943f445238e22 0x1fec24f823b1026 0x127c4014ac39022 0x127c3d74ad79002)) (q (w 0x2c2c56b82510f5a 0x2b0c1b183db1152 0x216a575c1bf0ab6 0x2bac1d280a90ebe) (w 0x2a8438786a90d0a 0x2c463858631037e 0x2c2c21787551529 0x2a84588836307b6)))) (q (q (q (w 0x6fc38786a90c62 0x1c2c3428aeb074a 0x8a456587a69623 0x148c57583bf1622) (w 0x1c3c354870b0d0a 0x2c461d289a495d7 0x73456183d90ab6 0x1e1c39887fb102a)) (q (w 0x2b5c57287e69587 0x127c57287ae9627 0x2c4c12887ad0f46 0x2c44589c55b159e) (w 0x2b0c1b183db1616 0x1a1409d8aeb0a46 0x4ee38786a90e16 0x4ea291c3bf1555))) (q (q (w 0xc5c185413b87fe 0x19f4561c0e90862 0x113c43a80010c06 0x1e5c42d4aeb9516) (w 0x4ec54e4b118ede 0x2c562548af68277 0x16f4237851d02b5 0x26e258bc1190d6a)) (q (w 0x6ac130815b0c5e 0x10bc07282c50582 0x2a3429b8b170d4a 0x161414585810232) (w 0x18bc56e88108c5f 0x2c5440a81cd07b2 0xefc3d38229006a 0x1fa411d855b074a)))))) (q (q (q (q (q (w 0x1cc43c2875f0ff6 0x161414787750f0e 0x2c2a317c58109f6 0x268a3c3c077118e) (w 0x1e1c5678a4704a2 0x1e1a523c55b042e 0x2b1c3524a8d8452 0xe941df8a8d1532)) (q (w 0x75a523c119148e 0x2c2c345863704ae 0xd8c0df822900ee 0x12c41eb4ac787b6) (w 0x1a8c3d885e70d2a 0x1eb454c8add0d4a 0x2b1c58983a5077e 0x18bc1b183db148e))) (q (q (w 0x13ec2c2828f037e 0x1440a7462f8b02 0xe7417782eb0832 0x211c41d4419873e) (w 0xdb41eb82db0962 0x1a8c34285e70d2a 0x10641d28a930d4a 0x15240e481cb0062)) (q (w 0x25c11c820f0426 0xd8c1ed8ac70f66 0x1dbc3cb8a77100e 0x6fc31788170e8e) (w 0x13ec2c2828f0516 0x22ec0ec44198b02 0x1d1e08a88668c5f 0x106241dc5ff0d8d)))) (q (q (q (w 0x2c0209dc13b07fe 0x211e147841984c6 0x2bac2ad8b13042e 0x2c2c1eb87b5077e) (w 0x179c34a86a90b9e 0x1c2438787110d0a 0x1d243b881bf0e16 0x291e1ff83db06c6)) (q (w 0x20243da823b121d 0x1dd41478ac70fee 0x21341ff8a470b0a 0x22c557813b1032) (w 0x291e3288b008277 0xa34372826303e6 0x90412887f91016 0x1edc1df855b042e))) (q (q (w 0x29de0df8119151a 0x1a8c1eb84af0855 0x45434088bf0cb6 0x6fc1da87871616) (w 0x2112257c3db06c6 0x127c120825115b6 0x2ca546c3bf0ab6 0x1f3c01a87650bae)) (q (w 0x6ac29645d78f6e 0xc0c1638845090a 0x3942118559093e 0x202c2eb8035125e) (w 0x18dc0eb826104c6 0x17944f1866f0bfe 0x1a04343868b07f6 0x8a403b8b0b095e))))) (q (q (q (q (w 0x20fc54687b7076a 0x1dcc3a581bf14ee 0xf6c1b187cf0f3a 0x22c09d884f1036) (w 0x179c385897e8277 0x231c1b64423889e 0xefc3d582db00ee 0x1dd43f6823b0ab6)) (q (w 0xf6408c8a970e12 0x6fc211882f039a 0x1f0c54587ff0e72 0x762211c78f1066) (w 0x1fb403b877511e2 0x156c128823b0f56 0x2a2c3ff8423074a 0x108e3e181bf0232))) (q (q (w 0x22a4257c49f1059 0x75c13081d3105e 0x20b457287ec8baf 0xefc2ad849f0482) (w 0x127c280882c8ecb 0x175a478c581118f 0x1dc478870b0c62 0x108c41587650f56)) (q (w 0x108e41987c3037e 0x8a42ad83bf0f55 0x148c3d545d7842e 0x76437280770ffe) (w 0x1d9608c85d7037e 0x15dc3ff82611481 0x157c3c78739039a 0x1e3e1db83708e73)))) (q (q (q (w 0x94455a48f180ee 0x23c43d583bf0ab6 0x113c417873907b2 0x7cc2f288d50ca2) (w 0x6fc3b2862d0c6a 0x1fb23b2c7c30bae 0x90441687ff159a 0xefc2ad849f04a2)) (q (w 0x12be22884ae91e3 0xf241b886810bca 0x75c13081d3105e 0x20ba520c363037e) (w 0xdc41ec8739095e 0x7cc2f288d50ca2 0xedc520862d0c6a 0x20ac47887ab00ee))) (q (q (w 0x22c2eb84230eca 0x1f0c4198835037e 0x20c409d880f06c6 0x15d2045cab70276) (w 0x464239413b89e2 0x12be01a83048847 0xc22ebc62310b1 0xb0a39cc0070006)) (q (w 0xd841c040dd81ba 0x23c60f881d68ecb 0x1a1a520c07714e2 0xefc5674a7793c6) (w 0x4544dc4a8b8f4a 0x148c40f4a9384d2 0x148c3904a978f5a 0xdda54cc0770e6a))))))) (q (q (q (q (q (q (w 0x8ec3d1437785b6 0x113c4114ab584a2 0x2b3627f8804958f 0x200a56dc4ff1071) (w 0xb6c2394add8a02 0x208c29187b095d7 0x2c5e35189a6962b 0x23258cc2d50901)) (q (w 0x227a453c1ff114e 0x2c6e16d836d0a6e 0x2c7602d805f02b5 0x1ce258fc2db06e5) (w 0x28da590c14905e2 0x1ac42374b23877e 0xa343fc4b258bca 0xd844144b279016))) (q (q (w 0x29061318a409653 0x1702595c2e10901 0x1c240ff8585010e 0x4240b945c18c76) (w 0x4d42e48582965b 0x127c42185010b93 0x24bc2138304965f 0xed401a82db1636)) (q (w 0x18cc337887f00ee 0x109e31a85fd11aa 0x1d9258dc4ff105d 0xb6c1804b318802) (w 0x2cd627f87de9667 0x1f7a59bc5010fb9 0x1d9c42d4b39889e 0x177259dc78d0e6e)))) (q (q (q (w 0xb5c2ea4b3d8d86 0x20a45198b3f90d2 0x1dc41f87b7151a 0x2a4c0eb86eb109e) (w 0x1dcc3a581bf04d6 0x1bf431886850f3a 0x219a519c3e913a2 0x17f40594a8d9526)) (q (w 0x4540ed4b418c6a 0x2a8446f87289687 0xecc21548df8082 0x1d3c0004b45862e) (w 0x10e185867d0086 0xf5c2f384b1168a 0x2a4c1ff83630b02 0x196c45c86a91542))) (q (q (w 0x1bf437b87010c62 0x2d160df83e913a2 0x1604408849f14b1 0x1bdc31888b90dd6) (w 0xf7c1ff89d10dfa 0x1bda5a2ca9d168a 0x161248ac9d1122a 0xf7c48a4b4791da)) (q (w 0x2c465508b10922b 0x2b3a5a2cb450115 0xf244e84b49874a 0x2abc5a28b3a9697) (w 0x19f43028ac2968b 0x160425885c50bb2 0x196c45c86a907ae 0x1bf437b87010bce))))) (q (q (q (q (w 0x1e5c1b183ff13a2 0x6fc40b8a870ede 0x2a1e5918a888bb3 0x10bc215831d0cf5) (w 0xf5c258891b06da 0x1a140df83630bce 0x2d24548467b87fe 0x19ec3c2875f0fd2)) (q (w 0x22e435483ff0b02 0x1bf437b87010cb6 0x22c2ec83df13a2 0x8a4112821b042e) (w 0x8b22eccb3b168a 0xd8c58585df0c8a 0xa3c37e86850f7e 0xf7c48a89d10526))) (q (q (w 0x17643e187790eae 0x10ba116c08b168a 0x1edc5438b49152a 0x89411487f9109e) (w 0x1d2c41a8a330436 0x274438086a90ee6 0x29421745d994fe 0x1f3c2ec881a814b)) (q (w 0xac2045c08b045a 0x2b52116c26701ce 0x22c55b45d98382 0x19160df8a408117) (w 0x2c12311c62302d9 0xc6a33dc097124a 0xc0a18dc02b004a 0x1942427c03505be)))) (q (q (q (w 0x52c24e49158c92 0x1a442f98380924b 0xd4c26785249467 0x2a1e1318a7094ff) (w 0xd5c2574a91851e 0x120409584c4952b 0x6fc1348b428257 0x8a4549886c9587)) (q (w 0x25c1df89c095ab 0x1e0c3ae885a9383 0x19125a2c72d1687 0x244c3344645844e) (w 0xd5603083549693 0x2d364e889c30855 0x2d3e00a801703b5 0x2d460d684e30a4d))) (q (q (w 0x253a5a9c5cb03ad 0x172c4e84b558452 0x2d5e479863a8b97 0x160c42c84ff0c45) (w 0x2d6645c8a9304be 0x194432786310c92 0xf8c4e84b5b8ca6 0x176c313816c96bb)) (q (w 0x2ae655c80ea96bf 0x44c58c4b618562 0x2d8e5a482fe9633 0x170a5b2c5cf0d59) (w 0x137c43345d38ba6 0x10d25b4c4dd16cf 0x4d44744b6b9386 0x8ac07382b296db)))))) (q (q (q (q (q (w 0x2dc6136856896df 0x1aa44bd80a50ec9 0x15a2052c6850d22 0x2dd61368b7389c6) (w 0x14ba5bbc2d910cd 0x197c2e14b79835a 0x13844334b7b8306 0xfac270856696fb)) (q (w 0x213a5bfcb750baa 0x14dc1be4b818772 0x2e0e1d682e70912 0x20425c2c07706e5) (w 0x201a5c3c7fb0dca 0x2b9c2c24b89844a 0x201c5c5c28f0832 0xf841b64b8d9712))) (q (q (w 0x21641b1886d05ae 0x2e46265846c971f 0x157c0e9827f1271 0xb7426e84229727) (w 0x5ac2688180972b 0x6061348115035a 0x9a61eb83e110cd 0xe0a5cbc4510d31)) (q (w 0x4ea5ccc02b004e 0x9f451d413b8abe 0x265a13ec1cd0276 0x12024cbc0fb077a) (w 0x115c274801f0042 0xb5c17f401f9726 0x2e4e53f88668043 0x1e5c3b7874510cd)))) (q (q (q (w 0x24bc30180ec9737 0x1fd25cec07715aa 0x8a410d87b3132e 0x2c7408c8790932f) (w 0x233e27988ce973f 0x2e86030805f0a59 0xa43b4811902ad 0x29dc53f4ba3804a)) (q (w 0x21645498ad5171e 0x21fc2ee4b8f876e 0x2d6e5ad8418974b 0x9f60e683f104f9) (w 0x16044bf85011081 0x210457287f2974f 0x7e02c801e9753 0x7fa5d5c49f174d))) (q (q (w 0x26f43f848bd917a 0x1e4c3b5885a937b 0x86c57288df175b 0x2ea427f89bd0526) (w 0x279c42049bd837e 0x204c53f8b9c93cf 0x18c42fc873f0f5e 0x1c344f18ba10e16)) (q (w 0x11441738972973b 0xf044f384ff173a 0x10744de88b5074a 0x1b04348801f054e) (w 0x2e4a4dec70b093e 0x13fc3c9873f0ed6 0x2e763bf885a93cf 0x2b945d7c75b0e52))))) (q (q (q (q (w 0x22d45d4818113ce 0xd8c45449e793c6 0xeec40688231042 0x6fc24f89bd13ce) (w 0x26f6388870d003e 0x2eaa4f3c3bb0835 0xdca4dec01f137a 0xd844644ba9918a)) (q (w 0x2326114807705b6 0xeec39087310e6a 0x46445a83a50782 0x1e0413e873d0e56) (w 0x1e060df85850eea 0x1cac5ca821b1519 0x18c435a88b50e62 0x2eae38e87170022))) (q (q (w 0x1c8439882291355 0x1cf408c8bab0782 0x9f2390c631037e 0x1e04385872100b2) (w 0x2bdc46488228e43 0xe941e083bb0f62 0x264441c88b50232 0x1ec23c0c1bf12fe)) (q (w 0x7fc2ad808904a2 0x6fc3f982930436 0x4644ef4991916a 0x7fc0448b1293bf) (w 0x277c3f782930436 0x22d415381bf1322 0x76403b88149323 0x1fcc58a81190436)))) (q (q (q (w 0x2e4a57bc8b51072 0x277c5d0873b0ed2 0x2bdc0c0c4ff0302 0x264639081bf1322) (w 0x20e43d889411029 0x278c4c883c10302 0x1c4435a86310c7a 0x1c843c0870b0e1a)) (q (w 0x2cba0c0c1bf137a 0x22d43fb82930436 0x209c1b08ae08e43 0x1c841d283bb1032) (w 0x1ed403b88188e43 0x18c40ec855b04a2 0x1fdc10d87750e16 0x20f408c81bf116a))) (q (q (w 0x232441347818e42 0xf041dd87b51032 0x20f408c8781074a 0x6fc04581810e42) (w 0x8945c54181953a 0x1e061f885768e43 0x2d12464ca93167d 0x21020c0c1810e42)) (q (w 0x1fcc4318501093e 0xedc5a08b8e9283 0x21c55a803500ee 0x24e4482855b0fd2) (w 0x1d6c394877f0fd6 0x250427f88630e56 0x24ec45a80590806 0x2e724a0c01f07f6)))))))) (q (q (q (q (q (q (q (w 0x24e24c8c8b50eb6 0x4d43a08821120a 0xa4c0ff88e9010e 0x18f455084031322) (w 0x6fc4a0870b0c62 0x127c1fd893b00b2 0x9f441c47419246 0x1b24358473d8e7a)) (q (w 0x13fc22784cb13be 0x1cac3f7827d0fe6 0x2a6439846c980b2 0x46457b81d904fa) (w 0x216a395c0590e7a 0x18cc46c8b1d1746 0x13fc39e81190e56 0x237c201805910c6))) (q (q (w 0x22d43a086c90526 0x2e3c4084731837e 0x1cac27f8791152e 0x7fc01389df037e) (w 0x1ad4318863d0e56 0x100c46f87310e16 0x22d43a086c90526 0x1d04364821b037e)) (q (w 0x2e3a364c1bf116a 0x208422885e50c5a 0x208c1b184ff093e 0x203439987890ec6) (w 0xf040df84030f52 0x1cae00f86c90776 0x1caa398c4030f51 0xeec1e087310452)))) (q (q (q (w 0x21fc4ef472b8d92 0x764411873d8c66 0x464114807704fa 0x24cc3d4880d0e6a) (w 0xeec39584031262 0x6fc20e86c90782 0x1dc442d46c987f6 0x1b24395c7490f36)) (q (w 0xa160ca82848d93 0x106428088e10c9d 0x1cd63fd8813051e 0x9840e98b8f1009) (w 0x1e0c0df8aa116aa 0x293a3a0c5010eba 0x2b3c4fe87e715c6 0x127c40185010e82))) (q (q (w 0x1dac3c985d68e83 0x160c259850102da 0x179c32488b904be 0x106432986510c9e) (w 0xd8c3a0828f04c6 0x2a4c0df849f0e6a 0x6fc5508b428967 0x2c8c45387ee8baf)) (q (w 0x207c32987ad0c7a 0x10645aa87690f22 0x175c14782630dca 0x100c0df84b3170e) (w 0x19444238b448833 0x1066491841903e6 0x89442381f116a9 0x1ff440687a904c6))))) (q (q (q (q (w 0x10641e083bb0806 0x8945ad4419837e 0x1e6c404828f04c6 0x60436484190ee2) (w 0x60654e81bf0116 0x1f1220cc92303fd 0x179c3e3844f093e 0x6fc3df83631152)) (q (w 0x9f43e4897f0e16 0x24d2259c7250ef6 0x18043dd860d0272 0x1e7c075811d146e) (w 0x1efc1b080770bce 0x75c4dc82b102ea 0x1c2c3188757083a 0x192412f87110b9e))) (q (q (w 0xa3c0df85850e12 0x5d625987bd04c6 0x1eec2f6808d03fd 0x1e7c0758b230c02) (w 0x5d43e087bf00ee 0x107449181d70562 0x173c385863d0c62 0xa3c0df85850e22)) (q (w 0x5d625987bd04c6 0x1efc2ebc227129d 0x18c40ba83c10f3e 0xa3c13185850e16) (w 0x5d60df84b30f7a 0xd7c3e2844f0bcd 0x1f04482839d1272 0xfec49d80870806)))) (q (q (q (w 0x1c943bd827d0f92 0x17b620187c08967 0x1c2c31e84b30831 0x1eec27f82930b06) (w 0x6fc13e88b50f92 0x2d8220cc7250ef6 0x229a259c28f0ca6 0x1eec259860d8c7a)) (q (w 0x75c03b879f1646 0xa3c3ab8779037e 0x188a259c7c104c6 0xabc42c84ff035e) (w 0x22e4328825f0b06 0x12cc31681f30bc6 0x98c49184030f7e 0x107420c87bd051e))) (q (q (w 0x10663ab8779037e 0x17b2259c8d50c51 0x1f340ba84190776 0x5d60458a9d0302) (w 0x219a0c0c2391619 0x2c4211cc7690f22 0x13845cd4419837e 0x18dc381856916ea)) (q (w 0x196c1eb45ed84d6 0x17b420c46238dee 0x17b61f288668833 0x1bf4229c4530bcd) (w 0x2dd42f6464f93a2 0xfb443346c993a2 0x76c08c864f0e4b 0x216413581bf1586)))))) (q (q (q (q (q (w 0x27445ba872483b7 0x1d400d80ca8c9f 0x16044bf850103b6 0x23cc32741db86c2) (w 0x85c40b81db0e12 0x1e5c3b787990e8a 0x76e20c82290f66 0x1b2631b87030d91)) (q (w 0x1e5c3b7874503b6 0x106411487b301f6 0x265a0edc08b02ea 0x1e6400dc8250036) (w 0x1e5c5af47258832 0x13340df826b169e 0x15a45ba825f09c2 0x1c2431888f30c92))) (q (q (w 0x1c9239ac5850e16 0x76e0ba808b03b6 0x6063d980fb0301 0xa4c3278a330df9) (w 0x209440b872586c2 0x106411487b3077a 0x1e5c3b78745074a 0x22c5c681db0e6a)) (q (w 0x76e0ba826b037e 0x209440b8b550301 0x6fc0eb80750806 0x201c14987f504d6) (w 0x1dbc3a286c9051e 0x100c41241818f2e 0x85c11487b30cf6 0xa2c14987f50302)))) (q (q (q (w 0x178c5ac418187f6 0x2d2c37e86f70c62 0x1e5c3b7826b037e 0x100c00d41818302) (w 0x6e3cc81811712 0x1dc5aa82ab125d 0x1ecc5aa88168303 0x209437e83bd0c62)) (q (w 0x9ac0df84031696 0x5d404581db0036 0x6360c680fc8037 0x76e3ae88b50eb5) (w 0xaae39488b50e59 0xef63c188b50efd 0xaae0ed82ab10b6 0x2d7a20cc2930e42))) (q (q (w 0x19ee0df826b169e 0x127c58346c98c62 0x1b241de879115ca 0x97c27084db099a) (w 0x19245a7856916ea 0x1c2c384863111e6 0x6fc39084190b0a 0x1cbc433441984d6)) (q (w 0x17fc34b46c98ebe 0x2d0438f4721816a 0x5400980411542 0x2dd45ae86c88e6b) (w 0x1b26135856909c2 0x1743bb81810f09 0x204424f88128303 0x1c9639287a88e83))))) (q (q (q (q (w 0x14043a08b550eaa 0x1bdc31888b90b02 0x1bbc39a86c90dfa 0x1b260df826b0302) (w 0x1d5438f87250f4d 0x9ac0c086c90452 0x133433d46c9837e 0x15a45ba825f09c2)) (q (w 0x1c2431888f30c92 0x60436485850e16 0x10641d283c10776 0xaaa20cc26b037e) (w 0x2032155c28f0526 0x1d5442d467b8806 0x1b2613581bf16aa 0x943aa80770165))) (q (q (w 0x17f4381864f004e 0x19ec36486350c6e 0x9ac1d281810e6a 0x1c7c42d464f837e) (w 0x60432782290eaa 0xaac1d283c10776 0x60620c826b037e 0x13401381ff03b5)) (q (w 0x211c27f816d0c4e 0x173c549825f0b06 0x18c431e85e31172 0x2d2c37e86f70e06) (w 0x2e82026c26b037e 0x1e4a155c50114de 0x1bbc3c882ab093e 0xd8c229404d809a)))) (q (q (q (w 0x160c27f850110b2 0x2d2c37e86f71172 0x86c50d81bf03b6 0x2baa0edc04d044a) (w 0x136c2b486fd0d6a 0x286c13581db0232 0x134112821b077a 0x18c45aa8730809b)) (q (w 0x9ac33d8b5d0dfa 0x1341e083bb037e 0x22c00d84190302 0x136557801b82ea) (w 0xc120bac403103d 0x27420c0c06100b6 0x3ec06541db8dfa 0x14003802e8557))) (q (q (w 0x150c2a38188877b 0x1066228886a8313 0x75c229c8c506e1 0x193e13583e30c4f) (w 0x15a233dc6bd0a4d 0x11b443f86ff02f2 0x1494293835305f2 0x1404226859f09b6)) (q (w 0x27d43c241798056 0x1b265d086d90d6a 0x50c2b4817d16ed 0x1ad4479889d08da) (w 0x167c26d86d90dae 0x1102392c02b089a 0x159c3a283d90776 0x1cdc399887f0dfe))))))) (q (q (q (q (q (q (w 0x5e41a783570286 0x167c26d87250a4a 0x1b241fd82e70a02 0x11b20a1c5010b3e) (w 0x1c3435a89e30dba 0x136c0a185810e16 0x14042a6844d0b3e 0x5e611a820c8287)) (q (w 0x17542ef82db0ebd 0x22742b48ba102fa 0xc8447188f30db2 0x174435f86c10032) (w 0x14040a18489121a 0x167c26d844d0a9a 0x160c09989ea8287 0x1b265d2846c8ba3))) (q (q (w 0x11bc36ec53903a9 0x15a2392c6b50c62 0x16b426d873184ce 0x113c5d289de8e83) (w 0x1d2647186d68e8b 0x13fc23687719312 0x464392477b889e 0x2a7a3ccc271044a)) (q (w 0x1a6431d47f584ce 0x1dc3448372904b 0x2e12423c3610756 0x1a3a435c3610756) (w 0xa0c45048df8d32 0x22862ba85730502 0x238614082830095 0xd42d98b490605)))) (q (q (q (w 0x80a498c2e70762 0x190c0ac80b50552 0x1a4c34b88d90bfe 0x154c17380350b66) (w 0xc0a49dc1350112 0x27c4247490b9216 0x12a4a0c5530706 0x276a4a7c4ed09d6)) (q (w 0x13f442e497f8236 0x25462a9895090bb 0x16624c8c5b113d9 0x40c032843b01b6) (w 0xac65b282b08207 0xd844c688791615 0x179437b4879874e 0x826104849c932f))) (q (q (w 0x165c4dec34b0829 0x27ae480842e93b7 0x28ce1d380e712b2 0x2a661b08aa912a1) (w 0x32c06380d90201 0x2b0e2ab887c9553 0x1c7438b801110b5 0x1c9432982ae8023)) (q (w 0x263238bc1190362 0xd841d580771302 0xb9c228885c8e3b 0x26060d886e290bb) (w 0xfec1ec80e50889 0xdc44978acf869e 0x23542fe830312a2 0x18b431a866f1226))))) (q (q (q (q (w 0x1dc1d583610c66 0x2952570c2e7006a 0x94c2ad4ae38a02 0x2ea257bc3bf15cb) (w 0xb6c44f81d90a6e 0x2c463a381d8961b 0x109e08c842703b1 0x7d2589c3bb0ab5)) (q (w 0xa440fe4b2f8776 0x50414a82129683 0x26461fe89909687 0xc7618e831f1305) (w 0x3f218fc3fb0b39 0x114446d4b4b833a 0x1dc3274b4f89fa 0x2d6e17385b296b3))) (q (q (w 0x226a5aec5410b29 0xaec2214b5f84a2 0x2d661b18b5896c3 0xaaa5bbc6430401) (w 0xfb42b342ab8782 0x2dce13a8b72970b 0x15a25c3c14d0939 0x4645864b8996a6)) (q (w 0x80443286a0961b 0x2cc31c82009717 0x109e03b8426971b 0xeac4ac84030d19) (w 0xedc1bb468d86c6 0xf4616d83d086ef 0x2e3e2ad84a304a9 0x1dc1d5868912b1)))) (q (q (q (w 0x244c2fe82fa8d13 0x211c0eb862d0c6a 0xbee1b083ab00ee 0x75c31886fd1459) (w 0x2e4e138807707d2 0x19c25cdc4510c51 0x30a338c219051a 0x2d1c4f44b9d81ca)) (q (w 0x2d1e2d183e30806 0x2e9632888f313d1 0x166201bc5d3006d 0x174e050874d01be) (w 0x4e23a6c177055d 0xd5c29641398b6e 0xdc25d4c1b10b6f 0x15aa5d5c36307c6))) (q (q (w 0xeac4c64bb187c6 0x1d925dac3631767 0x260c25780b5159e 0x22fc33785fd0cfe) (w 0xd431d863f0c82 0x2ede4ca8382959f 0x29525dcc8f30ca1 0x53a5ddc1b104e2)) (q (w 0x22e44f04bbd834e 0x2f060d2814e977f 0xe0a5e1c54d0115 0xd841c14bc593e2) (w 0x2f2626e8866978f 0x27a2598c54f1661 0xd943a84bcb87c6 0x2f364e189e88ea3)))))) (q (q (q (q (w 0x76a137c26f06a9 0x39c05841db8d0a 0x2f462018380979f 0x227a47fc08711fd) (w 0x2c3608c8b0d0a72 0x2f425e9c297013d 0x6641624bd186ca 0x2f5e04d821497ab)) (q (w 0x26c613181bf1361 0x2f6616d88cb1619 0x22925edc5070b2d 0x1dc5ec45cb8b96) (w 0x16ec0bf85c2914b 0x2f7608b886697b3 0x9f22b8c2710ae1 0x19c42d427d8022))) (q (q (w 0x4b2011c023025e 0x19e0f381eb0492 0x3fa097c45d0939 0x150c0f34bdf81a2) (w 0x344066857717c3 0x5ca5f1c27b0576 0x136c44e4185830a 0x2f9e201858097cb)) (q (w 0x12a278c01109e1 0x44438404b8022 0x184e008861290e3 0x28c249cc0111271) (w 0x4451d4a318022 0x1bb600886ec9477 0xc2019c0110065 0x4401740318022)))) (q (w 0x13e008804e805f 0x1ce20e6c0110399 0x4459047398022 0x4ee008813a9643) (w 0x233a4a7c011129d 0x8cf8022 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27447574532),(1,927837191354343568),(2,927837191689978000),(3,927848737300267152),(7,963876983758012502),(8,133),(13,628927947817538377307237294121),(14,85772108734610),(15,1139539913710772417),(16,12101460475855287984198),(17,13020446866),(22,12886352043),(23,106663500767378),(24,106663836401810),(25,109414427410578),(27,22971214066313621068128260),(28,10201727113),(29,126457663250626),(32,188421),(33,477423346976653316),(37,112161730035856),(38,76773431130070602698637365),(39,106663500832914),(43,125356406562981),(44,145),(49,1376393),(50,864779649745649816),(51,616563055272628431878146506900),(52,15034097870),(60,151736094490645),(61,151738242203669),(65,14027440332),(66,98966516703378),(69,9371954894728305049718),(70,152837887819799),(71,152837888065559),(78,819742003801809042),(79,963857191877664914),(80,963870386419851410),(82,583994494856049196937567081129750813122585),(84,12987084341976450662417),(85,136903694672053),(86,9334921800491002667168),(87,1148524020133961878),(110,8228117156068765073567),(116,158333969637400),(117,158336117121048),(118,158336117375009),(126,97318457409704),(127,1008894837821505688),(128,1008911880453079196),(129,77078245349856147724796056),(142,3800475159739217780742),(143,1315106070263595045),(149,5071186779644301834546367811715240),(150,1026915284316102818),(151,1071985919434211494),(152,1026919682631073957),(155,9408852906269715611798),(156,459389154841640964),(157,1139539910958743696),(161,69827377815653),(166,819750800968704162),(167,1035923583082487970),(168,1035927981531660455),(186,1026938371308290143),(188,9187334333254019203238),(192,180325813092369),(193,1459221260487196741),(194,95668988584098),(196,8781708636060866953378),(198,103915728519336),(203,1144020968852832382),(217,22971951976619962823475204),(219,126458200178887),(220,15302492357),(230,1139539913106530448),(233,139103993372860),(237,1535797850066878517),(248,2629941),(249,3416373),(250,136903694753973),(251,3137877),(253,927846537807249552),(260,71939609680754869964038323),(278,792320315380993947398562054169),(284,1026875695722496004),(300,250093509865237181970151407636),(301,3514697),(302,316950432383391463865967853604),(308,7017946481283562884306951064305668),(311,29319439790962212874534916),(318,1139539913442074768),(322,1067458677488124060),(341,75263934175139728844816520),(344,106692426240241958979567648),(367,179227241136199),(368,13691822274),(369,1076469725167599760),(372,1040435979809480854),(377,117661570228418),(378,819753549076562071),(379,14832672962),(381,2393539760489620294524042754596886),(397,180326417235975),(398,12544182334724164427853),(399,1148555359906414687),(402,126034501605920164077453380),(410,76473782480591128341561539),(424,11806492703664705544233),(426,436893697028702212),(429,126457663250629),(430,1612358492500041798),(437,14363025571),(439,21944729606),(443,12544240884268098854932),(478,62266099888742817472839812),(488,1531279404549447700),(499,11806492737749767331881),(521,139653010940118),(523,1126029113553232035),(524,1612353544966168614),(528,26575241222),(529,13134568224770857803817),(531,250093207522971193537280155673),(553,11400502217102437531668),(563,619040750289666803339458134178),(599,12101460473105703313433),(601,1535792350696718386),(632,1139541013624488080),(657,136903627645081),(670,1945619916787433522),(696,114852675792881974466060341),(729,12617964804669589348377),(730,869299193969549462),(731,1657395038999289904),(732,459414445756645382),(733,26642268164),(734,3449129),(735,26910703620),(736,566265752073565834223544982542906997268530),(737,1783467236833492996),(738,27447656454),(739,14093889002891899494455),(740,2596462901704762727087699535519785),(741,4722929483404359933988),(742,3121493),(743,3547457),(744,7748336085844318986679117423689767),(745,9408965495158673170578),(746,1747438439814529028),(747,93090424349585941761245209),(748,11437553347727542640662),(749,1823999633479827460),(750,1909591119768469554),(751,26105479174),(752,1531272257656758277),(753,3383611),(754,1860051523867394098),(755,1896080320886358066),(756,12544348973408136634373),(758,4612104877383062962180),(760,3252503),(761,243207575561175046),(764,3449113),(765,1121489221854093317),(766,3514649),(767,3547417),(771,1657393389530570849),(772,3252517),(774,69953016815458855882245368082138791942),(775,1535792350696718391),(776,13355938164705535475805),(777,1139522868864327824),(778,3547433),(780,1139548159443738805),(781,9408965499557860876432),(783,106390195055573523063570512),(784,3186987),(785,1715923141249351754),(786,477405752642813956),(787,1866199586675567109017255218135060),(788,1927605518277951538),(789,125351238590548),(791,13171227499348166475796),(792,3449141),(795,3547445),(796,2547993),(798,3449143),(801,3547447),(802,38689205278860139859189785),(803,186922883014661),(804,3416379),(806,106663500726356),(807,309511609325692409056575504404),(812,140204713017564),(813,3383643),(815,3252549),(816,3187015),(818,3137889),(822,1896063827003883528),(823,3481929),(824,11806492703664235782176),(826,3911052058432744062980),(827,3219787),(829,1616862642353045552),(831,3514711),(833,8523224525002509672598),(834,3449173),(836,227807264501303328064137478169),(838,38386789365533939371253785),(840,3449175),(842,3416411),(844,1878065922376876082),(845,1711436584656052277),(847,3800484194429753286741),(852,3514721),(853,1720444884563533889),(855,38689426549714282577526825),(857,292184378264271232259861397554),(858,3449189),(859,2924885),(862,3023207),(864,3449191),(865,3481959),(868,35667296630268925854646322),(869,3416427),(871,3481963),(872,792320314347832161333032591385),(877,3023201),(878,11363640238757300838436),(881,96718788228420168441004073),(882,1387164214929825833),(883,68915560935102388437794964),(884,9187505471133934075928),(885,11363757354887600840745),(886,8781690634857503539346),(887,4722929488352162258985),(888,14020552415698937159772),(889,7932955736791659724947),(890,128658162294893),(892,3121449),(893,819747501359243321),(898,3137905),(899,68915708522567426532245652),(905,316951037805725640340168998997),(906,1053968771675185248),(907,2596415854843674757659761282818089),(909,767558490878600102642631098393),(910,1906761930001980204350408436891673),(912,103668635911130597608833032),(914,127243427466056193372758052),(917,2064508),(920,1711438235534458945),(922,5608206545964795052037),(924,7600842276523591581840),(926,1391671115507998761),(928,208915598712897),(930,35667259736771980396216361),(931,22971546112217694292983812),(932,3023205),(934,792320313167227029817276080165),(936,12618104424505583263766),(937,1004420374849577106),(944,12101501009900530376729),(946,103367511432038939215175702),(952,13171551789861311094825),(954,1720445434923302967),(957,316951037436808775461765652521),(960,1139548159779242141),(963,1967621538214139726163142689194009),(965,1724943535046279218),(967,12544200348022960496660),(972,127244054686902437481455657),(1018,4722929489452277882921),(1042,1400684361875603506),(1053,2941209),(1059,215427259018350419494434127897),(1063,812187196989040207699890216985),(1065,136354475982937),(1066,7969961829224420925593),(1067,3121509),(1068,26306805766),(1069,1073790980),(1070,196819762864215),(1071,14020102025498287677493),(1072,1603340848153272388),(1073,1720445434923434039),(1074,3383607),(1075,342297762009759748),(1076,26105397252),(1077,12544177830023884349465),(1078,1769956437951381508),(1079,1148555359436914895),(1080,616565474637103347060052426914),(1081,3984951637366207643733),(1082,26373832708),(1083,1126029114962755762),(1084,240188780772717486579110027289),(1085,767558491468922935149192429609),(1086,767558490878627124790486777881),(1087,3481957),(1088,12544457057050414456914),(1089,2941239),(1090,8264952076524132671509),(1091,1126025815018324131),(1092,139104999809227),(1093,3137833),(1094,107603769945659106588074052),(1095,2617376772),(1096,3383659),(1097,3121515),(1098,1630363545429123114),(1099,7768479826514356864339480251113497),(1100,4353918045687124762674),(1101,136904298659993),(1102,1603340847884836900),(1103,1603336999258464292),(1104,76473782525619976178630788),(1105,3383655),(1106,250090487439994155861417467929),(1107,51509978373943148145705045120749010950),(1108,316951037805743658037213282354),(1109,1121496924677259414),(1110,13208400242012121219159),(1111,103367511445549738097262662),(1112,3137879),(1113,12655038456595997245502),(1114,136903694753975),(1115,1711438235534368828),(1116,3383679),(1117,2924853),(1118,767558489956262898957153337348),(1119,3416405),(1120,2793801),(1121,1477234009997623364),(1122,2793781),(1123,9187509996175850594400),(1124,6247192628587429667624416293470212),(1125,13171371632130576121876),(1126,972895731105456151),(1127,1139541013221834896),(1128,13355929156956256485450),(1129,1391677162620862514),(1130,3514709),(1131,15827702778744751554580),(1132,3481897),(1133,292187098531859824209815814185),(1134,2629943),(1135,1544799549951459378),(1136,9334971339537013407876),(1137,3416421),(1138,2924873),(1139,11400340061674174447624),(1140,11437512784544570728486),(1141,11474127037969012654088),(1142,3137917),(1143,186922882998277),(1144,11843079942089057124372),(1145,3416445),(1146,1711438235534327873),(1147,1121500773102297238),(1148,14093889002893308780606),(1149,1724949034416570460),(1150,10920765256400910974984),(1151,828762948695810071),(1152,2892117),(1153,1148555359436857551),(1154,1130525566757953686),(1155,1720445434923245630),(1156,14093889002891899494462),(1157,1616840650106912776),(1158,35667370448773168138600516),(1159,136903627571353),(1160,136903627546777),(1161,3383639),(1162,2629947),(1163,136903694655641),(1164,2393557093766823631470802915344404),(1165,16711614553),(1166,316951037805725638690498863186),(1167,14093889002891697987639),(1168,1711438235534450780),(1169,16711876665),(1170,8781690634857772146863),(1171,6789226075724801400982),(1172,855785096552554646),(1173,9334921797192333541524),(1174,1148557008100139191),(1175,84628054238694337497210900),(1176,31133049957884680311480345),(1177,9187505488726120464470),(1178,38386863053415099488682022),(1179,4612140935872332398628),(1180,76473782494110172755230864),(1181,2089306092920198416005987840630809),(1182,1139548160047980749),(1183,4353918048985860972594),(1184,255045270022387710269136879638),(1185,562164749229097570219685738810010436157444),(1186,1391671665264181284),(1187,3947941025936226435076),(1188,7017978670445036369236735538806788),(1189,11437512786193770946598),(1190,32644797613788317690273874),(1191,1067482319672279184),(1192,12618036868861905264722),(1193,267425577478545610713900548116),(1194,1603340847750594645),(1195,102762089264516544363667481),(1196,102762089264517644076621849),(1197,13208620922792378687586),(1198,14020102025498220863548),(1199,1603340847750594637),(1200,13208440772759499759657),(1201,1657384043010334768),(1202,1657395038999380065),(1203,1121499673590669476),(1204,11437512784544570728470),(1205,1657393389597630512),(1206,76471605598141849628164254),(1207,115457138711701987074515031),(1208,14093889002892570665047),(1209,108203546859987620177133638),(1210,492786358643666598805405686761074374787076),(1211,8781690634857772146851),(1212,1711438235534458977),(1213,12544200349672563974164),(1214,9187302805307043135638),(1215,13134568228071607279661),(1216,11806492703664571342889),(1217,12544200349672563974212),(1218,208915598770273),(1219,12544240884268300673106),(1220,13577380159482921230377),(1221,1387141674337476628),(1222,103366625961301253300871193),(1223,10920765256400910991368),(1224,1585320401323089985),(1225,29622150964808873643794457),(1226,2810167),(1227,1715936335791538226),(1228,14130620340011451170884),(1229,250093509754444113242552156201),(1230,3137895),(1231,3137847),(1232,115759000938956105846243366),(1233,115459500142646900101660766),(1234,12987084341976450695256),(1235,12987084341976450695253),(1236,108203214782563297027088425),(1237,93090424309049696622772249),(1238,871548476862227120910439555097),(1239,1603411766250586180),(1240,32644797613773472135553065),(1241,111230584369993758779367472),(1242,46527361385324137115995106698579836936),(1243,46527361385324133057634849288813182984),(1244,1387141674337476644),(1245,11363464596172743024676),(1246,1076483471210889374),(1247,1612353544966168646),(1248,9187446923243293974664),(1249,3121505),(1250,14093889002893308837953),(1251,14056995514745889734721),(1252,128651249950804),(1253,4722938500502709207095),(1254,14093889002893308911710),(1255,2892119),(1256,1711438235534327861),(1257,9187347847901326213280),(1258,103670111835338168452448288),(1259,115759000938956105846243350),(1260,115759370031484460199510048),(1261,77078245381398391103668382),(1262,2793783),(1263,1603340297994412073),(1264,14093889002893308969025),(1265,3481969),(1266,140204713033950),(1267,76775977037510186219716766),(1268,14020102025497213935669),(1269,103065648925530853865095200),(1270,12987084341976450695255),(1271,3023169),(1272,2941271),(1273,272377942098623962375451721798),(1274,1603350193733673045),(1275,1126024165750923445),(1276,9224412494276874133685),(1277,3449161),(1278,105565331120191),(1279,1148555359705424094),(1280,316950432973831407007083151428),(1281,38690238368600706784075858),(1282,13577380158381530554409),(1283,14020102025498220863580),(1284,767558490878627124790486802457),(1285,1891580570220855349),(1286,12138371980050819596356),(1287,30528771542542451175194694),(1288,108505446165401113207652422),(1289,30528992921487383668080676),(1290,292183471422314553749837234226),(1291,1753174),(1292,128658296316003),(1293,84),(1294,8191322758108935610527),(1295,77078245372386793534046367),(1296,1148555358362853535),(1297,250093510012824647008917037097),(1298,1531279404817907797),(1299,1531279405153484885),(1300,1531274456747122756),(1301,1535775856143138824),(1302,14020088499305169035317),(1303,1053947874310438973),(1304,6789217068525211025554),(1305,2596388618048186531751827945725977),(1306,115460902140262185182421086),(1307,136903694672025),(1308,112712828297396),(1309,1139534415615328400),(1310,5679629336938198912604547169042452),(1311,96718788507646094452654121),(1312,2596388615327107200832997578653721),(1313,1053965466496483421),(1314,130307833233565),(1315,125733007899172368481189929),(1316,1144040763551572070),(1317,139652339515511),(1318,111229661591435660485206040),(1319,115459500142646900101660782),(1320,3121521),(1321,4722929493303454466108),(1322,4722929493303454302256),(1323,115457138711701986873237598),(1324,126452360929364),(1325,684594977753718807),(1326,128650176143444),(1327,93697322468299567371010086),(1328,3121495),(1329,1711438235534450748),(1330,1603340847750471748),(1331,12618144968447101689926),(1332,6653432565369597321141889567621124),(1333,1148555359034204350),(1334,316951037805703120691959095346),(1335,13614273656976860627006),(1336,792320314347832162433349623833),(1337,1585337444088905815),(1338,75566645434563581378683042),(1339,3023189),(1340,8781690634857772081315),(1341,8818561578617231671459),(1342,1008928922883293336),(1343,1657395038999371853),(1344,8634103147275058257974),(1345,96718788498638894929469488),(1346,9408843898519362584720),(1347,96718788372538105765732377),(1348,139653010866271),(1349,9187446928192639074328),(1350,762594035856640976868962516996),(1351,288248519704313862),(1352,96718788507663686974218265),(1353,1387139475112828969),(1354,12101501009900396159001),(1355,9187505475531980849176),(1356,316943783476004166323491496021),(1357,2031632),(1358,248),(1359,4722830389369419259945),(1360,1387139475112869893),(1361,1026943874704900191),(1362,123159664386132),(1363,1008923976355536948),(1364,554662426678488025538321612936),(1365,136903694753945),(1366,1878065922376876085),(1367,1376296),(1368,136354475982943),(1369,10921224623563372568584),(1370,1121502422502916120),(1371,1474612),(1372,432363707780169734),(1373,1144039664039944292),(1374,139652338999380),(1375,1008923970248556629),(1376,485941499038807354403889826745294356791300),(1377,93694961032856553415655449),(1378,948300760072697460948850106453),(1379,1053959967327674454),(1380,18589204484),(1381,1585337444088922197),(1382,1053947874444697664),(1383,423348651380571136282447597559126849429526),(1384,1867876),(1385,14499631793124063444996),(1386,973113960970563035042932719620),(1387,1121501867177443392),(1388,33249260510085932907159634),(1389,1053967665653997668),(1390,1035933475935215680),(1391,2080894),(1392,765114950156139471863286145049),(1393,38690312263672189778624560),(1394,136903694557337),(1395,3137857),(1396,12544222867670566584340),(1397,1603340847750488100),(1398,123160135041213),(1399,12655042965143963943006),(1400,15033114711),(1401,12655042948649678766167),(1402,571692156758394550364021927334929477189636),(1403,136903627448473),(1404,129662016957052695708631120),(1405,13023815695588878073924),(1406,96718788372538105631416345),(1407,7932955736791659724953),(1408,96718788228421268288241705),(1409,12987084341976450662477),(1410,8191327264458147291289),(1411,1035883994488864772),(1412,13577380168828770410593),(1413,102762273749971679968665625),(1414,881443836595145818845928038420),(1415,12987084341976450695193),(1416,51176819439514443145680342389025193988),(1417,136904298913976),(1418,9187532497130147725336),(1419,15348267583411273302101),(1420,1062975421307985957),(1421,1053965466630742112),(1422,1333096278779002897),(1423,12544240882069076066324),(1424,571993285255278369058466283664),(1425,136903627563161),(1426,35667296630268925854498852),(1427,1144019870683217983),(1428,1144031961552691283),(1429,8707894651364081942692),(1430,95669055742119),(1431,1121520016703365301),(1432,103367843486943064869216278),(1433,12101519024300046729224),(1434,1053941277374930996),(1435,1035926878865449012),(1436,1053941275630002228),(1437,1835104),(1438,1616857143989387314),(1439,3136257265095241940996),(1440,767561212105432901075004178470),(1441,7121271975400382472342),(1442,1572928),(1443,314474553264173008282729300021),(1444,2810185),(1445,131403519197352),(1446,316950432568012046783952322613),(1447,35667259745779179785175081),(1448,13577380167729392492585),(1449,14056689230934203318292),(1450,93090424327064095132295193),(1451,3121463),(1452,37782178872750892799901721),(1453,12618036865013211652121),(1454,140203706269907),(1455,136904298733721),(1456,68010268698602296349024441),(1457,1544783056068984900),(1458,2892097),(1459,4021845113413562318852),(1460,490947885794377732),(1461,115154907121676045832028192),(1462,93696104915640006732079145),(1463,792320314347832162432544219161),(1464,1711438235534458925),(1465,1711438235534008365),(1466,208915800236077),(1467,130870573657116822674391062),(1468,13577380158381530390569),(1469,30226244885681620356562948),(1470,4612176934977100890116),(1471,117279824604644527495577604),(1472,812187196989080740096536551449),(1473,886468435639836381608034418775),(1474,14020102025498287841357),(1475,589329282504743889796995547298),(1476,316950432973687274224673505300),(1477,106692057264824239180267542),(1478,19607897928538539447156311339269521416),(1479,75264081852679509943681176),(1480,1603340297994780740),(1481,309514329408709980778553294873),(1482,13134536690777977167913),(1483,15385116041060580737074),(1484,12618104419557713788935),(1485,15790944410682190872626),(1486,7969682573058819293217),(1487,10921499343140977713169),(1488,202318730346513),(1489,10921499343140977713159),(1490,11843386224799486844981),(1491,115461049885321873817780318),(1492,13577380159482183032873),(1493,1531292598688981012),(1494,15435874308),(1495,1490998),(1496,1711438235534270524),(1497,103366625956796554161872921),(1498,12617996332616766644249),(1499,93998336303003415255498774),(1500,3121473),(1501,38690238409141897979666473),(1502,1076486766054400162),(1503,15237587135463301169217),(1504,1035932928931324066),(1505,76775054497614274967363687),(1506,108505446138378965351972886),(1507,103367511405016791560798230),(1508,4021845095821376274436),(1509,14020102025496744173621),(1510,13023977845516898148405),(1511,693275741697858330437659836436),(1512,12618144968447101689878),(1513,64684652652883257077194898),(1514,7121298997547902492832),(1515,7932955736241568268447),(1516,4021732515176540848132),(1517,1148555359705424062),(1518,30528181035036517274271748),(1519,1008927823371681944),(1520,1130506872912519316),(1521,9334921801040624099485),(1522,1603350193733672996),(1523,14093889002893308969047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23821dec0110779 0x4445048e18022 0x22860d788668023 0x2fa60f4806f1461) (w 0x2db6410855516d9 0x2fae0d885b10d5d 0x1f743e887d30fb2 0x2243d74bed8f72)) (q (w 0x155c0fe81ff026a 0x13f43ef41fd96da 0x1f5c17389f317df 0x1ce039875297e3) (w 0x1d4e289829b0b2d 0xa742cc4bf38aba 0x257a5fbc41117eb 0x1b74238495f89ca))) (q (q (w 0x15da36ec6b50c62 0x2fe62af84f10506 0x2fee19b80d70095 0x2b624aac4cb12a9) (w 0x16b452a4bfd8762 0x25661d5895894ab 0x2ffe2b384e10ba9 0x12a369c5c50da5)) (q (w 0x7a40f280d3032a 0x1b8c48a825e9803 0x2a0a48ac28d0382 0x2c00e4c038b5a) (w 0x301e2a68582980b 0x2f061088bc1041d 0x1c44604c5cf055d 0x13f41478c071817)))) (q (q (q (w 0x6c435787f30ff2 0x301e26584b48d5f 0x1b925edc56117b5 0x7624a2c119128a) (w 0x27b2606c4710a72 0x1ac0504c0f87b2 0x23e2608c0cb0192 0x21f23c5c3650f16)) (q (w 0x159a47cc6990c76 0x304e236887f0dfe 0xb6c292874908d9 0x23cc4904c1586ae) (w 0x305e30383e90dae 0x248260cc3e30acd 0x13345004c1b87d2 0x304e26d8c129403))) (q (q (w 0xea60ec4d308dd 0x1ac51842cf859e 0x11445fe4c1f83d2 0x30860d882b497fb) (w 0x21f24d9c9b3055d 0x740f5487d8522 0x23f2611c54906d2 0x23da47ec0350456)) (q (w 0xa642cc4c25810e 0x30a616b836c984f 0xb3401d4c2b87da 0x16a41ff891e985b) (w 0x13fc5378988985f 0x30c626f85d494df 0x5e2598c3a71661 0x11ac4b14c338386))))) (q (q (q (q (w 0x27ec4f1815b095e 0x10cc35286a70b7a 0x8ac07381b106ae 0x148c04e4c35806a) (w 0x6fc3144c37916a 0x23ae47582009873 0x141261dc3af0ea1 0xfa460945058da6)) (q (w 0x6f410046d385b6 0x2996532836c987b 0x186261fc1051461 0x2461f46198aba) (w 0x25a61468968987f 0x2992620c13f0419 0x7b2532c8bf11c6 0x22ec4dc4c4380ea))) (q (q (w 0x311610d81190846 0x1b1a623c5510115 0x9ac2b44b7796ee 0x312e2d785709893) (w 0x75a626c2671301 0x2e22627c077043a 0x16842b34b8984d6 0x1bf4052870098a3)) (q (w 0x314e0e08200814b 0x28c460f80091781 0x239c4d54c558386 0xd44da48e7806a) (w 0x8cc10849b580ee 0xc4262bc1c3012e 0xc8c4334c5985a2 0xd4115815a98b7)))) (q (q (q (w 0x187e1ff861e98bb 0x9c44ddc2191375 0x2d447f815698bf 0x28c2630c5f90b7a) (w 0x79a631c0090246 0x1ce2632c26100ea 0x1640fd4739800a 0x1c00286ec83f7)) (q (w 0x2d62633c0590006 0x612634c2270756 0xd0c6164107820e 0x2cb60cf8b2c830b) (w 0x4ba11bc2371685 0x118453c412f8a0e 0x2d0e2d189e894f3 0x2f42616c02b10b1))) (q (q (w 0x113c4aa4bd18a9e 0x25ce228897292ab 0x2a4253ac34b14e9 0x89c5c94a918b52) (w 0x26c611289b09727 0x2d02504c5571411 0x113c6034b418aa2 0x31362d68c4c980f)) (q (w 0x2a3a583c73f160d 0x16bc1164a8f80ba 0x1c7610e871c845b 0x2d625a3c54f168d) (w 0x153c43e4b59837e 0x2ff627e8bfc90fb 0x193a026c1cf0099 0x169c3bd464f837e)))))) (q (q (q (q (q (w 0x2b8e2cf8ae28ef7 0x24ea635c02b10b5 0x154c5c1493b843e 0x2eee2d68bba9707) (w 0x2952636c01717b9 0x15ec00d4c6f89b6 0x1c5e11287168037 0x2d3a5bfc5ab16fd)) (q (w 0xedc4274b4f8aaa 0x9a61b18268909f 0xfce1f9804707ed 0x25ca1fbc1cb0de5) (w 0x13544bf46f38a9a 0x25ce10e8a0889ab 0x1c724b8c5a512e1 0x88443e471d837a))) (q (q (w 0x22a62a688a890fb 0x193a026c57b0099 0x132c3bd464f86c6 0x24ee1d8893a8ef7) (w 0x1b4a213c229084d 0x54c00d46d38b56 0x1ce602c87388037 0x1ce24bfc09b0739)) (q (w 0x37c1714a09834e 0x31ce0d4851498e3 0x165263ac50f0b2d 0x31e62078c778a1a) (w 0x2f3a63dc29f18e9 0x8325e7c077044e 0x27ac5854c7d8282 0x26fa4f5c3b501ce)))) (q (q (q (w 0xf8c40749bf967a 0x2fbc3ee4b3d87be 0x31fe08c89ba97df 0xef602c80030779) (w 0x230e16d83b31185 0x1642cc8c710b29 0x320606f82a298e3 0x2fb63e9826717d9)) (q (w 0x320e10c82250f75 0x1f524cbc9970acd 0xff42154c8586c6 0x7043e84c87874e) (w 0xd841d4894c9913 0xb6c173890c9917 0x1c244798730921b 0x1a64384858a991b))) (q (q (w 0x2efe5df86f6991f 0x28a2648c3bb0735 0x2782649c6fd0d0a 0xd45154c8d991a) (w 0x325614787d29457 0x325e37b81c10bc9 0x280a64cc0830881 0xc4264dc3610752)) (q (w 0x1a144c142cd859a 0x18842ea4c9d8dfa 0x9cc0d782ae8c43 0x328626687de993f) (w 0x27a651c0cd00c9 0x1541798ca58016 0x26410a42f380a2 0xb361a182cc994f))))) (q (q (q (q (w 0x154c42e89f10709 0x123a1a1c2e70762 0x16944b74385826a 0x1b0c38685010a9e) (w 0x27c6127855a92df 0x32a602c8bf90ae5 0x5ca655c1a102e5 0x5ce26284bd0346)) (q (w 0x16400180070045 0x169c1488588995b 0x32be1d689508b13 0xe0a09bc3bb026d) (w 0x1ac04e4b6396c6 0x32ce52885249963 0x1c1e04082430e0d 0x7b265acbb90e61))) (q (q (w 0x20a65bc1950326 0x32e62218447065e 0x32ee3f681351059 0x7aa65ec3fb0b31) (w 0x16447085750326 0x30762278c1c997f 0x33061b283fd12a1 0x12a278c05909e1)) (q (w 0x164171404b80b2 0xe602c803885c7 0x186a309c0590c25 0x16449c461b80b2) (w 0x28ee02c8a3a9273 0x1a542c0591509 0x164001400780b2 0x1602c80048007)))) (q (q (q (w 0x2c820e6c0590399 0x16409d4b2180b2 0x253e02c894e8277 0x2382467c059119d) (w 0x16400848e180b2 0x9f602c827c8023 0x30025fcc05917f1 0x1645fd4c0180b2)) (q (w 0x5f60be874c80b3 0x129e0a4813f094d 0x16723a6c5130b2d 0xa6c0024bfb882a) (w 0x2d742cb80e30816 0x5c40024cc38a82 0x1b9422688d282e3 0x16c40d88b6e998b))) (q (q (w 0x277c45d86ea998f 0xb6c57d8c869993 0x15745354afb87b6 0xabc0f881d49997) (w 0x9e413b804a999b 0x334614e8596999f 0x3f2010c31d0041 0x7140cb4cd38332)) (q (w 0xd9c1d14cd5838e 0x144c1de4cd7950a 0xa7c1064cd98a22 0x62c07e4cdb8296) (w 0x3376022812c8317 0xba518ca31003a 0x31f266fc46108be 0x22da63ec1c30462))))))) (q (q (q (q (q (q (w 0x99c116865111e6 0x52c59083a299c3 0xe8c1788c669643 0x338e2ca8b5d0a7e) (w 0x1c0018005001d 0x33960678064801f 0x13a52ac1b114a9 0x126c66b83a306d2)) (q (w 0x26c150805105d2 0x18242e1404f8822 0x14241de449b823e 0xef410845098a16) (w 0x7ec0e1822f052a 0x6a40024609852e 0x65a673c34b01c6 0xd2c0d48003000e))) (q (q (w 0xca4189419781c6 0x33ae041844899d3 0x33b622484050105 0x10ca677c2ef0939) (w 0xd45344cf18d52 0x65e673819694d3 0xba5ebc2a117ad 0x329c66c8cdf19de)) (q (w 0x336266fcbd7042a 0xbbc0194cef8136 0x1dc32788088067 0x1c1758cd699e7) (w 0x33d620589e499af 0x33de14f82a1000d 0x233a67cc3db1615 0x33ee32c857704fe)))) (q (q (q (w 0x72c001814b194d 0x337c1cc8a78994f 0x127266fc14b042a 0x337c2a381c90066) (w 0x10442078ca70296 0x8540278b20994f 0xd4266fc59b19de 0x132c3b84cfd9772)) (q (w 0x464237477193be 0x72c0e4802299ff 0x33fe2988cfe9a03 0x261a681c40f0e71) (w 0x104468149878a66 0x34160d2814c9a07 0x1672683c45d097d 0x39c01b4d098ac2))) (q (q (w 0x342e1f18a00806f 0x3422686c54703d1 0x33540f54d098a0e 0x26fe22889be99ab) (w 0xe7c1ce8347059d 0x24e2167c54508aa 0x128c03147818f02 0x12414449398196)) (q (w 0x14fc2604d0f808e 0xf8c42144c18986 0x132c22786c88987 0x1fec1f487fe9a23) (w 0x181c3f64d138ace 0x1fc2303c7f30fe2 0x208268ac7eb0aa6 0x345668a85570aaa))))) (q (q (q (q (w 0x207440683b50f51 0xe9c1d587aa9a2f 0x1e9c1d7880e9a33 0x1ffa68bcd171a32) (w 0x20aa68cc5ad0b56 0x154c5244d1b8802 0x167c2d588349a3b 0x20e422888369a3f)) (q (w 0x15345244a199432 0x21141f48a989493 0x152a690c8351036 0x10044104d2388c2) (w 0x346c40f4d25905a 0x349e12481e49a37 0x347668e8a491051 0x20a2694c22f03c9))) (q (q (w 0x32ec3e14d219a42 0x205422888129977 0x122e228848a9a57 0x31c06480cd0109) (w 0x1274085854a9a5b 0x1f5c42e87de9a5f 0xa7c0024d318fba 0x15443f84d338542)) (q (w 0x68425f4d358a9a 0x14046924d378352 0x2122692c5850b06 0x34e637a883d0996) (w 0xd0a69dc1b11001 0x1ed43fb83438112 0x34f64248843104e 0x34d43fc85551089)))) (q (q (q (w 0x200413887da9a7f 0x21442d388089a83 0x11c02482869a87 0xcb619681b8850f) (w 0x15a2446c88d10a1 0x2e444244d458dea 0x16944194b91907a 0x20ca6a3cd1f10a2)) (q (w 0x1b4a6a4c8090b62 0x212c4288835089e 0x24aa6a5c83f1036 0x4d420c4d4d8386) (w 0x2e1e2508b869a9f 0x1c5a6a8c36113e5 0x16b43e9471784e2 0x355611786e69aa7))) (q (q (w 0x7a2472c8e5095d 0x1541514d578386 0x21442a688429ab3 0x1ff442e88029ab7) (w 0x204c1a187a69abb 0xd0e40a880d0fd2 0x8426afc4cd1095 0x27ca6b0c1c3183e)) (q (w 0xb9c1b0845109fa 0x358e4258829108a 0x202a6b2c3a91051 0x1f026b3c59f0b5a) (w 0x1f925b6c7eb16da 0x1343f14b35966a 0x206a6b5c8511ad3 0x298c40a4d6d9aca)))))) (q (q (q (q (q (w 0x19ea6b7c56b07d2 0x6c42d684fd099a 0x112c24e8a188cf7 0x210c5f587cc9ae3) (w 0x2fae41987f71012 0x1f4a6b9c8f51001 0x2faa6bac26b04ce 0x70c6aa4beb84c6)) (q (w 0x35de0e08b4e9aab 0x35e642685ad100d 0x35ee40785b10ff5 0x16526bec2bb088d) (w 0x21744214d7f8352 0x355a6c0c849104e 0x35c0f542318462 0x24843ef4d8381aa))) (q (q (w 0x1343ea4d8593a2 0x359c6a14d879036 0x20641b088269a87 0x362e58787a69b13) (w 0x363641a85b11015 0x36342d285a70ffd 0x2fb65f687e29b1b 0x2eea6c7c8dd198d)) (q (w 0x13343f94d9189fa 0x201c2d788309b27 0x2b1c40f4d95909a 0x365e12281e6958f) (w 0x366628084ff1081 0x20126cdc28d1001 0x2a044304d9d851e 0x281a540c7ef0fe6)))) (q (q (q (w 0x212c428888d10ae 0xa4c3fb488d907e 0x1ecc1da88169b3f 0x4643dd4da19062) (w 0x369614987e89b47 0x1fda644c1bf1911 0xd843644da7851a 0x36ae0da82be9b53)) (q (w 0x31226d6c1430fdd 0x14428b4daf89b6 0x14043ba87f08a2f 0x36ce43187ee9b63) (w 0x36d625e81a30989 0x1fea6dbc3e91059 0x1ac0174db9851a 0x319c53c86ec9b77))) (q (q (w 0x34ee69d87c48ddb 0x20326dccdb90fd1 0x20b26dec81d07d2 0x203a6dfc82f0832) (w 0x32be409880d195e 0x5162a481450429 0x2db26e0c9510fe1 0x370e3f587fd051a)) (q (w 0x1fea6e2caa10e4d 0x371e3d387bf15fa 0x5ee296817b0a49 0x30863e18c210ffd) (w 0x85439c81450061 0x2d3c3cf41458a92 0x208c4c687b09b93 0x20844c687ae9b97))))) (q (q (q (q (w 0x36c66d885809b9b 0x1f7a594cb291035 0x13342934dcf809a 0x1ce41de82129ba3) (w 0x70c57f8c548e73 0x271456e85809ba7 0x159c2668a2e9bab 0x24c1de4a2f8ad6)) (q (w 0x375e6ba856a8127 0x27824a5c1351295 0xec1d04dd98a02 0x2efe5df88f49bb7) (w 0x210a4e3c9c711e9 0x2fac4044db79b6e 0x36f66de882697d7 0x2afe5788abf1019))) (q (q (w 0x1fc26a4cd191a91 0x7d26eec803051a 0x1fd43fc4ddf8782 0x378642287cf1016) (w 0x1fcc4208a9f0f91 0x26a43e84de3900a 0x26844314de58f72 0x140411182931343)) (q (w 0x1ee43d087d1026a 0x206a6f3c04d0fba 0xd443f34d639ac6 0x351c0454de98f76) (w 0x37b66dd8bc09bd7 0x21426f7c14b0419 0xb9c5b14de19bc2 0x7ac05f81e496c7)))) (q (q (q (w 0x37c66e087ea817f 0x1fc2531c27114c5 0x21426f9c8030522 0x167c4224df589fe) (w 0x37e60de8b4e9bef 0x1eea6fdc7cf0ff2 0x12726fec1bd13be 0x1ec26ffc3470696)) (q (w 0x38063f988230e3a 0x25426b1cd6d1ac5 0x247c3f74e0386c2 0x2f3c3d84e059002) (w 0x1f7c40a8805105e 0x1f5408c87be979f 0x113c27f8c149c0f 0xea46a84e098996))) (q (q (w 0x1c6c3d34d5185ce 0xedc3d6471b8fd2 0xedc3d44e0b9022 0xea44524e0d8752) (w 0x1f7c40a87b106c2 0x2012707c7c91046 0x109c3da4d5d9aba 0x20643e6883d1066)) (q (w 0x384e2d5882a9c23 0x79270ac54f0115 0x38443f14e17848a 0x386635489ec9c23) (w 0x12723ccc7990df9 0x1f520cfc1a3033e 0x205440887fb0ee2 0x220c4a541a38f7e)))))))) (q (q (q (q (q (q (q (w 0x212c40587f91a9e 0x203a3b8c8450f9e 0x34fc3b84d8b9b16 0x20bc2d888048ee3) (w 0x387622688ac9c37 0x387e3df81350fd1 0x122a710c357101d 0x208441187eb026a)) (q (w 0x27f45934e238f82 0x2c9e06c8cb893fb 0x9143734e2580a6 0x116422d802e9c4f) (w 0x38ae28189f29c53 0x160a716c3a915b1 0x220c5a04e2f91f6 0x258609a8961037a))) (q (q (w 0x16142c085011be5 0x38ce11480b29c63 0x300271ac08103d9 0x37b2600c47d09d6) (w 0x12040f4845908b6 0x2440174ded8386 0x29561338a548123 0x122a71bc3ed0ba9)) (q (w 0x1bdc36088b90ba2 0x122e28185430dfa 0x17460158029091d 0x38e602e805f0565) (w 0x310a71dc8f51005 0x139c5b84c438226 0x1e24173830296e3 0x310271ec06100b6)))) (q (q (q (w 0x17421a4c418392 0x6fc3ec4e3f80c2 0x390e0df87d69c83 0x39163c282db0301) (w 0x80a723c0090039 0x1d44bd42038c86 0x392e0df85e49c93 0x26ea06ec0e301b9)) (q (w 0x209a726c4711176 0x50c40c4e4f8286 0x33406781e69ca3 0x39566ec88089ca7) (w 0x262a4cec99d06b9 0x9341624e5784c2 0x396614f8596849b 0x396e4098e1d1019))) (q (q (w 0x20dc4088e03103d 0x397e71e87929cbb 0x1c6a730c1c10d31 0xa8a38dc8131c3e) (w 0x36dc71d4e6381b6 0x136c2b34db79026 0x11342f24d739ae6 0x234622888d09c77)) (q (w 0x39962a3847903c9 0x1452733c1f31519 0x1f72734c05300a2 0x1e8a735c7db089a) (w 0x1fb43f487d11616 0x39be1468ac29cdb 0x3562738c4fd180d 0x39c44094d5980a6))))) (q (q (q (q (w 0x13f44104e719022 0x39d609382309ce7 0x39de41780e70f61 0x39e64118ac30f61) (w 0xd4429ec5cf0a79 0x6fc4df4e7b837e 0x2624528856c9cfb 0x1b0c4564e7f84ce)) (q (w 0x2c04e4e818bba 0x32362d18c8c9d07 0x962742c1050061 0x79c0f280750226) (w 0x310c1b9425985b6 0x17943588681113e 0x310e16d82590376 0x3a1e1d483b10f4d))) (q (q (w 0x1a5a744c3c1146d 0x16cc04482230406 0x3a2e11488468407 0x355e08980751aad) (w 0x1fea746c5ab101d 0x159a747c7bf14aa 0xef44554e919966 0x1cc21dec2a11412)) (q (w 0x36ec3734e938b5a 0x20407b89389d2b 0x318a74bc24b0782 0x242c2444c63838a) (w 0x122e24589209217 0x1f0c3f687f50ffd 0xa5c0a781789d33 0x37b20bcc1c300a2)))) (q (q (q (w 0x212a23ac47908ea 0x20fa23ccd9909fa 0x14c28b4db39b66 0x37b6280883e8a2f) (w 0x1f6a74dc50110a1 0xb6c3644e9d809a 0x24362a9890c9d3f 0x3a3a750cbc30fc9)) (q (w 0x8a43d149c99392 0x220c5b64e8f8436 0x72751cd151c46 0x6c4666401d80da) (w 0x8d423a89f680db 0x740f24ea58946 0x1fea00ec193196e 0x32de40d880f0b52))) (q (q (w 0x2a42753c4b306d9 0xa3c3224ea995ce 0x20fc408882b0f5a 0x2f02755c8010fb6) (w 0x64c2ba4ead8132 0x3ac611a8c549d5f 0x3ace3ed84cb0fbd 0x3ad63e985b10fb1)) (q (w 0x3ade41685b11005 0x1f543ed8c8b0fad 0xd5c5074eb98fba 0x3aee3fe836105ce) (w 0x3af640085b11055 0xdda359c44d0d65 0xdf275fc7a500ee 0x22040f3437d98d6)))))) (q (q (q (q (q (w 0x21f2440c1bb0a76 0x21f60e086990c76 0x280a728ce511021 0x1efa760c6d30a6e) (w 0x3b0e40887d50dde 0x3b1610c821d0f49 0x2292763c2db108d 0x350c6f048a58452)) (q (w 0x7041108e6e9d93 0x1e9c11688dd1cdf 0x203c40687fb0fd2 0x1fa43fd87a70442) (w 0x2b9c484422d9b72 0x2a463d3828f1522 0x1312573c4510bcd 0xda6dacdb5020e))) (q (q (w 0x1e82765ca05035e 0x2dfa766cec50442 0x122a5bfc8f310d2 0x220c248448b8a9a) (w 0x21446ad8d689d9f 0x296e52d880c9ab7 0x1f443f68a410f45 0x266c3e44a418fd2)) (q (w 0x3aec3ff4d699072 0x132c60a4ebb9002 0x3b463ff8805182b 0x1fec3d38e6f0fd1) (w 0x37343f84ed3901a 0x3b5666387b89b9b 0xad276bc1850745 0x16276cc05d00be)))) (q (q (q (w 0xe540394059832a 0x65e2c9819680e7 0x35321cac57b1491 0xa9c766422f845e) (w 0x17662a885d89493 0x330263cc56118f1 0x11844bb4cc1875a 0x35361b18cf892ef)) (q (w 0x11e24a5c5551295 0x10345fa44798906 0x380e1d48e0297eb 0x305a52bc54d14ad) (w 0x15442c44c178b56 0x2e260df8b888b13 0x187a643c3db190d 0x14656461f8b42))) (q (q (w 0xe162aa8384995b 0x22b264fc5ad193d 0xedc45248ad8aa6 0x353e2aa8d4e914b) (w 0x38724d4c5551351 0x6a41de4e1d8aa6 0x6e0e7801a877b 0x32fa383c0450e0d)) (q (w 0x16945844cbf8092 0x34be2308d2e9613 0xda653c513194d 0x168c4e340378026) (w 0x2efe2d18bbe938f 0x11d24b0c22512c1 0x72c756447588aa 0x2a661d98a989d5b))))) (q (q (q (q (w 0x1e2a61ac5b11869 0x8a4473478b8a9e 0x861d4802091cf 0x3952711cd151c45) (w 0x155c1014e558a9a 0x27e64fc8ea48407 0x2bea48ec54f1239 0x16bc6704afb86c2)) (q (w 0x349668e8d2499c3 0x3a0273fc5ad1cfd 0x155c43e4ea58aa6 0x347e68f8d2090fb) (w 0x122a690cd351bcd 0x15442e0448b8b3e 0x4e0098eca8b83 0x22f2567c3ab159d))) (q (q (w 0xcac16648bd8aa6 0x319c0d084c71a6e 0x38c166c1fb093a 0x165422e840b0b2e) (w 0x184a633c5070ac2 0xb323c0c781127a 0x2f6c48185950822 0xb36283845d0ac2)) (q (w 0x31ea49ec55f1951 0x169c1f34c7b8ac2 0x9e613c870687cf 0xda383c29f194d) (w 0x16b4531403780ba 0x11d623b847494c7 0x30d223bc0091d59 0x132c5374c358772)))) (q (q (q (w 0x2bee1d38afa94df 0x2ffa653c57b1a49 0x35b468f4bff96ea 0x4e2d880129953) (w 0x227626f811b1139 0x347e3fd85af101d 0x6fc2eb86e50f3d 0x7c43724d2584c6)) (q (w 0x3ab627e88149bcf 0x1e8a002c0050c99 0x13f460a464d844e 0xc00380049d97) (w 0x1e14d8c74800b 0x1eb2007c823001e 0x1eda63ac8010bae 0x380a766c80b0bae))) (q (q (w 0x4cc6194edb9162 0x3b7e4e189a69dbb 0x39c03cc5eb00f1 0x25ec5cc842f10d2) (w 0x1a1434886a90bc2 0xd8447a86fd0e02 0x39ba2f5c3a707d2 0x1fbc770c98d132a)) (q (w 0xa7c63e4ee38f5a 0x3b963488b3098fb 0x802773c6c11c45 0x88c0448b7f0c76) (w 0x7045364201826a 0x2dfe1e08c1094db 0x83421d8bd50e71 0x91445a81c30c12))))))) (q (q (q (q (q (q (w 0x2f56728881a8e73 0x207a608cdad0fed 0x1a441be4dad9c9e 0x393e77286a486fb) (w 0x281429284fd0f91 0x2dae5b585709ca3 0xad21f5c3eb1141 0xb9c3b0426f84de)) (q (w 0xd5c450852c8ec3 0x2bf61388afc9dcb 0x214413883e90ad5 0x247c05485f29dd3) (w 0x22e43548b991662 0x1bf437b87010d22 0xe9c1b08b431466 0x10d2054c40107d2))) (q (q (w 0x11427c440196ca 0x2f5440944f9808e 0x24661b08918923f 0x2562519c1271a4d) (w 0x12cc5854b318d0a 0x2d4e5a9856a9687 0x8425b2c9e31311 0x842017c02f0062)) (q (w 0x25c493403183f6 0x2f560c88130924f 0x295a775c13511cd 0x1fca52bc4330cca) (w 0x2002776c7ef0996 0x87c3dc4ed19da2 0x30d43e44eef8432 0x3ac2778c82f0f62)))) (q (q (q (w 0xd5c2194ef38226 0x201273bc82f1cee 0x3b543d04ef5982e 0x20ac4aa882e9dab) (w 0x39de73b88049def 0x1fec3d382210fd1 0x1f6413185d69df3 0x3bee40787ff0f56)) (q (w 0x20043f7894b0f89 0xd5c74c88329dfb 0x6f45c94e998a4a 0xecc1dc87a69727) (w 0x3c0603b80b69dff 0x1fbc3d68b930fb5 0x3afe75f88009727 0x20f43e6853b1149))) (q (q (w 0x20643da8e110fc6 0x1f344a587f69c23 0x252c3e14f039012 0x210a782c7ff0fda) (w 0xc457f4db79b6e 0x26aa018c0970482 0x1cec11c4f07843a 0x1db43ca88668473)) (q (w 0x1b044d44f098e86 0x1f8c0a187da9e17 0x1fda786c7dd0fca 0x210c3da87cd1276) (w 0x8645a94f0f904e 0x30443f84f11837a 0x4d41014c118ff2 0x50c3d6420385ce))))) (q (q (q (q (w 0x6f46274f138f5e 0x36b66d68820989f 0x37ee4258dfb0fc9 0x3c561e08ae50949) (w 0x79c02580cd058d 0x94407d8b7e9e2f 0x2dfe1278daa81f7 0x26826d5ce0f1071)) (q (w 0x2ed43d24e0f8a02 0x1f9a78cc7fd0fce 0x50c4014f1b8b4e 0x3c7e09a89a09e3b) (w 0x1ed2790c451096d 0x3c746a04f239e26 0x3c9619e84469e3b 0x1932793c24b1135))) (q (q (w 0x113c768464d9492 0x1fec768c801100a 0x268614889a09e53 0x205258dcb1b1069) (w 0x229441f4f2b89fe 0x206c3f287cf0f6e 0x1f6c0de87ee9e5b 0x2b6e56d883e9e5f)) (q (w 0x3cc64088f2f18e9 0x1eb2799c2f11921 0x1f6c40f87ef12e6 0x15ac26d8d409e6b) (w 0x6e619981b89e6f 0x281279ccdc7101d 0x113c60a4f3b94a2 0x4067298100982b)))) (q (q (q (w 0x1e9a798cf310fb5 0x3cf63df8811186a 0x3bc44024f3f8ff6 0x3c6678c87fa9de3) (w 0x208a518ca310dcd 0xe127a0c4ff1936 0x4d4111808916ee 0x29f21c2c2e70aa6)) (q (w 0x6d42cc82c5019e 0x6d6127829b16fe 0x16ca3b0c3af0ec1 0x2dfe1c282e70a6e) (w 0x3d0e41685af1005 0x3d161c2853b1275 0x25aa7a3c6bd1751 0x1a8c36b843507d6))) (q (q (w 0x1ad45f243eb86ae 0x1af635e898897cb 0x3c427a4ca050f8d 0x7244434f4b84e2) (w 0x3d36112879e910f 0x1d327a7c44f1289 0x1cf43724f51853e 0x39bc46e8b6e8e7b)) (q (w 0x209c3e687b50362 0x1f625b7c8330fee 0x29141424f5392c6 0x1f741358842850b) (w 0x3d5e03180c09eab 0x327e5ba8bb9193d 0x3d6640e8e1d1055 0x3d6e424844f1079)))))) (q (q (q (q (q (w 0x224e25a88931a89 0x1f1469d86d11001 0x1de2368c82b0f5a 0x203a5cfc77d173e) (w 0x380c40e4d459dee 0x204a77bc82d101e 0x15ca7aec80d10ba 0x336a142c577050a)) (q (w 0x1d127afc2350386 0x1cf43dd4f618aae 0x1b227b1c7ef0fa2 0x258a7b2c1c10aae) (w 0x113c4c94f678e92 0x1e7c77087ba9ed3 0x8b611688189ed7 0x333c0ca80cf0511))) (q (q (w 0x3b920cac2bf058a 0x306c420428994fe 0x200253fc82d1086 0xb6c4154f6d92aa) (w 0x3db44024f6f901e 0x366e6cd87ee9ee3 0xac0138bc70ec5 0x149418e88a0978f)) (q (w 0xc765d085e10a4e 0x21bc2cc82a10009 0x118623086e6800b 0xa8467b8003005d) (w 0xbe03e8e748007 0x1e9a67bc13502b1 0x203c3fd87d5150e 0x2dd471b8bfe9ee7)))) (q (q (q (w 0x38de782882c96eb 0x1f1a782cdb91ee5 0x26a27b9c8031752 0x155c5db4f479e8e) (w 0x20343f48a5b1da6 0x2b0c227882494b7 0x2ede3fe88050aae 0x20647bace211d21)) (q (w 0x27264e488189eef 0x15b25b7cda716dd 0x1efc1338c4d1772 0x9326d3c8190fd2) (w 0x144c2ca424d81de 0x3dee6bf8a6a9ef3 0x2e127becab90565 0x13642e14b8589c2))) (q (q (w 0x3a7c41e44d789ae 0x206424f8d391eb6 0x1f1435a89549eff 0x1cc452a86fd0f92) (w 0x1e940e08bb69f03 0x88c5dbc7e71002 0x3e0e3f387bd0f4a 0x3e1640d82db107d)) (q (w 0x12a7c3c1770365 0x4a409181730652 0xca622b894f0902 0x3e2628685070075) (w 0x32ac02a805117f5 0x1584263810f0312 0x62617285b2821f 0x6c42d68ba5055d))))) (q (q (q (q (w 0x31c46484ba584e2 0x150c2a48407026e 0x32ae1f788e097f7 0x15d27c5c5750ae6) (w 0xdc21a4f8d84f6 0x22fc33786a3060a 0xf6c40d40378d0e 0x20a45448a989f1f)) (q (w 0xd2c2234f91883a 0xcc42244f938682 0x35944a94f958ae6 0x20fc594881b1f0a) (w 0x359600580a09653 0x2ba26d6cdad1051 0x9ec1604f9786c6 0xc9c19d83129f33))) (q (q (w 0xfd2193c32d05a6 0x1f4011432d866e 0x151c2a482d280fb 0x17ce2f9876487eb) (w 0x293a3b2cadb1b65 0xdca6d9c9890e0a 0x22fc5758d579aae 0x1b9a7cdc2db11c6)) (q (w 0xf6c4f54f9d80ea 0x27ae3ed882b06c6 0x3e7e77f83b70f55 0x2cf441983db1031) (w 0x20441ed882a9f43 0x20b44e688349f47 0x3e9e0df85d69f4b 0x1c927d4c6311036)))) (q (q (q (w 0x12a392c11909b6 0x244c6604fab8252 0x25c6964fad8cd2 0x1dc1db83729f5f) (w 0x202c63f87ce9f63 0x3a242918ae50ff2 0x227644e8bc898ff 0x30c25e4c3631035)) (q (w 0x155c61d44dd89ba 0x23c43384c318112 0x15b2478c1bd04c6 0x27f44744c3b84ce) (w 0x20241f187fa9f67 0x3ede16d89529f6b 0x20f27dcc3e31c5d 0x2eac1b98fbb85b6))) (q (q (w 0xd941b1880c9f7b 0x2d265a483009f7f 0x209c7dd80350b66 0x1ed43e687f71032) (w 0x209641288e89f83 0x203c7b78f9f06d9 0x3f0e4fd84ae91d3 0x30c401a80890e41)) (q (w 0x20243fb882701ce 0x3f163da87cd1066 0x28c6373806b1461 0x10bc352863d1cdd) (w 0xffc4284fc781ce 0x30c661887ac9f93 0x1c5a7d9c1331f65 0x215c211471789b6))))))))) (q (q (q (q (q (q (q (q (w 0xd9448e48578ace 0x3f2e1d8891d8806 0x263c18184870b6d 0x1a9c2de89fb13c6) (w 0xd407384350d4a 0x1d822dbc1b106ae 0xf6c3f447619f5a 0xee43dd86fb0b6e)) (q (w 0x1c3a7d6c7a30fda 0x5fc62d4af995f2 0xd8c5d8856706da 0x131262dc8f3117e) (w 0x12c1fc81870abe 0x118c24083330596 0x192165c05901ae 0x110422384c581a2))) (q (q (w 0x3c6456e88b29f9b 0x2a0e65a8a829e33 0x270457f80db0201 0x2552080c24b0386) (w 0xed41ab88e591ca 0xffc4d34cb585b6 0x12bc3e785a51f9f 0x1a1c45f866f0d46)) (q (w 0xd8c16d835706da 0x28c27e8c3b507b6 0x30cc2da8fd38292 0x2c5a2dac1c3048a) (w 0x1edc45f85a507fe 0x3bfc16d8fd106da 0x3f461ed83631222 0x19dc1858ad31611)))) (q (q (q (w 0xf5c16b82df0cc6 0x1a544f184af0606 0x1a9435186a713f6 0x16941ff8035161e) (w 0x20fc3d687c506ae 0xde47e8873b0f22 0x244477f84a10906 0x2de216fc3db06c6)) (q (w 0xdbc427466389a2 0xb5c267832486df 0x1b6433182390612 0x120c1bc836f13f6) (w 0x1eb43b4879107b6 0x20e425087c51222 0xc961ab82df059a 0x12bc33182d70471))) (q (q (w 0x3bfc192866b0dae 0x12843e289110f5a 0xd5c16f82cd1072 0xdbe522832c864b) (w 0x213e2ae86191f1a 0x16c42d58801107a 0xc9616f82cd064a 0x21243da8cb50f99)) (q (w 0x15c016816695a7 0x15e06b83f8805b 0x59e173896f06b9 0xd76320867f17a1) (w 0x2245bf89951879 0x25be09a821b037a 0x30ba26bc5bb09ad 0x24ea4cac3631332))))) (q (q (q (q (w 0x84a49dcf450a6e 0x2de611d89998532 0x2dfe35286851a99 0x153c5e8840315dd) (w 0x3941fd8cb895df 0x17f433f80b50702 0x154c50884909e8b 0x33160df8cc49423)) (q (w 0x24fa7e8c5610b29 0xd744b94fd58382 0x1c2c29c8f0a86bb 0xf6c1b187869e17) (w 0x13a422b812a9faf 0x297652e88108257 0x3dea7ecc2810ae9 0x5840314fdb880e))) (q (q (w 0x10d20b0c10118ae 0x12ba7eec0e70772 0x25e258ccc5d1632 0x3e327efc5ab09b6) (w 0x2fdc6564fe18abe 0x3f25fbc00718f2 0xa6c5ef82c7031e 0x34453e4fe3853a)) (q (w 0x3f967f182c10b32 0x233c7f3c47d1c69 0x3e3412284a51fd3 0x12927f5c27b0aba) (w 0x18647f58fe50f02 0x15741228f8d04f6 0x1fcc4aa87ee9fcb 0x1e8c16d8f649fd7)))) (q (q (q (w 0x3d963d687a90f4e 0x2c3c7f6c901144d 0x3fb44d34fef87b6 0xe544e688209fdb) (w 0x3fc61ab8afa939b 0x79a1d7c3af1f8d 0x15342c24fc7846a 0x165c1a585989fe7)) (q (w 0x3b8c4004ff59ab2 0x113477e4ee3903e 0x20427fbc63d0bce 0x34947034ff998ea) (w 0x73c13181d51ff2 0x15dc1f8813a9a4b 0xa84656413b8abe 0x3fee12a855a9ff3))) (q (q (w 0xdcc2b98537135d 0xb6c1bb83b707b2 0x175c62787e686ef 0x1dc2af8376935f) (w 0x18d446a863310fe 0x4ec13081bf135e 0x15842cb437784fa 0x1dc77689529ffb)) (q (w 0x9241db87d106ee 0x156c78a84a50f46 0xb6c3f8844d06c6 0x100c7154fff8fde) (w 0x3ffe2348ffe9c57 0x1e0455a85411369 0x2ab402685f71e36 0x128c3dd855b042e)))))) (q (q (q (q (q (w 0x994267849a936b 0x1ca43bf84a90d5e 0x3e2c2af87f28937 0x13242de88fd0936) (w 0x1e8c5278db30e16 0x91448887e71e36 0x1eec28089b50fa2 0xb947ff87ef0946)) (q (w 0x156c10b83630fe2 0x293a24dcd3f0ff2 0x2ab43e846af9e36 0x1b0c38686af03ea) (w 0x126c28084890d7e 0xd8c3f887f91a7e 0x398c65c449b8776 0x3dec3c08d59136b))) (q (q (w 0x398e2ae8ccb080e 0x3c6c7c5801b0fa1 0x1fcc13e84e90abe 0x39ec3e84f7b88a2) (w 0x24443f38f1b13fa 0x126c1db87a3156a 0x398c3fc8d3f1ef6 0xeec2ad84a30f76)) (q (w 0x1fac3f483630fe2 0x128c3dd8f7b115a 0x1404357870b0d82 0x126e3fc8d3f0fe2) (w 0x1abe1b184031c59 0x31de656840b18ed 0x3a92716cbf5000e 0xaec2cd4e7b86ca)))) (q (q (q (w 0x32e424b84a104aa 0xeec7998c910ab6 0x3dee20381cf0a82 0xd5c2d583df1d21) (w 0x90e1218f989fff 0x1d6a7ccc4a10099 0x30f60138029187a 0x4006208840f1959)) (q (w 0x22c648388b117a1 0x1102801c1050299 0x101c2cd44c5898a 0x2bfe1198afea00b) (w 0x2bf2803c1c10fd5 0x1f5c3e08a2d1772 0x2bf64138dbd0f52 0x1f0440688a5103d))) (q (q (w 0x39bc3d74dbd8f52 0x207a804c8030fe2 0x402e77187ad0756 0x11343d88c670f5d) (w 0x22ec586500d889e 0x46410d81bd1356 0x3b245dc077076e 0x7427b40ed8c02)) (q (w 0x38c50e44f7948a 0x28761b380228c03 0xb1a5e9c06b17a5 0x18040fd500f82c6) (w 0x10aa300c033093a 0xffc41550119c42 0xffc4075013907e 0x1ecc1db8816a02b))))) (q (q (q (q (w 0x2fa62a48be8a02f 0x2bbe3db8aef0f51 0x37fa096c1930259 0x1ec20a6ccad029a) (w 0x33920c9c7b709fe 0xa6c65642b98572 0x34244025019853a 0x25e2684c8031016)) (q (w 0x219a80dc3df0c46 0xd8c1db901d9856 0x158c4708f16a03f 0xa54187830d0316) (w 0x3fa14ac1c30c12 0x334c162430d9ca6 0xa6414a45639866 0xb4c4fc830d0ac6))) (q (q (w 0x4a423f838b0722 0x31540bc8bc10046 0x127c0e1847508ee 0x5e61df855918c6) (w 0x30ca14ac56117ed 0x2f0402880df029e 0x2eaa1c8c1c3046a 0x182660c85638b9a)) (q (w 0x206c4078e210c3d 0x3bdc7cb8cae93f3 0x1a443428fbf157e 0x2ec47d486fc97ef) (w 0x334e40587b704e2 0x3c1a729c2711e39 0x380c3eb4f07837a 0x3c5e3548b0e9c07)))) (q (q (q (w 0x24ca78ec1bd1685 0x12844164fa9929a 0x154445c85830a02 0x3f72810c5a70522) (w 0x202c6c6902386ae 0x408c3e95025906a 0x409e3d087d91d6a 0x2e6a811c5b12045)) (q (w 0x3c725cdc1bd0aaa 0x2e6c3d84f1d88a2 0x10aa5cdc7a30f5e 0x273c4a850298db6) (w 0x20347df8abf1322 0x104465649cf901e 0x40ae48185990e9a 0x348a816ca450ae9))) (q (q (w 0x18ec45e4d2386d6 0x40be45f8b16917b 0x16c44d350319616 0x27ac40050338ffa) (w 0x27ae6c68fed0f5a 0x19d281ace030fb9 0x30bc41443198632 0x14045f348298ffa)) (q (w 0x1ffc54c8802a06f 0x199481950398ffa 0x3fb441b48299052 0x2ec281dc54d2067) (w 0x1a144798fbd18ca 0x219a632c6a50d46 0xfbc27b503d8f1a 0x2914081844500b2))))))) (q (q (q (q (q (q (w 0x16641de850d0682 0x3e2c1e08c2713ca 0x31f465640598aba 0x92402c840b081a) (w 0xafc5e988aa877b 0x8bc0f2816302ba 0x13de0e1824904f6 0x358c1c08d991165)) (q (w 0x2d8a459c3791a3a 0xde468e88451f0a 0x11141a788b30806 0x1ac20d81e70572) (w 0xa9404f893d00aa 0xa2c04380df1476 0x358461988ab024a 0x12847df84a30492))) (q (q (w 0x1ae1bc84f70386 0x20fc42584cb1651 0x397458f8e5a824b 0x1c2c34286910d82) (w 0x4946cc84030b16 0x1d41f7893d1432 0x57469381e911c2 0xe9447b82110516)) (q (w 0x34740e18fbf0492 0x12841bc84a3077a 0x307c0ae806a824b 0xe940e183bd024a) (w 0x1ae1e084a30492 0x21140e084791cf5 0x1abc43e87ae824b 0x4946cc84031e32)))) (q (q (q (w 0x28641bc8d151f7e 0x3efc621827b13fa 0x49650c83791a2a 0xde440d84030685) (w 0x1fc46cc86ae8837 0x286420d81250ff2 0x244c5d98df0824b 0xd0c16d846d0d62)) (q (w 0x40c198844507f6 0x132452288e11eca 0x157432c86190aee 0x3efc1e083a5024a) (w 0x2f12081ca1906f2 0x1fbc173885d0112 0x345441b87ad1072 0x747ec441b86f2))) (q (q (w 0xfc42ae8281003b 0x106c08181251476 0xde47df83c1074a 0x24f4655813a8207) (w 0x9240358103024b 0x203a035c4a10946 0x25d41854103a022 0xf5c5d085bb0cf2)) (q (w 0x1c3434a86cb13c6 0x14042e885810e12 0x6436083630a9a 0x330216ec44d05ba) (w 0xf6c7c8441b95e6 0x28142648b1889ef 0x15415246798362 0x2a3c21a487d80a6))))) (q (q (q (q (w 0x25d61b48a1c9167 0x12fc263832b0621 0x2092195c54506ce 0x188c2b348258382) (w 0x36c06c82148c47 0x1ee03d80b6943b 0x32b2579cfc30d49 0xb440b94b1f881a)) (q (w 0xac48114173801a 0x2224199812a8563 0x4ae2af84ef0ae6 0xcce5d4870513c1) (w 0x12c0c882cb1655 0x13a40e9857301ae 0x1fea165c55f08ae 0x66c07e44ef9b4e))) (q (q (w 0x2ca61608889858e 0x3eac0f24b63819a 0x295e1ff8a569767 0x8145e2c2e30741) (w 0x101c150855b13ca 0x2f4e2ae8a6b0776 0x129263ec88f131d 0x8d47c58c5508fa)) (q (w 0x39a44de4cab9d12 0x1574693c5990b2e 0x358e2668e7e9ac3 0x1cbc3c2875f10cd) (w 0x396e2ae87809be3 0x25c64b887051611 0x3f6c4818bd31369 0x157466583bb080e)))) (q (q (q (w 0x2c7e2058b1e9613 0x8a002cf51000a 0x13d451d407f80fe 0xca278cc5750aee) (w 0x24f40e9801101ae 0x79a06bc55f09d2 0x28ec32c41d38466 0x368457f88528653)) (q (w 0x74e04081d28cb3 0xca2429c55d1e31 0x214c1408283119e 0x233c23e8d828653) (w 0x8a429c5750aee 0x15d26d0c1c5038e 0x27da576c57315da 0x39a41518f5188ea))) (q (q (w 0x6a46318975093e 0x3fd424f85149f23 0x16640d48f91046a 0x14564f280d70946) (w 0x3e2c78c8283119d 0x3e462d389e09e33 0x3dae3de83fd1ed5 0x2f409488890485)) (q (w 0x15d42a18be1017e 0x9ec251855b1fd2 0x90e1ed881c817f 0x1002444ca9f0f85) (w 0x37740738cc707b6 0x1ebc1ab88030f8e 0x1006251849f105a 0xa0c46780110901)))))) (q (q (q (q (q (w 0x3eb43f3401190a6 0x3f9c4a748538fe2 0x27ec4f186789bbb 0xff454c4fab8b7a) (w 0x1a5c32185d89f5b 0x3f0e044898d0446 0xb2a085c10b1a45 0x2f4c731412b8256)) (q (w 0x288465642cb8776 0x20aa510cc7918f6 0x27125e9cb09064a 0x2c7c02c4af995f2) (w 0xef61de8caa9cc7 0x15d2141c2832059 0x15e2196c577065a 0x88c78f4fe784f6))) (q (q (w 0x264436d8ba89fd3 0x91e1238e34a023 0x88607382210561 0xc32158c2db0f4d) (w 0x70c10780ad01b2 0x27405587b8815b 0xe844a980d900ee 0xeec1af83691972)) (q (w 0xb6c265844f1922 0x3663df83b70146 0x166471ac29d1959 0x1f3c2ae8753205b) (w 0x16942d58ad30f7a 0x28c06c87c30b62 0x363206cc7bf0f92 0x148c05d8cd91972)))) (q (q (q (w 0xefc1d0855b012a 0x25624b80d90f3e 0x154406cc8990f7d 0x156c11d8c890f76) (w 0x1f3c2d387bd165e 0x132c22783bb080e 0x2b4e3e280950f92 0x65c3e6855d2055)) (q (w 0x1f0c2d285ab0f9e 0x65e3e2809515a6 0x1d4c4818e352055 0x1f3466cc55d15a7) (w 0x16942d587bd0f9e 0x2544f2503f8b62 0x127c3e28407059a 0x36204ad03f0f86))) (q (q (w 0x9f43e484cb089e 0x1ee43dd81bd0aa2 0x169c3de8b2f116a 0x127c3e280950f9e) (w 0x25681f87c30776 0x30dc3e785a70f79 0xe842a0836910de 0x14c17884051e66)) (q (w 0x40fc3e183bb012a 0x21bc0cb8594812b 0x148c3dc88b51ef6 0x1f3c5978407059a) (w 0x1f342d6859f0f7a 0x1f0c1dd849f012a 0x34464c4095a07e 0x342a06cccb9008e))))) (q (q (q (q (w 0x1f343e482db076e 0x65e3e2879f0f7e 0x101c5ae84970741 0x25543ea4c99826e) (w 0x22e41e985869a17 0x1b5c3658c070daa 0x40fe26585a71312 0x20827a9c1b11ea5)) (q (w 0x3d5c1e150418806 0x24cc7a787fe9eaf 0xde441787d90f86 0x20042d48eaa9e9f) (w 0x24fc4074eab9056 0xa741615043905e 0x1f044d887fca08b 0x38c4f249b18fae))) (q (q (w 0xf4c25a50478b2e 0x2ce659c87da87a7 0x1e943e988a50ff5 0x1f0476387b8a093) (w 0x1ee2763c79f0f7e 0x6fc213504b837e 0x1f247e187b0884f 0x36f43eb504d8fe6)) (q (w 0x26561ed8994a09f 0x3b8a65bccb70115 0x216a771c81f06ca 0x22943d150518eee) (w 0x414e3e887bb0fd2 0x204c3ea8cc50ff5 0x208282ac8110f7e 0x1f5c3fe87c1198a)))) (q (q (q (w 0x1cfc5d64cc5903e 0xecc16d8994975b 0x266e4cd87e8932b 0x415e3e089510f8d) (w 0x206a82cca190d31 0xd8c3d3505b9b4a 0x417e1b187bea0bb 0x204a830c3631021)) (q (w 0x22943d7506386c6 0x2092832c7dd0f8e 0x34cc0014825851a 0x15d451c8aec8007) (w 0x41968328836a0cf 0x3ec63cf82db1f61 0x207a834c3850fad 0x25da835c8370aa6))) (q (q (w 0x10547fa8a75068e 0x2f6c28389ff01c6 0xffc405506d88ba 0x289c56b506f8ffe) (w 0x1ffc3fd848307b6 0x1452838c8bf0776 0x15343894515877e 0x202c6c6907387fe)) (q (w 0x251a83ac7ff07b6 0x252427e8f2109a2 0x35c1fd880507ae 0x200483a855d0a2a) (w 0x35341ed87d3144e 0x1b2c838880306c6 0x1d7439688bf0d2a 0xefc3d287fb0f06)))))))) (q (q (q (q (q (q (q (w 0x23224a4c3bb0ffe 0x128c3de84af0452 0xd5c3c1875d0e5a 0x1f4c6a6868b0c6e) (w 0xefc3d287fb074a 0x252433583bb0ffe 0x26e228ac55d0a2a 0x35ec1318f0503e2)) (q (w 0x409a464c7fb0faa 0x3be4464494987b6 0x20b467c87dc9193 0x35343ef4cf98f5e) (w 0x3b143e94f058f62 0x15542594ec59492 0x1f4c4018d4d06c6 0x278c2ee44b38f4a))) (q (q (w 0x24064809022a0e3 0x212c3f283db1e39 0x1fe440d87b71792 0xf6c4804f1d9a7e) (w 0x204c416906319f2 0x4aa83ac8030f5e 0x41de25180d781ae 0x41ce3db83db20e5)) (q (w 0x173c47e81d1055d 0x1c2c38885bd0bce 0x41e60d882270b06 0x4cc51e883b0831) (w 0xa2c107820d010e 0x15344b0885320f2 0x3e7c2288077044e 0x1c543ec88350f86)))) (q (q (q (w 0x1eac3ff880f105e 0x20ee83a854906be 0x1b642de89fb1631 0x25861ab81b11752) (w 0x25843e78a570f91 0x2586073847906ae 0x40c251ed0730f4d 0x1fec3e9880b07fe)) (q (w 0x258677f8a3d12c2 0x23f41b888d50c39 0x1f643e18f9f00ee 0x25843d587ff101e) (w 0x295e24f90751b1a 0x1f643e18cbb11cd 0x1f4258cc7ab101e 0x1f743dc87df169e))) (q (q (w 0x2d3c3f447878f0e 0x32ee3df88151026 0x37263d88dc90f5d 0x2c6465d8787156a) (w 0x44c52b823b1912 0xf6417b82170902 0x41dc25185730ab6 0xd9c1af8545093e)) (q (w 0x4609180108f0f 0xfbc51d81911655 0xd9c3c385730aea 0x15142a489750022) (w 0x33c676844287df 0x22a23c3ca3b0aee 0x295e41788351c82 0x3ce40df88a91d99))))) (q (q (q (q (w 0x18c435485cf1cee 0x149436c86df0dc2 0x11e452b8eff06ae 0x2f3a52bcd8d1d42) (w 0x1b5c2fc86cb1e42 0x3bfc1ab85250db2 0x15340264ab588f2 0x5a455a88351633)) (q (w 0xe8404382070222 0x2e3c7508a5707f6 0x98430990751b1a 0x127c83b84a30aee) (w 0x15244ba801106be 0x1e1c23e84c90a8a 0xfbc27a88cf09e6 0x29dc1b842078ab6))) (q (q (w 0x1f0c7cf80771312 0x1ffc40787150fb2 0x3f748374a578f56 0x149436f86a9161e) (w 0x295c51e847906ae 0x28f61af90751b1a 0x1c3c35489a71b15 0x3c741ff8d990b02)) (q (w 0x295e78e85a51a7e 0xffc2d281f7174d 0x295c4098cf9108a 0x37e43f641f79a7e) (w 0x20b441787d90f86 0xf6451e823b03ee 0x41dc251855b040e 0x25d4008835f093e)))) (q (q (q (w 0x1e1c26485450a92 0xfbc27a88cf09e6 0x41d45e18f8e840f 0x13cc3c38a3d1b1a) (w 0xfbc26484f5119e 0x15142a489750022 0x295e2519077093e 0x20d43e186bd0de5)) (q (w 0x295c3ff882f0e2a 0x41dc25190751b1a 0x15244ba8011093e 0x13cc3c384c90a8a) (w 0xb941f784f5119e 0x6f44df46bd840e 0x20b441787d90fda 0x34fc2bb83d903ee))) (q (q (w 0x1af42ad823b04fe 0x13cc3c3820705ca 0x41dc1f784f5119e 0x25d4008835f093e) (w 0x309a008c5450a92 0x7de2a088b50712 0x1f0c35884a31a89 0x20bc2288b4f1c96)) (q (w 0xd7c2cc901918f2 0x1fb40de85550a82 0x2d3c3e1420783ee 0x400400381b5105e) (w 0x1f643f681bd040e 0x7dc2a0835f105a 0x330c61b8bc4836b 0x2fd453583bb080e)))))) (q (q (q (q (q (w 0x81e1b489750a82 0x26a46f28d4d0f3d 0x1a642f286bf0d02 0x277443d427f8aaa) (w 0x1ec43ef82291a9a 0x32ec13f84510f92 0x3c1440a43ef8aaa 0x1af64aa87ac89eb)) (q (w 0x6cc29446f39a9a 0x39c471084d50612 0x2044397878514ba 0x342c3ed41b38de6) (w 0x1a0427a81b30613 0x179436b86cd0d62 0x128c50c90590bce 0xa9c2aa83ef02a6))) (q (q (w 0x15647f141b39912 0x128c2ba83ef8aee 0x2554627883704c2 0x1a2c421887f0c6e) (w 0x33e410e8b590d0e 0x1ebc40988410fba 0x6d477f835f0366 0x2d7414584fb040e)) (q (w 0xe8414d8cad18f2 0x7dc2cc829d013a 0x6ce2a0861b06d2 0x98408983ef0901) (w 0x12bc5aa81d905aa 0x3fac25187bb0452 0x1a2c43f866f0c6e 0x1dc6a687f70d0e)))) (q (q (q (w 0x1e8c3e88357182e 0x6cc3f887e90fe6 0x32b404e8c790742 0x186c14e829b1912) (w 0xda42a085450b32 0x81c0da8eff03ee 0x2e6c64489aa8367 0x76634588d50c6e)) (q (w 0x39b422881bd04fd 0x7661ed81d919f2 0x7643f481bd1975 0x1f446448b4e83b3) (w 0x7660ec87dd0f72 0x1f7c3f981bd1fad 0x44c0ec88150f62 0xa6c2cb84fb14f6))) (q (q (w 0x32b410b824f000e 0xe24208840f0ab6 0xd7c2a281b50366 0x7dc4ba85490a82) (w 0x6ce2a08ad3040e 0x38440dacd391ffd 0xdbc83341d9883a 0x10740ec81f7850a)) (q (w 0x766250849f0a82 0x3d3c41584cb105d 0xb345ae84fb03b2 0x9542ad83bb093e) (w 0x156c1c481b30942 0x240c69984a104aa 0x7660d989750a82 0x81e178809d0741))))) (q (q (q (q (w 0x9fe69982f112ed 0x7662a081d92055 0x5121f7c5410b31 0xfbc208840f00e6) (w 0xcaa0a2c36906ce 0xcae4ba854102e2 0x20ba1f7cc170f61 0x186e3f687c31bf2)) (q (w 0x1f8c41990311031 0x13347ff46f38f6a 0x29ec0b282548f0f 0x104465685970ab6) (w 0x15242a085450712 0x5160a281b312ea 0x1ee43d085b70fb1 0x1e9467987d293bb))) (q (q (w 0x5142cc4a578ff6 0x13d441741458a82 0x1ed4811883289eb 0x103c2cc4a779012) (w 0x1ed20a2c541028a 0x6fc2eb8efb07de 0x1e9255ac2631392 0x2b4e3fd87ff1616)) (q (w 0x1ed44198b0b1031 0x4742e7817c9737 0x26ec4f485e70e06 0x30f443d8b9b04e2) (w 0x1a147d08ad3037a 0x5f62aa863d0c62 0x1f8c1108273203d 0x1f4c3d087d90faa)))) (q (q (q (w 0x5f43be87590e4e 0x1a147d08e6d1d8a 0x35d44e18bb082fb 0x3e843ea90270fc6) (w 0x1bf46eb8a769377 0xd7c0be89c38d4a 0x352483a8fa10516 0x270e6a489c282fb)) (q (w 0x23a44f186451499 0x133425186ff1eee 0x13d45cd8ab513d2 0x270c342863115a6) (w 0x103c4dd859509f6 0x35240be8d331442 0x7640a2828b20ea 0xd7c2a089750366))) (q (q (w 0x2d643ee417d9f42 0x20aa27ac7af1026 0x290432285551132 0x1ffc25987e68c8b) (w 0x26ee44c87ac8967 0x18b432289491df5 0x15542f289bb0d42 0x1652322cc891482)) (q (w 0x41dc5c78c730712 0x15040d981d9028a 0x41d432284b28713 0x98c11046459912) (w 0x3e8c3f787ad1056 0x25262268e6b1002 0x12cc524864d0fa1 0x322483a89490c8a))))))) (q (q (q (q (q (q (w 0x15544a4853c8c8b 0x1e9c3f487d5150e 0xe2432287fb101e 0x32246ac90670992) (w 0xd7c2a081450516 0x6cc0ec817d20ea 0x191652e85248a7b 0x5142528d590711)) (q (w 0xe260d9817d03b2 0x1554326c44d1131 0x12ca4a4c7ed1056 0x25242d88801089a) (w 0x41d464490670992 0x14f41c484a31af6 0x6cc0ec817d0a82 0xdbe1b782848713))) (q (q (w 0x98c03b84530bad 0x114e3ff87ab1c82 0x12ce1d082050ab5 0x3bec31986cf0c21) (w 0x20bc720845308a2 0x35ec75a8f9f0b62 0x26244f783508a7b 0x1e7a308c7d90f86)) (q (w 0x39424a4ca8706a2 0x252476a49c386ae 0x18444e186e10b9e 0x128c25985150a7a) (w 0x132427d834906de 0x288420790670b2a 0x5f483a83891a66 0x6cc0ec81450516)))) (q (q (q (w 0x5f61af854112ea 0x101c6408d591bb5 0x34cc1a484b28713 0x101c7ed85950712) (w 0x7640a2817d0776 0xd9c4ba85410366 0xcf40298fcc828b 0x172c650417d8076)) (q (w 0x6ce6a184791d22 0x6cc3d788fd0f8d 0x16f427c84810226 0x350c6ad8dd70dfa) (w 0x281428087ce8367 0x12f42648f491d22 0x375c37f89e30366 0x295a0d9cd431ab6))) (q (q (w 0x7663fd87a5076e 0xd3c19d84a50366 0xfc406884471f26 0x441fc438987b2) (w 0x194223832f094a 0x15042a282f70712 0x156c10b814506ce 0x15346c3432f8776)) (q (w 0xf8c1c4c81b1026 0x350c6ad81d90366 0x19425282e10aee 0xcec1ac834119ca) (w 0xcbc2208443069e 0x5141b385410a8a 0x6ce1dd855b042e 0xb8665c80d900c9))))) (q (q (q (q (w 0x1f8c3e688a51079 0x26c0d982e0865f 0x156c11f817d0742 0x3e420d9c3bb06ce) (w 0x2c643db433b8a9a 0x1ee21f8c7a10f5e 0x1ef2259c7d30456 0x12ce2598229044e)) (q (w 0x12cc3d28f4d0f41 0x13e61388fa68967 0x1f743f28b370675 0x1bdc31888b909f2) (w 0xfc41f18dd70dfa 0x12cc6ad838903b2 0x138c1398ae28677 0x1bf4342878e84e7))) (q (q (w 0x1eda28ac07713d2 0x36c65c453d9e46 0x21f43c7c2e10c23 0xd04262487d8776) (w 0x290617084c59f26 0xba41cb809b12ee 0x1f6a1cbc9750776 0x29263ef87d3207e)) (q (w 0x5140d9887d072d 0x81e02982068367 0x3fea1cbc3bb1ff5 0x21f61dd81b30942) (w 0x1dc38586851f79 0x39544214a4d876e 0x394c1f18f1094af 0x350c0ec8a4d14ae)))) (q (q (q (w 0x14f478680771822 0x3044762835f123e 0x14f466988508a7b 0x5146a1891f1e1a) (w 0xe84712809c8a7b 0xeec1b4836702fa 0xcea0bec87d0366 0xe5a19dc1451a86)) (q (w 0x15143768ce705d2 0xe4c1b4836712ea 0x5f4202840900e6 0x1294008833a872f) (w 0xeec0a28541072e 0x5bc51d82848677 0x156c0b2811102e2 0x128c09e897d0a7a))) (q (q (w 0x15042a2833b0942 0x1cc1dd89750a92 0x5f42028409195a 0xaf402b8cea827b) (w 0x22a46e741659a1e 0x21120becc891bf6 0x34fc0be87dd009a 0xcee6fb884282fb)) (q (w 0x21221cbc3b716b1 0x167c3e687f7169e 0x32240be833b1bf6 0x1f3477587f682fb) (w 0x14f63da87e31032 0x167c3db83970fc9 0xe5c2cf881a872f 0x14f6644833b0a7a)))))) (q (q (q (q (q (w 0x1c244d585810fc9 0x21f634e86950c62 0x11f41eb83071b69 0xe241f883e310fa) (w 0x29ec089853d1ad6 0x32240be832b09f6 0x15141fd8405195a 0x25d42a4854106be)) (q (w 0x218a0bec4a51a7e 0x26ac3f287d1166e 0x1bf437b86311172 0x14f46b58d8507e2) (w 0x12046da81131976 0xbdc1fc83371912 0x111c22080f907b2 0xe840c2803b067a))) (q (q (w 0xd7c2a2809d02fa 0x85c1b483670a82 0x32e20bec4a51a7e 0xbde02980f30812) (w 0x1d944aa86ef0fbd 0x1bf437b86b51172 0x206219bcec31832 0x65a197c7b5065e)) (q (w 0x167c69c832f066e 0x81c24b832b066f 0x3cb41b4809d0742 0xcda195c35f065e) (w 0x101465686ed0a16 0x3cb4197832b0726 0xd7c2a2817d093e 0x22d40a2836906ce)))) (q (q (q (w 0xbdc2ad824f042e 0x3aba0bec3bb027a 0x4c62a0813117aa 0x28ec65c82bd0aed) (w 0x4440cf816f0726 0x15042a28cad028e 0x51e17b89750a92 0x4c40a38405040d)) (q (w 0x15040be8781094a 0x156c12788b506d2 0x204a09ec13d0776 0xac43d64147a0ca) (w 0x5be77f8b0b06da 0x202c77485cd1615 0x158c4f4417d8f6e 0x156441d419f967a))) (q (q (w 0x114a008c011093e 0x4f44078f9f06be 0x44c0168110840f 0x1fb4606823f027e) (w 0x1a2c810887f0c6e 0x3dbc1b986810d0e 0xd7c2a284a31f46 0x89c01c89750a92)) (q (w 0x20d43d580771f3e 0x4f40a287ff101e 0x1504008402d840e 0x41dc09e81451b1a) (w 0xb43e188a51d56 0x1dc7cf819f1066 0x1ffc41a87ab101e 0x4f40a28d8d06be))))) (q (q (q (q (w 0x15341ed8cb68023 0x13244b0402d9f1e 0x127c83a802d147a 0x36341af854520ee) (w 0xb6008813d028a 0x1e7c01cc3ff1fdd 0x27aa103ce070232 0x1efa15ec3db07fe)) (q (w 0x1fec3d39015186a 0xbde7968eab057a 0x405440c8bcd0205 0x27a2195cfa10ff6) (w 0x40c43d243379dbe 0xcac1ff86f3066e 0xcae7d08eff1b1a 0x3e84195817d1035))) (q (q (w 0x2dfc812417d9b1a 0xcae40d87b71f1e 0x440be84a30059 0xb61af8145027a) (w 0x41d4620828b1fe5 0x30bc3f484a1047e 0x39c21986a11172 0x1fec3d38e21202a)) (q (w 0xcac01682f7057a 0x25d41af80111dfe 0x4609e81451b1a 0x1a943538fab0f71) (w 0xf6c15e90230946 0x1f543f28357076a 0x443e987a10fb2 0x4f40a285451b1a)))) (q (q (q (w 0xb6331830a8023 0x175401684a30f71 0xb5c00088690cfa 0x1a544f1836d07ae) (w 0x1a8c35387db0d0a 0x16945878fef0d4a 0x1f941ab83db07fe 0x1d6439387a10faa)) (q (w 0x1c4a0beceff0efa 0xf6c15ed0332076 0x128c25085a507fe 0xcae2d289a685ef) (w 0x353219bc8bf0d46 0xfe61ff83db205e 0x21a433e802d0ba9 0xdb41eb82d70002))) (q (q (w 0x1a9c342869513c6 0x269c1ab86a50d46 0x1d543bb871f0f3e 0xffc1ed8eff07f2) (w 0x5140be82f70b4a 0x1d24237400186be 0x1284103844f0a4a 0x22a427988131022)) (q (w 0x6fc40a86130992 0x3e840e685770ae6 0xb62d2901507b2 0x204c11d81490419) (w 0x15442a6828b0fd2 0x1a8445c85810b0e 0x388477f802d0206 0x1efa016c5a5202a)))))))))) (q (q (q (q (w 0x12844088f9919fe 0xc1c25e84c9093e 0x1a8c35a869507ae 0xd7c2a281030d4a) (w 0x3e82103d0150a82 0x204c10383d9039a 0xb427d8f2b0a02 0x15242a080010b4a)) (q (w 0x5f477f8011027a 0x61af8975028a 0xd7c83b84a11e59 0x27447e4402d828a) (w 0x10ac34286fd005a 0x22fc3518f8f06ae 0xd7c0be87b71a9a 0x3bfc0a280011036))) (q (q (w 0x81e24f883e805b 0x21fc016884b12aa 0x5f43db8d4d0d0e 0x514000881b06be) (w 0xbde26e894c805b 0x3a6c5c28b7310d9 0x177c17b883f20ee 0xb4422847910b2)) (q (w 0x1bf43ce87730e96 0xd7c0be8d4d0d0a 0x1edc7c78eff1036 0x12ba016c1450002) (w 0x2da441f42f7967e 0x5ec17b87cf0946 0x1e743b9874b0a4a 0x1a1c33789e306ae)))) (q (q (w 0x3bfc016881b1a9a 0x41af817d0f6e 0x127c796402d828a 0x13244a1417b8942) (w 0x212c23c857508a2 0x24bc83b8e57084a 0x15043e78f2d0452 0x1e743b9874b1dfe)) (q (w 0x17fc34080771f1e 0x1edc6a6868b0c6e 0x5ec4228d471036 0xd7c09e817d005a) (w 0x16c1450002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,75263565321320848855916641),(1,77076621919279674402685102),(2,9408965504507407949908),(3,1148555359705112751),(7,631424985795404165706375053398),(8,9187446938638604468376),(9,61146678546527873475934837109839495177),(13,576530579211067433),(14,626473224678932866986016997528),(15,1139539913710772417),(16,12545263198634733314118),(17,13020446866),(22,75263565321320849929863265),(23,8449433044007928406163),(24,75263565298804501731590297),(25,1040449724778561682),(27,464166418095714161938769819427955949273128),(28,4722938495554168725529),(29,126457663250626),(32,188421),(33,477423346976653316),(37,13691617436),(38,756675114666213429),(39,77077839584549566758051999),(43,138553297830077),(44,42374274431836973959298271059669082293),(49,1376393),(50,864779649745649816),(51,616563055272628431878146506900),(52,15034097870),(53,76473745582603227974934615),(54,2596309380213084979247301951561764),(57,122609707712663),(60,213308745646101),(61,5679758058523620585373368307621896),(62,873797844385079445),(63,873797844385112213),(65,14027440332),(66,98966516703378),(69,9371954894728305049718),(70,152837887819799),(71,152837888065559),(72,873798943896707223),(73,927842140230459543),(74,9187518998430054621224),(78,819742003801809042),(79,963857191877664914),(80,963870386419851410),(82,63307079739869055051735741535160541209),(84,2596462903820678032310628021444661),(85,136903694672053),(86,626465366845599835881179881624),(87,1148524020133961878),(95,76473745600604432546308249),(107,139103993372840),(108,1013431976446247069),(110,1004408832393609375),(116,158333969637400),(117,158336117121048),(118,213311698763809),(125,616562149537548458132774264968),(126,97318457409704),(127,1008894837821505688),(128,616561847342982539574571638920),(129,106393736843944824777932884),(131,11678343333),(133,1126026914798297251),(135,5172603779422606638722159625003180),(142,3800475159739217780742),(143,1315106070263595045),(146,139103993340085),(149,1139539913710403752),(150,1067478467288015010),(151,1148547113099509926),(152,9335079438022631293093),(155,9408960997608574828694),(156,459389154841640964),(157,139103993340092),(158,9187491976835176497304),(161,69827377815653),(162,9408960992110748008600),(163,69521647153879091205947474),(166,571996610686721521227194974366),(167,1035923583082487970),(168,1035927981531660455),(176,75263897380735173287911577),(178,623989789847106268921557622964),(179,572013784303673431),(183,841868141094023718949161156661),(184,1058459173606678686),(185,75566571647587285735071916),(186,1026938371308290143),(188,5050887035555111393456028137201832),(189,76775977064508140121210962),(190,76775976834809162271178804),(192,180325813092369),(193,1459221260487196741),(194,15436701895),(196,12618469210577439219737),(197,97318457376933),(198,103915728519336),(201,1144042958414012440),(202,76171071311253015941808304),(203,623992510372751100276307017768),(207,554635827838160413216601448468),(209,579424854241636467120710467668),(217,5050877131430260395615271253344408),(218,9298212980815133786209),(219,126458200178887),(220,15302631621),(230,139103993299137),(233,6936800029964349186201),(236,9298023803244316721208),(237,1535797850066878517),(248,2629941),(249,3416373),(250,136903694753973),(251,76473782516629822240194740),(253,113262516822174),(254,6288116494233228545185136960225321),(256,1393957205301128684181274591057806857450078212),(257,31133049957874784706830361),(259,1144051210052943972),(260,71939609680754869964038323),(272,316941969902676682758886449177),(278,76170591740942545474224212),(279,1139516820879220884),(280,824258248953856148),(283,869295345141883030),(284,125351037075500),(289,1008923970516992085),(291,6936791016167085154457),(294,7121298993149453263001),(300,3813548622131431893012901215772754),(301,3514697),(302,316950432383391463865967853604),(308,856682920078523877109178351620),(311,435582699274328089374773063944195065036804),(313,4686036001304858722349),(316,8412584591856715931801),(318,139103993340097),(319,77077802691061419875950755),(321,9335178529862038495389),(322,76473782516629821971759284),(323,138552223989949),(324,7464243680043279852881937854152708),(330,140203504885953),(341,75263934175139728844816520),(344,83569662271512),(348,860291443482411160),(350,569521331565931453671499595861),(357,9408979025202163491031),(358,140203505017047),(359,1031449123734872214),(366,8539211394174605562791073017405509),(367,628948804112666891293381369941),(368,68010268680582400214024344),(369,131404995747998),(372,1040435979809480854),(377,963879733409546391),(378,819753549076562071),(379,54500132889700658954458475962084409348),(381,2393539760489620294524042754596886),(388,1603406823749935156),(390,67706635115487758793293976),(396,3911047551534581809156),(397,180326417235975),(398,61151384142317271223509104037745664006),(399,1148555359906414687),(402,5050891988524452609002186201636949),(403,70730573180682396809871555),(404,1148557008570163381),(405,12987079838376823324757),(406,1139548159712133276),(407,76170739161759551667011666),(409,38690312232148091496046633),(410,76473782480591128341561539),(411,12581251468755213189205),(413,1144052859253301350),(417,70730646913600099130785876),(424,11806492703664705544233),(426,436893697028702212),(429,126457663250629),(430,314463369556530833908706779158),(437,14363025571),(439,626473226486938992032867680436),(443,626468692572159322395492392985),(446,1042381179858353073484579602436),(450,31133455808758555827576857),(452,9371981916326069272660),(456,75264118597542821405933727),(458,126458199531639),(459,76773431058013558282035256),(471,316941969976585269987894550553),(478,42374274434319201082916475147755380917),(488,1531279404549447700),(489,13355938164705535475807),(499,1441221704109432873),(501,566251128739942786681664298175510817587204),(503,70727768820660799204401176),(504,76775275858543161092603928),(505,16913268957),(506,909835989534924979),(507,968378385838825619),(512,41376866595259915531149404376190877781),(521,139653010940118),(523,1126029113553232035),(524,1612353544966168614),(525,4722830406963887308887),(528,26575241222),(529,13134568224770857803817),(531,3726679198785985650713),(560,571997215297214292179675316372),(563,619040750289666803339458134178),(570,8449631204041739903144),(571,8486470648993630453907),(572,139653681111143),(581,621501517061043527798427017308),(589,5152358512251521494834295915069494),(595,136351724134563),(599,12101460473105703313433),(601,864790095777169465),(608,1071986469458493610),(609,1135033556780425301),(610,591803349047092354351751217304),(618,1603340297994412077),(619,4612176969611717165060),(622,1747456585581592580),(631,623979814954544678693212225620),(632,139104127639708),(634,69519876140323582667063352),(635,76774685328522528730914901),(636,11363757346092111798297),(642,4649079464414406639622),(644,1076489519061254295),(650,316950432383504068151108608025),(651,139654017630367),(657,136903627645081),(696,114852675792881974466060341),(708,14093884489946221781047),(729,12617964804669589348377),(730,5050891988523308798280730473201816),(731,2596403474235352325518702523260953),(732,459414445756645382),(733,26642268164),(734,3449129),(735,26910703620),(736,69124237313667704372991300090091462706),(737,1783467236833492996),(738,27447656454),(739,14093889002891899494455),(740,2596462901704762727087699535519785),(741,4722929483404359933988),(742,3121493),(743,3547457),(744,1612353544697692167),(745,9408965495158673170578),(747,93090424349585941761245209),(748,1396185707231764502),(749,1823999633479827460),(750,1909591119768469554),(751,26105479174),(752,1531272257656758277),(753,3383611),(754,1860051523867394098),(755,1896080320886358066),(756,12544348973408136634373),(757,2596457949944125929702032685932596),(758,4612104877383062962180),(760,3252503),(761,56826890376897711427547095607728537606),(764,3449113),(765,1121489221854093317),(766,3514649),(767,3547417),(768,4827785482279489260633876944142482),(771,111229809516723451955486774),(772,4722929492202600701972),(774,69953016815458855882245368082138791942),(775,1535792350696718391),(776,8302034751047656267935),(777,139101912703165),(778,3547433),(780,1148557007965921461),(781,579423644946827892085540667445),(783,12987079853770187407440),(784,1346618072978554884),(785,38690238400127003955707978),(786,477405752642813956),(787,1866199586675567109017255218135060),(788,1927605518277951538),(789,125351238590548),(791,13171227499348166475796),(792,3449141),(795,3547445),(796,2547993),(798,3449143),(801,3547447),(802,111229809507663471310438480),(803,186922883014661),(804,3416379),(806,4353918046786837717042),(807,4612082381927599218708),(812,74961665813236577373405273),(813,3383643),(815,3252549),(816,3187015),(817,13577380157831774576681),(818,3137889),(822,1896063827003883528),(823,3481929),(824,11806492703664235782176),(826,3911052058432744062980),(827,3219787),(828,500950148459608887296795198953494533185561),(829,13245325253707664203817),(831,3514711),(833,8523224525002509672598),(834,3449173),(836,227807264501303328064137478169),(838,38386789365533939371253785),(840,3449175),(842,3416411),(844,1878065922376876082),(845,1711436584656052277),(847,3800484194429753286741),(852,3514721),(853,1720444884563533889),(855,4685968447312663076949),(857,292184982837861504016706060338),(858,3449189),(859,2924885),(862,13135108684766306279448),(864,3449191),(865,3481959),(868,35667296630268925854646322),(869,3416427),(871,3481963),(872,6490935641533378873900321536245820),(873,563005485335978069),(877,3023201),(878,127243169063020373735809060),(881,96718788228420168441004073),(882,1387164214929825833),(883,68915560935102388437794964),(884,9187505471133934075928),(885,11363757354887600840745),(887,4722929488352162258985),(888,14020552415698937159772),(890,128658162294893),(892,3121449),(893,819747501359243321),(898,3137905),(899,9408879931715770310831),(905,316951037805725640340168998997),(906,1053968771675185248),(907,38690238368585861632008233),(909,51512250241535284751863936940404834354),(910,28412966877251568434323481),(912,103668635911130597608833032),(914,127244054655354699497513001),(917,2064508),(920,1711438235534458945),(922,5608206545964795052037),(924,616562149869648404303693914270),(926,481940689828356137),(928,208915598712897),(930,35667259736771980396216361),(931,22971546112217694292983812),(932,3023205),(934,1148555359436652719),(936,12618104424505583263766),(937,1148555359436677295),(944,463924093771915289),(952,76775423657688928290668670),(954,1720445434923302967),(957,4685954935412255891497),(960,1139548160047980737),(963,68726859587681),(965,4722938493904230006834),(967,68010268680582400214294680),(972,115154796490756145734393897),(1018,4722929489452277882921),(1042,35666927609800915056779302),(1044,5152261935696356863681706970488887),(1059,215427259018350419494434127897),(1063,77078356106901579084865717),(1065,569520125001542817493208268854),(1066,7969961829224420925593),(1067,316950432973871941601611653161),(1068,26306805766),(1069,1073790980),(1070,196819762864215),(1071,14020102025498287677493),(1072,1603340848153272388),(1073,1720445434923434039),(1074,3383607),(1075,342297762009759748),(1076,26105397252),(1077,12544177830023884349465),(1079,1148555359436914895),(1080,616565474637103347060052426914),(1081,3984951637366207643733),(1082,26373832708),(1083,1126029114962755762),(1084,240188780772717486579110027289),(1085,767558491468922935149192429609),(1087,3481957),(1088,841856053016797495743725871155),(1089,2941239),(1090,8264952076524132671509),(1091,1126025815018365091),(1092,554647917207104583992330387511),(1093,3137833),(1094,628949710917712018875072872516),(1095,2617376772),(1096,3383659),(1097,38884543583048854910983467828685389884),(1098,1630363545429123114),(1099,7768479826514356864339480251113497),(1100,4353918045687124762674),(1101,136904298659993),(1102,881446255000259426257851170820),(1103,1603336999258464292),(1104,2804197860118739599364),(1105,3383655),(1106,3726625153941189763097),(1107,51509978373943148145705045120749010950),(1109,1121496924677259414),(1110,1612349146651181143),(1111,103367511445549738097262662),(1112,4722938488406671867926),(1113,7139725122455290769504878641479686),(1114,136903694753975),(1115,1711438235534368828),(1116,3383679),(1117,3726625139097782788121),(1118,8437737437063611909813829346918404),(1119,3416405),(1120,2793801),(1121,1477236209624981574),(1122,2793781),(1123,9187509996175850594400),(1124,67706930267897636680532004),(1125,13171371632130576121876),(1126,972895731105456151),(1127,139104127590556),(1128,1630362445917511754),(1129,1391677162620862514),(1130,3514709),(1131,15827702778744751554580),(1132,3481897),(1133,292187098531859824209815814185),(1134,2629943),(1135,1544799549951459378),(1136,139101912670389),(1137,3416421),(1138,264949697031026455141310341145),(1139,25691629246885207082303513),(1140,102767107391430977263468626),(1141,2393462999139871951393564320251912),(1142,3137917),(1143,186922882998277),(1144,38688024556629535091851284),(1145,3416445),(1146,1711438235534327873),(1147,1121500773102297238),(1148,2393566995775759166459895710367769),(1149,1724949034416570460),(1150,1333101226581327897),(1151,828762948695810071),(1152,1535780805421834265),(1153,1148555359436857551),(1154,1130525566757953686),(1155,1720445434923245630),(1156,14093889002891899494462),(1157,292187098531859827510028582920),(1158,4058770141607484907605),(1159,136903627571353),(1160,136903627546777),(1161,3383639),(1162,38688024574643933265870889),(1163,136903694655641),(1164,292182262422707962826025648148),(1165,16711614553),(1166,576530578204721239),(1168,1711438235534450780),(1169,16711876665),(1170,8781690634857772146863),(1171,64986552030362042941857945),(1172,855785096552554646),(1173,9334921797192333541524),(1174,1148557008100139191),(1175,84628054238694337497210900),(1176,31133049957884680311480345),(1177,9187505488726120464470),(1178,38386863053415099488682022),(1179,4612140935872332398628),(1180,75264081852675110420553876),(1181,3800421128089568092185),(1182,139103993299125),(1183,4353918048985860972594),(1184,255045270022387710269136879638),(1185,562164749229097570219685738810010436157444),(1186,3984951637364059840553),(1187,3947941025936226435076),(1188,792332405635453902851460808757),(1189,1396172513696210985),(1190,32644797613788317690273874),(1191,130307900350620),(1192,12618036868861905264722),(1193,267425577478545610713900548116),(1194,195720251220053),(1195,102762089264516544363667481),(1196,12544200349122673680409),(1197,13208620922792378687586),(1198,14020102025498220863548),(1199,1603350193599430733),(1201,1657384043010334768),(1202,1657395038999380065),(1203,1121499673590669476),(1204,11437512786193838170134),(1205,1657393389597630512),(1206,76471605598141849628164254),(1207,35667112099754152529567769),(1208,572016533485396055),(1209,11437373172956055117849),(1210,14430134434),(1211,1071983718196240547),(1212,1711438235534458977),(1213,12544200349672563974164),(1215,8191327264458147291295),(1216,11806492703664571342889),(1217,12544200349672563974212),(1218,208915598770273),(1219,12544321954009664127061),(1220,13577380159482921230377),(1221,1387141674337476628),(1222,103366625961301253300871193),(1223,10920765256400910991368),(1224,1585320401323089985),(1225,29622150964808873643794457),(1226,4685927911616609263671),(1227,316950433342838351573340012594),(1228,9408708773487305867414),(1229,3691648641373436106052458787520553),(1230,1724948483184304198),(1231,3137847),(1232,2596462901704762555947615093407782),(1233,115459500142646900101660766),(1234,12987084341976450695256),(1235,12987084341976450695253),(1236,13208364209366475661353),(1238,871548476862227120910439555097),(1239,762629099354133433325755711513),(1240,529896371895068790510588829782),(1241,61150978808604281310233549782835986480),(1242,557140121031331022555502264494),(1243,46527361385324133057634849288813182984),(1244,1387141674337476644),(1245,564546601449196805299624099864),(1246,1076483471210889374),(1247,4353913543185935155250),(1248,9187446923243293974664),(1249,911194597273169867031729414209),(1250,14093889002893308837953),(1251,4686036009553142448193),(1252,9298212961026810167380),(1253,4722938500502709207095),(1254,115460902239311690103242838),(1255,67707741568805226312007745),(1256,1711438235534327861),(1257,9187347847901326213280),(1258,103670111835338168452448288),(1259,115759000938956105846243350),(1260,115759370031484460199510048),(1261,77078245381398391103668382),(1262,304922911798887209745174042071294525505588),(1263,1603340297994412073),(1264,14093889002893308969025),(1265,3481969),(1266,140204713033950),(1267,76775977037510186219716766),(1268,14020102025497213935669),(1270,12987084341976450695255),(1271,3023169),(1272,136903694753961),(1273,272377942098623962375451721798),(1274,1603350193733673045),(1275,1126024165750923445),(1276,12987651865350568083540),(1277,3449161),(1278,139650863120447),(1279,1148555359705424094),(1280,316950432936937918859664048196),(1281,38690238368600706784075858),(1282,13577380158381530554409),(1283,14020102025498220863580),(1284,131405465313438),(1285,1891580570220855349),(1286,12138371980050819596356),(1287,30528771542542451175194694),(1288,272377941951022987637919629350),(1289,30528992921487383668080676),(1290,292183471422314553749837234226),(1291,1753174),(1292,128658297356387),(1293,84),(1294,824256599485063327),(1295,77078245372386793534046367),(1296,1148555359705292983),(1297,250093510012824647008917037097),(1298,1531279404817907797),(1299,1531279405153484885),(1300,1531274456747122756),(1301,12581075813524593516569),(1302,14020088499305169035317),(1303,14020579443893771149404),(1304,564556275180358766082416378007),(1305,9187509976388265722025),(1306,115460902140262185182421086),(1307,136903694672025),(1308,112712828297396),(1309,139103322218668),(1311,96718788507646094452654121),(1312,72241619756725139905167512),(1313,1053965466496483421),(1314,130307833233565),(1315,125733007899172368481189929),(1316,4746648405947485753995376602808361),(1317,139652339515511),(1319,115459500142646900101660782),(1320,3121521),(1321,4722929493303454466108),(1322,563010433809129513),(1323,115461713968143711800909948),(1324,126452360929364),(1325,529896371968783698214997606470),(1326,128658162163796),(1327,93697322468299567371010086),(1328,3121495),(1329,1711436585058705461),(1330,126034501646459158531842116),(1331,12618144968447101689926),(1332,54504919575507741254794359340167012356),(1333,1148555359034204350),(1334,38690312232141494225092663),(1335,316951037805743656935755333673),(1336,792320314347832162433349623833),(1337,1585337444088905815),(1338,9224430507026988785826),(1339,106394770294012396836978780),(1340,1071983718196175011),(1342,1008928922883293336),(1343,940910600817636908125599350869),(1344,107603032048849271606771766),(1345,38690238400111058620964912),(1346,1148540514955976878),(1348,139653010866271),(1349,9187446928192639074328),(1350,762594035856640976868962516996),(1351,35186586877958),(1352,376372462254893163423398895669),(1353,1387139475112828969),(1354,12101501009900396159001),(1355,9187505475531980849176),(1356,38689426693848164834402389),(1357,2031632),(1358,248),(1359,4722830389369419259945),(1360,1387139475112869893),(1361,1026943874704900191),(1362,123159664386132),(1363,1008923976355536948),(1364,554662426678488025538321612936),(1365,136903694753945),(1366,1878065922376876085),(1367,1376296),(1368,136354475982943),(1369,10921224623563372568584),(1371,1474612),(1372,432363707780169734),(1373,1144039664039944292),(1374,139652338999380),(1375,15034138713),(1376,485941499038807354403889826745294356791300),(1377,93694961032856553415655449),(1378,948300760072697460948850106453),(1379,1053967671492370518),(1380,18589204484),(1381,1585337444088922197),(1382,1053947874444697664),(1383,51678302170479572729160018755043139606),(1384,1867876),(1386,973113960970563035042932719620),(1387,1121501867177443392),(1388,33249260510085932907159634),(1389,1144042963514286180),(1390,1035933475935215680),(1391,2080894),(1392,765114950156139471863286145049),(1394,136903694557337),(1395,15532689993650257150002),(1396,12544222867670566584340),(1397,1603340847750488100),(1398,1139548160517734604),(1399,628938223096709281948654305302),(1400,15033114711),(1401,13023797676791180894233),(1402,571692156758394550364021927334929477189636),(1403,136903627448473),(1404,2596462901704283071225881262948417),(1405,4722821399764162748496),(1406,41875225656868812645460928837829967937),(1407,7932955736241769693337),(1408,96718788228421268288241705),(1409,12987084341976450662477),(1410,8191327264458147291289),(1411,126450682921004),(1412,77078356174457222830153920),(1413,102762273749971679968665625),(1414,881443836595145818845928038420),(1415,12987084341976450695193),(1416,51176819439514443145680342389025193988),(1417,136904298913976),(1418,9187532497130147725336),(1419,15348267583411273302101),(1420,756675114666090549),(1421,1144042963245850720),(1422,1333096278779002897),(1423,140202833862830),(1424,571995401465880107155968999574),(1425,136903627563161),(1426,35667296630268925854498852),(1427,8302034751047656005783),(1428,7121289990348446433440),(1429,8707894651364081942692),(1430,11544125607),(1431,1121520016703365301),(1432,15532572889063621042201),(1433,12101519024300046729224),(1434,1144042960293060660),(1435,1035926878865449012),(1436,1053967669210669108),(1437,1835104),(1438,15033409629),(1439,3136257265095241940996),(1440,93696436785893249061896230),(1441,2393566998798442753975027784630297),(1442,1572928),(1443,38388006850642804872822837),(1444,1544783055397879816),(1445,131403519197352),(1446,316950432568012046783952322613),(1447,3948067147619131342889),(1448,13577380167729392492585),(1449,316950432383391463865967853588),(1450,93090424327064095132295193),(1451,3121463),(1452,4612082381927599218713),(1453,12618036865013211652121),(1454,140203706269907),(1455,136904298733721),(1456,68010268698602296349024441),(1457,58337607600934473182716053),(1458,15680308983885810114601),(1459,4021845113413562318852),(1460,490947885794377732),(1461,21270183501183478756628970821187444768),(1462,767592345487589822659620749368),(1463,5111721881942067518111662128201793),(1464,1711438235534401581),(1466,117279824604644526690271236),(1467,108505445994246182942326806),(1468,9408960980014240940182),(1469,30226244885681620356562948),(1470,4612176934977100890116),(1472,812187196989080740096536551449),(1473,108211478923908318839423063),(1474,1711438235534270541),(1475,616566079173800131769123848354),(1476,4722929492200452956180),(1477,106692057264824239180267542),(1478,19607897928538539447156311339269521416),(1479,75264081852679509943681176),(1480,107603696158682811615428676),(1481,4624840054214150990941692652855361),(1482,13134536690777977167913),(1483,15385116041060580737074),(1484,12618104419557713788935),(1486,7969682573058819293217),(1487,10921499411318416277521),(1488,202318730346513),(1489,10921499343140977713159),(1490,37782326356634788665139241),(1492,13577380159482183032873),(1493,1531292598688981012),(1494,1884262),(1495,1490998),(1496,1711438235534270524),(1497,69218530291297490912559260),(1498,12617996332616766644249),(1499,38884543795994793832076711401613672504),(1500,3121473),(1501,4612181473764389068841),(1502,1076486766054400162),(1503,4686036009554216190017),(1504,69520023853916902279889046),(1505,76775054497614274967363687),(1507,12618536781614682906631),(1508,17046683731),(1509,14020102025496744173621),(1512,1540300897455366166),(1513,42374274431837880764311907532318474325),(1515,9408807852129016660127),(1516,4021732515176540848132),(1517,140203505017022),(1518,30528181035036517274271748),(1519,1008927823371681944),(1520,1130506872912519316),(1521,9334921801040624099485),(1522,1896084169512755236),(1523,14093889002893308969047),(1524,950360688592978072),(1525,623991301299465635943871905845),(1526,623991301299465635944677572660),(1527,1053968768722395188),(1528,4746613739996767375303257090572340),(1529,1148557008704118959),(1530,1148555359034024095),(1531,15533194461137402052628),(1532,1139541013625012405),(1533,1148554809278390451),(1534,3948067154218348855321),(1535,117279824604644527160033284),(1536,8744815162757190426802),(1537,11806479192865420795952),(1538,107212853936277),(1539,1630363545429123146),(1540,130870942632534542473691184),(1541,115759369887351677789863984),(1543,12987503193784427724887),(1544,9372081023009689092150),(1545,4722929488354981150788),(1546,4722861937659306844245),(1547,563008784206405717),(1548,1711438235534458965),(1549,14020102025498220830805),(1550,1603350194002108452),(1551,6789217068525211025559),(1552,6490925728340772410050774902964256),(1553,64987548177061670326337688),(1554,1121500773102297111),(1555,1148555358832697527),(1556,12544200349672429731917),(1557,12544348968460132958285),(1558,26307256336),(1560,103371569976950531444891703),(1561,1121500773102297254),(1562,3726679203734593282073),(1564,1927605518277951541),(1565,14020102025498287898689),(1566,11437801045707048001543),(1567,6789217068525412442264),(1568,855785096552456355),(1569,3813548622129218283724056069578834),(1570,32644723678175640747941929),(1571,76775054497614274967363639),(1572,1711438235534458933),(1573,114852565035850291229499445),(1574,1441220604597821481),(1575,11363577188362450542617),(1576,14020097521898660569180),(1577,11437512781245968597014),(1578,69520023853918551547347096),(1579,968374537346662553),(1580,116012302827723),(1581,8458081755155130084366599755710468),(1582,10920765252002864463897),(1583,11363757335096324431908),(1584,573066081850885116258075160963170582077448),(1585,1031425481885638808),(1586,480520577399077341537780247198880158621778),(1587,140203505017057),(1588,37782141979267693183123481),(1589,4764860420),(1590,3726584599003481112582),(1591,4612181469916098428976),(1592,1148555358832746647),(1593,1076488969238724799),(1594,6247546716616676226088411494522930),(1595,9408965506706431131806),(1596,140203504885967),(1597,140203504623791),(1598,89462908980436261364891652),(1599,419270084086339487682713617178362053623861),(1601,819747495520706613),(1602,12080275508),(1603,12987084341975980875856),(1604,12215287859),(1605,3984960646214394241109),(1606,4686036009554216321089),(1607,314472437348890322047164989490),(1608,9187491980683735875782),(1609,1715922041469313092),(1610,864790093024976948),(1611,1715936335791538231),(1612,77078208519436540722208918),(1613,4722929488354578456661),(1614,14056833363716747206724),(1615,4722929468561355636781),(1617,864779649745617045),(1618,963877533245440151),(1619,115460902284394965444321342),(1620,76775276056726831719489630),(1621,626473226929642833751368442024),(1622,13825851550),(1623,103371644088248671415205970),(1624,819742003801809045),(1625,1715941834155196496),(1626,3948058148668227002393),(1628,1013431976446247072),(1629,70730646769477209910034482),(1630,140204511314015),(1631,9335178500721624850580),(1632,188023401357399),(1634,4665518774182414040760486934003794),(1635,11806353092076256960537),(1636,4612167959116612280361),(1637,1148557008301646014),(1638,2596309380213084979247301951619108),(1639,112163139592373),(1640,1148555359906439327),(1642,76773947729005798654902398),(1643,9408807858725817925782),(1644,1148557008704299201),(1645,9408879910273146044591),(1646,1026913085091496093),(1647,631419243692949443141791310002),(1648,4612122903329531953177),(1649,631421359645206690014715691158),(1652,128657693196491),(1655,9408915964910835785879),(1656,129662016957052695440130080),(1658,1148557009174143183),(1659,89464310932993562019962888),(1660,841868748213638504633485402194),(1661,9408979025751919263937),(1662,14056995480657270841385),(1663,13134617768217264169001),(1664,13020618931),(1665,1148540514955804839),(1666,860287595661549730),(1667,9224444023324234539178),(1668,67102467394089429211332672),(1670,1022418282630906004),(1671,138552223965364),(1672,4353913542086423511090),(1673,114856217869496299065016384),(1674,126458199982199),(1675,123159664853081),(1676,123158188269693),(1677,8412724221584354345055),(1678,139653413519479),(1679,1008911878305325140),(1680,569507430837651946925357785138),(1681,1126026914798387363),(1682,6247546716617266756074955438727218),(1683,77078245426438236339355838),(1684,7121289989799294681252),(1685,128658296299604),(1686,65288783471741156182868104),(1687,9224444020573777477795),(1688,13208922725547043618868),(1690,126456052047991),(1691,9224435015574619676847),(1692,138554170441837),(1693,1026926279431847985),(1694,623992510446745258648289640542),(1695,139653413257335),(1696,8412580087704446599229),(1697,139654889734273),(1698,1603410125507002464),(1699,139654889996417),(1700,138553499058305),(1701,9372081025208712691838),(1702,1531277205324603417),(1703,1612347497383387177),(1704,4058747620860099223637),(1705,864790093159702580),(1706,68915892985504563731906708),(1707,6896474882491059329170697871720485),(1708,113812339941558),(1709,76776087740468983824908412),(1710,13208922725547043717184),(1711,1144042956669296749),(1712,77078356106902678596665534),(1713,4612181473216445292585),(1714,963877534856102039),(1715,139650862686333),(1716,38884543682078315213345253930234716210),(1717,76776087515282402702229622),(1718,139652339056729),(1719,14020579408709197504572),(1720,8781704146756165746787),(1721,14020552422296006926428),(1722,105565196886077),(1723,481941790480850985),(1724,138555109671041),(1725,123158188269652),(1726,68010268680583499793031353),(1727,1148555358832681135),(1728,13209003792540433563772),(1729,995395035397914781),(1731,9371756729744946544724),(1732,138552827412563),(1734,139653010686081),(1735,11474311698749485031449),(1736,37782916841618872312700969),(1737,1053942376752324662),(1738,1135043460573167745),(1739,9187347846801680384148),(1740,128658296529007),(1741,1026926280371372095),(1742,1053947874444656703),(1743,1135007170179334207),(1744,13020602547),(1745,6715371503096636547109),(1746,100064081641535),(1747,623976792123306653075123109953),(1748,292186493995163043351182737458),(1749,579424855053293206365541318712),(1750,9372081023009689354326),(1751,1711438235534401589),(1752,115460902095196502027583582),(1753,3894673292765732831966027762376745),(1754,9224435015574619766949),(1755,114857251058353993694576742),(1756,105565330767935),(1757,106663500767381),(1758,68916667681185716700332085),(1759,108207494967686874723516454),(1760,846820506820866178788146954294),(1761,767592345487634866357978972216),(1762,1387207645035118597),(1763,792339659780775504420849483836),(1764,579425457818976410823773536280),(1765,6937163505070396479972924734455863),(1766,6937153601551189208745129422815314),(1767,70728802031997456825106538),(1768,13577380167729393000496),(1769,569517404844670723730265407652),(1770,115460902140232498301288542),(1771,14020390286112351821916),(1772,14093889002893308911681),(1774,71637525813309103200968857),(1775,1121520015226871961),(1776,628949710769975966388443938942),(1777,579425458704555281634552528956),(1779,1445711010085642281),(1780,792339660297356396076405801013),(1781,9372081019707932868726),(1782,1144039657127600228),(1783,8523251547150365376687),(1784,5637767212),(1785,8486367065098930667583),(1786,1144052852139614315),(1790,107601113317208394874396723),(1791,1040455773703495846),(1792,4746613740603038102058592031440949),(1793,103371053594218906209919028),(1794,945855105870118013699806232670),(1795,810740298682105893),(1796,4722938498852972142677),(1797,125354526933081),(1798,117657945448533),(1799,2596462901704504288019784277573670),(1801,1026943869000851556),(1802,76775054497614274967363671),(1803,9187347846801680384164),(1804,15827882929327721644119),(1805,1053965470992965738),(1806,1612349146651205719),(1807,819747498071064615),(1808,15033073745),(1809,886435798775245876927977603158),(1811,616563055457095872614973587604),(1812,125909316329618),(1813,314469112544631961486801649734),(1814,1148555359705374913),(1815,316951038064047618514278383678),(1816,945855710333027821014393733214),(1817,693273020323384008928659669000),(1818,1148531167630713006),(1819,93700237531319549295919200),(1820,11806492703664705568785),(1821,15237542086271746850866),(1822,1477298332434628625),(1823,12987084341976316444689),(1824,123157382692915),(1825,117659824472115),(1826,180326685671441),(1827,89620667891861),(1828,12544457057050414473301),(1829,1860051523867394101),(1830,250093509127277334933721751588),(1831,13023973326523772608534),(1832,911194597273169867031729274945),(1836,1148555359906357423),(1837,1148557008570163393),(1838,103371644106263070327423064),(1839,1477307135976734737),(1840,1878065922376876087),(1841,42374274431836973959275734919523246254),(1842,1031449121855570101),(1843,1032464964420853876796971597828),(1844,131407344877727),(1847,1396163717603188761),(1849,1035945569489346646),(1850,1031424932129874068),(1851,7139987604130703679959142712983640),(1852,6288126397753543026389018359554098),(1853,495452590436966450),(1854,4353913543185935155253),(1855,4612181473766201106473),(1856,35667370426252420283252786),(1857,878301993499820183),(1858,106663836426386),(1859,10201276503),(1860,136904298651801),(1861,215427259018350417844965285913),(1862,123153960378452),(1863,819738698890780713),(1864,4722929493303454564432),(1865,208915598770241),(1866,564559297605601783394453438615),(1867,9187509996729230663833),(1868,61149599527981423129085342779215544423),(1869,1144052852139614311),(1870,68915413302575513063047268),(1871,35667296630268926056087602),(1873,4746653364356808875020817831280696),(1874,4058747620859629420594),(1875,292183471348527576355487383602),(1876,14130777970944869048345),(1878,128650310377556),(1880,75264118597542821405950104),(1881,1053967669210751028),(1882,1008911881727909940),(1883,1035951072483483750),(1884,69521647307008072653439028),(1885,4624944051454796070051438475780160),(1886,1026943873228742756),(1887,841868142570010942825430515765),(1888,38690238368603455831605333),(1889,68915413302575512928550968),(1890,864790094702649399),(1891,4340881364376092896533059973038120),(1892,76776087740475581834526846),(1893,38689574294826200968470613),(1895,11474406299083423137830),(1896,579424855422282109042209497152),(1897,11437945201585510613076),(1899,8486502191235264503958),(1900,11806492703664571351057),(1901,1724935288440676437),(1902,1121500773102297127),(1903,14056995498251604688981),(1904,28413003779759010407178265),(1905,564565342529852251021092044888),(1906,7464243680042910823424871488339972),(1907,1042416243725203791565267255382),(1910,1053967669344968758),(1911,810740296265965623),(1912,579423645315762800498437824606),(1913,75264118597542821405851685),(1914,70729244560186695968530496),(1915,12618608897491292913758),(1916,864791194214498361),(1917,93095553116461563034468402),(1918,93700163600222567883661412),(1919,10201342041),(1920,693273021504043199034315448328),(1921,93701049043938105942311015),(1923,11363577185613537116185),(1924,128649974612012),(1925,14130701413049067528233),(1926,9372081023009689075764),(1927,5111736737222538942674960648912961),(1929,8486529178192841777176),(1930,1121522766355112089),(1931,15827882929327721644057),(1932,1139548160047980725),(1933,864791192671346742),(1935,21270224090765416260302434594978152489),(1938,8302034751047723442336),(1939,136904298635417),(1940,70730573171665296513941568),(1941,128651384184916),(1942,76775202071566866254381138),(1943,1026920782679015475),(1944,762639980055881761603715891260),(1945,75264155680204696317477071),(1946,767591741024680021946532659262),(1947,940903345712967485400820850780),(1948,792349332072848207782563446844),(1949,14056995504297978896425),(1950,68914970508643105350778945),(1951,68915856024446474218356820),(1952,4746613724281617285635152538206293),(1953,8486511185784699068518),(1954,4783816135108381863228058268623947396704026632),(1955,316945899317567437954806636585),(1956,911193388347350252402487459905),(1957,38690238328053464515911700),(1960,75566313280557171493740712),(1961,111229440356598216869183529),(1962,1135033562014990397),(1963,554662729721599675036375105684),(1964,108207273579730894349721696),(1965,1135035764259651683),(1966,1612415124798005332),(1967,9408961000904961990831),(1968,264949696994119442450107220009),(1969,68915487143616992319643702),(1970,564565342160782237368689770520),(1971,1607844447109259312),(1972,264949697252400898673937408025),(1973,3894673304855913270728316775186472),(1974,13135108706756538835008),(1975,125359358738501),(1976,13135135748151216611392),(1977,911193389232974122921294086241),(1978,67704568827912537238110292),(1980,1148555359436914863),(1981,5172635970095052899205394250006581),(1982,53171716217530037204976791273106178054),(1983,623997044066219295402917249074),(1984,4746648398692012365916739593740353),(1985,38884543795994793832148807479766548542),(1986,139653278580805),(1987,22971951976617763598893060),(1988,1148549312391209154),(1989,1139548160517742773),(1990,1139548160517480629),(1991,139646433239133),(1992,1720444884563640385),(1993,1076484020496883872),(1994,76473782476093027010584736),(1995,1531277205526192148),(1996,9187518950598547259445),(1997,8458220421972238041895425263968338),(1998,68915560935102388437794837),(1999,123155503587413),(2000,16913268829),(2001,125359358771293),(2002,945862965290087209575113293918),(2004,338959124852684889886179035957594352689234),(2006,4722830406963753050197),(2007,534855083523314641897801269384),(2008,841850007206747510061557784616),(2009,767599598230850770643840335927),(2010,138551350763584),(2011,32644723813299024745349140),(2012,316951038064047618514278326334),(2013,1135032458745126981),(2014,102767992853125728721059860),(2015,1753171),(2016,41875306786507831715052429741795196998),(2017,314465182982266348834113527833),(2018,41875225656872439939500677579210948664),(2019,9187325326054764462228),(2021,576530578204712985),(2022,68010268680583499725652120),(2023,12987084358469326438485),(2024,140203706376414),(2025,38386083223296327902744487073223475351),(2026,4353918048985860972599),(2027,29319587324378007657021465),(2028,1139548160517382317),(2029,1148555359034204335),(2030,106390194929469983778414617),(2031,208915598712929),(2032,1139540463868977333),(2034,77078356174456670926577832),(2035,1139540462862344373),(2036,21270224090765416260302434044886720537),(2037,13135135748150545522742),(2038,4722821399764632567893),(2039,4722821399764632510489),(2040,576516284150898773),(2042,1148555357826056374),(2043,8539459001830422094901792951910450),(2044,1148531167496429742),(2046,140203706376382),(2047,68726859595873),(2048,140202699579566),(2049,819750800968704165),(2050,1148548761964437694),(2051,117659958689843),(2052,93700237387198861648117847),(2053,4624919286004549640364786031698002),(2054,9408852871077692203032),(2055,7121289990348245082272),(2056,38689684948264096920772649),(2057,1144039664710877279),(2058,123153825914964),(2059,16644243545),(2061,38690238400128653357367370),(2062,6896328776850893636544522459594756),(2063,841837008782066208752311255044),(2065,1585320401322909721),(2066,106394844080988689930092569),(2068,111528129662833258088038480),(2069,1148555359436857534),(2070,9408965499558330638510),(2073,569521331565818863680815333461),(2074,103371644043193983443836980),(2075,14093889002893308911703),(2076,4665508870662099523490423442677824),(2078,8264573732370501386244),(2079,38387453538401382226706473),(2080,1035945570563047519),(2081,70730425120284965035835442),(2082,9408708775685859311775),(2083,1148557009979555999),(2084,58035080853971410025447465),(2085,98967321206824),(2086,38883610691250450953437071153358889042),(2087,68916667735237712751018066),(2088,83564494372868),(2089,55012766377020469948334134),(2090,569521333927353424920846172242),(2091,846820508001791069176585666600),(2092,126039150807004854073573426),(2093,139650191228991),(2094,10201227288),(2095,11274969128),(2096,15301640275),(2097,15435874387),(2099,9335178530961281777844),(2100,4340881344729055872265393944207385),(2101,1035953272983052388),(2102,77078245430942385722540224),(2104,1661893140263092274),(2106,8486511185788121841766),(2107,139104932946149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c41f889d1299 0x21fc0bd8845005a 0x1e747c78d4d0d0e 0x206c3db874b0ee6) (w 0xd7c77f817d0002 0x39042f24001828a 0x20ac1b9844d0d02 0x1062016c80f1ede)) (q (w 0x8440998aad0d7e 0x114411d88b50716 0x128c83b882f0c36 0x15241af8d47005a) (w 0x1f643d580770022 0x20d42a6880f1f3e 0x4609e8001028a 0x40a28bc31069))) (q (q (w 0xb2008c011027a 0xd7c2a680110946 0x1eac03b8145106a 0x44078f9f0fb2) (w 0x127c4154011827a 0x20b425087c3114a 0x1eac40787d90022 0x61af813d0002)) (q (w 0x2008c4db10ad 0x1c9437e402d8a46 0x4f6112869b04e2 0x1ffa0a2c90f0001) (w 0x169c666417b84c6 0x20d20bec1bd0522 0x113c417817d059a 0x20ac08c817b1c9a)))) (q (q (q (w 0x6c43f682251ede 0x9043ec849f0ffe 0x20b400087c3028a 0x2ec65c4145805a) (w 0x226c64c890302f7 0xefc2a0817d880e 0xda41208fae87f3 0xa2c2cc4419877e)) (q (w 0x130c4228ba5080e 0x150440988031086 0x214409e820688a7 0x86c22983f91016) (w 0x4616d8010840f 0x350c229c5510099 0x81e00082070af6 0x8941fc89fd1749))) (q (q (w 0x1f9c3fb87f107c6 0x18c20c82070fd2 0x183437e42078002 0x1f3c5d885510522) (w 0x320c1fc8271012a 0x1de43e387cd037a 0x1eec3ab87bd0f7e 0x10640518379040e)) (q (w 0x3df2103c00100c6 0x375c14887030b9e 0x1d643be87d10fca 0x5f43ea83e30fa6) (w 0x1f8c10f8d530362 0x1f443e987dd0f72 0xefc0518541040e 0x18c20c8145005a))))) (q (q (q (q (w 0x3ecc088417d8002 0x245432981690c7a 0x1f7c09d82611302 0xb6c2a885a70ef6) (w 0x6c43ed81310fca 0x1f743dc849f1612 0x15242a287d30faa 0x85c031841912ea)) (q (w 0x4c600083bf0ab6 0x46413189fd1999 0x6c40de8453107e 0x211469a804c82d3) (w 0x11ca0b4c169093e 0x18cc43f8b9516ce 0x3e1441f811918fe 0x1dcc3ce8263093e))) (q (q (w 0x169c422881b0e96 0x85c031841902d2 0x4c400083bf0ab6 0x2c2416584a482d3) (w 0x9845b48c44840f 0xb6c3a288050276 0x1fec4058ad70aa2 0x5a4396875d0f06)) (q (w 0x4c40de820706be 0x1f3c04a845282d3 0x81c09881690f8e 0x32241308ccc8263) (w 0x1dec3f9813b13fa 0x3c6c3f782db0232 0x1fc43fc81b1093e 0x1fa43f387d10f76)))) (q (q (q (w 0x85c03184190262 0x81c00083bf0ab6 0x2b94016814502fa 0x3782016c001077e) (w 0x1722098c04d03de 0x1ee43f28b370522 0x5162aa84830fa6 0x15542418d430262)) (q (w 0x5a605d83a08263 0x101c63c8f891972 0x3e4c1a4816882fb 0x16642ca817d18e6) (w 0x156c10b8131080e 0xefc1b3854115ca 0x3082098c4830002 0x20ac30184a301d6))) (q (q (w 0x1ad42e789f510ea 0x27a413886fd0e06 0x35247d088330432 0x1d9c40787d90ffe) (w 0x405181310e6e 0x14044d040eb805a 0x4ac25241318aaa 0x120c3ec861b0257)) (q (w 0x169c026416983de 0x2012165c55502fb 0x5121d0c7bd169e 0x1dc41d085a70596) (w 0x156c09582171912 0xefc1af8169040e 0x7bc01684830002 0x41df8ae501d6)))))) (q (q (q (q (q (w 0xa2c53589fc81d7 0x15043fb83e3174a 0x1f9c3e882250fd2 0x81c24d8f1482d3) (w 0x10643f687bb02d2 0x40758af700c6 0x18a016c02d0906 0x15241208419124e)) (q (w 0xb2075c00112ea 0x2e72016c0010a46 0x1a9c1b8843500ea 0x16c47a341698d0e) (w 0x1f4c0de83a0840f 0x1ee45a787de8597 0x18f452f816887f3 0x277a0b4c6d913c6))) (q (q (w 0x10660d884cb1ece 0x1f9441f87450f9d 0x414c3f744979096 0x12f629985510937) (w 0x3442279c5a5101d 0x20ba285c83f1f0a 0x1f6441587c30e8a 0x704285453d8b4a)) (q (w 0x292c4258fbf0ff2 0x207470488228a17 0x36c5ef4563903e 0x22a2c3c2c7057e) (w 0x7224bc4970a7a 0x293a00ec2810ab2 0xff43f5453d9172 0x89c3f345c98fda)))) (q (q (q (w 0x175676287a30fa2 0x2882301c3db10e5 0xe64174467d8ac2 0xeec05540338066) (w 0x7240e586008733 0x2c14071803105c6 0x7261df885505e2 0xc2019c3f70065)) (q (w 0xcc07181c90a8e 0xefc582885505e2 0x1a0c4ba40318482 0x90404b80310a92) (w 0x131c0848b868063 0x15842838007025e 0x319c836403388ba 0x46459241098aba))) (q (q (w 0x102c04141c9837a 0x241a0e5c4430892 0x34b2171c4031db6 0x90403184770202) (w 0x30ac3a34477812e 0x28b412e86fd0d0a 0xf8c1b18271037a 0x10b212ec21f0766)) (q (w 0x66c0c5460181d2 0x8440868bc08337 0x704707410d8a8e 0x206c82d87e91026) (w 0x35ac2a788268d07 0x15443fb46ed90a2 0x2e22379c8511ad6 0x1f3c3f2822900ee))))) (q (q (q (q (w 0x344a38fc81b0f6e 0x267c52b47258e62 0xb02398c8431e06 0x1f1a0cdc2c70336) (w 0x173c28087f1189a 0x159c717870315ba 0x1dee26188128ecb 0x1a0e69f8e1f0d05)) (q (w 0x1cc43b2877b07c6 0x350c4fe8de11a7e 0x20ee10b8245046a 0x1fdc0e08e9b1fd1) (w 0x210c3e687b51b3e 0x300242bcd3f10a2 0x13a426484a31076 0x21b65448ca89077))) (q (q (w 0x1f0a439c3ff0f55 0x3e7c5d5487d87fe 0x11f45b181ec9137 0x914276894f0946) (w 0x1a0a44ec4eb199e 0x1dec74b83e31df2 0x378439887651f42 0x22746a189fd0946)) (q (w 0x132441d81c31a7e 0x3b82341c4e9129e 0xa443fe483b8762 0x300244ec4030fd6) (w 0x92c60048a9846a 0x36dc2b38f029207 0x1a0434288650dfa 0x80c3f349159f42)))) (q (q (q (w 0x200c3fe87a50f7a 0x165c2878b1e8407 0x44248fc5610b32 0x3a6480441118246) (w 0x1bfc31e89e31b86 0x345c7e285670dfa 0x4444ba8fa11a92 0x13ec28784bb02a2)) (q (w 0x15842a584e90992 0xb9c457411188ae 0x1a4471b8dc32012 0x3f142b386fd0c7a) (w 0x25d468a8fa11a2e 0x5c20a8c54b06be 0x165c2ca84c701c6 0x13246a4811102a2))) (q (q (w 0x152c7fa8c5909d2 0x44627584570ac2 0x72c06780cd03d5 0x360c10b82450222) (w 0x13ac23e8c010ab2 0x22a42518683129e 0x1fd43fe40cd9206 0x44641388210f82)) (q (w 0x20b43ff87f50f85 0x172408883fd1066 0x1eac770881c82a3 0x2a0a0b8c7ed0ffe) (w 0x2dbc37d84bb8362 0x1d743c182008feb 0x1fd440188090f4a 0x17ac3f342019a2a))))))) (q (q (q (q (q (q (w 0x34547b582010fee 0x1faa0a8c15102e2 0x540a881118222 0x3524116891506e2) (w 0x7d20a8cd171f42 0x3efc0a881718786 0x88c3f34151839e 0x80637d87a50f7a)) (q (w 0x265c37e84850cd9 0x3e7c1ab8fff006a 0x1ef41b185550e4a 0x20243d287fb0ffe) (w 0x29da116cfa11006 0x252c54186410d52 0x35247d08f9f0802 0x1e7a200c2010362))) (q (q (w 0x1f343e1828d19c2 0x8b46d384010bd7 0x8046a48fa110a6 0x3c0c1468d8e845b) (w 0x12ec42188330f6a 0x8b2200c2010bd6 0x1a0c2648151052a 0x13a406681c30376)) (q (w 0x32c0678ddc82a3 0x92c4a78081077e 0x33c2e980c08197 0x253c04085611bba) (w 0xfaa060c0cb0496 0x1a4471b8e5f178e 0x1bf4479863d13f6 0x40e2065cd150ace)))) (q (q (q (w 0x302116c7ff07fa 0x70c341815100c6 0x30625180cd038e 0x1a446e189512011) (w 0x3c3a0a8c2010c7a 0x13ec18e41c79d26 0x25442d683fb0b2a 0x370c8048b990e36)) (q (w 0x1a1431e869113c6 0x3c3c0e386fd0dfe 0x345410083a50406 0x54437e431d9f7e) (w 0x16b40884151838e 0x3c3c0a88e87038f 0xc7406c820307f6 0x2fec1458ff51f7e))) (q (q (w 0x128c7168f27123e 0x3340dd81c30182 0x13a426486830ac2 0xeec18e40c1929e) (w 0x38b427484c9171e 0x322448f828b0ac2 0x359418840cd8182 0x3540d084c70186)) (q (w 0x101c58f840d0b26 0xf0403180d90396 0x115c7fa80cd01ee 0x1584716894f09d6) (w 0xa8463b40cd923e 0x3340a8c56118f6 0x25446e640cd923e 0xd941d68a108343))))) (q (q (q (q (w 0x20cc41382e7026a 0xc4642187f70f9a 0x1ee218ecfff1039 0x3c3c40443eb9ea6) (w 0x207457e87fc898f 0x38dc1d687508b27 0x15b22e9c6910c7a 0x1d843da456d9aea)) (q (w 0x17ae42187cd1066 0x19b63e18bbb0ffd 0xdac44346838fb2 0x25644c887aa8df7) (w 0x1a1435485cf1e72 0x9c437e87010e06 0x1c9625989dd0ae2 0x1e943ff87610f79))) (q (q (w 0x164c83a85eb0e4a 0x35247d080c10992 0x19f455f84e9116a 0x8b43fd4593819a) (w 0x1d404380c6845b 0x1bf43488bf70ea2 0x25aa2f5c3fd12f2 0x18c2f5472594a2)) (q (w 0x24e407282b48bd7 0x89438180750b9e 0x159c138819f0362 0x67e3ec87c3101e) (w 0x1f1c3a8c3571e75 0x67c2f585530ace 0x67e6a48fa1045a 0x1ff44bc81b10e49)))) (q (q (q (w 0x67c2f5c81d0f82 0x3eb4413419f9a92 0x210c40c87f59066 0x2afc2c98241033e) (w 0x132445a8d490cfa 0x13a40668fa10182 0x210c7d68818833f 0x89413889b28b27)) (q (w 0x173c82b8f530362 0x1bfc381869113c6 0xe941fe89790dfa 0x164e7d085931f7e) (w 0x1a44145831f1ded 0x89427d86fd174a 0x20cc3e186830ace 0x3e8411685930fb2))) (q (q (w 0x17ac413431f9a92 0x65218fcd49063e 0xc7c003829901fa 0x13a426483c30482) (w 0x158406084ed09d6 0x1584510819f019a 0xdac087854a833f 0x32b44de8a75068a)) (q (w 0x3762b0800701ba 0x16542cc850d1c69 0x2062087c561000e 0x2453a431f9d1a) (w 0xa747ab8cad0142 0x3f459482c501a6 0x1c07a8251021e 0x32a050c3c30ac2)))))) (q (q (q (q (q (w 0x844b183030026 0x27b472f837b06ae 0x174c4f186a91c6e 0x1bfc380863d13f6) (w 0x178468a856d0dfa 0x13bc088822d17d6 0x2846a4891517da 0x210a009c3a51f42)) (q (w 0x115c00940218fea 0x13b44a784e90992 0x4e0cf80cd0182 0x35240ec840110a5) (w 0x4c1df82950966 0x13a406680c10992 0x2a141cd4013833e 0x1bf42b88e028143))) (q (q (w 0x40e434086851226 0x1fea010c0211452 0x2afc7d08021139e 0x200c64985708043) (w 0x32e42187dd1026 0x4463dd83571409 0x278c0888c5f07d5 0x25e437e86ff0c62)) (q (w 0x8b611687fc86f7 0x2afc7d080210195 0x32e08a83188043 0xff47d08a99139d) (w 0xdec06586228633 0x210c3c987dd0f8e 0xff401080190632 0x972010cfa1045a)))) (q (q (q (w 0x1f0439987890ec6 0x209c3f587d7101a 0x3e841168b3b0042 0x3e7c40740219a92) (w 0xaa445340cb9dfe 0x38fc1ab8963086a 0xc6c0888eef0aaa 0x18f44fd89e30d52)) (q (w 0x25e437e86ff0e02 0x1a140d6901c845b 0xd5c37e81690a5e 0x25e410d81350aaa) (w 0x1e0c39687bd0fce 0x8b43e987fb0eba 0x3d220b4c0a300c6 0x200c1ab8c4b14a2))) (q (q (w 0x2cec0b481ad8fba 0x2814214826e82d3 0x37147a98c3d0362 0x173c0888eef0aaa) (w 0x1c0c318863d13c6 0x4464bc86fd0dfe 0x8b212ec3630ff5 0xd8c40c880f0222)) (q (w 0x417482f8fa10146 0x4466a4836104ba 0x2e3c1bc83b302d1 0x38dc0d681110042) (w 0x1bf4318863d135e 0x13bc5f58d750ada 0x32247d08d4917da 0x684530856e8043))))) (q (q (q (q (w 0x165c27d8311063a 0x3efc55f8261056e 0x3f412883fb01ba 0x1c2ad810f052a) (w 0x132422b84a90042 0x3e842b080c109da 0x4c0cf84e9019a 0x1f1c4c088028027)) (q (w 0x140429e40218fe2 0x15a43b284c30dee 0x35d44fe8d3f1b0e 0x3366a18de10e62) (w 0x132427480c10026 0x6f410d8f1e81bb 0x5a669f8dea8223 0x37aa0cfcc891a41))) (q (q (w 0x94416080d30556 0x3044a784e901ea 0xa2c06e80131a7e 0x279c22241ad80c6) (w 0x14404181690892 0x110a0b4c0fd00aa 0x37ac0b28449067e 0x33c0b482c50ab2)) (q (w 0x36c20b2cd3f00ae 0x34fc42b871f11f6 0x8b62cf8d9e82d3 0x5a4116839710a1) (w 0x36422483fb07b2 0x156407e80550106 0x3e459482c3042e 0x34fc82d81651bd6)))) (q (q (q (w 0x33e440941658516 0x13a4264816482d3 0x304276894f09d6 0x5960d680dd0026) (w 0x22e4354842f1f49 0x22a0d6c6f70e02 0x13a46a38d3f0182 0x3a6c088422d8026)) (q (w 0x1f8c42187f70f9a 0x1f52088cd3f10a2 0x34fc0268b371f72 0x2d5c43d426f8222) (w 0xf8c0de821b0ace 0x1f943e787f91036 0x34fc088826f108a 0x407c12887b68223))) (q (q (w 0x15bc13082751652 0x21ec31d88bf11e6 0x206c1f181bd0436 0x1e743f287cf0ff2) (w 0x9be2cf87730e96 0xfec413802d1921 0x12442c582e50806 0x18fc31e86c30e16)) (q (w 0x6f410d813510f6 0x1f8c3fb87cd1d36 0x44419d826f10a2 0x1324116841d01f2) (w 0x13a406084ed129e 0x59406e80131a7e 0x145455c82b481bb 0x202c13882250362)))))))) (q (q (q (q (q (q (q (w 0x1e743b9841d116a 0x159c38185cf0f9e 0x2c143db411190a2 0x269c6a680eb07f6) (w 0x1aa4088883509ee 0x159c37e87010d0a 0x21441f187e5108a 0x44445a8d668223)) (q (w 0x8a41cb411190a2 0x21446a38e890f6e 0x21b20b2c7cf0fca 0x1dc3db83bf0782) (w 0x159c37e86851756 0xf8c08883a502ca 0x21443f28bc91036 0x13a400980c10992))) (q (q (w 0x2a4547411181ba 0x3bdc5e389cd035a 0xe941df8d1d1512 0x1bdc45c86fd0d22) (w 0x269a054cfa1146e 0x2a40b2c7ab10e6 0x3e842b387010d52 0x28c03b889a8153)) (q (w 0x159c37e86850152 0xedc30440a99f42 0x2f420d6c4c900ee 0x32441080870752) (w 0x9041e080f71382 0x1bf43488b190f5e 0x132405481ad1832 0x3742748013129e)))) (q (q (q (w 0x3041c480630222 0x8ec0ca40a98026 0x262429387d30356 0x38bc37f828b13c6) (w 0x1f541f18c190a9a 0x2a43ee8b370f72 0x13a406084eb0992 0x3046ad811101ba)) (q (w 0x262a054c4e90026 0x209c03b822915c2 0x1f8c3e688190f6a 0xeec59482610b3e) (w 0x22d474480f90476 0x2a46a38d430676 0x304276894f09d2 0x4e08880dd0026))) (q (q (w 0x4a054c1650f6d 0x13a442680138946 0xf6407284428183 0x35341b880b11062) (w 0x75c31a88d50bfa 0x89c03b8263037e 0x193c11487ca8163 0x24b414c884d1882)) (q (w 0x405c03b80b1100e 0xd7c3d988170fc2 0x318c0758073010e 0x1ce1c58975012e) (w 0x25d2058c4c513c9 0x1cc10880eb094e 0x2c4c08040dd8a92 0x3745f48063094e))))) (q (q (q (q (w 0x83c09f8e850532 0x25d41b380730422 0x8a039c54906d2 0xefc253814f005e) (w 0x335c681839d1642 0x25c62b82a1053e 0xbe0e1807315fe 0xca414380570889)) (q (w 0x70c09381e5078a 0x2f0473a8ca30946 0xe741d18b21067a 0x318c0e18073015e) (w 0x1efa02bc02f00a6 0x337c0a7409787c6 0x15c60f820b024e 0xbc63181c300e6))) (q (q (w 0xc107405780aa 0x70c0938141183e 0x37615081fa8007 0x32a088c22b0b6d) (w 0x1bf2093d0171626 0x39c115803518c2 0x1ecc426883111ea 0x166a09fc8070f96)) (q (w 0x374107809b1412 0x4fa02bc1c300ae 0x19646ca8fa10386 0x27dc2ae80ab058a) (w 0xfdc089838f1c52 0x336c0cc8dd3041e 0x340c18681fb0006 0x15c2038411081e)))) (q (q (q (w 0xe01781c300e6 0xbe4098ead1391 0x200a02bc3ef0f55 0x26e3e387af11fa) (w 0x27204fc009013d 0x2c04240098012 0x1be03780228017 0x8a038c0710045)) (q (w 0x153c5f340238132 0x2660e181d2810b 0x25ba04ec5b11751 0x16b438b40dd8aaa) (w 0x5062aa887a827f 0x40da050c3670141 0x169c53741658a9a 0x6666d08e94832b))) (q (q (w 0x3b2a0d6c55114d9 0x16b464f41d3889e 0x9be7208efa845b 0x2e9213ac21911e1) (w 0x13fc81f42a9844a 0xade2d78b6a856b 0x38aa088c5b10221 0x16c4808431188a2)) (q (w 0x8862d882208633 0x252219dc5a915f1 0x169c098433f8b62 0x6861bc81a08263) (w 0x5e21b4c2a71a49 0x16943894179965e 0x71e15381c686f7 0x224a1cbc59f1e81)))))) (q (q (q (q (q (w 0x36247e043c58952 0xfbe2d38db287d7 0x11da1fbc5b11385 0x16b47c044018062) (w 0x10462d88ee4881f 0xa221bec55506f9 0x174443342898b62 0xbde1db82f68853)) (q (w 0x11de24f83571059 0x20b2253c55d0b2d 0x20dc42188130da6 0x856179821489d3) (w 0x1662179c6310bad 0xb6c53244eb963e 0x13de1ec893c89db 0x145626f811715d5))) (q (q (w 0x3f7a29ec79910bd 0xff41f185ab014a 0x1a1416e836c814b 0xd8c2d281650e16) (w 0x33020b2c3ff07b6 0xb761ef83fd13aa 0xdea0a8c151123d 0xf6c2b6c54d07fe)) (q (w 0x10d44408b8a8ae3 0x31c07280cf010e 0x31e12589391552 0x31a067c3db1f59) (w 0x2472063c37100ea 0xefc20045938752 0x50429c89a88803 0x16de6d0854a8b53)))) (q (q (q (w 0x83445580df013d 0x174e115898e813f 0x8d40e18149013d 0x17ae1d98ec0813f) (w 0xb345ed829920d9 0x337c10281368c13 0x166a311c4071626 0x2a8c72e464f963e)) (q (w 0x18a416d867f0cb3 0xbbc68046839d4e 0x1da426b88388e27 0x82226bc7910e76) (w 0x117c24e42098a8e 0x82e4bb80230416 0x313a22fc54f14cd 0x1c5e2aa81bd11a6))) (q (q (w 0x316a38fc40912fd 0x1d0c42d473187c6 0x2123b2c76d0f2a 0x2aec74e47998e0a) (w 0x1ad467f47b38af6 0x153c37e87c10f97 0x1fd626d804d1892 0x326c1f6851510cd)) (q (w 0x1df43ac87270faa 0x1f5c3dc86fd0d6a 0x2dd21f6c7b30fea 0x1df41f687d50bbe) (w 0x1ecc3fa87270eb2 0x22d21f6c57b0dda 0x12cc51f46ed8776 0xc445a8d750fa6))))) (q (q (q (q (w 0x173c2bd8f0d0f72 0x85c2e047f58e06 0x22c20e855b005a 0x32243e885510526) (w 0x1f84479857b0fea 0x1f641f489868feb 0x1f841dd87d50116 0x1bf434287f5074a)) (q (w 0x1bc23f0c7db0af6 0x1c9c3f08b710bda 0x17b63ed877d0eb2 0x1f4c6a984bb0fa1) (w 0x249225dc29b053e 0x52e120814b042a 0xb6410acbdd1839 0x155c2f286c90d62))) (q (q (w 0x150c0a58c890fa2 0xd9425d874d0a7e 0x101c58f87d70a26 0x1f7c3be87590e4e) (w 0x3acc3ed855b042e 0x12843dc8c671672 0x93c03247e1893e 0x129478a80d91972)) (q (w 0x2d3c3f540d98ab6 0x69c2cd47f5a00e 0x1ff43fa8c330e72 0x1f04028805514aa) (w 0xf8c4a689330946 0x247c41184cd074a 0xeec20e880d1f7e 0x345480385e4900f)))) (q (q (q (w 0x69c4aa8c330d62 0x157478c84a71266 0x20842288807104e 0x208c4068fbf083a) (w 0x2552403c91f0776 0x127c4998ac71582 0xfec41384cd07c6 0x201c289859b094e)) (q (w 0x1ccc3c48fbf083a 0xeec411880d0ec6 0x1bd47d44807923e 0x21fc4aa4817874a) (w 0x24cc16d8a290d0e 0xe9420e83e3093e 0x20c61dd8823101a 0x1574275c74d09d5))) (q (q (w 0x247c1dd8831104e 0x234408a89468e9b 0x18cc46c86cf11fa 0x128c3fe87c10bae) (w 0x390c7db89330f02 0x1f5c13084c900ee 0x10dc40385770ae6 0x15742cc8e73163e)) (q (w 0x3efc1d2841d104e 0x20343b187330f12 0x208422883c10f52 0x247c1dd88230e9a) (w 0x2eac3428a0a909b 0x208c26683e300ee 0x8d4631814e90a7 0x201c3e087f51866))))))) (q (q (q (q (q (q (w 0x13f442987d70946 0x208c1e087a9074a 0x1d3441083e3102e 0x3efc48f880d109a) (w 0x322a3a6c41d0776 0x1f6c403c6f507c6 0x15ba426c32f0faa 0x20dc37a82db193a)) (q (w 0x20e437a8c8a90a7 0x9b426c856e90af 0xf8c45f88f3203e 0x28a435b886089b3) (w 0x3dfa35bc2db09a6 0x37ba430c5310a72 0x21844c987f70296 0xe941fd8b1f0b1a))) (q (q (w 0x1d3448f83bb1f7e 0x15743da85430a7e 0x8320a5c3c109d6 0x21b62ac88618932) (w 0x1fdc2ab81c11efd 0x15740a5859b10da 0xeec7df84eb0a86 0x1f720a5c74d123e)) (q (w 0x264c38e8a191e32 0x23643a3809a90db 0x175c423863305ae 0x128c40184b30f8e) (w 0x1dac50c88478f02 0x1ebc40987930e7e 0x21ee3ee81bf0782 0x1e4c39f876b108d)))) (q (q (q (w 0x6fc1e087af1026 0x3edc41b48478fba 0x1f7403b887b108e 0x132443687f11866) (w 0x69c2bb857304c2 0x16641fd8b1f086e 0x204c3d7855d094e 0x3efc1e083a51086)) (q (w 0x52c3a6891f0776 0x11ec1fa807090db 0x2fc2038c20d0426 0x39ea109c7df08a2) (w 0x156403843f588a2 0xa1451c86fb0626 0x15cc0db8c3313a6 0x3802038c55d0aee))) (q (q (w 0x3224109869908a2 0x18644868ee2836f 0xd0c34781b71e32 0x98426480710342) (w 0x6740d385770ae6 0x2c7c20584370876 0x129c2cc84fb07f6 0x3efc1e083a50aba)) (q (w 0x154c0a5891f0776 0x1fda038c74d10da 0x7041c187e3184a 0x2e5c173867f037e) (w 0x360442486bf0d8a 0x52c436855300e2 0x247c1dd8fbf074a 0x16b45d840718e9a))))) (q (q (q (q (w 0x1a4c47986c31aba 0x9841c0802f0d1e 0x166c0f383fb0e72 0x329402a81a71b76) (w 0x5740828391029e 0x70c47b8087183e 0xf041d28c33046a 0x159448f83bb1f7e)) (q (w 0x1d342a9848300e2 0x9b4271856e8297 0x20543d883e3203e 0x22fc3b687950e86) (w 0x1b0c42e868f11e6 0x407c3f441b78d26 0x5ac3d1877f0e52 0x13345cb84b70382))) (q (q (w 0xc4e36588bf08a2 0x10ee3d88b5b0fe5 0x10ec18986bf10b9 0x6841fd859b09f6) (w 0x154c0a581b71732 0x3efc1e083a50906 0x1c43a6891f0776 0xc4e24c864e8297)) (q (w 0x28c42cd849f1779 0xe040ae810507f6 0x70c47b8087183e 0x30b223dcc33046a) (w 0x1e4c3f885b310ea 0x3f237dcb990e7e 0x3cc16082c504ee 0x1f9c7ea8ad681fb)))) (q (q (q (w 0x32b407e89c9081e 0x247c27d85130a22 0x1c4266814b0aca 0x9de24f85590942) (w 0x1fa43f783e30d6d 0x166c1fd898d10db 0x11ec038849f04ee 0xf041dd8fbf0e9a)) (q (w 0x52c37d8277874a 0xeec7df874d08f6 0x32b237dc3a50782 0x914289851101fa) (w 0x39bc1fd88050b36 0x21043f984a11b96 0x11ec0a5891f0df6 0xf041dd8fbf0e9a))) (q (q (w 0x1eb207ec63b074a 0xf8c35b86fb893e 0x3f43d887af0f4e 0xf040a58071123e) (w 0x9dc37d40fd874a 0x9b42b742778782 0x204c3d7877b203e 0x9b62b2873f0f26)) (q (w 0x70434c844f04ed 0x9b41dd8fbf01fa 0xe945cc814b0782 0x22fc3a683bb1f7e) (w 0x1c426680fd11e6 0x1fa44aa82768df7 0x11ec0a586fb0fe2 0xf041dd8fbf0e9a)))))) (q (q (q (q (q (w 0x9de07e88e3074a 0x260c16d849f1071 0x11ee420881507c6 0xe9407e88bf04ee) (w 0x52c038874d123e 0x1a3c45f847a81fb 0x1d41308be084ef 0xf8c5d582450ade)) (q (w 0x1334749849f1eda 0x1bee24f881088f7 0x16d43f4447b88f6 0x255434c87fb0382) (w 0x238c23d8469089e 0x23cc2668e93117e 0xeec7df84eb0942 0x247c3a6814b04ee))) (q (q (w 0x3f434783a50782 0x1dac136447b80e2 0x23cc13b84cd08f6 0xe9407e868f117e) (w 0x1c43a6891f0782 0x1be42b740fd8296 0x79c39c82610136 0x1540d38dbb0b36)) (q (w 0x4141c8814f194a 0x23dc60f811302ba 0x345461982350386 0x15941e083bb0ef6) (w 0x41607e814b00e2 0x53e3fd849f1ee1 0x2a043f782db0fd1 0x3a4c0a7849f0b6a)))) (q (q (q (w 0x53e25088e311e6 0x128424f85b510d9 0x27c24f8a3084db 0x1fba13bc23511ee) (w 0x3b4c1f186b7093e 0x53c31d826d04ee 0x41427584a10a86 0xf041dd83a5099a)) (q (w 0x3f42ab8071123e 0x70c13b41058e9a 0x41442087f30942 0xeec0a580fd0aae) (w 0x3f63a6891f0782 0x1f7c3e4822916b1 0xc4a082c8150f62 0x13ac2a1820d19b6))) (q (q (w 0x2d643d6414b8ab2 0x53e1f186b70fb6 0x53c4088cc90fa9 0x1efc5ac879e84db) (w 0x9b613682778f72 0x3a3c3d082230fa1 0x25c35b87be8627 0x41413683130f8a)) (q (w 0xe940a5849f0942 0x3f4038891f0782 0x10ec17389be812f 0x6de27a814b836e) (w 0x9b673e8b590f61 0xe463d084d90d7d 0x1f7c69887270efa 0x1f52136c26d0eb2))))) (q (q (q (q (w 0x9b423dc8151cfa 0x9b627a855305ce 0x4141f184a310ad 0x154c17389bf08f6) (w 0xe443ea447b837e 0x1f7c69887270efa 0x1f1a1c8c47b0eb2 0x3d5411488530946)) (q (w 0x1f7440987af0ef6 0x3f404b826d0722 0xf041d280710aca 0x1d3448f83bb1f7e) (w 0x25e7ae881480e3 0x24344a980770f5d 0x3efc73040fd85b6 0x11b2136c68f0776))) (q (q (w 0xb9c70e82ff0a36 0x1b0c13687e905b6 0x1a3c34988e30cde 0x11341dd8d15074a) (w 0x322427b87f684db 0x1a644fa8feb1452 0xb6c22688e3117e 0x29c28d8fb688db)) (q (w 0x1afc17f83011c3a 0xb9c1c1846d0cd6 0x11343f487a305b6 0x13ec7e8843a814f) (w 0xfec35f8e1d10ba 0xf047df826d0342 0x70434c83a50776 0xe94226826d014e)))) (q (q (q (w 0xeec1e08fbf1a2a 0x1dec49e87dc814f 0x4164514886b07b2 0x1b22136c813117e) (w 0x43c0358a191a72 0x1f7411183fb0f8e 0x40244b981ff0342 0x704136863b0d1e)) (q (w 0x1ebc3f882db0112 0xf041d280a71026 0x3454038828b1f7e 0x38b440040a78776) (w 0x416432185611cde 0x7042d9868f0d2e 0x20dc3f787ad05ce 0x34547df83c1014e))) (q (q (w 0x128c10140a78776 0x128c3cf42039cde 0x190c10187a51296 0xf04716828b0d2e) (w 0x1c405383bb1f7e 0x16cc82842038ac2 0x296c2f082031732 0xf041d285611c5a)) (q (w 0x22fc1dd8d151f7e 0x128c3e4420385ce 0x22432181ff0446 0x114421d87b10d2e) (w 0x80c0e08d150d32 0xa2c1dd8fbf0782 0x80e5d680a700e2 0x136464483290fed))))))))) (q (q (q (q (q (q (q (q (w 0x1d6c394877f172e 0xf8c2d688f484db 0xbfc83b87f685ff 0x1fcc2b08e2d0fce) (w 0x1fa43d187f104da 0x3efc1e088f30406 0x80e05383bb1a2a 0x1e047fa907718e5)) (q (w 0x9b6038855d13ca 0x114427d8fd10fe5 0xb9c447848f0922 0xfec3bf87290fe2) (w 0x52c3da443b8342 0x804111810f0f5e 0x70468a8fbf03fa 0x1e7c5ad87c68297))) (q (q (w 0x10ec2518fbf0296 0x1afc0d083fb04da 0x29c101863b0d1e 0x3efc1e083a51a2a) (w 0x29e038828b0776 0x3ab20a5c85d1071 0x52e0a58e1d100e 0x52c409877b10a5)) (q (w 0x1afc6ae8d8104ce 0x3a4c7b887fa8297 0x2e42101c8f311c6 0x80c40c843b9f76) (w 0x52c69c8a1911c6 0xb9c1c1414b8946 0x12946318bc1010e 0x154c1c882350386)))) (q (q (q (w 0x1f1c1158b008707 0x99c2d683830f5e 0x194434786bf1aba 0x20143c184d88707) (w 0x178417f87a50eba 0xe0e1c188bf11e6 0x1f8c30a8ef318b9 0xb9c73e86c70362)) (q (w 0x21246c087cd0aa6 0xe0c42188090f6a 0xe940a58fbf005e 0xa6414583bb0782) (w 0x52e03880a702a2 0x34ac3ea81bf1cf5 0xd463e43839026 0x1e843e987270efa))) (q (q (w 0x1b1c0df904b0c2a 0xe4625988ad1d4a 0x51c3ee8263108d 0xf041dd8fbf1006) (w 0x52c2ae8cab0532 0x239a0a3c0a700e2 0x1a2444783210e8e 0x1f7c40282631d16)) (q (w 0x1e543a187b10f92 0xe4429c84510eda 0x32ac1c181470966 0xa641dd8fbf0782) (w 0x279427d855d02a2 0x29c14f8b1f0296 0x132c07e414780e2 0x6fc7528841106e))))) (q (q (q (q (w 0x3acc75c40fd9432 0xa141c183d901fa 0x51c251823f00b2 0x52c2ae89e509f6) (w 0xa640a8829f163e 0x3efc1e083a5014e 0x9a202cc0710776 0xdc41e483cd02d6)) (q (w 0x178c32d88d504be 0x98c2eb862d0c6a 0x1e243eb8e4300ee 0xef2053c7630e66) (w 0x208c053855d0652 0x1ea414c87fd02a2 0xa2c02c880d0782 0xe941dd8fbf00e2))) (q (q (w 0x1f047398d6281fb 0x209c1f188170946 0x5443fe882301fa 0x1c47df841d0532) (w 0xeec02c8821101a 0x55c0bb815881fb 0x18fc45f88d9203e 0x88c09a8b6d0c76)) (q (w 0x24cc25187c1006a 0x1e241d283e30d66 0x345441087630e66 0x19320a3d0070fd6) (w 0xca47c589330992 0x10740a388270aba 0x2034038828b1f7e 0x345441083c10f52)))) (q (q (q (w 0xeec02c80fd200e 0x52e46b8c38828f 0x208a134c44d05b6 0x1ff42b980a70182) (w 0x24cc1368781086e 0x1dc413855d04d2 0x51c3eb821d16b2 0x208407e8d150fd6)) (q (w 0x107402c880d0f52 0xeec7df83c1074a 0x127c02cc0710516 0x1ec42658f64814f) (w 0x3efc1e087ad201a 0x30602c8c670776 0x1d1a07ec55711f1 0x1f144ac8f0707c2))) (q (q (w 0x1cd440887910ed2 0x2ce422788bf03e6 0x36ac56180fd0c76 0x8743dc4147a09e) (w 0x30424d81470446 0x3efc1e083a50942 0x319c038828b0776 0x51e0538c8900b2)) (q (w 0x319c1dd8831104d 0x53c3d3426d80b2 0x25140a787d48723 0x2d643ed414f889e) (w 0x9dc1c8814f1022 0x3efc1978dab0dea 0x128425981d9093e 0x2c7c656851113ca)))))) (q (q (q (q (q (w 0x51c14c829f0542 0x1c41e083bb074a 0x348a0a3c05918ce 0x3374602414f838a) (w 0x152c3738be900de 0x6e467482d280df 0x15246d08327088a 0x2e1c2c7806e8373)) (q (w 0x7a40698e4680df 0x163c24e900303ca 0xeec0dc806f029e 0x51c2508c670782) (w 0x1442ac80a700b2 0x65a193c07101b6 0x99c2d68203148e 0x8045db8d3907d6))) (q (q (w 0x7ec289849c832f 0xc9a0fdcd590546 0xb946ac81fb081a 0x319c25080a7032e) (w 0x3efc038828b00b2 0x65e1d283bb0782 0x3edc7b289930fd1 0x165403a83fb1dc6)) (q (w 0xe942ac849308c2 0x14fc22584a11f7e 0xeec1e081970a8e 0x319c0a38d3904da) (w 0x10ea0cbc0a700b2 0x1bf417f82a39eb6 0x3ef4343868510fe 0x80c30b85d2864f)))) (q (q (q (w 0x20643d387bf006a 0x2022101cd39064e 0x20044028fb50d6e 0x1d409982030ff6) (w 0x27c51886e71156 0xe940cb82350386 0x319c1dd8fbf0782 0x1640a384a1014e)) (q (w 0x12740c487ee832f 0x794089900315d6 0xf8c060856f04c2 0x91414c8d3904da) (w 0x21bc2a1853f0a22 0xa6c58f829d195a 0x1a044898071032e 0x1a1437e868710fe))) (q (q (w 0x319c0a384a11f7a 0xeec7df83a500b2 0x1a1c43f82a3014e 0xeec7df83a51f7a) (w 0x62602c80a718ce 0x1a4457585b30fdd 0x15bc37e80c10d6a 0x111417283d907d6)) (q (w 0x44c8018359093a 0x7a413082b9199e 0xe940c4807503ce 0x12841dd8fbf0782) (w 0x29c6338d3904da 0x14440a382450532 0x32b443785430a7e 0x65c14d8b1f053a))))) (q (q (q (q (w 0x3f20c4c05900e2 0x204422781c10446 0x80e3d387e90f7e 0x65c14c8189102a) (w 0xeec7df83c104da 0x128463380710516 0x20320c4c0a700b2 0x3efc40a80050406)) (q (w 0x65e2ab8e9e800b 0xb6c1118acf1585 0x2240cb844f0f92 0x3e0a0cbc1c10aae) (w 0xf84636861911fa 0x235430a8a2907b2 0xb6c7f586b90d76 0x65c3bf875b0f76))) (q (q (w 0xf3428f8c06832f 0x18641308bb71302 0x28a418283d90aee 0x224446a825b0b9e) (w 0x88c35886b90d76 0x1f0416d803512aa 0x15740cb88230fd6 0x3efc1d280c1032f)) (q (w 0x15740028f8b0992 0x51c25080a70312 0x1c4145805918ce 0x398a060c3bb0782) (w 0x51c038829f046a 0x1ba101c189014e 0x3de443781b90ab2 0x263407282e507f6)))) (q (q (q (w 0x17f433f80b50b66 0x7fc07e86410896 0x7042ab80890446 0x1fbc3d687c5006a) (w 0x53c10180c11266 0x128405381890aba 0xa2c02c8c67028e 0xeec1e08fbf00e2)) (q (w 0x1e3a02cc41d074a 0x3fd47938071963e 0x1640fa80ab0aba 0x3061fd900a814f) (w 0x29c0d48fdb13ca 0x157402c80ab03ea 0x29e793881120c2 0x29c66580c10b31))) (q (q (w 0x7d42ae90611022 0x29e02c80ab1e4e 0x101c40f83b11dc5 0x3c9c3d681f507f6) (w 0x149a060c0590156 0x34ec2d68c4d13de 0x166c27d87c51002 0x7d448f86f50182)) (q (w 0x156c12480ab0fde 0x306053883d00b2 0x39bc3c78407103d 0x356462686530c7a) (w 0x2ac3f78f270f5a 0x3042ad82490f8a 0x20f402c81f51002 0x251c1e240a7814e))))))) (q (q (q (q (q (q (w 0x20e437a8a1909fa 0x16b439d87690f22 0x30641b8219045a 0x217c0b684e10c41) (w 0x179c32586fd04be 0x155410c822d0b5a 0x1bf45be885e828f 0x4740ea416d8b5a)) (q (w 0x41840a3816d0c62 0x20dc54f80c10952 0x3cbc39d87690f22 0x1f6c3f78219045a) (w 0x34ea060c5ad014e 0x319c37a8a830942 0x35042d68d9b0182 0x1f6c40087ef0432))) (q (q (w 0x29c79840c1814e 0xea46148746823b 0xa1440f83d91022 0x3bf441b8c671612) (w 0x75408e8ae50f8a 0x1da43c8805904c6 0x1fbc10c8f2f0e76 0x418405387db1002)) (q (w 0x1a14060883d0aba 0x3b8a08ec63d0c62 0x1e3c70583fb080e 0x15747fa80591e2a) (w 0x319c48f80c1107a 0x27940d489b4828f 0xf6457a83fb0b32 0x98c0a38839050a)))) (q (q (q (w 0x1e4402c8d9b1fea 0x20043ed873b0ed2 0x157483080a71e5e 0x30608e80c1107a) (w 0xfec40f8bfd106d 0x41842cc8a6b09d6 0x1eb406081511072 0x1bd452a87c4823b)) (q (w 0x15742ad883d047e 0x3040a8880100b2 0x28dc08e414789f6 0x4760608059028e) (w 0x156c3748c691021 0x129c41e81ef00b2 0x29c3ed80c1037e 0x166c203881f1002))) (q (q (w 0x3a24032411d823a 0x3e4c1a0844101a2 0xa846568b1f00b2 0x196060811d053e) (w 0x1f142d68cfd14c5 0x279441e855b047e 0xa2c14f8b1f00ca 0x3040a88839023a)) (q (w 0x29c3ed80591002 0x15bc5ab8f3480cb 0x2d8419e83d90736 0x9ac2ad8b5f1afa) (w 0x27945ae883d1a72 0xa2c05387db00b2 0x43c14e8cad0532 0x306032829b163e))))) (q (q (q (q (w 0x3047c982bb0ab5 0x16414d829d195a 0x2d3c3e240c180ca 0x207c12787ef06ca) (w 0x20dc2ad88b5037e 0xd2428885411922 0x154205864f0b32 0x19405387db00b2)) (q (w 0x476060891f1072 0x2e5c2b783cb0969 0x26a435f88f30d96 0x20e441b8a190aaa) (w 0x32e40798cac828f 0x135c13581470a26 0x1f6c2ae858d107a 0x13ec08e80c1123e))) (q (q (w 0x22d43f780a71e5e 0x1642ad824f0f8a 0x2ddc4d4414780ca 0x20dc50c8089026a) (w 0x29ac275881f1a2a 0x3cbc3f787c5028e 0x22d410b824f0f5a 0x29c02c855b16be)) (q (w 0x13ec060891f00ca 0x2a4c1f285c2828f 0x18d40b6c5bb0ade 0xd41d88f450e02) (w 0x1fbc3e280890aae 0xd9410b824f0f5a 0x135c2ad8b5f116a 0x101c41e826b103e)))) (q (q (q (w 0x4740a3859b094e 0x1f6c03280c1123e 0x1e443b4873b014e 0xec47a2406580b2) (w 0x3d6c3758635006a 0x29e0448d390392 0x30602c87e10fc5 0x3ec08ec13d1009)) (q (w 0x7248068f5b089e 0x7bc02c8365014e 0x319c0a980631a72 0x332441140a780ca) (w 0x155c05340fb904e 0x156c10b80c101f6 0x129c02a8051080e 0x19402c864f0b36))) (q (q (w 0x2d7c73c40a798ce 0x18b409f8865100a 0x7247ad844f0dd6 0x319c0328d3906ca) (w 0x4f6145855706f2 0xea437288c51451 0x1d1440a880505b6 0x1d4c14283d91f7e)) (q (w 0x4f42ae89e5163e 0xde40538c6700ca 0x24fc3ea413d8aae 0x19409e87df1d66) (w 0x1f4a09ec55718ce 0x3bbc189821b16be 0x4f60a981ef027a 0x3ccc3f184bb1959)))))) (q (q (q (q (q (w 0xb475980df13ca 0x10743eb8c99080e 0x3dea0a3cc6700b2 0xb42ca8f3302f6) (w 0x156c20e8c99080e 0x1d4c3fe417b80b2 0x33d4823873d195a 0x5ec41180fb0aba)) (q (w 0x248c0a380fb98ce 0x19402c80a7027a 0x155c49f40a783de 0xb6426a8866827b) (w 0xd942f286c90d62 0x7bc0bd87c10aae 0x132c3ab87790e46 0x319c25087c9089e))) (q (q (w 0x19405384a10f72 0x98c1bc8ec6814f 0xb431141478f72 0x1ef40a387c117f6) (w 0x85c3dd88b51d12 0x16420e855b0942 0x1f9c5af849a828f 0x1fcc07d8f6306ca)) (q (w 0x51c0a98c670fa2 0x29c2ad821700ca 0xa2c60440fb80b2 0x35d4749859b0e06) (w 0x1f8c06081b11aa6 0x5ee22789450183 0x5ec3e98cc91011 0x1940a38c671a72)))) (q (q (q (w 0x3ec45a855b042e 0x32b20bdc0a700b2 0x157467a90471cb2 0x1f7c08e88488313) (w 0x3ec45a818902f6 0x19402c80a7028e 0x34e406040a798ce 0x6243e984b30f72)) (q (w 0x322445a8e890942 0x16463380a7037e 0x165472c8b1e814f 0x3ee42689b08183) (w 0x2c7c3278205120a 0x4763ef87e309a6 0x47414f900501f5 0x3a24269823f0182))) (q (q (w 0x1f7c3f1855b116a 0x1640a881bf0fba 0x62429d80a700ca 0x19fc4a840c19912) (w 0x129207dc6290762 0x29c02c855b047e 0x166c6ac878e823b 0x19fc5ad87fc828f)) (q (w 0x1f9c3d285550c52 0x6e67438a1482f7 0x1a6438b863b1da5 0x98c22681b90f52) (w 0x1ccc44788248373 0x85c0dc82e70f12 0x5ec22680590ab6 0x3ec3f5417b889a))))) (q (q (q (q (w 0x3454226817b0f46 0x51c1fd84071f7e 0x47406080a71e2a 0x20ea060c06500b2) (w 0xfec20387d706ca 0x16478a87a1028e 0x1f4c08e87d1014e 0x41a43dc40c18182)) (q (w 0x129207dc7d10f42 0x29c060817b849e 0x156a060c0590ab6 0x5ee053805902f6) (w 0x51c3d783fb1075 0x1fc402c83651e2a 0x3040bd8803023a 0x356406c41b9814e))) (q (q (w 0xb409b859b01be 0x5ec0dc8821080e 0x29c02c841d0182 0xd9407e40a7823a) (w 0x3f624184a48183 0x1e7c34c86511899 0x7042ab883b201a 0x6c42d68a82823b)) (q (w 0xd9408e417b8f82 0xfec63386f502f6 0x92410b84a5028e 0x7d479380650ab6) (w 0x47602c80a70156 0x26ea0bdc83b0f69 0x1324002883b201a 0x155c0bd855d1f16)))) (q (q (q (w 0x51c1fd8c670382 0x1942ad8249094a 0xa3402c80ab03ea 0x29c793811d1f7e) (w 0x141db819682f7 0x209c411855d0996 0x4747df817b0f52 0x9242528c67051a)) (q (w 0x29c79380ab0ab6 0x3da2002c06500b2 0x1ff440283b106ca 0x51c1fd80050f4a) (w 0x7d403284a518ce 0x156c12480ab1e4e 0x2ac5d780a700b2 0xea002c0a700b2))) (q (q (w 0x101c0a3411d9d06 0x7d479380ab000a 0x39a2002c059014e 0xd2463880d90ac2) (w 0x92401681371922 0x156c203841d094a 0x32b2053c059000a 0x144c2888c99164e)) (q (w 0x1640028407014e 0x356474480b0814f 0x2c602c8c731cd2 0x179c6fe81bd0fe5) (w 0x2554700417b8d6a 0x1b0c7b88d3104c6 0x286464485dd10fe 0x1947df83431a2a)))))))) (q (q (q (q (w 0xfec002850f014e 0x156c252823f049e 0x65e58f8f1500b2 0x93c3c780530989) (w 0x156c0028f15094a 0x65e0cb859900b2 0x2c7c65680530c21 0x144c28884eb0373)) (q (w 0x65e0028059032e 0x287407880f304a9 0x12642508cb9195a 0x16342a185130a22) (w 0x1640cb855b000a 0x93c26280d881e3 0x158478a84a51cd2 0x65c2ad80050b1a))) (q (q (w 0x129206cc0f100b2 0x36402c855b0492 0x1f9c73f87ba81e3 0x39bc7a28640832f) (w 0xd42ab83b10112 0x202441387f70f6a 0x2ac0538fbf0f9a 0x15742ad8249042e)) (q (w 0x7d4288878f0b32 0x2c7c06c8f2700b2 0x80e00280f10a26 0x1ff2102c3e31391) (w 0x7042078d09027a 0x272410281970906 0x16642ae82031a72 0x144c2888b1f0f1e)))) (q (q (q (w 0x156c12480f118ce 0x3640fa8f270156 0x19400284fb014e 0x1d92002c0590af6) (w 0x1424f8bad08a2 0x62427d8e7a80cb 0x27441908ad4814f 0x1bdc31688590602)) (q (w 0x16b42ee85e50cde 0x1f7c0df80a71092 0xec449d87f3046a 0x1ec41b282e7006a) (w 0x156c3b687950e86 0x364206cc55300b2 0x19ec42e40f1899a 0xb9c2a98e7c827b))) (w 0x2c42cc419781b2 0x2ff42ae818907f6 0x127c5c787a10fc6 0x58c059000a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121514518876684440),(1,77077470577593456098975911),(2,140204444516577),(3,1148555359705112751),(4,819744752983539863),(5,107214464581781),(7,631424985795404165706375053398),(8,38690238368600706582487081),(9,1121526615115612389),(13,576530579211067433),(14,626473226929584262766285521048),(15,1139539913710772417),(16,792351145461640688917201862716),(17,968380584794800279),(22,1121514518876684384),(23,9298212981919142182996),(24,1121523315238166681),(25,631424684338825108086054199478),(27,464166418095714161938769819427955949273128),(28,4722938495554168725529),(29,126457663250626),(32,188421),(33,477423346976653316),(37,13691617436),(38,756675114666213429),(39,77077839584549566758051999),(43,70730425273416698349395992),(44,140204444491993),(49,1376393),(50,1148554809882452067),(51,616563055272628431878146506900),(52,15034097870),(53,76473745582603227974934615),(54,2596309380213084979247301951561764),(55,1563331796706919159242455255489002428479542624510562025624),(56,631417430082818550021330682008),(57,9408870920118200631479),(60,213308745646101),(61,5679758058523620585373368307621896),(62,873797844385079445),(63,873797844385112213),(65,14027440332),(66,1720445434923434071),(69,9371954894728305049718),(70,152837887819799),(71,152837888065559),(72,873798943896707223),(73,927842140230459543),(74,9187518998430054621224),(75,1612417324895879252),(76,846777347407585433),(77,89468997018539962955251748),(78,1657385142521962537),(79,75264155630643657657573528),(80,9408812373322172489902),(82,309520676859702900722970042393),(83,631425892895493614026386759730),(84,871586562711279205021735624728),(85,136903694672053),(86,626465366845599835881179881624),(87,1148524020133961878),(88,23295459106280166191500549038004635601294705967156),(95,76473745600604432546308249),(96,29621892593281207156228121),(99,76900059170337321875403334687700850179115888931061553592440023802827019575334),(101,15033630809),(102,628949710769975966389249572972),(103,576517383662526549),(107,139103993372840),(108,347129391227367004454447849926694799941673),(110,3800421122591875735577),(116,158333969637400),(117,1121514518876709044),(118,213311698763809),(120,4612167960216727887913),(125,4340886319763618022415629113786418),(126,15302197351),(127,1008894837821505688),(128,616561847342982539574571638920),(129,106393736843944824777932884),(130,70728802032010650830323800),(131,11678343333),(132,9408979017505716224192),(133,1126026914798297251),(134,8486524692189158899862),(135,140203504943297),(136,31133418937806549493817369),(142,69520835582715937890173079),(143,1315106070263595045),(146,139103993340085),(147,118209849262169),(149,1139539913777512616),(150,1067478467288015010),(151,1148547113099509926),(152,38387195094808426260611110),(155,9408960997608574828694),(156,459389154841640964),(157,139103993340092),(158,4612167960218204381225),(159,4612140917728041410601),(160,93695551328666912121307177),(161,69827377815653),(162,5152207462710470438892623272271924),(163,631421359423845761681165041816),(165,292183471200940111316721770516),(166,571996610686721521227194974366),(167,1126026914798411939),(168,140203504967863),(176,75263897380735173287911577),(178,38387195256960555049214037),(179,572013784303673431),(180,102767181178422669022642258),(182,517280375533232797366334213269907499433988),(183,841868141094023718949161156661),(184,9187487472684585361560),(185,75566571647587285735071916),(186,1026938371308290143),(188,616563358574147622445000335528),(189,8539473854088062236405127384285237),(190,756674564305985589),(192,180325813092369),(193,1459221260487196741),(194,15436701895),(197,97318457376933),(198,103915728519336),(201,1144042958414012440),(202,38387748686306561579532329),(203,2843683972934590500489929907717789747465592873),(204,68915929883496310778380439),(205,7121289990348177973408),(207,69519950053424309927411839),(208,846820506821127390865136476242),(209,579424854241636467120710467668),(214,4722938493904699932727),(217,5050877131430260395615271253344408),(218,9298212980815133786209),(219,2609500278249238285153113980223143377528881202),(220,9408852906269111476398),(227,623991300930485710773939781697),(228,292186493995163040600390279209),(229,9408852908468805927072),(230,139103993299137),(233,4722848424661401477205),(236,9298023803244316721208),(237,1535797850066878517),(248,2629941),(249,3416373),(250,136903694753973),(251,76473782516629822240194740),(253,631419243840446824642264875166),(254,6288116494233228545185136960225321),(256,864791195288797241),(259,33249260510087580630835241),(260,8781690619464139595955),(261,71939609631215274062962839),(265,579420622558199140293647417396),(266,7220847336252308275284278734012420),(272,29319845619332384710647833),(279,1139516820879220884),(280,824258248953856148),(283,869295345141883030),(284,125351037075500),(289,1008923970516992085),(291,6936791016167085154457),(294,7121298993149453263001),(300,3813548622131431893012901215772754),(301,3514697),(302,12885581888),(308,292184982837843487968727572500),(311,11364203261286811893856),(313,4686036001304858722349),(314,4722659247085551091732),(315,54407860673282948014211112),(316,8412584591856715931801),(318,139103993340097),(319,77077802691061419875950755),(321,9335178529862038495389),(322,76473782516629821971759284),(323,138552223989949),(324,911157118322119401300960526340),(330,140203504885953),(340,4612100385331395076137),(341,75263934175139728844816520),(344,83569662271512),(346,4685954935412054540329),(347,2535568624824790168057856701931552),(350,569521331565931453671499595861),(357,579413973466483998756365140023),(358,140203505017047),(359,1031449123734872214),(366,38690238377610654817902624),(367,628948804112666891293381369941),(368,68010268680582400214024344),(369,4722938496653009264702),(372,1040435979809480854),(377,127242578753699215946694681),(378,819753549076562071),(379,6652840823984566304133830898925572),(381,2393539760489620294524042754596886),(383,208915598581825),(388,1603406823749935156),(390,67706635115487758793293976),(392,38387342839915396110893126),(393,819754098428944425),(396,4058720595963330175017),(397,180326417235975),(398,8265105184068996005974),(399,138553498542164),(402,5050891988524452609002186201636949),(404,1148557008570163381),(405,12987079838376823324757),(406,1139548159712133276),(409,38690312232148091496046633),(410,76473782480591128341561539),(411,12581251468755213189205),(413,314472436869256960633098338369),(415,96720264359779574422683701),(417,70730646913600099130785876),(424,11806492703664705544233),(426,436893697028702212),(429,126457663250629),(430,314463369556530833908706779158),(436,762639979170302874848474865714),(437,14363025571),(439,626473226486938992032867680436),(443,626468692572159322395492392985),(445,38387748668289965993197653),(446,8539149487198449816577431746772996),(449,8634112153373794558036),(450,31133455808758555827576857),(452,9371981916326069272660),(458,126458199531639),(459,579420620602943357018958430293),(460,1121520016703283381),(464,579413973023469395465476694066),(471,316941969976585269987894550553),(488,1531279404549447700),(489,13355938164705535475807),(499,1441221704109432873),(502,76170739314888537141149823),(503,475423985896382971147356479529),(504,76775275858543161092603928),(505,16913268957),(506,495454789795766322),(507,111229809237436498082275393),(508,579410346246010551577348571186),(512,75263897380735173287805081),(519,579424853355945021715967025217),(520,911157117953089944234594713604),(521,139653010940118),(523,1126029113553232035),(524,3948058148666884923433),(525,4722830406963887308887),(528,26575241222),(529,13134568224770857803817),(531,3726679198785985650713),(532,886400735240481582120471494660),(553,756675114665697333),(559,1540300897455366214),(563,619040750289666803339458134178),(570,8449631204041739903144),(571,1121522216329855057),(572,139653681111143),(581,621501517061043527798427017308),(587,5152311464182946515770439277101106),(595,140204713033918),(599,12101460473105703313433),(601,864790095777169465),(606,68915487143616995340050551),(608,1071986469458493610),(609,1135033556780425301),(611,5111736737222907940615627595546706),(622,1747456585581592580),(628,9298194966423268016226),(630,15385071001765034000469),(631,623979814954544678693212225620),(632,139104127639708),(633,123153960394836),(636,11363757346092111798297),(642,4649079464414406639622),(644,1076489519061254295),(645,9371999957115945271422),(650,1603336998385721385),(651,139654017630367),(657,136903627645081),(670,38690238400130850434228265),(689,579424855422381188235152506965),(694,572013784035197013),(696,69825901371477),(707,67708000228597907930349720),(708,14093884489946221781047),(713,576530578204713045),(724,886458763938100011655152197673),(729,12617964804669589348377),(731,1126024165751013557),(732,459414445756645382),(733,26642268164),(734,3449129),(735,26910703620),(736,69124237313667704372991300090091462706),(737,1783467236833492996),(738,27447656454),(739,14093889002891899494455),(740,1008923976489754678),(741,4722929483404359933988),(742,3121493),(743,3547457),(744,1612353544697692167),(746,864791196094103609),(747,93090424349585941761245209),(748,1396185707231764502),(749,1823999633479827460),(750,1909591119768469554),(751,26105479174),(754,1860051523867394098),(755,1896080320886358066),(756,12544348973408136634373),(757,4722929488354914041941),(758,5111731785764539469068029570031668),(760,3252503),(761,56826890376897711427547095607728537606),(764,3449113),(765,1121489221854093317),(766,3514649),(767,3547417),(768,7140121263267935896187938829500440),(769,486444291670679637),(771,111229809516723451955486774),(772,9408965506706834194615),(774,69953016815458855882245368082138791942),(775,1535792350696718391),(777,139101912703165),(778,3547433),(781,579423644946827892085540667445),(783,12987079853770187407440),(786,477405752642813956),(787,1866199586675567109017255218135060),(788,1927605518277951538),(789,125351238590548),(791,13171227499348166475796),(792,3449141),(795,3547445),(796,2547993),(798,3449143),(801,3547447),(802,111229809507663471310438480),(803,186922883014661),(804,3416379),(807,1148548761964232878),(812,103371644106268575536021592),(815,3252549),(816,3187015),(817,13577380157831774576681),(818,3137889),(822,554655172237860884555412275253),(823,3481929),(824,11806492703664235782176),(826,3911052058432744062980),(827,3219787),(828,500950148459608887296795198953494533185561),(830,140203504885943),(831,3514711),(833,313097665108932881710398369909843518177330),(834,3449173),(838,38386789365533939371253785),(840,3449175),(842,3416411),(844,1878065922376876082),(845,1711436584656052277),(847,3800484194429753286741),(852,3514721),(853,1720444884563533889),(855,4685968447312663076949),(857,292184982837861504016706060338),(858,3449189),(862,13135108684766306279448),(864,3449191),(868,35667296630268925854646322),(869,3416427),(871,3481963),(872,6490935641533378873900321536245820),(873,563005485335978069),(877,3023201),(878,127243169063020373735809060),(881,96718788228420168441004073),(882,1387164214929825833),(883,68915560935102388437794964),(885,11363757354887600840745),(886,1121520016703365303),(887,4722929488352162258985),(888,14020552415698937159772),(889,76776087524296201711124604),(890,128658162294893),(893,136904700624980),(898,3137905),(899,9408879931715770310831),(905,1040449724778733747),(906,1053968771675185248),(909,51512250241535284751863936940404834354),(910,28412966877251568434323481),(911,8302007728900404600991),(912,103668635911130597608833032),(914,1715940184753446960),(917,2064508),(920,1032480683002317199324374679556),(922,5608206545964795052037),(926,481940689828356137),(928,208915598712897),(930,35667259736771980396216361),(931,22971546112217694292983812),(932,3023205),(936,14056995504299119747113),(937,1148555359436677295),(944,463924093771915289),(946,1917034),(952,76775423657688928290668670),(954,1720445434923302967),(957,138553900974173),(960,1139548160047980737),(963,68726859587681),(965,4722938493904230006834),(972,1661898639767617623),(985,68916667735237711140741220),(997,15532694497799505879081),(1018,64684246446167281873076265),(1044,5152261935696356863681706970488887),(1063,77078356106901579084865717),(1066,7969961829224420925593),(1068,26306805766),(1069,1073790980),(1070,196819762864215),(1072,8818584103213042426034),(1073,1720445434923434039),(1074,3383607),(1075,342297762009759748),(1076,26105397252),(1077,12544177830023884349465),(1079,1148555359436914895),(1080,616565474637103347060052426914),(1081,1008889887938306072),(1082,26373832708),(1083,1126029114962755762),(1084,240188780772717486579110027289),(1086,1008898684031328296),(1087,3481957),(1089,2941239),(1090,8264952076524132671509),(1092,554647917207104583992330387511),(1093,3137833),(1094,628949710917712018875072872516),(1096,3383659),(1098,1630363545429123114),(1099,7768479826514356864339480251113497),(1100,4353918045687124762674),(1102,7896071254740224958527),(1103,1603336999258464292),(1104,2804197860118739599364),(1105,3383655),(1106,3726625153941189763097),(1109,1121496924677259414),(1112,4722938488406671867926),(1113,7139725122455290769504878641479686),(1114,136903694753975),(1115,1711438235534368828),(1116,3383679),(1117,3726625139097782788121),(1118,8437737437063611909813829346918404),(1119,3416405),(1120,2793801),(1121,1477236209624981574),(1123,9187509996175850594400),(1124,67706930267897636680532004),(1125,13171371632130576121876),(1126,972895731105456151),(1127,139104127590556),(1128,1630362445917511754),(1130,3514709),(1133,292187098531859824209815814185),(1134,2629943),(1135,1544799549951459378),(1136,139101912670389),(1137,3416421),(1138,264949697031026455141310341145),(1140,102767107391430977263468626),(1141,2393462999139871951393564320251912),(1142,3137917),(1143,186922882998277),(1145,3416445),(1146,1711438235534327873),(1147,1121500773102297238),(1150,1333101226581327897),(1151,828762948695810071),(1152,1535780805421834265),(1154,1130525566757953686),(1155,1720445434923245630),(1156,14093889002891899494462),(1157,292187098531859827510028582920),(1159,136903627571353),(1160,136903627546777),(1161,3383639),(1163,136903694655641),(1164,292182262422707962826025648148),(1165,16711614553),(1166,576530578204721239),(1167,140203504967870),(1168,1711438235534450780),(1172,855785096552554646),(1173,9334921797192333541524),(1174,1148557008100139191),(1175,84628054238694337497210900),(1176,31133049957884680311480345),(1177,9187505488726120464470),(1178,38386863053415099488682022),(1179,4612140935872332398628),(1182,139103993299125),(1183,4353918048985860972594),(1184,255045270022387710269136879638),(1185,562164749229097570219685738810010436157444),(1187,3947941025936226435076),(1189,1396172513696210985),(1190,32644797613788317690273874),(1193,267425577478545610713900548116),(1194,195720251220053),(1195,102762089264516544363667481),(1197,13208620922792378687586),(1198,14020102025498220863548),(1199,1603350193599430733),(1201,1657384043010334768),(1202,1657395038999380065),(1203,1121499673590669476),(1204,11437512786193838170134),(1205,1657393389597630512),(1206,76471605598141849628164254),(1208,572016533485396055),(1210,14430134434),(1211,1071983718196240547),(1212,1711438235534458977),(1213,12544200349672563974164),(1216,11806492703664571342889),(1218,208915598770273),(1222,103366625961301253300871193),(1223,10920765256400910991368),(1224,1585320401323089985),(1225,29622150964808873643794457),(1226,4685927911616609263671),(1227,316950433342838351573340012594),(1228,9408708773487305867414),(1229,3691648641373436106052458787520553),(1230,1724948483184304198),(1233,115459500142646900101660766),(1234,12987084341976450695256),(1235,12987084341976450695253),(1238,871548476862227120910439555097),(1243,46527361385324133057634849288813182984),(1244,1387141674337476644),(1246,1076483471210889374),(1247,4353913543185935155250),(1250,14093889002893308837953),(1251,4686036009553142448193),(1253,4722938500502709207095),(1255,67707741568805226312007745),(1256,1711438235534327861),(1259,115759000938956105846243350),(1260,115759370031484460199510048),(1261,77078245381398391103668382),(1263,1603340297994412073),(1264,14093889002893308969025),(1265,3481969),(1266,140204713033950),(1271,3023169),(1272,136903694753961),(1273,272377942098623962375451721798),(1275,1126024165750923445),(1276,12987651865350568083540),(1277,3449161),(1278,139650863120447),(1279,1148555359705424094),(1280,316950432936937918859664048196),(1281,38690238368600706784075858),(1282,13577380158381530554409),(1283,14020102025498220863580),(1286,12138371980050819596356),(1287,30528771542542451175194694),(1288,272377941951022987637919629350),(1289,30528992921487383668080676),(1290,292183471422314553749837234226),(1291,1753174),(1292,128658297356387),(1293,84),(1295,77078245372386793534046367),(1296,1148555359705292983),(1297,250093510012824647008917037097),(1298,1531279404817907797),(1299,1531279405153484885),(1300,1531274456747122756),(1301,12581075813524593516569),(1302,14020088499305169035317),(1303,14020579443893771149404),(1304,564556275180358766082416378007),(1305,9187509976388265722025),(1306,115460902140262185182421086),(1309,139103322218668),(1312,72241619756725139905167512),(1313,1053965466496483421),(1314,130307833233565),(1316,4746648405947485753995376602808361),(1317,139652339515511),(1320,3121521),(1321,4722929493303454466108),(1322,563010433809129513),(1324,126452360929364),(1326,128658162163796),(1329,1711436585058705461),(1332,54504919575507741254794359340167012356),(1336,792320314347832162433349623833),(1337,1585337444088905815),(1340,1071983718196175011),(1342,1008928922883293336),(1343,940910600817636908125599350869),(1348,139653010866271),(1349,9187446928192639074328),(1350,762594035856640976868962516996),(1351,35186586877958),(1352,376372462254893163423398895669),(1354,12101501009900396159001),(1355,9187505475531980849176),(1357,2031632),(1358,248),(1359,4722830389369419259945),(1360,1387139475112869893),(1361,1026943874704900191),(1362,123159664386132),(1363,1008923976355536948),(1365,136903694753945),(1366,1878065922376876085),(1367,1376296),(1368,136354475982943),(1369,10921224623563372568584),(1371,1474612),(1373,1144039664039944292),(1374,139652338999380),(1375,15034138713),(1378,948300760072697460948850106453),(1379,1053967671492370518),(1380,18589204484),(1381,1585337444088922197),(1382,1053947874444697664),(1384,1867876),(1387,1121501867177443392),(1388,33249260510085932907159634),(1389,1144042963514286180),(1390,1035933475935215680),(1391,2080894),(1394,136903694557337),(1395,15532689993650257150002),(1396,12544222867670566584340),(1397,1603340847750488100),(1398,1139548160517734604),(1399,628938223096709281948654305302),(1400,15033114711),(1401,13023797676791180894233),(1402,571692156758394550364021927334929477189636),(1403,136903627448473),(1405,4722821399764162748496),(1409,12987084341976450662477),(1410,8191327264458147291289),(1411,126450682921004),(1413,102762273749971679968665625),(1414,881443836595145818845928038420),(1415,12987084341976450695193),(1416,51176819439514443145680342389025193988),(1417,136904298913976),(1418,9187532497130147725336),(1419,15348267583411273302101),(1421,1144042963245850720),(1422,1333096278779002897),(1423,140202833862830),(1425,136903627563161),(1428,7121289990348446433440),(1429,8707894651364081942692),(1430,11544125607),(1431,1121520016703365301),(1432,15532572889063621042201),(1433,12101519024300046729224),(1434,1144042960293060660),(1435,1035926878865449012),(1436,1053967669210669108),(1437,1835104),(1438,15033409629),(1439,3136257265095241940996),(1440,93696436785893249061896230),(1441,2393566998798442753975027784630297),(1442,1572928),(1443,38388006850642804872822837),(1444,1544783055397879816),(1445,131403519197352),(1446,316950432568012046783952322613),(1447,3948067147619131342889),(1448,13577380167729392492585),(1449,316950432383391463865967853588),(1450,93090424327064095132295193),(1451,3121463),(1452,4612082381927599218713),(1455,136904298733721),(1457,58337607600934473182716053),(1458,15680308983885810114601),(1460,490947885794377732),(1468,9408960980014240940182),(1469,30226244885681620356562948),(1472,812187196989080740096536551449),(1473,108211478923908318839423063),(1474,1711438235534270541),(1475,616566079173800131769123848354),(1478,19607897928538539447156311339269521416),(1479,75264081852679509943681176),(1481,4624840054214150990941692652855361),(1482,13134536690777977167913),(1483,15385116041060580737074),(1484,12618104419557713788935),(1487,10921499411318416277521),(1488,202318730346513),(1489,10921499343140977713159),(1493,1531292598688981012),(1494,1884262),(1495,1490998),(1496,1711438235534270524),(1497,69218530291297490912559260),(1498,12617996332616766644249),(1500,3121473),(1502,1076486766054400162),(1503,4686036009554216190017),(1504,69520023853916902279889046),(1505,76775054497614274967363687),(1507,12618536781614682906631),(1508,17046683731),(1509,14020102025496744173621),(1512,1540300897455366166),(1513,42374274431837880764311907532318474325),(1515,9408807852129016660127),(1516,4021732515176540848132),(1517,140203505017022),(1520,1130506872912519316),(1521,9334921801040624099485),(1522,1896084169512755236),(1524,950360688592978072),(1527,1053968768722395188),(1529,1148557008704118959),(1530,1148555359034024095),(1531,15533194461137402052628),(1532,1139541013625012405),(1534,3948067154218348855321),(1535,117279824604644527160033284),(1537,11806479192865420795952),(1538,107212853936277),(1539,1630363545429123146),(1540,130870942632534542473691184),(1541,115759369887351677789863984),(1543,12987503193784427724887),(1544,9372081023009689092150),(1545,4722929488354981150788),(1546,4722861937659306844245),(1547,563008784206405717),(1548,1711438235534458965),(1549,14020102025498220830805),(1553,64987548177061670326337688),(1555,1148555358832697527),(1557,12544348968460132958285),(1560,103371569976950531444891703),(1561,1121500773102297254),(1562,3726679203734593282073),(1564,1927605518277951541),(1565,14020102025498287898689),(1566,11437801045707048001543),(1567,6789217068525412442264),(1569,3813548622129218283724056069578834),(1570,32644723678175640747941929),(1571,76775054497614274967363639),(1574,1441220604597821481),(1576,14020097521898660569180),(1577,11437512781245968597014),(1578,69520023853918551547347096),(1585,1031425481885638808),(1586,480520577399077341537780247198880158621778),(1589,4764860420),(1591,4612181469916098428976),(1593,1076488969238724799),(1594,6247546716616676226088411494522930),(1597,140203504623791),(1601,819747495520706613),(1602,12080275508),(1603,12987084341975980875856),(1604,12215287859),(1605,3984960646214394241109),(1606,4686036009554216321089),(1607,314472437348890322047164989490),(1608,9187491980683735875782),(1610,864790093024976948),(1611,1715936335791538231),(1618,963877533245440151),(1619,115460902284394965444321342),(1622,13825851550),(1623,103371644088248671415205970),(1624,819742003801809045),(1625,1715941834155196496),(1626,3948058148668227002393),(1628,1013431976446247072),(1629,70730646769477209910034482),(1630,140204511314015),(1631,9335178500721624850580),(1632,188023401357399),(1634,4665518774182414040760486934003794),(1635,11806353092076256960537),(1636,4612167959116612280361),(1640,1148555359906439327),(1642,76773947729005798654902398),(1643,9408807858725817925782),(1644,1148557008704299201),(1648,4612122903329531953177),(1649,631421359645206690014715691158),(1655,9408915964910835785879),(1656,129662016957052695440130080),(1659,89464310932993562019962888),(1660,841868748213638504633485402194),(1661,9408979025751919263937),(1663,13134617768217264169001),(1664,13020618931),(1666,860287595661549730),(1667,9224444023324234539178),(1670,1022418282630906004),(1671,138552223965364),(1674,126458199982199),(1675,123159664853081),(1676,123158188269693),(1677,8412724221584354345055),(1678,139653413519479),(1679,1008911878305325140),(1683,77078245426438236339355838),(1684,7121289989799294681252),(1685,128658296299604),(1687,9224444020573777477795),(1688,13208922725547043618868),(1690,126456052047991),(1691,9224435015574619676847),(1692,138554170441837),(1693,1026926279431847985),(1694,623992510446745258648289640542),(1695,139653413257335),(1696,8412580087704446599229),(1697,139654889734273),(1698,1603410125507002464),(1699,139654889996417),(1700,138553499058305),(1701,9372081025208712691838),(1702,1531277205324603417),(1703,1612347497383387177),(1704,4058747620860099223637),(1706,68915892985504563731906708),(1707,6896474882491059329170697871720485),(1708,113812339941558),(1710,13208922725547043717184),(1711,1144042956669296749),(1712,77078356106902678596665534),(1713,4612181473216445292585),(1716,38884543682078315213345253930234716210),(1718,139652339056729),(1719,14020579408709197504572),(1720,8781704146756165746787),(1721,14020552422296006926428),(1722,105565196886077),(1723,481941790480850985),(1724,138555109671041),(1725,123158188269652),(1727,1148555358832681135),(1731,9371756729744946544724),(1734,139653010686081),(1737,1053942376752324662),(1739,9187347846801680384148),(1740,128658296529007),(1742,1053947874444656703),(1744,13020602547),(1745,6715371503096636547109),(1746,100064081641535),(1748,292186493995163043351182737458),(1750,9372081023009689354326),(1751,1711438235534401589),(1754,9224435015574619766949),(1756,105565330767935),(1757,106663500767381),(1758,68916667681185716700332085),(1759,108207494967686874723516454),(1760,846820506820866178788146954294),(1761,767592345487634866357978972216),(1762,1387207645035118597),(1763,792339659780775504420849483836),(1764,579425457818976410823773536280),(1767,70728802031997456825106538),(1768,13577380167729393000496),(1770,115460902140232498301288542),(1771,14020390286112351821916),(1772,14093889002893308911681),(1775,1121520015226871961),(1777,579425458704555281634552528956),(1779,1445711010085642281),(1780,792339660297356396076405801013),(1782,1144039657127600228),(1783,8523251547150365376687),(1784,5637767212),(1785,8486367065098930667583),(1786,1144052852139614315),(1791,1040455773703495846),(1792,4746613740603038102058592031440949),(1794,945855105870118013699806232670),(1795,810740298682105893),(1797,125354526933081),(1798,117657945448533),(1801,1026943869000851556),(1802,76775054497614274967363671),(1803,9187347846801680384164),(1804,15827882929327721644119),(1805,1053965470992965738),(1808,15033073745),(1809,886435798775245876927977603158),(1811,616563055457095872614973587604),(1814,1148555359705374913),(1816,945855710333027821014393733214),(1817,693273020323384008928659669000),(1820,11806492703664705568785),(1821,15237542086271746850866),(1822,1477298332434628625),(1823,12987084341976316444689),(1824,123157382692915),(1825,117659824472115),(1826,180326685671441),(1827,89620667891861),(1828,12544457057050414473301),(1829,1860051523867394101),(1831,13023973326523772608534),(1832,911194597273169867031729274945),(1836,1148555359906357423),(1837,1148557008570163393),(1838,103371644106263070327423064),(1839,1477307135976734737),(1842,1031449121855570101),(1843,1032464964420853876796971597828),(1844,131407344877727),(1847,1396163717603188761),(1849,1035945569489346646),(1851,7139987604130703679959142712983640),(1854,4353913543185935155253),(1856,35667370426252420283252786),(1857,878301993499820183),(1859,10201276503),(1860,136904298651801),(1861,215427259018350417844965285913),(1862,123153960378452),(1864,4722929493303454564432),(1873,4746653364356808875020817831280696),(1875,292183471348527576355487383602),(1876,14130777970944869048345),(1878,128650310377556),(1880,75264118597542821405950104),(1881,1053967669210751028),(1882,1008911881727909940),(1883,1035951072483483750),(1884,69521647307008072653439028),(1885,4624944051454796070051438475780160),(1886,1026943873228742756),(1887,841868142570010942825430515765),(1889,68915413302575512928550968),(1892,76776087740475581834526846),(1895,11474406299083423137830),(1896,579424855422282109042209497152),(1897,11437945201585510613076),(1899,8486502191235264503958),(1900,11806492703664571351057),(1902,1121500773102297127),(1903,14056995498251604688981),(1907,1042416243725203791565267255382),(1910,1053967669344968758),(1911,810740296265965623),(1912,579423645315762800498437824606),(1914,70729244560186695968530496),(1915,12618608897491292913758),(1919,10201342041),(1920,693273021504043199034315448328),(1923,11363577185613537116185),(1924,128649974612012),(1925,14130701413049067528233),(1926,9372081023009689075764),(1929,8486529178192841777176),(1930,1121522766355112089),(1931,15827882929327721644057),(1933,864791192671346742),(1938,8302034751047723442336),(1939,136904298635417),(1940,70730573171665296513941568),(1941,128651384184916),(1942,76775202071566866254381138),(1943,1026920782679015475),(1947,940903345712967485400820850780),(1950,68914970508643105350778945),(1951,68915856024446474218356820),(1953,8486511185784699068518),(1954,4783816135108381863228058268623947396704026632),(1956,911193388347350252402487459905),(1957,38690238328053464515911700),(1960,75566313280557171493740712),(1962,1135033562014990397),(1963,554662729721599675036375105684),(1964,108207273579730894349721696),(1965,1135035764259651683),(1967,9408961000904961990831),(1968,264949696994119442450107220009),(1974,13135108706756538835008),(1975,125359358738501),(1977,911193389232974122921294086241),(1978,67704568827912537238110292),(1986,139653278580805),(1987,22971951976617763598893060),(1990,1139548160517480629),(1992,1720444884563640385),(1993,1076484020496883872),(1994,76473782476093027010584736),(1995,1531277205526192148),(1996,9187518950598547259445),(1997,8458220421972238041895425263968338),(1998,68915560935102388437794837),(2000,16913268829),(2001,125359358771293),(2008,841850007206747510061557784616),(2010,138551350763584),(2011,32644723813299024745349140),(2014,102767992853125728721059860),(2015,1753171),(2017,314465182982266348834113527833),(2019,9187325326054764462228),(2021,576530578204712985),(2022,68010268680583499725652120),(2023,12987084358469326438485),(2024,140203706376414),(2025,38386083223296327902744487073223475351),(2027,29319587324378007657021465),(2028,1139548160517382317),(2030,106390194929469983778414617),(2031,208915598712929),(2032,1139540463868977333),(2034,77078356174456670926577832),(2035,1139540462862344373),(2037,13135135748150545522742),(2038,4722821399764632567893),(2039,4722821399764632510489),(2040,576516284150898773),(2042,1148555357826056374),(2043,8539459001830422094901792951910450),(2044,1148531167496429742),(2046,140203706376382),(2047,68726859595873),(2048,140202699579566),(2051,117659958689843),(2052,93700237387198861648117847),(2055,7121289990348245082272),(2057,1144039664710877279),(2058,123153825914964),(2061,38690238400128653357367370),(2063,841837008782066208752311255044),(2065,1585320401322909721),(2066,106394844080988689930092569),(2068,111528129662833258088038480),(2069,1148555359436857534),(2070,9408965499558330638510),(2073,569521331565818863680815333461),(2074,103371644043193983443836980),(2078,8264573732370501386244),(2080,1035945570563047519),(2081,70730425120284965035835442),(2082,9408708775685859311775),(2083,1148557009979555999),(2084,58035080853971410025447465),(2085,98967321206824),(2086,38883610691250450953437071153358889042),(2087,68916667735237712751018066),(2089,55012766377020469948334134),(2090,569521333927353424920846172242),(2091,846820508001791069176585666600),(2094,10201227288),(2095,11274969128),(2096,15301640275),(2097,15435874387),(2099,9335178530961281777844),(2101,1035953272983052388),(2102,77078245430942385722540224),(2104,1661893140263092274),(2107,139104932946149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1866953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c40558329098d 0x127c09e8fbf032e 0x36400280590946 0x3e540e540b180ca) (w 0xdc449783d901ca 0xedc31a88d50bfa 0x20341318b5500ee 0x15741948e430fae)) (q (w 0x1402c8fbf104e 0x3b9c36c40d98f52 0x16b43eb8dd10156 0x39cc0d880d901e2) (w 0x128c24f80b11046 0x1f32058c00500b2 0x1ee48258a63014e 0x19fc2d987bb046a))) (q (q (w 0xd9435f86c511e6 0x1f243cf885d05ce 0x128c2ad80b10f82 0x29e032800500b2) (w 0x14473482a10c9d 0x16cc1a787e71f9a 0x27cc33f890b07f6 0x154c36280350762)) (q (w 0x1ef427e82e706ca 0x1ff46ae88050f4a 0x164251849f014e 0x204a032c065000a) (w 0x1f1c3d781f316aa 0x1f7413181bf0946 0x1424f855b046a 0x2cfc74540a780b2)))) (q (q (q (w 0x1e4c39f876b1026 0x26c08a8263037e 0x8d43ee80a70c2e 0x1f1c40187af0ab6) (w 0x1402c84a3093e 0x402446e8c02814f 0xca426387f11006 0xd940d880a7171e)) (q (w 0x19441088030f8e 0x156c10b84a3093e 0x3f32032c059000a 0x1c7c64882e1067a) (w 0x1642ad82350366 0x39a452040a7880e 0x19420380a7028e 0x1960028059093e))) (q (q (w 0x115c6ac8d3700e1 0x247c0a885610026 0x1402c849f00ca 0x1c62b08e2c80cb) (w 0x20c21e8d0f0585 0x3d14380856e814f 0x133401a83b10112 0x1ebc3e387f106ca)) (q (w 0x2c668a88211082 0x1b042f383651c45 0x1144266856f0dfa 0x3743ef40d99a2a) (w 0x1ec400780dd8fe6 0x2c406c800f8f92 0xb0c224826107b2 0x3c62cb84fb17ea))))) (q (q (q (q (w 0x4f61f28e670d7d 0x1ccc3b187c11c46 0x9ac06c83f50f12 0x85c007845101f6) (w 0x1c844c6400f9912 0xd9401a83b10112 0x20843d787c70fe2 0x29c07880e5001e)) (q (w 0xa6c2cb84fb033a 0x101c58f840b1a7a 0x85c251849f07f6 0x2fd40388e5b0ab6) (w 0x19445a81f51912 0x3e4a007c059000a 0x16542cc8c730576 0x164002855b093e))) (q (q (w 0x3e032800f00e2 0x1f02053c3a9036d 0x29c41188210fea 0x34546448fbf0686) (w 0x3c627e83f4814f 0x3c43e480dd0f61 0x101c0538d3c81bb 0x85c251849f07f6)) (q (w 0x22d40fa80711cb6 0x164002855b00ca 0x23cc0f9816c814f 0xec404480b50bee) (w 0x1f747aa84cd006a 0x21043d787c70fe2 0x3743b5873f0f26 0x234207dcc89042e)))) (q (q (q (w 0x3643fa86cb0796 0x388c266826b0d7e 0x208c41087c10fae 0xe120a3cc8901f6) (w 0x210c3fb87b508a2 0x51c42488270f9a 0xd2408e41479912 0x13ec0a3839b120a)) (q (w 0xaec07980a70b36 0x128c2ad849f01ca 0x1445a8e5b03ea 0x1504032807100b2) (w 0x3c9465c40a7801e 0x1ed2079c4070736 0x1f3442187f71262 0x128c24f8fbf104e))) (q (q (w 0x3cc03288b51cb6 0x140078541014e 0x39cc411411d80b2 0x3a8a07dc14701f6) (w 0x15ba0a3c8231ce6 0x1fc426681fd16ae 0x322410b80f10f8e 0x374420415184d6)) (q (w 0x54407887dc82db 0xa2c08e814702da 0x3e4c1a783d90b36 0x127c65c84470886) (w 0x1c42ad82170946 0x19445a81f51912 0x3c2a080a701e6 0x2a32078c059000a)))))) (q (q (q (q (q (w 0x2c47a283e50c6a 0x3d5401a83b10112 0x1ebc3e387f10fba 0xd9406e876b0e7e) (w 0x102c68a8c89042e 0xfec69e80fb00ba 0x150405380f301e2 0x396c45a8071001e)) (q (w 0x156c251806503ea 0x2c602c8005093e 0x9ac6a7813d01b1 0x1f043eb87eb1ce6) (w 0x1ccc3b188231042 0x34f407d805d0162 0x29c07980f107f6 0x1c400785411912))) (q (q (w 0x1940fa8e5b116a 0x156c10b84a3093e 0x370a007c059000a 0x85c6a786c70c86) (w 0x127c410855b04a2 0x1fac02c84a30f82 0x196002800f1d12 0x115c7fa8d370371)) (q (w 0x127c48f85610026 0x3a2402c855b04a2 0x208a038c005001e 0x1d92032c07100ca) (w 0x3efc740407180e2 0x322427e84511a2a 0x127c0328071175a 0x140078e891e4e)))) (q (q (q (w 0x4dc05d80f2800b 0x3c7938005005a 0x1620e80590ab6 0x1343ee81450fa1) (w 0x3e69f8d431d92 0x17643e88f1b1bd1 0x1c2c388863d0b9e 0x4ac3b88d990b16)) (q (w 0x156c10b89fd001e 0x128c0028d3f0776 0x21c7448523093e 0x111c19e8c9080b3) (w 0x2ec02c83fb1972 0xeec2ad841d005a 0xcc4024887080b3 0x35400540498106))) (q (q (w 0x332005c0c30892 0x3a032c4c9119e 0x120443881910af2 0x2c07b843900ca) (w 0xd6c01d800d0092 0xe741cf82cf080a 0x148c744821700b2 0x107401680050ab6)) (q (w 0x127c1dd84a300c6 0x1f4477781448017 0x14f2007c7d30fba 0x1f9c3dd87d109b6) (w 0x114c2f6403b8fde 0x1f9409f87ce8093 0xec024880b107e 0x146a189fd0de6))))) (q (q (q (q (w 0xee00584a50062 0x148c01d83bb15c9 0x1d2c3b98b688077 0x1b92024c0050f3a) (w 0x12457586bb0c6e 0x1f943e781191036 0x148c002880b107e 0x266c3f7404995ee)) (q (w 0x3e6429885510f76 0x97a02cc5a704c6 0x137c265864b0c4a 0xb6c08c8c450dba) (w 0x201412e874480cb 0x154403282610276 0x1d743de87e70ff6 0x27f402c88010e5a))) (q (q (w 0x18343294059800a 0x373c09d82610dc6 0x169c0d88551032a 0x1ee43ac877d0fa2) (w 0x27f402c87db0fa6 0x2bdc10b80491912 0xec744855b1e2a 0xeec1bc80050016)) (q (w 0x3132005c5230146 0x1fe43e787411772 0xee428880b107e 0x2e00583bb122d) (w 0x154c3f984011045 0x138c78440498aaa 0x1f240d8896b09c2 0x15ec2d3800e80b3)))) (q (q (q (w 0x220c0a0400f8fa6 0x1c61f18a0280cb 0x13ec2908ab30939 0x29e0e18fc68107) (w 0x15946a180051a31 0x278c7c3852e8163 0x35e205dc3570dfe 0x66c0f240c38162)) (q (w 0x13fc60340cd84f6 0x37613080a681b3 0x203a078c3bb1679 0x1e341df87ab203e) (w 0x1bf434287670e6e 0x1bfc4f187c316a2 0x3ce1dd80f10ace 0x3cc1b188c711d1))) (q (q (w 0xefc2b386fd0d0a 0xeec41a880f01e2 0x1d9c39b903c81e7 0xeec07984e109c6) (w 0x3de1ff8b0e81e7 0x2a407b8a950f9d 0x1a1c45f866f0d46 0x27e2054c36306da)) (q (w 0x1e9c71087bf15e6 0x1d406e40a98152 0x29c3be867481ef 0x3ee6a68bab00ea) (w 0xf5c07d878516f5 0x2e0207dc2610032 0x60c280865d0cc2 0x14cc82f83630b02))))))) (q (q (q (q (q (q (w 0x3f7c0bf84e101f6 0x22e42b585671242 0x1a144fd88f30d2a 0x187c35286a30d42) (w 0x202a07dc35707fe 0x7a408988fd02f2 0x1f9403a81c3046a 0x1a142de8d4d1756)) (q (w 0x4763e7881b074a 0x357c22b819b0901 0x39411d82610992 0x10d4812856b0ace) (w 0x3e1408e86a50dfa 0xb541bc835701f6 0xeec07880f30152 0xfc207dc3a5077e))) (q (q (w 0x1d413080a7093e 0x1a144798bab0ad6 0x269c3d686a50d46 0x1edc43982b10f4e) (w 0xefc1d280a901f6 0x2a607980f10776 0x32441cf84091d05 0x2232078c3bb06ce)) (q (w 0x11e4422849f1f0a 0x3ee04f8f9c81e7 0x3cc42883e31035 0x3e146b688e481e7) (w 0x3a2437687b71036 0x212c07980b10a3e 0x2b6c25087cf10a2 0x2c623c8845093e)))) (q (q (q (w 0x11e4422849f1a95 0x13f442440b18162 0x1427440f39086 0x4766cc8a19108a) (w 0x1438a86d31d59 0x47427e84791072 0x2ea08eca1901e6 0x3f7c609893705b2)) (q (w 0xc0a05dc5ab07be 0x4ae4fd85e7090a 0x4ac37e85df17fd 0x5e43f985550382) (w 0x148c01a810503ea 0xecc0678823162a 0x16ac1ab881506c6 0x1f2400287151486))) (q (q (w 0x11e43b687430f2a 0x2c1a095c4a309fa 0x28044f182d70cc6 0x204c4c283b30dfe) (w 0xf7c2d584cd20c6 0x1438a8477026f 0x4ac42288410f8e 0x47425180f31b32)) (q (w 0x4f623c88448257 0x16209fc3b90221 0x16651686ff13c6 0x28145c28bd91add) (w 0x1a1c34289e30dfa 0x1fcc10f8135018e 0x33c4118101077e 0x205402483630766))))) (q (q (q (q (w 0x4fc3d880590fbe 0x1e543e488051486 0x18c27e876d0e86 0x4dc3e3404986ae) (w 0x35241ab80491082 0x4f4002812b0e2a 0x3664079811d0946 0x1bfc4f189628093)) (q (w 0x1fea02cc1b1130a 0x164400844f0c06 0x3ce301881880b3 0x34e402c883d1eb6) (w 0x113c36987be80b3 0x16602c87cd0f8a 0x47637e86b50429 0x113c6098a0705b2))) (q (q (w 0xf9408e87408257 0x1d9c39b878d0256 0x12843e1849f1056 0x128402c88330ffe) (w 0x1666a48049093e 0x202208ec7251241 0x1d447ef412b87be 0x20e43e48805105e)) (q (w 0x12846a480591092 0x166024849f1a72 0x3c2209bc2db1029 0xd4c09b8473022e) (w 0x1bfc35a89e3140a 0x1f2440287410dfa 0x350c56d8d391092 0x2c401d4137800a)))) (q (q (q (w 0x14250813709fe 0xee024849f00b2 0xaaa02cc9551035 0xedc03a87b704a2) (w 0x3e141f1836d06ea 0x1ae446a881b1792 0x18c6a58adb00b2 0x12424f803b0942)) (q (w 0xb6c1db836c80b3 0x16627f80588163 0x4de0708ca50331 0xc6c5398e3f0b71) (w 0x1c044fd86a90606 0xd5c1ef89210dfa 0x1ba0a2c0350b56 0x128467182f10012))) (q (q (w 0x150c29f859b093e 0x2072004ccad0b2a 0x1f6412280090182 0x1fb411181c11992) (w 0xa2c14c829b053a 0x1441580a30b36 0x8a46644009893e 0x2bc04f813680df)) (q (w 0xde41b289930fda 0x9141fd80a3000a 0x150c03a8e26815f 0x1d4c53c836312a6) (w 0x40041c6880f1ede 0x1f640fa80af103a 0x514415800900de 0x1424f84a10906)))))) (q (q (q (q (q (w 0x20ac03787d88013 0x141d283b903ea 0x2627d849f0012 0x1f543d389111019) (w 0x4643548a7300df 0x3f7c30189370e02 0x22ca057c3df0b56 0x204438083b30d52)) (q (w 0xf7c0578769130a 0x2be15385ab06ae 0x1ae446a891b06d9 0x203c7b78d4506c6) (w 0x2bc3d582511f42 0x12424f8d390012 0x2601d8059000a 0x27ec3338b81152d))) (q (q (w 0xd5c1fe86fd0b8a 0x384c415901b12f2 0x113c25887910ed2 0x34e424180090a6e) (w 0x1640028049093e 0x113c05d40098076 0x1c8c3bc87c50f86 0x128402c80050012)) (q (w 0xa9c024849f1a72 0x3cc41940098076 0x20f47ad8df5000a 0x12424f8d390012) (w 0x20bc002884a8013 0x205202cc5ab0b3e 0x2be37e8685144e 0x14521882f0ace)))) (q (q (q (w 0x3c5c38040bb80b2 0x3061ef8c5107fe 0x2cbc79583e3072d 0x2ec42580c1105e) (w 0xec45e840bb80b2 0x1f7c11486ee81e7 0x2ee02c88390176 0x3cac3ef83e30021)) (q (w 0x16441c87c91bbe 0x290c0578c50826f 0x20e442581371636 0x20bc2f58814815f) (w 0x1ec405780051486 0x20e43e480590176 0x128401d80091092 0x26024849f1a72))) (q (q (w 0xee58d86031035 0x127c56d844f0996 0x3352024c84b027a 0x1d4089826101e2) (w 0x254c47e898105ca 0xd41db880b0602 0xeec3db8f2d03ea 0x18542e7850b0016)) (q (w 0x255435c86bb04b6 0x12440d8bc91f0a 0x113c26584a10f9e 0x212c09e849f15b6) (w 0xedc25740598ff2 0x2c35c87b704b6 0x206c7c2850b12aa 0x2b6c25087cf1096))))) (q (q (q (q (w 0x16428f813d093e 0x2b6c22784cb0076 0xee425813d093e 0x2b406682970619) (w 0xeec07d40598386 0x8d40e180ab12a6 0x2f247c28f2d076e 0x12474487b71036)) (q (w 0x2b6c265844f0076 0x212c09e84a1093e 0xf0c05581f68077 0xa64024c55d000a) (w 0x157472c84a72002 0x2427d846913ca 0x141e180aa815b 0x27942ae8e592002))) (q (q (w 0xf6470c8656815f 0x1f6c142833f0b62 0x127c56b882b103e 0x33c432b40bb8906) (w 0x1ebc19f80e7075a 0xd5c4018eb71042 0x208c3b087b081f7 0x1c5407d84fd0f92)) (q (w 0x2b405780bb17de 0xa6414583fb000a 0x27942ae8e592002 0x2b600484fb094e) (w 0xa6405684a30091 0x396425389e52002 0x12627d80090aba 0x3adc4108afb1025)))) (q (q (q (w 0x33c41140ad86ae 0x2be27e8ead1c36 0x278c1eb84ab1e91 0x1a8c35384a30d2a) (w 0x2b464383db106e 0x200c75b88211026 0x1c541ab80af1082 0x13ec4f283fb000a)) (q (w 0xc8c11c40ad8012 0x278c5148a050cc6 0x264435286a70d0a 0x20047d188110f8a) (w 0x37c2057c3571072 0x1aa42378b03022e 0x113c36c86df0d6a 0x20543df87fb140a))) (q (q (w 0x2afc0578afb14ba 0x180a057c357000a 0x16c46bd8801089e 0x140578e1b0a32) (w 0x2427d89e507f6 0x2be056849f0942 0x1cf44a98f9d0fb1 0x203c7b784cb089e)) (q (w 0x1f0c417882b0ffe 0x128424f80af0177 0x2be0028abf015a 0x3ee40684cb0c05) (w 0x2bc4118ac7103e 0x127c4bb82090176 0x2afc7df80ad0942 0x32b41a380490482)))))))) (q (q (q (q (q (q (q (w 0x1472c82992002 0x157482384a713ca 0x12627d803b0012 0x2b1c40f80fb1039) (w 0x722056c0051046 0xd94265844f0aae 0x20bc41587ed0fb2 0x7243ea40af8f86)) (q (w 0x132c2ab83650c06 0x15ca07dcaaf089e 0x132428c86a5181e 0xfec2ae81c902f6) (w 0x2427d803b13ca 0x34ba08bc5570092 0x45c2258b8706d6 0xd1c07d87c90fbe))) (q (q (w 0x1540568365015e 0x128424f8005082a 0x157482389e50092 0x2b44004803b09f6) (w 0x180c3f44055893e 0x3bb43f7844f01f7 0x2b405780550fe6 0x1402484a1093e)) (q (w 0x213c7fa40558076 0x105424f804900aa 0x242ae904713ca 0x15601d800509f6) (w 0x127c2ae800503ed 0x279402a900117e6 0x2b600484fb0076 0x308c2a58495073d)))) (q (q (q (w 0x78c0f081df1962 0x12542db41178ab2 0x258a09bc2ef0726 0x351412f8e77095a) (w 0x1ad432489e30d52 0x194c32886550cae 0x254a09ec0cb055e 0x16c428c8bd31ede)) (q (w 0x13ec4f2900117e6 0xd8c48880050196 0x27948008bf31af6 0x1efa0a2c00509f6) (w 0x6c428e905f1f6e 0x9840a2813d1a76 0x45c65f80cb00ce 0xa0c14583fb000a))) (q (q (w 0x35c425089110402 0x151c53c81a5093e 0x411c056813703f6 0x40045f9855d0092) (w 0xec25389e500aa 0x3eda08bc00909f6 0x32c5e98ef10996 0x2ec79e8911000a)) (q (w 0x2ee48880050196 0x418482e8c35101d 0x45c05d905f06c6 0x128448883fb000a) (w 0x69424f8d7114f2 0x2b409b81fb0a8e 0x2fcc2ae8049208e 0x129c4f280552002))))) (q (q (q (q (w 0x2ee00484fb0076 0x173c257851f1301 0x351435c86bb04b6 0x45e61a87ed1ede) (w 0x45c3d5860300dd 0x3fbc3df406f8196 0x1bc3e1879f012a 0x1be1bc8ef10996)) (q (w 0x1bc41583251021 0x19c1308911039e 0x1405d8075197e 0x127c6b884a107f6) (w 0x7ec2a38a79034a 0x12482380ad026e 0x1548008bf30aba 0x13ec01d84a713ca))) (q (q (w 0x32d43fd40678012 0x1ef440287ff0f4a 0x3ec3f6406f9002 0x19c0e08eed0fde) (w 0x244409b8d7100de 0x12840248005015a 0x6945f9855d093e 0x129c4f280552002)) (q (w 0xee00484fb0076 0x213a02ac4fd0ec9 0x19e0028fe50946 0xee01d80551759) (w 0x169c1e08aab1599 0x12842bd8dcf092e 0xec27f8d99093e 0x13fc3e488a50f62)))) (q (q (q (w 0x127c56d84a1039e 0xec795857b1b32 0x2c6c2d28ff080ab 0x127c56d8ddf162a) (w 0x366427f80a30af6 0x3fc42b140ad8076 0x2b6c79389111636 0x169c6cc857b093e)) (q (w 0x2b601d80ad159a 0x259a05dc4ff0075 0x1fcc566811304f6 0x4cc111822b02aa) (w 0x22642258d710106 0xc04290851b05ca 0x13ec30b866b060a 0x127c56d82db0012))) (q (q (w 0x1ec401a83b70af6 0x366425087c9015a 0xf842e140838076 0x22fc28a85bb06da) (w 0xb6c1db808311c6 0x1d0c3ca87c90f62 0x2cd405680bb0eda 0x127c56d84a100aa)) (q (w 0xec795857b1b32 0x2cd41cc882e80ab 0xc40c988a51fde 0x13fc41187c90fe6) (w 0x15442bf854f0afa 0x366424f8adb0942 0xc12041c03b0af6 0x19444fd8f9b0a36)))))) (q (q (q (q (q (w 0x8ac0d882af0ca6 0x9ec5668d9d0b4e 0x1fcc11a8c4304c2 0x229401a8b350382) (w 0x14e40418009076e 0x2b6c16d84a10f92 0xec2bd8d99093e 0x20c0df80548013)) (q (w 0x11c207dc03b1e56 0x45e47188bf1aae 0x2b405d80090f61 0x20c02a80fb166a) (w 0x2601d8f2b0af6 0x2401d83631e55 0xee1fd8c908013 0xeba02acea90d55))) (q (q (w 0x1dc7db408387fa 0x20bc81187b0815b 0x2bc40e40bb900a 0x3ee266811c815f) (w 0x209c4068a03103d 0x4de525808a823b 0x3fa056c3b70159 0xafc16380db17c6)) (q (w 0x20b206dc24504f6 0x1e6429640ff8c36 0x39c11580b4827b 0x51e03a80a6828b) (w 0x5465d880f71755 0x1bf20b6c26b16a5 0x30fc5e0417b8f96 0x2f9437e41838422)))) (q (q (q (w 0x14045df41899fbe 0x64e20189c68323 0x79418680510315 0x159a028c27b019a) (w 0x167c0a184db0986 0x65e2018dac8317 0x1eb43f78bb5103d 0x22742c1419982ea)) (q (w 0x23b44d1419d8b02 0x222c47e41a59ae6 0x24c10741b39f22 0xc842b740939bde) (w 0x167c3ce41b78646 0x23cc1f189d1000a 0x6e42d5878c8373 0x1e5c47983e313a2))) (q (q (w 0xb9c281890a8373 0x1e74002878c8393 0x77e2d5859f0397 0x219c0dcc1b90f09) (w 0x1dec2b784e509ce 0x15940a1873f0ed6 0x2ec20a1c8f304d6 0x23cc13581e18b3e)) (q (w 0x167c251838883c7 0x73c0f188110af6 0x78440841438286 0x167c6d741e191e6) (w 0x9ac24f81e103c7 0x27420a1c8f30286 0xd720f0c3e90b42 0x7ee14980890762))))) (q (q (q (q (w 0xc4c3dd821d0f3d 0x4d476741fd839e 0x20b20a0c5550282 0x154c40142038b56) (w 0x8262d5881c840b 0x16ac3b3873710cd 0x6e400284e309c2 0x23cc4e8826b0ade)) (q (w 0x216a10ac14315be 0xf7c3b387370372 0x50c56f8005042a 0x8561f188108287) (w 0x6e60a181b91535 0x722116c44d103d 0x1dc13441c988a2 0x1274284821084bf))) (q (q (w 0x127c3cb426d88ba 0x1e0c05c88b4850b 0x173c05a82ad0eee 0xb9418186730bfe) (w 0x37c0f4808704da 0x8d445582610516 0x1840e189671866 0x2e602f805b00ba)) (q (w 0x19ac45f83d10f09 0xab206fce4500ea 0x17fc2e780b503f2 0x1e0c3bb8e450ce6) (w 0x37c0f482450496 0x1dfc02f805b00ba 0xab205ac1130172 0x7e602f805d051a)))) (q (q (q (w 0x1e342cf8e2d15bd 0x136c4b5856904db 0x7e43c1827b0f36 0x27ec47985cf0db2) (w 0x98402f866b0ce6 0x98405a85431c8a 0x2d608980b90efe 0x272c2cf85750f35)) (q (w 0xb4c56f84fb0972 0x11ac172849d025e 0x1840c0830305aa 0x150c2a4845d00b6) (w 0x9b43c141f99b42 0x136c3a0852f12d6 0x13b2136c05f00c2 0x15dc264878507b2))) (q (q (w 0x9b43cd82978aea 0x19ac4fd88f30db2 0x7aa0fcc54303f2 0x2d40fc811301be) (w 0x2c7408980b90efe 0x8e402f805b02b2 0x1e5c01e803f050a 0x187412d8e44816b)) (q (w 0xa1411c80b50173 0x56205ac03d007e 0x16c05a81330172 0xfc142823900be) (w 0x2e45cf40b5807a 0xa1411c8153016a 0x1e1205ac03d007e 0x28ea05cc78d0766))))))) (q (q (q (q (q (q (w 0x132425f8573030e 0x1845d0852f09f6 0x2b7a06fc55f00be 0x1e0c06f80050b4e) (w 0x1e6c05c827d0276 0x16f40f986d90dd6 0x11743be8b9f0c2e 0xf401f82850472)) (q (w 0x37e05a81530f2e 0x1dfa0c3c1250171 0x98414881f992ce 0x2c742b482b30226) (w 0x1b842de88f30b9e 0x2b7c29786d90dae 0x7d400287831a86 0x61c3cd84db0172))) (q (q (w 0x1e5c05a83a501be 0x8e402f805d00c2 0x2d601e803f050a 0x27ec2ad83a51c89) (w 0x136c2cf852f0db2 0x17c030800515be 0xa1411c80b5042e 0x1e6c3cb803d007e)) (q (w 0x1b5c4798fde81bf 0x37c3c684db12d6 0xa1411c805f0f36 0x2b7a06fc03d007e) (w 0x1e143048afb0b4a 0x1dfc3bb80310f12 0x8e4030821b0452 0x2d401e803f050a)))) (q (q (q (w 0x61e3c680df0abe 0x1824668814f0299 0x43c14a80070a0e 0x16942d8879d0f06) (w 0x1e3c6855f08ba 0x1e0c13c84f11fc1 0x54c111821f0eee 0xcb406a8bf8829b)) (q (w 0x157c13d8fe1045e 0x1e1457d878881ab 0x1e0c11587770062 0x1dfc3c6806101aa) (w 0x61c3be8007029a 0xfc142823902a6 0x1e06f80b5007a 0x12cc7448c830ef9))) (q (q (w 0x1c13e81250f06 0x54c05a80df0f2e 0x2d614681f8800f 0x1e0a06ac2671db1) (w 0x37e130827b1db2 0x16ac0a6cf270f19 0x61e03084cd14a6 0x1e420a6c5b10299)) (q (w 0x1ad44aa81f9893e 0x1e0c0a6852d0db2 0x9840c3879b04f6 0x92c0f287850012) (w 0xfc784805f00c2 0x5360038797007a 0x1e6c24f895d0471 0x7943c1826104f6))))) (q (q (q (q (w 0x23cc05b82170456 0x17436c86d70bf2 0xfc0038f0900b6 0x1ddc03a8797007a) (w 0x245d040b7829a 0x1e5c00380b7030f 0x8be13d8e16816f 0x72e2d385b10395)) (q (w 0x77c3cd822f0f06 0x38e406f80b484db 0x61c11586e10b9e 0x9b4003822f0f06) (w 0x8ac06a40b58f2e 0x61c37085cf0f06 0x2d40fa80070f36 0x5343bb80b7074a))) (q (q (w 0x61a05ac79704da 0x1e0c76c865513c6 0x7ac10b824504c2 0x1e5c13680b503d2) (w 0x1d244ef40b5800e 0x18424f85290472 0xfc0038f0900be 0x2d43be80b7807a)) (q (w 0x7e205ac0070012 0x3c2405a80d58996 0x1e5c01e803f000e 0x1ad444f8784816b) (w 0x2426585290db2 0x2d4089805f00c2 0x3c241428239089e 0x1e5c01e803f000e)))) (q (q (q (w 0x2426580b6816b 0x1c784849f0472 0x1e5c05bc03d007e 0xb6c2ab8da881bf) (w 0x8e43c4844f0996 0x3c243c2849f0a46 0x1c0dd803d007e 0x1dfc10f87830f2e)) (q (w 0x2d406f877d0386 0x5341118776829b 0x37c3be81c30efe 0x2b2403d40df816a) (w 0x1b6435a85f912aa 0xe9411c84cb0a52 0x1c6403081f5093e 0x1d3c02f805b00ba))) (q (q (w 0x37c01e803f1e12 0x1ee0038009039e 0x1e243c682ef01e1 0x18f42e78e6f198e) (w 0x1ddc6d086d90dc2 0x2d40e1877f051a 0x1ec3c180d50a52 0x3c2402f80610012)) (q (w 0x1ddc01e803f000e 0x113c838407b8f2e 0x8e4294855706c2 0x244424f80d50f12) (w 0x1ec3cb87850012 0x17c03081c30efe 0xf401f80071e12 0x1df2003c0b50376)))))) (q (q (q (q (q (w 0x1e3cb8007016e 0x1ee3c483a91c79 0x55205ac36318c9 0x86c67b40b78226) (w 0x1c583805f00b6 0xaaa06ac03d007e 0x23543c6837500ea 0x1ddc35c83b304a2)) (q (w 0x229444f8a2300c6 0x113408c815305b6 0xf401f8007160e 0x1e141148f0081bf) (w 0xe9472f83bf0eee 0x17e4003805b00ba 0xedc49740f193f6 0x1ddc3c2814d80ee))) (q (q (w 0x4f20aac5f900ba 0x184002879d0a02 0x22d4200413d80be 0x5543c2807b0016) (w 0x27ec06a877f01e2 0xfc0038b070b7a 0x1e0a03dc153007a 0x29cc5168789052a)) (q (w 0x1e74002878d07be 0x1bf429680090a02 0x18403d86a50db2 0xfc0038b0700be) (w 0x1dfa03dc1df007a 0xacc3bb821f02c2 0xfec2ce828b198e 0x1e343c183df0862)))) (q (q (q (w 0x1e740028561052a 0x14b427d80090a02 0x18432986a50db2 0x1c583805f00ba) (w 0x1df40ef803d007e 0x2e421a415580f6 0xf7c0ef805d00c2 0x2dc24041878f1a)) (q (w 0x60418182d5090e 0x1e4426484570172 0x23cc4f18fdf0a5e 0x240c386a30d4e) (w 0x2c1c02f805b00c2 0x77c01e803f000e 0x1e340aa89fb0b7a 0x38fc35389e30a5a))) (q (q (w 0x17c03083df0172 0x56205bc78d03be 0xa44115877f1dba 0x2c2c187770516) (w 0x14045d086d51172 0x2cbc3ce87830a9a 0x5542de80b7000a 0x1c583805f00b6)) (q (w 0x1df40ef803d007e 0x4f4583407b80f6 0xb7205bc03d007e 0x17405b878d0172) (w 0xf401f8007160e 0x1ee03d878903be 0x1a6406b844d0471 0x3545a786170f2a))))) (q (q (q (q (w 0x1ec3cd8153037a 0x2c1c2a6878506c6 0x2e6003803d007e 0x1dfc05c81f50ef9) (w 0x7243c440b9916a 0x9f4597813d9e12 0x16c03085710f1a 0x15343c2807b0f36)) (q (w 0xf401f8007160e 0x4f20aac0b9074a 0x12943c6801f0776 0x3c436c852d0b4a) (w 0x2e41d281550efa 0x17c02d80610a9a 0xfc0038b0702a6 0x7e03d879b007a))) (q (q (w 0x3c41fd86a50859 0x35dc3bf88b5184e 0x37c3c880d71e12 0x1e343be83b307b6) (w 0x184002855d1fca 0xfc583815300ba 0x1e140038363007a 0x7a02dc07b0f36)) (q (w 0x2c1c02d879d0a02 0x7e01e803f000e 0x2e8436a88b91f21 0xfc583854d0a02) (w 0x1e0c0e58007007a 0x3543be405b803e 0x100448885bd0efe 0x38fc3c487770d4a)))) (q (q (q (w 0xecc1ed80cf027e 0x16c3ce80050f1a 0x1e1400f87830396 0xfc0038b0702a6) (w 0x9ec6944007807a 0x1c3cb401f8386 0x1c2508778800f 0x77c3cb405b8f2e)) (q (w 0xd9412d8c3880bf 0x11343c48e5f0aa6 0xf401f805b160e 0xd8c26580ac80f7) (w 0x1e143bb8f09015b 0xe9403d83bf052a 0x128c11c844d0ab6 0xf401f805b160e))) (q (q (w 0x1e5c0e58783049e 0x397a03dc0070ef2 0x19c14a82970cd6 0xe9403d877d04f6) (w 0x128c2ae855b0472 0x93c02d803f007a 0x17c3cd81cb0f06 0x1ee00387790f2e)) (q (w 0x114428086af0f09 0x16943c6827d1e12 0x72c3c1807b0f3a 0x2c1c3cb805f0f36) (w 0x17e01e803f00b6 0x1e3402f8b130f11 0x93c03d879d0b4a 0x1c3bc81cb0f06))))))))) (q (q (q (q (q (q (q (q (w 0xe43c6405f8f2e 0x8e43c287770776 0xf425185230ab6 0x1e5c127805f007e) (w 0x60201cc0070ef2 0xf6c1b183b3141a 0x1e3411c878505b6 0xe43ce80050946)) (q (w 0xfc3cb80070ef2 0xdc5134039807a 0x1c03083db0766 0xb6c01e803f00be) (w 0xdc589878c806f 0x1de425182390f0a 0x1e5c01e803f000e 0x9d201bc0390f06))) (q (q (w 0x1ddc3bf878500ee 0x924129823f0efa 0x17401c8783006e 0x17c3cb80070ef2) (w 0x33c05b878c800f 0xfc02d8b070f0a 0x1c3c4805f007a 0x280c3f740078f2e)) (q (w 0xe62ab87e9006f 0x85201ecf370acd 0xf601e8fb50d36 0x203201bc0370fed) (w 0xfe43ee403f8486 0x17612b858480b7 0x2f1a02fc89f0ebd 0xc6a030c3790752)))) (q (q (q (w 0x100c1c3407b875a 0x1244362867f06ca 0xac0028adf0a02 0x1dbc2a98029004e) (w 0x123c29b8b98816f 0x1ec33488a31226 0xac05b8767075a 0x38ca03dc5530052)) (q (w 0x1d543ab8077076e 0x940138b230946 0x2de3b7807b0ec6 0x30f410d84a30ead) (w 0x1dbc3af80b70eb6 0x1b1c32186c50bfa 0x1d740bc875a816f 0x85c11582230ab6))) (q (q (w 0x24443aa84a30eae 0x2e603d87630ede 0x1d6a06ac9111d61 0x55c08980d518a6) (w 0x1d6425187570172 0xa40128027016e 0x1ec3b1876f0906 0x2de36386430c2a)) (q (w 0xa4013822318a5 0x1dbc48887550c86 0x17a05cc07b0ec6 0x2e43ad80d50226) (w 0x1ec3b184830eae 0x1da435f88e30d8e 0x1dbc3ac85d1016e 0x1d7c1d28b328173))))) (q (q (q (q (w 0x2e412480d58ab6 0x1dbc012802b0eb2 0x2dc3b486c504b6 0xac06a40b98ba2) (w 0x30f206ac76f004a 0x1dbc06a8217047e 0x1b1c32186c504b6 0x2e42e880b70ed2)) (q (w 0x2e62e880b701fa 0x165c2ca8d372001 0x14043b940df8ac2 0x2dc24884fb01be) (w 0x11343b687690026 0xac05c844b08a2 0x1d8c3b784830052 0xf6c50740b780f6))) (q (q (w 0x8fc09383570ebe 0x1d6c59185330056 0x1d9c03d87630aaa 0x2dc2a68773000a) (w 0x230406a40b98ede 0x1d9c3af83db144e 0x2dc2a68773000a 0x3f5c3af40d58ede)) (q (w 0x85c11a87590232 0x1da405c875701aa 0x1d5400287670a6a 0x1dcc2aa875b1646) (w 0x1ec3b180b70a9a 0x12424640b98ede 0x19a43ae88a3052a 0x1d7c1ed831b027e)))) (q (q (q (w 0x2e425187570772 0x1459187670eaa 0x15342aa87730eb6 0x1d8c3b780b70a62) (w 0x1ee014802b00f6 0x2de03d849f0ed5 0x23ac471853100bd 0x86c5d181190c2e)) (q (w 0x1d640de84a10eae 0x9c01889110eb6 0x2dc3b48029004a 0x2c3202fc07b0ed6) (w 0x238c3af83b700ee 0x1d641148ba30c2e 0x1da402f875503ea 0xb3416f40b9816e))) (q (q (w 0x19ac47189550eda 0xb6c21383010eb2 0xe941dd87670ebe 0x9401587570172) (w 0x1ec3b580b70ed2 0x1dac250805f0eaa 0x12843b540b980f6 0x18544c7407b80f6)) (q (w 0xedc16d83010ce6 0x1ec3ab822b0ebe 0x17c3aa80b90eba 0x9401580b70ed2) (w 0x1a9c64340298052 0x107c1bf405f8cde 0x17c45f891306da 0xd5c461866b0cd2)))))) (q (q (q (q (q (w 0xea41b080270056 0x1da4014876305b6 0x182013c75f016e 0x143b9854f1692) (w 0x1da416d80270ece 0xac3af83a9016e 0x1dbc0148763004a 0x1efc82f8ae8804b)) (q (w 0xb1c0c78b28804f 0x1c012885a8053 0x17e1fe880e8057 0x2ca401485431fb1) (w 0x1dd2030c27b019a 0x246203dc7e9202a 0x59205bc2e70752 0xff43fe40b9874e))) (q (q (w 0x1c2e140cd8ffe 0x37e00385da81ab 0x3c600380250bbd 0x3f601280070841) (w 0x49e012800710b1 0x2bd209ec02510d1 0x21d20aac007004a 0x942df4165804a)) (q (w 0x61e01283548303 0x219a0c7c025151d 0x2a320e4c007004a 0x31aa0e5c007004a) (w 0x1c4a141df800e 0x1c45041e9804a 0x1c21441eb804a 0x94003841083f3)))) (q (q (q (w 0x8ae003837c842b 0x8e601280070511 0x17ca09cc0250271 0x1412121c025000e) (w 0x407a12dc007004a 0x1d1a136c025000e 0x22f213ac007004a 0x1c26e4279800e)) (q (w 0x940038b10850b 0x1c01282f68513 0x1c0128946852f 0x9400387308543) (w 0x962cf87cc800f 0x1b0424882e7142d 0xa8e09a85810e16 0x943e38fcb0f3d))) (q (q (w 0x2a8401540258f82 0xab617187be8557 0x3242e780e50565 0x22c471880870e22) (w 0xea42d3821f0362 0x204c4018df30f8e 0x32603188212082 0x1c2c31e86c10b51)) (q (w 0x140410f84030b12 0x160a156c5a7055a 0x4d410f81311e16 0x14042d382ad0f82) (w 0xb9c1d48a108263 0x1ef43fd8403026a 0x4c2156cfbf0ffa 0x32428082ad0522))))) (q (q (q (q (w 0xa442d382e28193 0x22445842ad95be 0xa8a157c5a30522 0x208441385010b3e) (w 0xace38588628547 0x55c0ac817704d9 0xd411186850b7a 0x5661598157826a)) (q (w 0x5de45188650b51 0x2082111c403142d 0x18ac409422d845a 0xae680488208567) (w 0x207440683db1051 0xf6c56242bb9512 0x3efc15d8caf1dee 0x3634718870b0d22))) (q (q (w 0x10a15dcadf1512 0x159c1eb84e309c2 0x1a544798fa11242 0xb1e020802a8087) (w 0x159a167c1bd1b45 0x36d424042d38dea 0x3fe216cc4570ac2 0x20c40042dd853e)) (q (w 0x19dc09340839056 0x32b46bf859885c3 0x30c43f742e3882a 0x1eec2e48c3485df) (w 0xbde3f787e70f46 0xc061ab902912c9 0xc0e6a180051a91 0xc163d585b10f49)))) (q (q (q (w 0x272090c1210461 0x411a189c6a713c6 0x146b082e318e6 0xc861fe88208637) (w 0x353a191c6db12c9 0x145c152406580ca 0xc961478ade854b 0x722170c2e10615)) (q (w 0x8c5e0430b89a2 0x143416e43279a02 0x23345c642a5854a 0xcbe14980648653) (w 0x226044869101e5 0x7c06d816300b1 0x5ac1504059846a 0x23e047814481e7))) (q (q (w 0x3b20a2c2e70621 0x12645de40ed81e2 0x1662078cb2d0982 0x58e63d8595054a) (w 0x40041c781a716f1 0x24b445a84a71a4e 0x5ae2ae80050532 0x2e0a0b1c56102c5)) (q (w 0x10020d3c6c10d22 0x3f4400442a18946 0x3ff400442a589f6 0x1d24211431189f6) (w 0x2a40554331940a 0x3de07b856a8153 0x18449e80d10659 0xcf62af824504f6))))))) (q (q (q (q (q (q (w 0x213a1a0c3b31445 0xcb21a1c005067a 0x3f21a4c575148a 0x24410840fd8be2) (w 0xa741264211847a 0x127c8218aa2847b 0x13341fe85c90aae 0x70408783fd105e)) (q (w 0xfec14c824d8b92 0x217441743539562 0x20b45cb86bf021e 0xff4417836506a6) (w 0x17240e08557021e 0x26fa1a9c3fb0532 0xd940e082e70aa6 0x4cc043894086ab))) (q (q (w 0x8ec1d2820d041e 0xb9c1aa85c9116a 0xff4417845106ca 0xff441683fb021e) (w 0xfec1a985990a86 0x93455841339562 0x2182106c3fb0266 0x150c099820d0476)) (q (w 0xfec1a985990b36 0x4ce54482091562 0x30a104c5650185 0x1222099c5650266) (w 0x17240b1804903be 0x1bf436085e70382 0x1cdc1fd805f05fe 0x120c40e83650af6)))) (q (q (q (w 0xa94637405f819a 0x127c3e18aa30362 0x17220efc3fb0942 0x20ac0b184a31112) (w 0xfec228844d105e 0x17a106c82d019a 0x77c416820d0aa6 0x334133881d0266)) (q (w 0x358c411405f9512 0x1f040e381630092 0x30ea024c57b0aca 0x128c02441c79966) (w 0x71c26d8aa3093e 0x4cc1fd8357054a 0x33402f83df07fa 0xd407e808e8093))) (q (q (w 0x1260248a8880bf 0x23e41783fd1045 0x159a07ec3211059 0x1b3437e88d1078e) (w 0x232c57541c7899a 0x43c54441df85b6 0xc72024c04907f6 0x4cc0e386c110ba)) (q (w 0x23c00480fd099a 0x1b3c1e940fd8092 0x4cc59e89210dfe 0x13340048aa3089e) (w 0x3f2024c049011e 0x19b2024c049093e 0x23e0dc86d712ca 0x23c3dc8a550fa5))))) (q (q (q (q (w 0x3f616b81c8811f 0x4ce44a80f3180d 0x7e20c6c18d0581 0x28ac1b941b98d82) (w 0x26742c041c7876e 0x2c1442a83fb05ca 0x391c6028466841b 0x8c44b380d317d2)) (q (w 0xa12069c1c3047e 0x14540e4424d827a 0x113446d4285972a 0x1ef40e080648583) (w 0xc7640287e71006 0x22442f283cf01b1 0x12a464a8a488643 0x5f418e435389fe))) (q (q (w 0x127c06b89fd001e 0x292c5728f2715be 0x85c74480050016 0x3e1e0855b04a2) (w 0x4ec48382611815 0xd4c3eb81b10fbe 0x292c4fe8f990f72 0x3c9c0028adf0b4e)) (q (w 0x85c744800b15ca 0x3c541e0855b04a2 0x156c1288b45001e 0x3cc25b400f8782) (w 0x4ee44880f3896a 0x2ce475983090d62 0x11a40bec7270fbe 0x1f24265893e8613)))) (q (q (q (w 0x153c18481bf114a 0xc762348363209e 0xc2445d80951f31 0x1bb425284bd20a6) (w 0x2456f800f063a 0x141b1846904fa 0xc2403b814a812b 0x156c50c83bb1a3a)) (q (w 0xedc04a824f0942 0x11a413e800905b6 0x1e8a04ac00506c6 0x153c2a887a90dda) (w 0x6fc22784cb0d92 0x2543d087b10562 0x9f456f800f06c6 0x1bb43f44095800a))) (q (q (w 0x1456f8551157a 0x156c1dd80968297 0x1efc35f824f0942 0x205422787450d32) (w 0x162a04bc14b04fa 0x11bc35888b90642 0x156c6d2824f1c0e 0x25c7df83bb0dda)) (q (w 0x29740df844f0296 0x2b7c04a87d5102a 0x11a4002827d0012 0x46431789de812b) (w 0x3bb204bc8230f82 0x11a43648c8f0526 0x1b3c00c80f28233 0x113c26585dd0232)))))) (q (q (q (q (q (w 0x3c201806b209a 0x292c1d2800915be 0x310c4064119800a 0x145258119158e) (w 0x203208cc3a508d2 0xc262348ac704b2 0x27c21f812d1fcd 0x1ac252812d80c2)) (q (w 0x3c0e1801f0612 0x9ec122846904fa 0x2cbc7df81f5074a 0x44c03a81de8613) (w 0x8bc49587e91dda 0xc2408c81bb0382 0x91413d83a51f7e 0x11a404a81f5165e))) (q (q (w 0x1ac3e2409584fa 0x1eb440f81751f86 0x3c0028adf0fde 0x233c7f34119874a) (w 0x128c030843f01f2 0x20da0bac24503ea 0x514035801f025a 0x5d440f88390232)) (q (w 0x2cbc12283a51f7e 0x9f40078adf03ea 0xb5c144401f800a 0x18c4348886b20ae) (w 0x46603b870b0d0a 0x83c043825705f5 0x4642c5412d8516 0x1f1a08cc403025a)))) (q (q (q (w 0x462096c7c9028a 0x4660df82290e6a 0x1eba0bac2130fb9 0x4b408c87b1028a) (w 0x2b7c201838302ea 0x46624f8d1d0012 0x2e5c2fb80ed0299 0x1ea440687c11042)) (q (w 0x4643eb88231c86 0x1e0424f85431a3a 0x8ec1d28ad10946 0x9f4007841d116a) (w 0x2d1404a801f000a 0x7f419740ed8e56 0x208c3f587c11042 0xea438d41198fae))) (q (q (w 0x3c31e86910342 0x1456f84030946 0x1e8c5fe87f0825b 0x7f469841458fe6) (w 0x162c38586c1025a 0x46420181450526 0x2b7c00784a3093e 0x14525827d0012)) (q (w 0x207c0fd87ee8233 0x322408c87db0f5a 0x140078adf01da 0x1cac5a28095003e) (w 0x19483140ed9f7e 0x20543f48da520be 0xb9401d406586c6 0x2b7c22889bf191e))))) (q (q (q (q (w 0xedc194403b800a 0x1f2401a8141026a 0x162a01dc3bb0076 0xe7c1fd808713ae) (w 0xeec0028adf1922 0x7fc31c80b28233 0x18c413a8f06825b 0x5061fd858b0e16)) (q (w 0xb5c0968087120a 0x1f1c1db8035038e 0x372403b803b0e7e 0xb941dd800515be) (w 0x2b7c149805b0232 0xee0008009000a 0xd44df85f7136d 0x1fc45cb8077076e))) (q (q (w 0x1fcc3e887a30f76 0x34fc0328cbb0076 0x9f456f8781093e 0x32240078001000a) (w 0x85c04a801f0dda 0xee1dd855b049e 0x71c1ce82d70281 0x1dc09682e5010e)) (q (w 0x382c83080350232 0x12f43e282931022 0x1f6c3d6873b0fde 0x322410b824f0076) (w 0xeec37680010ab6 0x2404a801f01da 0x1456f8b4504fa 0x24ca00fc72b001e)))) (q (q (q (w 0x12842ad8837123a 0xddc3d1403b847e 0xf9c1b18fb1047e 0x7cc46a86510b82) (w 0x169c0df828f0c6a 0x3c000800515be 0xeec2ad8217039e 0x41742268aac80cb)) (q (w 0x1e8c69f87af0b82 0xda42eb823f0942 0x98c0df828f00ca 0x40028adf0b4e) (w 0x156c10b81cf001e 0x29647c840658776 0x9542a888970942 0x73c14782a70fd2))) (q (q (w 0x2563d385a704c6 0x8fc703806d0f7d 0x156c10b8065012a 0x73c147800f0776) (w 0x2b7c2d38263037e 0x24744094065800a 0x134250800515be 0x3c4068abd1d0e)) (q (w 0x1940028adf0b4e 0x2b7c2d38f9880db 0xab43d74095800a 0x1e8c52587a9012a) (w 0x256007800506ee 0x113438582f30f5d 0x2082076c78b120e 0xe9407687a904be)))))))) (q (q (q (q (w 0xd8c026823f0ab6 0x2b7c147800f1a3a 0x3b613181bf000a 0x134299854f1b79) (w 0x1b404a80ed0942 0x2b7c2d3800f00ca 0x1cf47d84065800a 0x14c431a8d6911aa)) (q (w 0x12847cc84b306d2 0x6fc0e782a7001e 0xd8c56f85a704c6 0x12840d1406d800a) (w 0x169c0e782a700da 0x1b6004800515be 0xd8c1ea80d91029 0x1c2c38485e70d96))) (q (q (w 0x210204ac1bf1f22 0x15343d78813015a 0x240368a19012a 0x3c0028adf00ca) (w 0x189c1e48e0480cb 0xf9c3e283630076 0x18b40f988b90ca2 0x382c63a822700ee)) (q (w 0x107403287ad1022 0x98c0df82a7001e 0x1cac0028adf0b4e 0x7c41a8403b803e) (w 0x15343d787c70bae 0x128c24f804d0712 0x98c0df81cf051e 0x1960028adf0b4e)))) (q (q (q (w 0x128c24f8d1d0099 0x3c032406d95be 0xee00f872b0076 0x1c2c31e82c712d1) (w 0x49400485a710c6 0x1456f8551042e 0x1ec435e87a680cb 0x1424f8d3e812b)) (q (w 0x182c08f81b2815b 0xfbc26884cf01be 0x1eec15a87ef015a 0x1943f987a30e52) (w 0xa3c153800f0492 0x14092800915be 0x100c24f8dc080cb 0xae2056c7eb1fd6))) (q (q (w 0xa9c251849f0262 0x22456340d9851e 0x7042f380d9012a 0x18f43488ed3015a) (w 0x292c0ce870b0d6a 0x156c1d283bb1f7e 0x169c153800f00ca 0x14092800915be)) (w 0xcb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1121514518876684440),(1,77077470577593456098975911),(2,17114800353),(3,15385161086951452483588),(4,16712024175),(5,136904298913945),(7,139104932864153),(8,38690238368600706582487081),(9,1121526615115612389),(13,576530579211067433),(14,626473226929584262766285521048),(15,136904298168384),(16,792351145461640688917201862716),(17,968380584794800279),(18,76170813101858233835839528),(19,12544542628192113197076),(20,8744625989032852390048),(21,4),(22,1121514518876684384),(23,9298212981919142182996),(24,1121523315238166681),(25,631424684338825108086054199478),(27,5111731775788982653568108353699894),(28,4624840038497119184745536651190354),(29,136904298168373),(30,940910600596104818265989029941),(31,123159664369750),(32,188421),(33,1032518163355360745403844280324),(36,1121519466879885407),(37,13691617436),(38,756675114666213429),(39,77077839584549566758051999),(40,5132004285198932481096193146159256),(42,4686004472808932286489),(43,70730425273416698349395992),(44,76473745578086434342346904),(45,579425458261770326186840719410),(46,14093889002893308837949),(47,693275741697952910979583254553),(48,9334921797192333459616),(49,1376393),(50,76473745582583986520596532),(51,77078356174458872432959669),(52,15034097870),(53,76473745582603227974934615),(54,9372067511660111200309),(55,70730573171665299198640192),(56,4722929488354310004818),(57,9408870920118200631479),(60,213308745646101),(61,14094321378694777528404),(62,873797844385079445),(63,873797844385112213),(65,4624944044803342865418744242823193),(66,1720445434923434071),(69,9371954894728305049718),(70,152837887819799),(71,554655172680776407005164060780),(72,873798943896707223),(73,69823066997088299727077529),(75,4746613736369916075418986129801236),(76,846777347407585433),(77,89468997018539962955251748),(78,1657385142521962537),(79,75264155630643657657573528),(80,9408812373322172489902),(82,309520676859702900722970042393),(83,1121499673590669460),(84,628948803522168400258874212477),(85,136903694672053),(87,579424855422381217925523898464),(88,12544240884268099321881),(90,58657297045785808293186065331894550613),(91,35667112131299693168336916),(92,4685936921015692746837),(93,106394106211225743292973148),(95,76473745600604432546308249),(96,4722938508749046554649),(97,138551351058557),(99,76900059170337321875403334687700850179115888931061553592440023802827019575334),(100,313095671064060658888719172182758237585463),(101,15033630809),(102,1008923977160843328),(103,576517383662526549),(105,41543425767695390326904899190176120984),(106,217708402933764),(107,139103993372840),(109,76473745578086434208088216),(110,1121496924677111869),(116,158333969637400),(117,1121514518876709044),(120,71335294236799458801410210),(121,13355938164705535475716),(123,940909692241483572476843360277),(125,4722929491653448925232),(126,46733875052548),(127,579425459885146902349816152117),(128,616561847342982539574571638920),(129,106393736843944824777932884),(130,70728802032010650830323800),(131,11678343333),(132,9408979017505716224192),(133,1126026914798297251),(134,8486524692189158899862),(135,140203504943297),(136,31133418937806549493817369),(139,69289741696796573780939395931612790852),(142,623990696467332667295549538386),(144,824258248953847956),(146,139103993340085),(147,392),(149,1135012665723953216),(151,1148547113099509926),(153,1630363545429123076),(155,76775054650744362369351808),(156,56077777690628),(157,15237506060223909740548),(158,3186692),(159,3800466178929919860761),(161,229264885522485),(163,1121499673590669333),(165,1121520015226363988),(166,10330559516385485258777),(167,1126026914798411939),(168,7708157523876733414250440402075733),(170,8518876981115259980619280447586308),(171,1042383295810565264018587721732),(172,21270224108096576810401340684299870212),(176,75263897380735173287911577),(177,9408897949963040325815),(178,3219460),(179,572013784303673431),(180,102767181178422669022642258),(181,77078356174458872432959671),(182,38690238328048516579344404),(183,841868141094023718949161156661),(184,9187487472684585361560),(185,75566571647587285735071916),(187,124825649622811528627937321),(188,616563358574147622445000335528),(189,14056954971902741749801),(190,1053967669210759220),(192,3284996),(193,569508035411300779773693984918),(194,15436701895),(195,53331750125572),(196,563006585048932388),(197,114857251058300662884114517),(198,58337681387913517202735264),(199,4295237656),(200,4686036009553746427969),(201,4686036009553008189505),(202,38387748686306561579532329),(203,76776087740495375190974559),(204,846819903538944344145236099157),(205,7121289990348177973408),(207,69519950053424309927411839),(208,846820506821127390865136476242),(210,4624864813618514173659911723663452),(211,15532653962653812375639),(214,4722938493904699932727),(217,38387748699797567641518105),(218,9298212980815133786209),(219,1711436583045472316),(220,127243796409965758881562628),(228,5100634116),(229,11363536653766646636548),(230,139103993299137),(233,4722848424661401477205),(236,9298023803244316721208),(237,1535797850066878517),(240,14020097521897922273333),(241,1711437685778587701),(244,8376907545761727842981900853067780),(245,41785804333060),(250,136903694753973),(251,76473782516629822240194740),(252,108203214751035349379940356),(254,819747501359177781),(256,864791195288797241),(257,1035951068255592550),(258,1035933475398148160),(259,33249260510087580630835241),(260,12885958781),(261,71939609631215274062962839),(262,294039692281836701113804727609795441123429),(264,58639654561374146215035033),(266,13577299087540655497220),(272,29319845619332384710647833),(273,14362337375),(277,1042376646386529518625174773764),(278,1035953272982888534),(280,824258248953856148),(283,869295345141883030),(284,13577299093039622922244),(286,9408708769088319774873),(289,846786653651262990050719612952),(291,6936791016167085154457),(294,7315693572),(300,3813548622131431893012901215772754),(301,69276682502246),(302,12885581888),(308,292184982837843487968727572500),(310,12544348966808113586180),(311,11364203261286811893856),(313,4686036001304858722349),(314,342302711490060292),(315,54407860673282948014211112),(316,1029997245735304188209695965188),(319,77077802691061419875950755),(321,9335178529862038495389),(322,13134536690776366456836),(323,138552223989949),(330,140203504885953),(331,99135053515204285146800132),(336,75264081888720952017477785),(337,5111736737220509575614982842146857),(338,140204444467311),(340,4612100385331395076137),(341,169328549208114),(343,38388006855147504011763737),(344,83569662271512),(345,126459138826324),(346,4685954935412054540329),(347,2535568624824790168057856701931552),(349,628943061456706241733768167479),(350,569521331565931453671499595861),(352,292187098531873335008697925673),(357,579413973466483998756365140023),(358,140203505017047),(359,6715371503096569421861),(361,14020579463684980449372),(364,9408902456311916609732),(366,140201558532279),(367,628948804112666891293381369941),(368,7114162251),(369,9408965500658379243678),(372,1040435979809480854),(375,103371570112087107769737303),(378,819753549076562071),(379,4624944051454796425877594774970422),(383,208915598581825),(384,38689684997806442070900824),(385,138555176779905),(386,1008911879848861720),(389,59930564984836),(390,67706635115487758793293976),(392,140204444205167),(393,1589831148111405097),(396,4058720595963330175017),(397,631425893818128127314141823182),(399,138553498542164),(401,1589841044588822625),(402,17046183999),(403,69521167601592367714730146),(405,12987079838376823324757),(406,1139548159712133276),(408,316945294780789573609169788969),(409,38690312232148091496046633),(410,76473782480591128341561539),(411,12581251468755213189205),(413,314472436869256960633098338369),(414,76473745627643073344741544),(415,96720264359779574422683701),(416,250093510197310102144522035241),(417,77078356174455571414950056),(420,9335178529862038847676),(436,762639979170302874848474865714),(439,626473226486938992032867680436),(445,38387748668289965993197653),(452,9371981916326069272660),(458,126458199531639),(464,579413973023469395465476694066),(499,1441221704109432873),(502,76170739314888537141149823),(505,16913268957),(506,495454789795766322),(507,111229809237436498082275393),(508,579410346246010551577348571186),(512,75263897380735173287805081),(519,579424853355945021715967025217),(521,139653010940118),(523,1126029113553232035),(524,3948058148666884923433),(525,4722830406963887308887),(559,1540300897455366214),(570,8449631204041739903144),(571,1121522216329855057),(581,621501517061043527798427017308),(595,140204713033918),(601,864790095777169465),(606,68915487143616995340050551),(631,623979814954544678693212225620),(632,139104127639708),(633,123153960394836),(636,11363757346092111798297),(657,136903627645081),(689,579424855422381188235152506965),(694,572013784035197013),(707,67708000228597907930349720),(713,576530578204713045),(734,3449129),(736,69124237313667704372991300090091462706),(739,14093889002891899494455),(741,4722929483404359933988),(742,3121493),(743,3547457),(746,864791196094103609),(747,93090424349585941761245209),(748,1396185707231764502),(755,1896080320886358066),(756,12544348973408136634373),(757,4722929488354914041941),(764,3449113),(765,1121489221854093317),(767,3547417),(768,7140121263267935896187938829500440),(771,111229809516723451955486774),(772,9408965506706834194615),(775,1535792350696718391),(777,139101912703165),(781,579423644946827892085540667445),(783,12987079853770187407440),(787,1866199586675567109017255218135060),(788,1927605518277951538),(792,3449141),(795,3547445),(798,3449143),(802,111229809507663471310438480),(803,186922883014661),(812,103371644106268575536021592),(815,3252549),(818,3137889),(823,3481929),(824,11806492703664235782176),(828,500950148459608887296795198953494533185561),(830,140203504885943),(833,313097665108932881710398369909843518177330),(834,3449173),(838,38386789365533939371253785),(840,3449175),(842,3416411),(844,1878065922376876082),(847,3800484194429753286741),(852,3514721),(853,1720444884563533889),(857,292184982837861504016706060338),(858,3449189),(864,3449191),(869,3416427),(872,6490935641533378873900321536245820),(877,3023201),(883,68915560935102388437794964),(886,1121520016703365303),(888,14020552415698937159772),(890,128658162294893),(893,136904700624980),(898,3137905),(899,9408879931715770310831),(905,1040449724778733747),(910,28412966877251568434323481),(917,2064508),(922,5608206545964795052037),(930,35667259736771980396216361),(954,1720445434923302967),(963,68726859587681),(985,68916667735237711140741220),(1018,64684246446167281873076265),(1063,77078356106901579084865717),(1079,1148555359436914895),(1083,1126029114962755762),(1084,240188780772717486579110027289),(1086,1008898684031328296),(1087,3481957),(1090,8264952076524132671509),(1096,3383659),(1099,7768479826514356864339480251113497),(1100,4353918045687124762674),(1106,3726625153941189763097),(1109,1121496924677259414),(1112,4722938488406671867926),(1114,136903694753975),(1115,1711438235534368828),(1116,3383679),(1119,3416405),(1121,1477236209624981574),(1124,67706930267897636680532004),(1130,3514709),(1135,1544799549951459378),(1136,139101912670389),(1143,186922882998277),(1145,3416445),(1146,1711438235534327873),(1147,1121500773102297238),(1151,828762948695810071),(1152,1535780805421834265),(1155,1720445434923245630),(1156,14093889002891899494462),(1159,136903627571353),(1160,136903627546777),(1163,136903694655641),(1166,576530578204721239),(1168,1711438235534450780),(1172,855785096552554646),(1174,1148557008100139191),(1178,38386863053415099488682022),(1182,139103993299125),(1189,1396172513696210985),(1190,32644797613788317690273874),(1194,195720251220053),(1195,102762089264516544363667481),(1197,13208620922792378687586),(1199,1603350193599430733),(1202,1657395038999380065),(1203,1121499673590669476),(1205,1657393389597630512),(1206,76471605598141849628164254),(1208,572016533485396055),(1210,14430134434),(1211,1071983718196240547),(1212,1711438235534458977),(1213,12544200349672563974164),(1218,208915598770273),(1224,1585320401323089985),(1226,4685927911616609263671),(1227,316950433342838351573340012594),(1228,9408708773487305867414),(1234,12987084341976450695256),(1235,12987084341976450695253),(1238,871548476862227120910439555097),(1244,1387141674337476644),(1246,1076483471210889374),(1247,4353913543185935155250),(1250,14093889002893308837953),(1255,67707741568805226312007745),(1260,115759370031484460199510048),(1261,77078245381398391103668382),(1264,14093889002893308969025),(1265,3481969),(1266,140204713033950),(1271,3023169),(1272,136903694753961),(1275,1126024165750923445),(1276,12987651865350568083540),(1277,3449161),(1279,1148555359705424094),(1281,38690238368600706784075858),(1289,30528992921487383668080676),(1290,292183471422314553749837234226),(1291,1753174),(1292,128658297356387),(1293,84),(1295,77078245372386793534046367),(1296,1148555359705292983),(1297,250093510012824647008917037097),(1298,1531279404817907797),(1299,1531279405153484885),(1300,1531274456747122756),(1302,14020088499305169035317),(1303,14020579443893771149404),(1304,564556275180358766082416378007),(1305,9187509976388265722025),(1306,115460902140262185182421086),(1317,139652339515511),(1320,3121521),(1326,128658162163796),(1332,54504919575507741254794359340167012356),(1336,792320314347832162433349623833),(1337,1585337444088905815),(1342,1008928922883293336),(1343,940910600817636908125599350869),(1348,139653010866271),(1349,9187446928192639074328),(1352,376372462254893163423398895669),(1358,248),(1359,4722830389369419259945),(1361,1026943874704900191),(1362,123159664386132),(1363,1008923976355536948),(1371,1474612),(1373,1144039664039944292),(1374,139652338999380),(1375,15034138713),(1379,1053967671492370518),(1381,1585337444088922197),(1387,1121501867177443392),(1388,33249260510085932907159634),(1390,1035933475935215680),(1391,2080894),(1395,15532689993650257150002),(1398,1139548160517734604),(1399,628938223096709281948654305302),(1400,15033114711),(1403,136903627448473),(1405,4722821399764162748496),(1413,102762273749971679968665625),(1419,15348267583411273302101),(1425,136903627563161),(1429,8707894651364081942692),(1431,1121520016703365301),(1432,15532572889063621042201),(1435,1035926878865449012),(1437,1835104),(1438,15033409629),(1440,93696436785893249061896230),(1441,2393566998798442753975027784630297),(1443,38388006850642804872822837),(1445,131403519197352),(1446,316950432568012046783952322613),(1447,3948067147619131342889),(1448,13577380167729392492585),(1452,4612082381927599218713),(1455,136904298733721),(1457,58337607600934473182716053),(1458,15680308983885810114601),(1481,4624840054214150990941692652855361),(1483,15385116041060580737074),(1493,1531292598688981012),(1494,1884262),(1495,1490998),(1496,1711438235534270524),(1497,69218530291297490912559260),(1503,4686036009554216190017),(1504,69520023853916902279889046),(1505,76775054497614274967363687),(1509,14020102025496744173621),(1512,1540300897455366166),(1515,9408807852129016660127),(1517,140203505017022),(1520,1130506872912519316),(1529,1148557008704118959),(1531,15533194461137402052628),(1538,107212853936277),(1540,130870942632534542473691184),(1544,9372081023009689092150),(1545,4722929488354981150788),(1546,4722861937659306844245),(1547,563008784206405717),(1548,1711438235534458965),(1549,14020102025498220830805),(1553,64987548177061670326337688),(1555,1148555358832697527),(1557,12544348968460132958285),(1561,1121500773102297254),(1569,3813548622129218283724056069578834),(1571,76775054497614274967363639),(1578,69520023853918551547347096),(1585,1031425481885638808),(1601,819747495520706613),(1602,12080275508),(1604,12215287859),(1605,3984960646214394241109),(1606,4686036009554216321089),(1611,1715936335791538231),(1619,115460902284394965444321342),(1622,13825851550),(1623,103371644088248671415205970),(1630,140204511314015),(1632,188023401357399),(1634,4665518774182414040760486934003794),(1635,11806353092076256960537),(1643,9408807858725817925782),(1644,1148557008704299201),(1648,4612122903329531953177),(1655,9408915964910835785879),(1660,841868748213638504633485402194),(1661,9408979025751919263937),(1663,13134617768217264169001),(1664,13020618931),(1666,860287595661549730),(1667,9224444023324234539178),(1670,1022418282630906004),(1674,126458199982199),(1675,123159664853081),(1677,8412724221584354345055),(1678,139653413519479),(1679,1008911878305325140),(1685,128658296299604),(1690,126456052047991),(1692,138554170441837),(1693,1026926279431847985),(1695,139653413257335),(1696,8412580087704446599229),(1699,139654889996417),(1702,1531277205324603417),(1704,4058747620860099223637),(1706,68915892985504563731906708),(1708,113812339941558),(1712,77078356106902678596665534),(1720,8781704146756165746787),(1721,14020552422296006926428),(1722,105565196886077),(1725,123158188269652),(1731,9371756729744946544724),(1734,139653010686081),(1737,1053942376752324662),(1739,9187347846801680384148),(1744,13020602547),(1750,9372081023009689354326),(1754,9224435015574619766949),(1756,105565330767935),(1757,106663500767381),(1759,108207494967686874723516454),(1762,1387207645035118597),(1763,792339659780775504420849483836),(1764,579425457818976410823773536280),(1770,115460902140232498301288542),(1771,14020390286112351821916),(1772,14093889002893308911681),(1775,1121520015226871961),(1777,579425458704555281634552528956),(1779,1445711010085642281),(1782,1144039657127600228),(1791,1040455773703495846),(1792,4746613740603038102058592031440949),(1795,810740298682105893),(1797,125354526933081),(1798,117657945448533),(1801,1026943869000851556),(1802,76775054497614274967363671),(1805,1053965470992965738),(1808,15033073745),(1809,886435798775245876927977603158),(1821,15237542086271746850866),(1824,123157382692915),(1828,12544457057050414473301),(1829,1860051523867394101),(1831,13023973326523772608534),(1832,911194597273169867031729274945),(1838,103371644106263070327423064),(1842,1031449121855570101),(1844,131407344877727),(1854,4353913543185935155253),(1857,878301993499820183),(1860,136904298651801),(1862,123153960378452),(1864,4722929493303454564432),(1875,292183471348527576355487383602),(1882,1008911881727909940),(1883,1035951072483483750),(1884,69521647307008072653439028),(1885,4624944051454796070051438475780160),(1886,1026943873228742756),(1887,841868142570010942825430515765),(1889,68915413302575512928550968),(1896,579424855422282109042209497152),(1899,8486502191235264503958),(1903,14056995498251604688981),(1912,579423645315762800498437824606),(1914,70729244560186695968530496),(1919,10201342041),(1926,9372081023009689075764),(1929,8486529178192841777176),(1940,70730573171665296513941568),(1943,1026920782679015475),(1951,68915856024446474218356820),(1953,8486511185784699068518),(1957,38690238328053464515911700),(1960,75566313280557171493740712),(1962,1135033562014990397),(1963,554662729721599675036375105684),(1964,108207273579730894349721696),(1967,9408961000904961990831),(1968,264949696994119442450107220009),(1974,13135108706756538835008),(1975,125359358738501),(1977,911193389232974122921294086241),(1978,67704568827912537238110292),(1990,1139548160517480629),(1992,1720444884563640385),(1995,1531277205526192148),(1996,9187518950598547259445),(2000,16913268829),(2001,125359358771293),(2014,102767992853125728721059860),(2015,1753171),(2021,576530578204712985),(2023,12987084358469326438485),(2025,38386083223296327902744487073223475351),(2027,29319587324378007657021465),(2030,106390194929469983778414617),(2031,208915598712929),(2032,1139540463868977333),(2038,4722821399764632567893),(2040,576516284150898773),(2042,1148555357826056374),(2043,8539459001830422094901792951910450),(2047,68726859595873),(2048,140202699579566),(2051,117659958689843),(2055,7121289990348245082272),(2057,1144039664710877279),(2065,1585320401322909721),(2069,1148555359436857534),(2070,9408965499558330638510),(2073,569521331565818863680815333461),(2074,103371644043193983443836980),(2082,9408708775685859311775),(2083,1148557009979555999),(2084,58035080853971410025447465),(2087,68916667735237712751018066),(2090,569521333927353424920846172242),(2094,10201227288),(2099,9335178530961281777844),(2101,1035953272983052388),(2102,77078245430942385722540224),(2107,139104932946149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1866953 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6c17c8d3b0a59 0x27c373807506e6 0x2b7c22f806b094a 0x140928009001e) (w 0xeec1d281c3046a 0x22634886850156 0x25640f89551045 0x25448387050111)) (q (w 0x140928adf0d6a 0x1f02044c0ab0776 0x347441182b50942 0xa3c7c880851576) (w 0x1efa04acadf0b4e 0x2af4406819500d6 0x1c2c0448811102a 0x169c14782a7012a))) (q (q (w 0x3efc002800915be 0x1ae09280ab0776 0x22c457781b30f81 0x347462a80870226) (w 0x128c631849f1782 0x70c1d283bb00d6 0x2403280ab046a 0x169c147800f024a)) (q (w 0xec55b800515be 0x18ca007c72b003e 0x7e13787c316ca 0x189c3168e3b1f45) (w 0xee1b180770bae 0x113432983dd0371 0x204408d8a710442 0x23246bd8db90fd2)))) (q (q (q (w 0x3224065803b101e 0x1aca01dc2630baa 0x41743d5806587b6 0x1ae06587a70f5a) (w 0x175406587350075 0x1f6a01dcc8900d6 0x1f643ea8c8500ca 0xee0658c890076)) (q (w 0x1f6c1ed8901144d 0x1963ec87a10faa 0x1a141b688ef01f9 0x408c11086a504ca) (w 0x22614683db06c6 0x155435940958196 0x30140228b62815b 0xffc4ec8774808b))) (q (q (w 0x165c5a582be81b3 0xa747418cd681bf 0x36456f80df0536 0x7b40cd812901ca) (w 0x7bc2a18da1008a 0x11f419c40d9848a 0x12c0298ed700d2 0x1fc6dd830d14fa)) (q (w 0x11423f819b0252 0x32c06c8d9703ca 0x91424f8c6312ea 0x1a60ab87c880a7) (w 0x248453f8d930f62 0x210203fc5650ace 0x1554573406980d2 0x1a42668e9108ee))))) (q (q (q (q (w 0x278c30381c11b92 0x241b1807f0dfe 0x984029882e80d3 0x1bf43038bb11242) (w 0x127c2b283f30db2 0xa5429181f502f2 0x1a14477806880ff 0x127c1d2829500fe)) (q (w 0x1a629181f502f2 0x10e4d380430d45 0x278c03fcb5104d9 0x366385870d0d0a) (w 0x2cf40fa80690785 0x37e61581c880d3 0x1f6a076c363117e 0x28b43f340a5814a))) (q (q (w 0x1aa44d340fd8fa2 0x47e51387ee8233 0x59208cc1190e1d 0x168409387750e52) (w 0x49659d8adf07fe 0x4941ff85a10231 0x46659d83e915be 0x1c043548fcf15bd)) (q (w 0x49e2a6837a824b 0x128c809812d906e 0x2cec1f480310316 0x4c608c856515be) (w 0x1a94342812719f1 0x16841f48127934e 0x2cec56f83ff06c6 0xfa409281310942)))) (q (q (q (w 0x49659d8adf0b42 0x16841f4849f0de1 0x3d52098cb3b15be 0xfa42b581311786) (w 0x2cec56f85a10aca 0xfa47e74125824a 0x1aa459d8adf0b42 0x2a2092c1250e02)) (q (w 0x2cec56f85a10942 0x3c2098c119024a 0x3c6619839b030a 0xffc05484a30579) (w 0x16841f481250262 0x49608c8b3b15be 0x20840438e4f134d 0x1604145850111ee))) (q (q (w 0x3da098c395194e 0x1c2c3848bf711e6 0x2cec56f85a107d2 0xfa409880490232) (w 0x12459d8adf0b42 0x47207bc119024a 0xa2c48485850a66 0x27c24f8a3111ee)) (q (w 0x4c655f82350386 0x14cc2a7849f0239 0x2b7c2d0856507d2 0xd3c05a861e8283) (w 0xc3c176834d093e 0x24c0a480910826 0x13ec00488f71866 0x5042c285810516)))))) (q (q (q (q (q (w 0x2b7c2d083e90262 0x8d40e180491676 0x159455f80f70232 0x1d47cb4091824a) (w 0x23cc2b58261014e 0x24438587090d0a 0x2b7c2d083e9157e 0x128409281191676)) (q (w 0x127c1f6409181ee 0x49404884a10aca 0x2d659d8adf0b42 0x2cec2d084a30115) (w 0x2d456f83950122 0x353412140f7824a 0x78437e86850d22 0x15947868dad074e))) (q (q (w 0x3dc56f839503de 0x4940248091016a 0x172a048c1191676 0x30ac02f87a104ea) (w 0x1bf434285f90bd2 0x7641b183e91bae 0x2cec2d782770aca 0xde40f784a3054e)) (q (w 0x158402b809a816b 0xa2c4fb85bd19c2 0x2ec461984590dfa 0x1cc00183270226) (w 0x8d462a826718c6 0x16bc15380910946 0x32c05a40f79676 0x128c25940b581ee)))) (q (q (q (w 0x10d207bc0b5054e 0x158402b80e706ae 0x16f435489f70136 0xc9c37e870108b2) (w 0x99c63181131762 0x3bfc07b84a318aa 0x16bc05a821700e6 0x24459d83e9054e)) (q (w 0x5e460b810480af 0x3bfc02b8ef5116a 0x1e1c42040579676 0x128c0048b3b00ae) (w 0xa8202bc0910cfa 0x8da02bc0570a46 0x309c2529001071e 0x1bfc4f1896480e7))) (q (q (w 0x1cc06180b585a6 0x2cec1f485650012 0x15c0488a210dea 0x247ff8b3a80e7) (w 0x1cc2b080f78dea 0x1f4a039c0570122 0x17ac400411980ca 0x15c252412587d2)) (q (w 0xa7c17580a08263 0x22ac619802305ba 0x1d4118812102ba 0x2ec437e868506e2) (w 0xd8c59d83e904ce 0x17345e540238122 0x4c4011806502de 0x2cec1f48eff024a))))) (q (q (q (q (w 0x30c591805706c6 0x8e03988b50aca 0x15e40081891005 0x136c22681d1132d) (w 0x9c46a0880300ae 0x2ec2032c5650186 0x2cec1f480739dbe 0x8c45a80c30092)) (q (w 0x11fc16c40a18aca 0xc1c6ba8a2f12ce 0x1a542b383d70992 0x9842b280c311e6) (w 0xd8c59d83e9162e 0x24445a80c30092 0x44c02b41218aca 0x35d4130826712ce))) (q (q (w 0x8c45a8b3b0242 0x16ac03940578142 0x8143fe407387d2 0x48637e8fde8143) (w 0x3b2098ca270d0a 0x23cc2f4898502fe 0x269c35286a30d0a 0x12459d83e90b56)) (q (w 0x1cc02b83a50046 0x8e01180491676 0x35ca02bc13d00f1 0x1244d2407987d2) (w 0xfa438086a91a2e 0xf0c45a40ed9676 0x159418180ec827b 0x4f410440ed827a)))) (q (q (q (w 0x4f40768dd70283 0x341a0a2cb3b07d2 0x41c51785610a0e 0x13240a28f5f12ce) (w 0x5045d8856704c2 0x2cec1f4813d01da 0x35ca076c0230122 0x82c1d14107893e)) (q (w 0xb7413f82f112ea 0x30cc0018fd2827b 0x8d40e184a111ee 0xb74288813c8007) (w 0xe7af90010006 0x25d45eb87130745 0xb7465682e9009e 0x13e288851319de))) (q (q (w 0x166a0a0c7072001 0x3b40a0804f027a 0x242076c0230122 0x1bd44b2413d8b36) (w 0x5262078124828b 0x158400486f50186 0xb7424f886f0942 0x2cec2b2813d0532)) (q (w 0x166209ec0230122 0x144416e80930a86 0x3b41208091027a 0x1bd47ff40938046) (w 0x2f6c24f80ed8012 0x4f604880231676 0x128406180090291 0x164424f86090dea))))))) (q (q (q (q (q (q (w 0x8c049813d0532 0x8e0488b3b0aca 0x127c37a8009011d 0x356420a82cd1222) (w 0x1284011809101c6 0x3b2047cb3b0b56 0xb8c1a383450066 0x2cec0478523093e)) (q (w 0x2442c880e30046 0x23e24f81448067 0x23a049c5ab0ac2 0x24c4ff808f8b56) (w 0xfa408386ff13c6 0x24401985ab054a 0x1bd418040939676 0x43c24f8049157e))) (q (q (w 0xa942d580930a46 0x24459d83e90066 0xb4c528808e8067 0x1f12047c49f0012) (w 0x24e4b284db013a 0x23a076c10b1a09 0xcc04883e917b6 0x2d2019cb3b0b56)) (q (w 0x159406183e90dea 0x278c12d8092811f 0x30c09280790dfe 0x2cec24f84a90aca) (w 0x1e604884830af6 0x1e4004849f011d 0xa5407b40799676 0x128424f809100f2)))) (q (q (q (w 0x17ac04187ac80f3 0x159406182f7023a 0x8c1b18b3b07d2 0x128401980791a2e) (w 0x1e40198171093e 0xfa42f587ac8107 0x21e4052408f8b56 0x16ac01b8039011e)) (q (w 0x2cec1f48565209e 0x345c024802306c6 0x127c250803300f2 0x7f45ac40338106) (w 0x3304003868e8073 0x2dc00a85ab074e 0xcc68a804907d2 0x10a003cb3b0046))) (q (q (w 0x1594003873f0b56 0x1241b18b3b07d2 0x159402140078066 0x1ccc024836307d2) (w 0x1e0038b3b0b56 0x10e3ee869f0fb5 0xfa42aa81310fdd 0x17aa03cc0231676)) (q (w 0x1e4041c8370406 0x1e60198b3b07d2 0xcc59d83e90105 0x62416789968107) (w 0xfa422685ab09b6 0x23e01183631676 0xa540328a9f1001 0x1f147098b4f1072))))) (q (q (q (q (w 0xfa404787ef1e5e 0x8c04883631676 0x1c55b80790066 0x2e4c40040658106) (w 0x179c0de811e811f 0x113409083630d0a 0x2bdc047409387d2 0x24c60b8839052a)) (q (w 0x2cec03c808300ca 0x2adc00380230122 0x4541d980de80cb 0x18c464187bb03aa) (w 0x1bf413884a30d0a 0x2cec1f480fd0fce 0x8c394806506c6 0x7f45ac87a280f3))) (q (q (w 0x1e429184a31dfe 0x1c0118b3b0aaa 0x1eba041c53500ca 0x148c2518eff0072) (w 0x1c01980231676 0x3ec12d403980ca 0x1f1c0d883e91ee6 0x1bfc4f184a31006)) (q (w 0xe47a18803145a 0x2cec1f480830073 0x19401980910af6 0x2cec1f480388107) (w 0x19401980910af6 0x18c46e2802a8073 0xfa46eb81bd0dfa 0x86410d87bc811f)))) (q (q (q (w 0x6fc03c408f811e 0x159418184a3011e 0x72a03cc0651676 0x3a9c37b862d036e) (w 0x9dc08284511c96 0xfa40df873504d6 0xa5401c808306c6 0x148c0fe8b3b1dfe)) (q (w 0x1e42518023000e 0xe655b80650122 0xb62032c5af11e9 0xf5c16a84c9060e) (w 0xdb42b38a2f1ae6 0x1a8c34288f30d2a 0x269c03cc3630d4a 0x2cec2d5809107d2))) (q (q (w 0x364c25180528107 0x1cc18082610dea 0xfa404182950012 0x8c048856507e6) (w 0x2cec2d580070072 0xfa42d589a680a7 0x15c1b840739676 0x148c03c807280af)) (q (w 0x1c04883e900a6 0x2cec1d98b3b0b56 0x6400a837480a7 0x1a14039c02b0033) (w 0xd8c2d58c1b0dfa 0x1a203ccb3b07d2 0x2cec2d580910a46 0x1a600380390946)))))) (q (q (q (q (q (w 0x1ec434283bf018d 0x27409f821f0db2 0x1f2409a80691dea 0x155441c84a300c6) (w 0x21043f983b30bd6 0xfa4004807906ae 0xe4019802306c6 0x1a659d85ab000e)) (q (w 0xa1c611824b03c9 0x71420b8b2b008e 0x3622b800d0246 0x11e0c282c905b1) (w 0xe6c1df8a1f05e9 0x152c6d080470746 0x4c22b800d12ea 0x159425282950ac2))) (q (q (w 0xfec01c80330046 0x1c048806900a6 0x1bf43428056801b 0xdc39d8d730112) (w 0x128c09283b30bd6 0x16ac0348295001a 0xd8c59d83e90aca 0xe40e780230122)) (q (w 0x8642e04007800e 0x2b7a006c1bd0522 0x1a343f3401387da 0x2cc43f540238ffa) (w 0x8c5e58f4b0dfa 0x2d1a011c3e300ee 0x1ea43d287a30522 0xeac15740238046)))) (q (q (q (w 0x1f4c3eb87a10fa2 0x3644f040238046 0x1e843ee8b370a9a 0x2b7c39387b90fa6) (w 0x1bb4251849f000a 0x1e7a019c0070016 0x1456f84f907ce 0x1bf431884a3000e)) (q (w 0x7645e587030b9e 0x1bb400584b30066 0xce25180070aca 0xe63fe85931005) (w 0x1c002803300d9 0x1f5c2c987dc808f 0x2b7c24f8033008e 0x2eb2019c007000a))) (q (q (w 0x1c0028adf123a 0x159411182a2808f 0x2b7c3e087eb1496 0x11a029c007000a) (w 0x127c25180530752 0x1c2c02e40478066 0x14e003800515be 0xcc002819f15bd)) (q (w 0x127c02380070016 0xedc01b40338946 0x1a1475f800d0f46 0x1bf447983bb005a) (w 0xf41b183e30046 0x1c0028adf083a 0x65c51a400d8aca 0x4c0a187090942))))) (q (q (q (q (w 0x2c2b2800515be 0x1c0198ab7001a 0xedc03887da801b 0x12f40268c850f42) (w 0x1c019800515be 0x6f41f1816c8027 0x30447868077043a 0x159400984a11e26)) (q (w 0x1c019800515be 0x36003800d16be 0x4e0068e89000d 0x1dc1db81db1f79) (w 0x3c4c786836307c6 0x1456f85650942 0x8e0098033000e 0x1bf43d6868512ad))) (q (q (w 0xb62b2803d1406 0xf8c1b18a030fb5 0x280c37687b2806f 0x1456f8037005a) (w 0x4c0068033000e 0x361f183630046 0xedc3d080110f3d 0x4c019800d1c16)) (q (w 0x82006c3e30046 0x2efc38185010b9e 0x128c56f82ff04ce 0x1c0028d3f07c6) (w 0x1cb456e81588023 0x1ef43d287e71006 0x1c0028adf0022 0x23cc0a840118946)))) (q (q (q (w 0x3762009c00d117e 0x185c384809b0a9a 0x44c003800515be 0x3411a84a318aa) (w 0x8447982fe8043 0xfec07888048043 0x160c2c0848b0516 0x25d406c847d13ee)) (q (w 0x2b7401c854d0776 0x1ef43d288030e5a 0x1c0028adf0042 0x128c62a812918c6) (w 0x127c1f1800d046a 0x34740c888208043 0x127c005803907c6 0x1c0028adf0042))) (q (q (w 0x34741f180390326 0x2b7c010849f0016 0x1faa010c007000a 0x2c06487f10b26) (w 0x34fc00883c10496 0x128c003800515be 0x8424f8011801a 0x2b7c20181a48043)) (q (w 0xf8c00380051496 0x846b94023942e 0x2c4789402187c6 0xf8c1b18072805b) (w 0x84019c6fd0d0a 0x7940228da08043 0x1a14512403783da 0x136c60c40398dfa)))))))) (q (q (q (q (q (q (q (w 0x383401cc3e30072 0x340108b2f1bbe 0x27c6aa403d800e 0x1a447de819900ea) (w 0x207c1b08e0d0d0a 0x2ec412b8906808b 0x128402286fd0e16 0x1456f8fcb106e)) (q (w 0x207c6ef87ad0aca 0x1160068007165e 0x68201ec021007a 0x1a143488bab028e) (w 0x383456f840300a6 0x3efc0028d1d1bbe 0x84597803d093e 0x11e130800d000e))) (q (q (w 0xc5402387330391 0x4a40cd80f90096 0x3064130817f006e 0x128c6ef8b2f1762) (w 0x841228007007a 0x140403f4047801a 0x24a2026c8210f52 0x241c0d080870516)) (q (w 0x64026840317a2 0x1a1434889e31172 0x11c37e86ff0dee 0x127c0128fbf07c6) (w 0x2cbc706803d0946 0x159401082451bbe 0x34003800515be 0x1a4400981a08043)))) (q (q (q (w 0x2141d4870b0e12 0x2b7c22b80090806 0x11541b18007000a 0x2cbc711403d8042) (w 0x115c004800d0022 0x11e0108455000e 0x8d40868dbb014d 0x151c0068a33008e)) (q (w 0x8422c845b08aa 0xc9c026802480a7 0xf8c1b180190aca 0x1bfc4f18047046a) (w 0x1b0402982611762 0x116c0028adf0d0a 0xf4010845508b2 0x96003800d0946))) (q (q (w 0x8d400983271c19 0x34251845908b6 0x2ec413080530d7e 0x8422a80250dfa) (w 0x914732403d807a 0x2ec4130803d0022 0x3422a80250dfa 0x183c7de40258042)) (q (w 0x2ec413081e700ea 0x842258c110a8e 0x3c4c1db8363001a 0x34fc56f80250aca) (w 0x9ca01ec007000a 0x112c64b4047835e 0x159460883630042 0x1c0028d3f004a))))) (q (q (q (q (w 0xf41228d72809b 0xf8c012800d009a 0x15346f6895a807b 0x9646dd88371156) (w 0x984232846303ce 0x151c2258bb105a6 0x1c0028adf0042 0x3411a83e306c6)) (q (w 0x7e2026c0130d7e 0x20dc40080470a9a 0x640168c2b008a 0x112c02686fd0d0a) (w 0x1afc1f183630042 0x3c4c1db803d0026 0x1c0028adf004a 0x1bd40198c188027))) (q (q (w 0x94010801308ba 0x2aec64688008027 0x34009800b1bbe 0x1c0028adf0012) (w 0xbf460940258dea 0x112c1f180391d22 0x2437a80250042 0x128c23a8010804b)) (q (w 0x92c6ef802108aa 0x460038013001a 0x3434011815d0421 0x118c22e807d094a) (w 0x2c008802508ca 0x151c0098ddf0496 0x167c003800d0042 0x1e003800515be)))) (q (q (q (w 0xa8469a400b9436 0x276c613400d872a 0x4e0e188768023 0xa12010c4511aa1) (w 0xc6a011c68710fe 0x60430240259fea 0x6a40718cac805b 0x38400840338696)) (q (w 0xe62ae82991332 0x40b201ec55d19f5 0x1162ae8bf310de 0x70c47080991765) (w 0x70c0c140478466 0x14e09d86d4809b 0x5c0ee40578a56 0x69c7ac4015802a))) (q (q (w 0x1e9a00bc6c106f2 0x1fec3df880f0222 0x203401f8fec80bb 0x1eaa034c81d103e) (w 0x1f6440787c3114a 0x1c6054872a80db 0x1f02039c8f312f1 0x237c1c04079813a)) (q (w 0x264440f407f86ca 0xf6c3ff40839002 0x128415d40858ff6 0x23e5d7803f0aae) (w 0x269c04189551c35 0x1a1c45f887f0d46 0x20e1b183db06e2 0x207c3e08ac70681)))))) (q (q (q (q (q (w 0x81c3fd40918fae 0x203c4098d2b0f7e 0x1c02e88128127 0x176065872b1f42) (w 0x3e840038e8d1ee9 0x403c0cd40999a72 0x962ae80248137 0x3a04fc1eb12d5)) (q (w 0x32c02f400b8016 0x252c5d784010f4e 0x23d437e85f90c7a 0x203c68f87bf07be) (w 0x1c1bc800b0ff6 0x1534280833280bf 0x1341c58f50814b 0x8d42ae855b094a))) (q (q (w 0x2b7c053c05d009b 0x2c0808bad014a 0x40405340a580c6 0x10ca054c0630016) (w 0x278438786a910fa 0x2a456f854d0a02 0x1e7c1ab83b901ce 0x2c0808bad014a)) (q (w 0xf6c1bd40a580c6 0x2b7c2a687fb07fe 0x40405280a7175a 0xc0a052c0630016) (w 0x4040528d8d009a 0x7a2052c0630016 0x1144264814d084a 0x98c05d85750f7a)))) (q (q (q (w 0x189c2ff86a304c2 0xf6c340868b117e 0x1cd41b18d4d00ee 0xc1400483b91af6) (w 0x6fc5918a210966 0x2c1818eb50aba 0x19bc14b40a7975a 0x35347eb8687022a)) (q (w 0x2c8c54584b30ff6 0x1ef43e98357037e 0xc4c3cf40a98e5a 0x189c65e8077134a) (w 0x371c145836307b6 0x2c60df8263067e 0x1e843ea83db0221 0x288400480b10f72))) (q (q (w 0x2c200805d0aba 0x29405480a7175a 0x2c60059066814b 0x7c1fb89ef0149) (w 0x288400480b10992 0x100402e80cb0aba 0x12ca00fcbad0016 0x2b7a052c00b0802)) (q (w 0xb3483640b59c2a 0x2ee0058b3a816f 0x259a061cd8d0115 0xb440b98db50502) (w 0x1b9c040807d09e2 0x15140e1824b093e 0x388203ec4a10a82 0x206219842f07b6))))) (q (q (q (q (w 0xf6c7d181331029 0xde455f80270632 0x22fc32386cb117e 0x3d5a013c379157e) (w 0x1c2c04386851c92 0xcec4e288b11c42 0x24f405b83d915be 0x92c05d83fd0abe)) (q (w 0x12840058379157e 0x2bec3e240c7922e 0x3261ed83570632 0x297404e844f00a5) (w 0x1cbc3df8811102a 0xc9206cc0090192 0x3642af80c7016e 0x128405d800b01ca))) (q (q (w 0x157c05b40c7893e 0x22e435580d915be 0xff406380810d42 0x12840058abf0176) (w 0x1fea063c379093e 0x2ec06388011fe2 0x21fc7b640c7893e 0x2dc51388050d0e)) (q (w 0x16c475e855d07b6 0x127c0638d8d1af6 0x35ea063c0bb0016 0x1b5a041cabf0106) (w 0x3243df809d004e 0x2403a80831e52 0x127c05b814f0dce 0x2ebc2ae81c30942)))) (q (q (q (w 0x31c2a7855715be 0x2ec1fe800b0496 0x374368402786f2 0xb6c05d800b05de) (w 0x173c4bd8a2900ea 0x1a9435686850d22 0x128479f83db134a 0x9c68b80bb07fa)) (q (w 0x20e24f83790016 0x127c037c5b100dd 0x3634250855d016e 0x2ec00580270106) (w 0x1c043548a72804f 0x1c3fd8d7b00ca 0x2c013872b1f42 0x136c27740278176))) (q (q (w 0x1c05d83df1022 0x128424f83030e56 0x194181807080cb 0x19408080030942) (w 0x203400584a100c6 0x18e013872b000e 0x203424f8995103d 0x9c3fe80bb175e)) (q (w 0x4c0a7807c80cb 0x1c603c80090abe 0x25dc29884fb0665 0x4c1af807d022e) (w 0xb6c461855f05ca 0x8d42d8881f0ac6 0x2c55f880d0f82 0x1c436c89fb0dae))))))) (q (q (q (q (q (q (w 0x18c3fe84a100ca 0x4e24f80bb004e 0x1aa4406803f1359 0x1ea46638a890cae) (w 0x2c2bd828f0026 0x1f043fe80bb0b62 0x207a009c0270942 0x16c4406849f182a)) (q (w 0x9c41187fd0176 0x2c2ae80b70012 0x4e031801315be 0x14b469d84cb1de1) (w 0x3cfa013c96506ae 0x2b7c01fc2df07fe 0x19600980bb059a 0x15ec01f40718942))) (q (q (w 0x269201fc0130176 0x3cfc1ed80270db6 0x1e9a013c06f1dfe 0x30543d8407d8442) (w 0xf2403e80890f5a 0x9840378f29004e 0x40ac1a48baf0516 0xfc56f855d0006)) (q (w 0x2c77f80710942 0xe00980630176 0x9e3fd83330f7d 0xe00989110005) (w 0x1aa401383db1349 0xffc77f85810e1e 0x127c001403f8176 0x2483b80648007)))) (q (q (q (w 0x244403180030942 0x2e481940038026 0x1a446578e5d07b6 0x36346ea80690e16) (w 0x347405d8adf07fe 0x5847df800b157e 0xaca009c0030016 0xd8c50d40639596)) (q (w 0x1c3c3548063035a 0xffc0098baf146a 0x2c6c680030176 0x1aa4565401395be) (w 0x341ff8dd50e1e 0x2b7c0058d8d0026 0x9a032c0bb0006 0x2ec03288130a02))) (q (q (w 0x2b7c005800d1b1a 0x3600980030946 0xacc26d895f013d 0x203402f84a31022) (w 0x1ad434889e31982 0x1cbc47a86fd0dfe 0x1c68f88130ff6 0x2ec005872b1f42)) (q (w 0x2a944e740138006 0x1a2013c8130ff6 0xc05d8bad0836 0xf64005891120ee) (w 0x3ada032c013127a 0x3a9a037c5b11d76 0x8b416d90071a2a 0xfec1fe8aa302c6))))) (q (q (q (q (w 0xf64013806f00ca 0x41dc49e8fbf157e 0x2ec00580131222 0xcea006c00d0006) (w 0x204c3fd8e210a9a 0x1c3c35489a48027 0x4c819854d1baa 0xffc0058d8d1dfe)) (q (w 0x1612009c0bb15be 0x153407380810cca 0x21440987a7051e 0x1961ff8eff07b6) (w 0x2c251907700b9 0x4a02ec003001a 0x2c56f8d8d00ca 0x28841e140138176))) (q (q (w 0x4c032c5610ab6 0xc006800b00ba 0x2c04a4071846a 0x1aa03ecbaf0176) (w 0x286a041c7af0aaa 0x2ebc0e0808300fa 0x2c001800d00e2 0x200c056880080fb)) (q (w 0x2ebc0e0807d012b 0xf6c0068eff00e2 0xc50d83630176 0xc5c170400d80ba) (w 0x1a7435283d70856 0x2ebc0e085551fee 0x1761b180bb07b6 0x155440082c10f79)))) (q (q (q (w 0x1f60018bac80e3 0x2b7c6c6854d007d 0x2ac1e1804d175a 0x3400480030016) (w 0x1efc044879e807f 0x1b5404e404d9dfe 0x24146804d02ee 0x13412e83a0809b)) (q (w 0x2ebc10081c1175a 0x3400180bb007e 0x34001802e807f 0xfe01f872b000e) (w 0x1a8c081404d8946 0x34e47d0800700e6 0x2ec005872b0606 0x204426583008113))) (q (q (w 0x14b204ecd7b102a 0x1a144f1801903d6 0xd5c4d386a50d4e 0x74025831506c6) (w 0x2742ad855d0506 0xc12480130112 0x240268eff007e 0x16c400580bb001a)) (q (w 0x1aa404040198176 0x132429280e70dbe 0x15cc6bd8e210f4e 0x2c00c83d907b6) (w 0x3bfc044855d0012 0x134009800d0176 0x132c4a640198006 0x97404288051002)))))) (q (q (q (q (q (w 0x852040c8030ff6 0x1cec81186a713c6 0x44c1b18a130f5a 0x12c4b6831501a6) (w 0xd2473481a9003a 0x279465e82830ab6 0x24003872b0aba 0xfec12480131432)) (q (w 0xc77f80810032 0xfc006804d0016 0x132c19140198176 0x20543d388111fba) (w 0x2400c8d7b1c42 0x13405d8eff0102 0x660058003001a 0x1cbc26580530471))) (q (q (w 0x641ed8fa3102a 0x2ec0058eff0102 0x1340018a190012 0x6d43954019801a) (w 0x74c40f401d8012 0x244401380cf1046 0x3405d800b175a 0x3aea01fc0030032)) (q (w 0x16c475b89110766 0x2c251803f1af6 0xfe00180190176 0x24443fe80cd0041) (w 0x35ec2d88eb71c36 0x6400180bb0016 0x1ff2010c00d0012 0x200c3fd80cf1222)))) (q (q (q (w 0x12e00180190176 0x1b2c18a830b01e5 0x1fd422886d7008e 0x1f04399882300f2) (w 0x12940068009019e 0x8402580bb007e 0x3efc0058019004e 0x6403e89110006)) (q (w 0x1cac003802e8043 0x34001803f0042 0x20345528ad88043 0x34ac4888abf1f7e) (w 0x2c01083db1026 0x2400c80030176 0x106440f4003801a 0x1f5c3fe87c11046))) (q (q (w 0x207c6f383e6801b 0x663eb87fd0f82 0x8600584a11d6d 0x1c2c34884a12069) (w 0x2b7c2a789c50116 0x1f5c3ea8eb50fa6 0x9e0058003154e 0xbe25184a11d71)) (q (w 0x2c75a80cf0fb9 0xc3ea80bb0fae 0x2dc0048318807f 0x132401787b9007e) (w 0x9c2ae83db0162 0x1f543eb80070e56 0xc05d800b0fa6 0x1fec548880c804f))))) (q (q (q (q (w 0x20142278a22805f 0x3efc0428ad70f7a 0x842d8855d016e 0x2afc24180bb1b1a) (w 0x86003872b0016 0x2400680c91da1 0x157405b84a1093e 0x1cac00180bb0016)) (q (w 0x127c00c400d800e 0xc005808b0a9e 0x8400684a115be 0x2af47cc400d804e) (w 0x2c6bd802715be 0x15843044019801a 0x1efc4088419102a 0x9c00c84a1093e))) (q (q (w 0x2ec00687fb0016 0x41dc4df8e1a801b 0x2841d3806f05ce 0x3adc2d883db0ffa) (w 0x2ec00583031af6 0x347df8027037e 0x8605d80cf0033 0x208c264845100ad)) (q (w 0x6c483b80b10012 0x2c04587c10aba 0x1ccc003872b0006 0x1acc40f84a30ffa) (w 0x6fc01083b306ae 0xf6c00c8fbf004e 0x860068bad0176 0x8941458c090dc1)))) (q (q (q (w 0x1f046b08e510362 0x253483584a320ee 0x2c455f84c906ae 0x2eb42ae82630aa6) (w 0x1cac0108d1d0142 0x2ec005800707b6 0x347df80270006 0x41dc15940218032)) (q (w 0x26fc50a8fa1102a 0x2c173841b075a 0x2a9440985530176 0x3efc00c8021101a) (w 0x2c01381bf001a 0x6600f80a8801b 0xc05280bb014e 0xe2200fc483001a))) (q (q (w 0x120c005801f1b1a 0x834408401f8006 0x1543d382a1077e 0x15343ea87fb0a02) (w 0x2ec0058adf1b1a 0x86006800301d6 0xada013c23f121d 0x2c3958fa109b6)) (q (w 0x1941b7403f8176 0xfc023c55d0162 0x8fc00584a31022 0x1e9c0738eff06ae) (w 0xc00f8021004e 0x1f543fd80bb001a 0x115433c401f8006 0x18c44fd89e306d2))))))))) (q (q (q (q (q (q (q (w 0x388432986550b7a 0x3bfc2598dc70f7e 0x98c01884a10f4e 0x35ec3fd8813037e) (w 0x2ec005801f0faa 0x1ef200fc00d0006 0x189c1318ad72092 0x120c03b836307b6)) (q (w 0x128425980bb1dfe 0x34001801f0062 0x9341984021837e 0x1eb43cf82b106ae) (w 0x6fc39a80210f4a 0x127c25980bb1dfe 0xc00680310942 0xc005849f0232))) (q (q (w 0x2792010c00d0062 0x846c68141009e 0x1c395800d0016 0x128c75e4021803e) (w 0xed426480a7129a 0x2c8c2ae83050162 0xc0058d8d1d6e 0xd8c003872b001a)) (q (w 0x7c05d802107b6 0x2c02380128063 0x128c11f80210006 0x9c00f80070e56) (w 0x6456f4013801a 0x4c5d680a50ada 0x841ed800d0006 0x36018801f0176)))) (q (q (q (w 0xf7c3ea82a90f7d 0xa3400180bb000e 0x7da009c00d175e 0xb3424f80198aba) (w 0xc0058d8d0606 0x2c00c801c803f 0x1fea00cc0030176 0x1cac009c0070026)) (q (w 0x661668018803b 0xc0058c4715bd 0x62010c00d175e 0x128400f8021093e) (w 0x155401d4019975a 0xc0068019175e 0x21404a401f8016 0x3bfc00f87fb04ba))) (q (q (w 0x32245d780bb0016 0x642418003001a 0x6424184a515ee 0x378c5cb86d6803f) (w 0xfe42d883f704c6 0x120c04983630596 0x2c400484c90aaa 0x17c395855d20ee)) (q (w 0x32245d780bb0016 0x7c00c8003001a 0x7e251801e8043 0x155400f80210185) (w 0x2ebc001800b0032 0x363409b4019801a 0x6400680030016 0x3483b8024803f))))) (q (q (q (q (w 0xe9c02e40218032 0x12a4662905507fa 0x120c00e80250042 0x3efc001800d0176) (w 0xdba00ec01f0032 0x2c2ae80b10212 0x127c00f80190006 0x2eb2012c0130e56)) (q (w 0x640128d15003a 0x13ec038401d801a 0x7482385b11d6e 0x940108ff505c6) (w 0x3efc009872b0aba 0x2ebc05d800b003e 0x64001800d1912 0x7611581388027))) (q (q (w 0x2ec1ab8afb0fa9 0x643eb800b1d6a 0x128c009401f8006 0xc00f87db004b) (w 0x345c1b0801c803f 0x762e3870b005e 0x1c2c09c8501002d 0x346c39d85c7126a)) (q (w 0xc644800b103e 0x86400981530032 0x2ebc05d85a5003e 0xcea00bc025001a) (w 0x94c06283a5011e 0x15ec00980190016 0x21c0eb80750aa2 0x32240c383fd0bb2)))) (q (q (q (w 0x26e408d863d0006 0x3943188015002e 0x171c38885cf0ce2 0x86405d85a504c6) (w 0x740068baf003e 0x54c00c800b07fa 0x5405d85a50026 0x18f40018c891682)) (q (w 0x2ebc10c82630c62 0x17ba00bc01f001a 0x1dd444b808d02ca 0x154400a80bb0b4a) (w 0x17641318631051a 0x2ebc00f82190c7a 0x2ec1ff8017001a 0x5c38586aa802f))) (q (q (w 0x345d780bb0aa2 0x8b42648898802f 0x128c058880d103e 0x4c644855d0942) (w 0x760018019001a 0x3400e84a11a29 0x9e200ec0130032 0x18c34c807f0082)) (q (w 0x8646448af1175a 0xd942ab83fd0d4a 0x845d7828d003a 0x16c437e88b70e56) (w 0x98c001800d0016 0x5c56f80bb003e 0xaa00bc0130942 0x5c1318631002a)))))) (q (q (q (q (q (w 0x345d7801f0432 0xc0c0958b4c802b 0x33400187d30e56 0x1ff41d683570016) (w 0x5e05d8019002a 0x21440084c91915 0x128c05888030ff6 0x2c00b855d0942)) (q (w 0x543fe80130006 0x28c0c740138032 0xd5c06683ad0866 0x2b7c2e3870f0d52) (w 0x1ff400580131b1a 0x2ebc05d8019002a 0xf6c43c4013801a 0x1f4c5d780bb0ff6))) (q (q (w 0x6400580cd0ffa 0x4c3d2800d0006 0x3440144003802a 0x184c576832d0aee) (w 0x15242a18d01066a 0x3c001823b0a8e 0x1dc04b400d8aca 0x1e7a009c81f0f52)) (q (w 0x155c38e87ad0e8a 0x4e0f78e010026 0x1cac003831f1d85 0x2f45f08348802b) (w 0xf6c19b8a26802f 0xe5200ccadf07fe 0x1694093808b0a46 0xffc00c812d0946)))) (q (q (q (w 0x1c007836315be 0x3ca00cc3db0006 0x224413085750992 0x7f403b86810c4e) (w 0x1cfc3d781691082 0x14c468a85550a46 0x15741d983db001e 0x32245d7805b0012)) (q (w 0x128c06b836302d6 0x1c39580030032 0xbd4800839c803b 0x6ac16190450536) (w 0x132401485290ab2 0x152c196857501a2 0x1a1c225826113c6 0x1dc5858b430c4e))) (q (q (w 0x148c00081fd1b92 0x15741d983db001e 0x16c004803d06ae 0xd8c0b58c89175e) (w 0xc00c84a301ae 0x600e80070e56 0x7634586370555 0xecc00e88ef0055)) (q (w 0xd8c6448baf00b6 0x1f1c1fa87c8803b 0x400e821b0f82 0x5ac5d78c8900b6) (w 0xd8c25180d70012 0x1c39580190006 0x1aa00ec4a50003 0x20dc3ed852300ee))))) (q (q (q (q (w 0x235416d865906e2 0x1a643148ea70d1e 0xd8c0b58a191912 0xc003872b001e) (w 0x7e00c83b307b6 0x1c00783630d05 0x1802010c3b307b6 0x22fc0c086a30c0a)) (q (w 0xc1538659144e 0xecc1ed8007001e 0x10b401680e8804b 0xc15386910d4a) (w 0x17ec01283b307b6 0xecc0df8021045a 0x27c400783c30146 0x1f5a010c003000e))) (q (q (w 0xa541fd80210086 0xc00e801f021e 0x41ab801907b6 0x12940af823c803b) (w 0x5ac03280390022 0x345411d8299125a 0x1cac2ae8003001e 0x8743134011800e)) (q (w 0x155404187dd00ee 0x5ac1a48baf04c2 0x14d400882950a46 0x3c1b18001003a) (w 0x15741d983db0006 0x6003872b0032 0x128c2aa82691055 0xa540b5861b175e)))) (q (q (q (w 0x1cac29180cb105a 0x46003800f0006 0x2cc00688ff1b7d 0x2e5c2fa82e50d7e) (w 0x8ec2288e4b137e 0x3fc41780350452 0x20ac25180d70f86 0x4456f854d04d2)) (q (w 0x148c06587ab110a 0x39043ec800306c6 0x3c3958001105a 0xf64359400d800e) (w 0x20bc83b81cd1056 0x20742a982e71cfa 0x20b4720800d157e 0x1cac00780010fb2))) (q (q (w 0x6001800706c6 0x286a006c6a314e5 0x136c0bd40018002 0x161c2bc401183c6) (w 0x129c24c80388033 0x760018299008a 0x2b7a00fc18d0589 0x16ac2d2872b003a)) (q (w 0x262010c0030476 0x336400e40258aca 0x2f6c18880250e56 0x411d8299093e) (w 0x3bc4de401d8006 0x7e00184a7003e 0x1efc40a8f611019 0x20e2012c7d51022))))))) (q (q (q (q (q (q (w 0x3a9c020815505b6 0x2442ab807f0bce 0x9846b8802507b6 0x32245d780af0692) (w 0x127c1fd8fbf157e 0xcc00e80ed0516 0x7c14e82e3068e 0x12845f9855b0786)) (q (w 0x4022855d19b2 0xb8c1a3812f0006 0xf0c00f829d01da 0x336400e84a10ab6) (w 0xc000804517e6 0x37fc171401f8aba 0x141c5ed904701da 0x336400e84a108ba))) (q (q (w 0x15740018001008a 0x984009817c804f 0x9c0048349004a 0xfec00f821704a2) (w 0x1142ae8fbf093e 0x400184a119b2 0x4e00e8c89175e 0x1efc10d849f0029)) (q (w 0x4c39580070faa 0x4250801d175e 0x1efc00886fa8027 0x351c56f80011b0e) (w 0x1cac00387d50026 0x6a008c0010942 0x203c3df8abd0b4a 0x2d403440158faa)))) (q (q (q (w 0x127c0098a890942 0x8c514401b8002 0x1d1441781cd07b2 0x7639b8003037e) (w 0x1f0c7b7854f0fb2 0x54010881d1056 0x3efc0098abf15be 0x400884a1093e)) (q (w 0x3dbc00e401f8036 0x16943ec882b0f86 0x6c00f8a4b002a 0x2b7c55f8fbf093e) (w 0x400884a10026 0x6e036882a802b 0x13cc24f83630b4a 0xc25080150a46))) (q (q (w 0x76000801315be 0x1a14513816f0fb5 0xffc1ed832b0d4a 0x6ac1308018803f) (w 0x33fc0ad81d50992 0x14d435a85bd0c62 0x73400486448033 0x1a9436c842b07b2)) (q (w 0x381c11480350032 0x1f543df88110f4e 0x6c1ab83ff003e 0x15445d7823b093e) (w 0x32c00e808b0a66 0x4425080150a46 0x4001801315be 0x1c0a580028023))))) (q (q (q (q (w 0x361a009c011001e 0x2b7c2cf80010942 0x440078007000a 0x29a43df40018026) (w 0x204406a84a30cbe 0x136c27184e113f6 0x32c4fc80c10d4a 0x38843d3880f0e5e)) (q (w 0x1600584f30af6 0x14bc00484c91fc1 0x1ec38689e30a5a 0x1cac06d80590356) (w 0x400184f3000a 0x19a002c00b1c42 0x20543c3872b19b2 0x7d41e182950012))) (q (q (w 0x4001800515be 0xcf2002c00b101e 0x4416882f0942 0x40ca004c0030016) (w 0xffc1ed85a505be 0x310c226844f0012 0xf0c13d80cb048a 0x2b7c2a8836303ea)) (q (w 0x1c3958059175e 0x40058003000a 0x404c16f812c8013 0x2b7c0048fa31056) (w 0x400281f50786 0x213a004c00b0006 0x7d41e18009052a 0x400280070e56)))) (q (q (q (w 0x3e32004c00b0006 0xdc028847d0a86 0x9ec06d80090946 0x91400280070e56) (w 0x1600580030002 0xc0008245017d 0x204c7d0841a8013 0x244424f8049101a)) (q (w 0x1c40780050002 0x1c746800b0e56 0x1400580090e56 0x1429180028013) (w 0x3e84039800c801f 0x204426d800f101a 0x1cac0038e8d101e 0x91a003c0090016))) (q (q (w 0xd0c19680f50136 0x1400582450aba 0x4003827b0012 0x25c440a400d8006) (w 0x204c250833d14ba 0x203c408880d02ce 0x1c29180090016 0x2b7c00280030002)) (q (w 0x5c030400f801a 0x140058245067a 0x1c13d81f50012 0x20aa008c0030002) (w 0x2b7c0048fa3025a 0x148c0068a89001e 0x44250800b000a 0x169481940138006)))))) (q (q (w 0x310c226882d07b6 0x442508d1d0026 0x3456f800f1512 0x9ec2918fbf074a) (w 0x914004800703ea 0x1400580030002 0x153a 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h13 h17 h23 h29 h33 h36 h39 h45 h56 h58 h60 h106 h116 h122 h123 h128
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u14 := (R u45 (R u29 (R u13 Z590 13) 29) 45)
  have u15 := (R u45 (R u29 (R u13 Z596 13) 29) 45)
  have u9 := (R u45 (R u29 (R u13 Z599 13) 29) 45)
  have u93 := (R u29 Z1428 29)
  have u100 := (R u36 Z1799 36)
  have u109 := (R u45 Z2276 45)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4095,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z1346,Z2388,Z3469⟩,⟨Z459,Z1525,(R Z2592 u122 122),Z3707⟩,⟨Z789,(R (R u36 Z1823 36) u52 52),(R u56 Z2811 56),Z3878⟩,⟨Z1079,Z2193,(R Z3232 u61 61),Z3986⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4126,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1381,Z2439,Z3517⟩,⟨Z526,Z1579,(R u116 Z2682 116),Z3758⟩,⟨Z873,(R u6 Z1923 6),(R u56 Z2869 56),Z3904⟩,⟨(R u71 Z1150 71),(R Z2221 u123 123),Z3267,Z4016⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4153,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1411,(R Z2482 u128 128),Z3578⟩,⟨Z574,(R Z1636 u128 128),Z2749,Z3787⟩,⟨Z929,(R u71 Z1994 71),(R u121 Z2940 121),Z3928⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2268,Z3324,Z4038⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1481,(R u121 Z2529 121),Z3642⟩,⟨(R u71 Z730 71),(R (R Z1741 u100 100) u106 106),(R u56 Z2767 56),Z3832⟩,⟨(R u116 Z987 116),(R u57 Z2067 57),(R u121 Z3142 121),(R Z3958 u106 106)⟩,⟨Z1307,(R u45 Z2334 45),Z3384,(R Z4060 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1359,Z2415,Z3491⟩,⟨Z484,(R Z1532 u93 93),(R Z2615 u52 52),Z3713⟩,⟨(R u65 Z830 65),(R u45 Z1860 45),Z2844,Z3882⟩,⟨(R u70 Z1093 70),Z2197,Z3236,Z3995⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4131,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1389,Z2453,Z3534⟩,⟨Z532,Z1595,Z2700,Z3762⟩,⟨Z889,(R u70 Z1940 70),(R u56 (R Z2882 u52 52) 56),Z3909⟩,⟨(R u71 Z1156 71),(R u36 Z2225 36),Z3274,Z4022⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4160,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1416,(R Z2487 u128 128),Z3591⟩,⟨Z578,(R u65 Z1670 65),Z2753,Z3801⟩,⟨Z939,(R u71 Z2003 71),(R u121 Z2944 121),Z3935⟩,⟨(R u121 Z1257 121),(R u45 (R u13 Z2280 13) 45),Z3333,Z4043⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u29 Z1486 29),Z2541,Z3652⟩,⟨(R (R Z760 u14 14) u15 15),(R (R Z1772 u33 33) u39 39),Z2784,Z3839⟩,⟨Z1004,(R u121 Z2106 121),(R (R Z3180 u58 58) u61 61),Z3965⟩,⟨(R Z1319 u122 122),Z2341,Z3390,(R Z4066 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4116 u106 106),Z35,Z35⟩,(R Z1372 u123 123),Z2427,Z3501⟩,⟨Z503,Z1541,(R Z2619 u52 52),Z3719⟩,⟨Z840,(R (R Z1900 u69 69) u109 109),Z2849,Z3886⟩,⟨(R u70 Z1100 70),Z2205,Z3253,Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4144 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1403,Z2459,Z3566⟩,⟨Z550,Z1610,Z2712,Z3775⟩,⟨Z897,(R u70 Z1947 70),(R u57 Z2920 57),(R Z3918 u106 106)⟩,⟨(R u56 Z1181 56),(R u36 Z2232 36),(R u56 Z3284 56),Z4027⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4167,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1420,(R u57 Z2499 57),Z3615⟩,⟨(R u70 Z674 70),(R u65 Z1684 65),(R u56 Z2757 56),Z3823⟩,⟨Z949,(R u36 Z2022 36),(R u57 Z3012 57),Z3940⟩,⟨Z1274,(R u45 (R u13 Z2289 13) 45),Z3341,Z4048⟩⟩,⟨⟨(R u65 Z408 65),Z1494,(R (R Z2565 u52 52) u58 58),Z3658⟩,⟨Z772,Z1789,Z2788,Z3861⟩,⟨Z1043,(R Z2140 u58 58),(R Z3184 u58 58),Z3975⟩,⟨Z1328,Z2371,Z3425,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4121 u106 106),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1376,(R Z2432 u109 109),Z3510⟩,⟨Z516,Z1567,(R u116 Z2627 116),Z3733⟩,⟨Z860,(R u6 Z1912 6),(R u56 Z2861 56),Z3899⟩,⟨(R u71 Z1142 71),Z2214,(R (R Z3260 u123 123) u128 128),(R Z4010 u60 60)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4148,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1407,Z2465,Z3572⟩,⟨Z557,Z1616,Z2729,Z3782⟩,⟨(R (R Z921 u17 17) u23 23),Z1952,(R u57 Z2927 57),Z3924⟩,⟨(R Z1213 u120 120),(R u36 Z2241 36),Z3320,Z4032⟩⟩,⟨⟨Z315,(R u29 (R u13 Z1434 13) 29),(R u121 Z2522 121),Z3619⟩,⟨(R u71 Z717 71),(R u36 Z1705 36),Z2762,Z3828⟩,⟨(R Z976 u52 52),Z2039,(R u116 Z3098 116),Z3947⟩,⟨(R Z1293 u58 58),Z2329,Z3375,Z4055⟩⟩,⟨⟨(R (R Z442 u9 9) u14 14),Z1519,(R u116 Z2571 116),Z3665⟩,⟨Z781,(R u36 Z1800 36),(R Z2803 u120 120),Z3874⟩,⟨(R u6 Z1071 6),Z2170,(R (R Z3210 u122 122) u128 128),Z3981⟩,⟨Z1339,(R (R Z2380 u106 106) u109 109),Z3434,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4096,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1347,(R u45 Z2394 45),Z3470⟩,⟨(R Z469 u106 106),Z1526,Z2594,Z3708⟩,⟨Z791,(R (R u36 Z1824 36) u52 52),Z2817,Z3879⟩,⟨(R u70 Z1086 70),Z2194,(R Z3233 u61 61),Z3989⟩⟩,⟨⟨⟨Z88,Z4127,Z88,Z88⟩,Z1383,Z2444,Z3519⟩,⟨Z527,(R Z1581 u93 93),(R u116 Z2688 116),Z3759⟩,⟨Z880,(R u6 Z1924 6),(R u56 Z2875 56),Z3905⟩,⟨(R u71 Z1152 71),(R Z2222 u123 123),Z3268,Z4017⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),Z4156,(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R u6 (R Z264 u5 5) 6) u14 14)⟩,Z1413,(R Z2484 u128 128),Z3579⟩,⟨Z575,(R Z1637 u128 128),Z2750,Z3789⟩,⟨Z933,(R u71 Z1997 71),(R u121 Z2941 121),Z3929⟩,⟨(R u121 Z1246 121),(R (R Z2271 u100 100) u106 106),Z3327,Z4040⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u29 Z1482 29),(R u121 Z2531 121),Z3644⟩,⟨(R u71 Z732 71),(R (R Z1745 u100 100) u106 106),(R u56 Z2768 56),Z3833⟩,⟨(R u116 Z990 116),(R u57 (R u45 Z2070 45) 57),(R (R Z3155 u93 93) u109 109),Z3959⟩,⟨Z1309,(R u45 Z2335 45),Z3385,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4101,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1365,Z2416,Z3495⟩,⟨(R (R Z495 u9 9) u15 15),Z1534,(R Z2616 u52 52),Z3715⟩,⟨(R u65 Z832 65),(R (R (R Z1875 u5 5) u33 33) u39 39),Z2845,Z3883⟩,⟨(R u70 Z1095 70),Z2200,(R Z3237 u61 61),Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4140,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1392,Z2456,Z3546⟩,⟨Z533,Z1601,Z2703,Z3763⟩,⟨Z892,(R u70 Z1941 70),(R u56 Z2883 56),Z3910⟩,⟨Z1163,Z2227,(R u56 Z3278 56),Z4024⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4161,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1417,Z2488,Z3593⟩,⟨Z579,(R u65 Z1673 65),(R u56 Z2754 56),Z3803⟩,⟨Z942,(R u71 Z2004 71),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3937⟩,⟨(R u121 Z1258 121),(R u45 Z2281 45),Z3335,(R Z4045 u60 60)⟩⟩,⟨⟨(R u65 Z396 65),(R u29 Z1488 29),Z2560,Z3653⟩,⟨(R (R Z761 u14 14) u15 15),Z1783,Z2785,Z3840⟩,⟨(R u29 Z1013 29),(R (R Z2112 u106 106) u109 109),(R (R Z3181 u58 58) u61 61),Z3967⟩,⟨(R Z1320 u122 122),Z2343,Z3412,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4117 u106 106),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1373 u123 123),(R Z2429 u109 109),Z3503⟩,⟨Z506,(R u29 Z1547 29),(R u116 Z2621 116),Z3721⟩,⟨Z845,(R (R Z1902 u69 69) u109 109),Z2850,Z3895⟩,⟨(R u70 Z1102 70),Z2207,Z3257,Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4145,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1404,Z2460,Z3568⟩,⟨Z551,Z1612,Z2713,Z3776⟩,⟨Z898,(R u70 Z1949 70),(R u57 Z2921 57),Z3919⟩,⟨(R Z1184 u23 23),(R u36 Z2234 36),Z3317,(R Z4029 u60 60)⟩⟩,⟨⟨(R u71 Z312 71),Z1421,(R (R Z2511 u17 17) u33 33),Z3616⟩,⟨(R u70 Z676 70),Z1687,Z2758,Z3825⟩,⟨Z951,(R u56 (R u36 Z2023 36) 56),(R u57 Z3013 57),Z3941⟩,⟨Z1290,(R u45 (R u13 Z2291 13) 45),Z3353,Z4050⟩⟩,⟨⟨(R u65 Z409 65),Z1496,(R (R Z2567 u52 52) u58 58),Z3660⟩,⟨Z775,(R Z1794 u100 100),Z2796,Z3866⟩,⟨(R (R Z1051 u69 69) u93 93),(R Z2141 u58 58),(R (R Z3205 u122 122) u128 128),Z3977⟩,⟨Z1330,(R (R Z2376 u106 106) u109 109),Z3427,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4122 u106 106),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1377,(R Z2434 u109 109),Z3512⟩,⟨Z519,Z1569,Z2639,Z3735⟩,⟨Z863,(R u6 Z1915 6),(R u56 Z2862 56),Z3900⟩,⟨(R u71 Z1144 71),(R Z2217 u123 123),(R (R Z3262 u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4150 u60 60),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1408,Z2468,Z3574⟩,⟨Z559,Z1619,Z2730,Z3783⟩,⟨(R (R Z924 u17 17) u23 23),(R u71 Z1988 71),(R u57 Z2928 57),Z3925⟩,⟨Z1216,Z2255,Z3321,Z4033⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u29 (R u13 Z1436 13) 29),(R u121 Z2523 121),Z3620⟩,⟨(R u71 Z720 71),(R u36 Z1707 36),(R u56 Z2764 56),Z3829⟩,⟨(R Z977 u52 52),(R (R Z2060 u100 100) u120 120),(R (R (R Z3101 u122 122) u123 123) u128 128),Z3949⟩,⟨(R Z1294 u58 58),(R u45 Z2330 45),Z3378,Z4056⟩⟩,⟨⟨(R (R Z446 u9 9) u14 14),Z1520,(R u116 Z2579 116),Z3666⟩,⟨Z784,(R u36 Z1803 36),Z2806,Z3875⟩,⟨(R u6 Z1073 6),Z2188,Z3211,Z3982⟩,⟨Z1342,Z2382,Z3436,(R Z4091 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4097,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1354,Z2413,Z3472⟩,⟨(R Z472 u106 106),(R Z1528 u93 93),Z2606,Z3710⟩,⟨(R u65 Z821 65),(R (R u36 Z1825 36) u52 52),(R (R Z2832 u23 23) u39 39),Z3880⟩,⟨(R u70 Z1089 70),Z2195,(R Z3234 u61 61),(R Z3993 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4129 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1386,Z2445,Z3521⟩,⟨Z528,(R Z1584 u93 93),(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3760⟩,⟨Z882,Z1926,(R u56 (R Z2880 u52 52) 56),Z3906⟩,⟨(R u71 Z1153 71),Z2223,(R u56 Z3272 56),Z4019⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4157,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1414,(R Z2485 u128 128),Z3581⟩,⟨Z576,(R Z1638 u128 128),Z2751,Z3791⟩,⟨Z935,(R u71 Z1999 71),(R u121 Z2942 121),(R Z3933 u60 60)⟩,⟨(R u121 Z1251 121),(R (R Z2275 u100 100) u106 106),Z3328,Z4041⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u29 Z1483 29),(R u121 Z2532 121),Z3645⟩,⟨Z739,Z1746,Z2770,Z3835⟩,⟨(R u116 Z992 116),(R u57 (R u45 Z2076 45) 57),Z3158,Z3960⟩,⟨(R Z1317 u122 122),(R u45 Z2337 45),Z3386,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4113 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1370 u123 123),Z2418,Z3498⟩,⟨(R (R Z496 u9 9) u15 15),(R u29 Z1535 29),(R Z2617 u52 52),Z3716⟩,⟨(R u65 Z834 65),Z1879,Z2846,Z3884⟩,⟨(R u70 Z1097 70),Z2201,Z3251,Z3999⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4141,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1400 u60 60),Z2457,Z3563⟩,⟨Z534,Z1608,Z2704,Z3764⟩,⟨Z894,(R u70 Z1944 70),(R u56 (R Z2884 u52 52) 56),Z3913⟩,⟨(R u56 Z1176 56),(R u36 Z2228 36),(R u56 Z3279 56),Z4025⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R Z4165 u60 60),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39)⟩,Z1418,(R u57 Z2490 57),Z3613⟩,⟨(R u70 Z670 70),(R u65 Z1679 65),(R u56 Z2755 56),Z3805⟩,⟨Z945,Z2005,(R u57 Z3010 57),Z3938⟩,⟨(R Z1263 u93 93),(R u45 (R u13 Z2285 13) 45),Z3337,Z4046⟩⟩,⟨⟨(R u65 Z402 65),(R u29 Z1490 29),(R (R Z2562 u52 52) u58 58),Z3654⟩,⟨(R (R Z763 u14 14) u15 15),Z1784,Z2786,Z3841⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),(R Z2138 u58 58),(R Z3182 u61 61),Z3969⟩,⟨(R Z1321 u122 122),Z2346,Z3422,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4118 u106 106),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1374 u123 123),(R Z2430 u109 109),Z3508⟩,⟨Z507,Z1565,(R u116 Z2623 116),Z3722⟩,⟨Z856,Z1905,(R Z2855 u120 120),Z3896⟩,⟨(R u70 Z1103 70),Z2209,(R (R Z3258 u123 123) u128 128),Z4005⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4146,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1405,Z2461,Z3569⟩,⟨Z552,Z1613,(R Z2721 u61 61),Z3778⟩,⟨Z907,(R u70 Z1950 70),(R u57 Z2922 57),Z3920⟩,⟨Z1194,Z2236,Z3318,Z4030⟩⟩,⟨⟨(R u71 Z313 71),Z1422,(R u121 Z2516 121),Z3617⟩,⟨(R u70 Z677 70),Z1693,Z2760,Z3826⟩,⟨(R Z974 u52 52),(R u56 Z2025 56),(R u57 Z3014 57),Z3943⟩,⟨(R Z1291 u58 58),(R u45 (R u13 Z2294 13) 45),Z3372,(R Z4052 u106 106)⟩⟩,⟨⟨Z421,Z1499,(R u116 Z2568 116),Z3661⟩,⟨Z777,(R Z1795 u100 100),Z2797,Z3868⟩,⟨(R u6 Z1063 6),(R Z2142 u58 58),(R (R Z3206 u122 122) u128 128),Z3978⟩,⟨Z1332,(R (R Z2377 u106 106) u109 109),Z3432,(R Z4074 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4124,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1378,Z2435,Z3514⟩,⟨Z521,Z1570,(R Z2646 u123 123),Z3737⟩,⟨(R Z868 u17 17),(R u6 Z1918 6),(R u56 Z2863 56),Z3901⟩,⟨(R u71 Z1146 71),(R Z2219 u123 123),(R Z3263 u123 123),Z4013⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4151,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1409,Z2470,Z3575⟩,⟨Z566,Z1625,Z2747,Z3784⟩,⟨Z925,(R u71 Z1991 71),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3926⟩,⟨(R u57 Z1220 57),Z2256,Z3322,Z4035⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u29 (R u13 Z1445 13) 29),(R u121 Z2525 121),Z3632⟩,⟨(R u71 Z721 71),Z1710,(R u56 Z2765 56),Z3830⟩,⟨(R u116 Z981 116),(R (R Z2062 u100 100) u120 120),(R u121 Z3132 121),Z3953⟩,⟨(R Z1295 u58 58),(R u45 Z2331 45),Z3380,Z4057⟩⟩,⟨⟨Z450,Z1522,(R u116 Z2580 116),Z3670⟩,⟨Z786,(R u36 Z1810 36),(R u56 Z2807 56),Z3876⟩,⟨(R u6 Z1074 6),Z2191,Z3216,Z3983⟩,⟨Z1344,(R u45 Z2383 45),Z3437,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4099 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1356,Z2414,Z3488⟩,⟨Z474,(R Z1531 u93 93),Z2613,Z3712⟩,⟨(R u65 Z824 65),Z1852,Z2843,Z3881⟩,⟨(R u70 Z1091 70),Z2196,(R Z3235 u61 61),(R Z3994 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4130,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1387,Z2450,Z3524⟩,⟨Z529,Z1587,(R (R u116 (R Z2698 u100 100) 116) u120 120),Z3761⟩,⟨Z886,(R u70 Z1935 70),(R u56 (R Z2881 u52 52) 56),Z3907⟩,⟨(R u71 Z1155 71),Z2224,(R u56 Z3273 56),(R Z4021 u106 106)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4159 u60 60),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1415,(R Z2486 u128 128),Z3589⟩,⟨Z577,(R Z1639 u128 128),Z2752,Z3792⟩,⟨Z937,(R u71 Z2002 71),(R u121 Z2943 121),(R Z3934 u60 60)⟩,⟨(R u121 Z1252 121),(R u45 Z2278 45),Z3331,Z4042⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u29 Z1485 29),Z2537,Z3651⟩,⟨Z758,(R u36 Z1754 36),Z2771,Z3837⟩,⟨Z998,(R u121 Z2104 121),(R (R Z3179 u58 58) u61 61),Z3963⟩,⟨(R Z1318 u122 122),Z2340,Z3388,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4115 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1371 u123 123),Z2425,Z3500⟩,⟨(R (R Z500 u9 9) u15 15),(R u29 Z1538 29),(R Z2618 u52 52),Z3718⟩,⟨(R u65 Z835 65),Z1890,Z2847,Z3885⟩,⟨(R u70 Z1099 70),Z2203,Z3252,Z4000⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4142,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1402,Z2458,Z3564⟩,⟨Z537,Z1609,Z2706,Z3767⟩,⟨Z896,(R u70 Z1946 70),(R u56 (R Z2885 u52 52) 56),(R Z3917 u106 106)⟩,⟨(R u56 Z1178 56),Z2230,Z3280,Z4026⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4166 u60 60),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1419,(R u57 Z2493 57),Z3614⟩,⟨(R u70 Z673 70),(R u65 Z1682 65),(R u56 Z2756 56),Z3806⟩,⟨Z947,Z2011,(R u57 Z3011 57),Z3939⟩,⟨Z1269,(R u45 Z2287 45),Z3339,Z4047⟩⟩,⟨⟨(R u65 Z403 65),Z1492,(R (R Z2563 u52 52) u58 58),Z3656⟩,⟨Z771,Z1786,Z2787,Z3854⟩,⟨Z1031,Z2139,(R (R Z3183 u58 58) u61 61),(R Z3973 u60 60)⟩,⟨Z1322,Z2369,Z3424,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z4120 u60 60) u106 106),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1375,(R Z2431 u109 109),Z3509⟩,⟨Z510,Z1566,(R u116 Z2626 116),Z3724⟩,⟨Z858,(R u6 Z1909 6),(R Z2857 u120 120),Z3897⟩,⟨(R u71 Z1139 71),Z2211,(R (R Z3259 u123 123) u128 128),(R Z4009 u60 60)⟩⟩,⟨⟨⟨Z162,Z4147,Z162,Z162⟩,Z1406,Z2462,Z3570⟩,⟨Z553,Z1614,(R Z2722 u61 61),Z3780⟩,⟨(R (R Z919 u17 17) u23 23),(R u70 Z1951 70),(R u57 Z2926 57),Z3923⟩,⟨(R Z1212 u120 120),(R u36 Z2238 36),Z3319,Z4031⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u29 (R u13 Z1431 13) 29),(R u121 Z2519 121),Z3618⟩,⟨(R u70 Z679 70),(R u36 Z1704 36),Z2761,Z3827⟩,⟨(R Z975 u52 52),(R u56 (R u36 Z2028 36) 56),(R u57 Z3015 57),Z3945⟩,⟨(R Z1292 u58 58),(R (R u45 Z2297 45) u61 61),Z3373,Z4053⟩⟩,⟨⟨Z437,Z1518,(R u116 Z2570 116),Z3663⟩,⟨Z778,(R Z1797 u100 100),(R Z2802 u120 120),Z3873⟩,⟨(R u6 Z1069 6),(R Z2143 u58 58),(R (R Z3207 u122 122) u128 128),Z3979⟩,⟨Z1336,(R (R Z2378 u106 106) u109 109),Z3433,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4125,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1380,Z2438,Z3515⟩,⟨Z522,Z1578,(R u116 Z2675 116),Z3756⟩,⟨(R Z870 u17 17),(R u6 Z1920 6),(R u56 Z2867 56),Z3903⟩,⟨(R u71 Z1148 71),(R Z2220 u123 123),(R u56 Z3266 56),Z4015⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4152,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1410,Z2474,Z3577⟩,⟨Z569,(R Z1635 u128 128),Z2748,Z3786⟩,⟨Z926,(R u71 Z1993 71),(R u121 Z2939 121),Z3927⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2259,Z3323,(R Z4037 u106 106)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R u29 Z1450 29) u61 61),(R u121 Z2528 121),Z3635⟩,⟨(R u71 Z729 71),(R Z1718 u33 33),(R u56 Z2766 56),Z3831⟩,⟨(R u116 Z984 116),Z2064,(R u121 Z3136 121),(R Z3957 u106 106)⟩,⟨Z1298,(R u45 Z2332 45),Z3382,Z4058⟩⟩,⟨⟨Z453,Z1523,(R u116 Z2583 116),Z3672⟩,⟨Z787,(R (R u36 Z1820 36) u52 52),(R u56 Z2808 56),Z3877⟩,⟨(R u6 Z1077 6),Z2192,Z3228,Z3985⟩,⟨Z1345,(R u45 Z2385 45),Z3439,Z4094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
