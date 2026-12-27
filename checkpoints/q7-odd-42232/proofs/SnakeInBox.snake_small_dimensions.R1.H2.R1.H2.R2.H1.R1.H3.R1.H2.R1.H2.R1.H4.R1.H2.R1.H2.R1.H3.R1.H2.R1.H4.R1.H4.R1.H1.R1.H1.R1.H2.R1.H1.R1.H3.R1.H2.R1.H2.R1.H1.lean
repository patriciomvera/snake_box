import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2475526 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 6715398561535624495238) (lf 12886147096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808193998979228) (lf 68725718605853)) (node (node (lf 1695919) (lf 3309887) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 14631305306) (lf 15906218155) (lf 15906218155)) (lf 5704884293) (lf 1892455)) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 1679437) (lf 139104127639757)) (node (node (lf 14966579351) (lf 11275395112) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 14698602707) (lf 1859763))) (node (node (node (lf 73733) (lf 3473683) (lf 73733) (lf 73733)) (node (lf 92919941079177) (lf 11274977320) (lf 92919941079177) (lf 92919941079177)) (lf 105015911309487) (lf 69825364418639)) (node (node (lf 5570224147) (lf 3342667) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 14362001492) (lf 7449468967) (lf 7449468967)) (lf 118211393167559) (lf 1071983720075411622)) (node (node (lf 32437673615379) (lf 3473791) (lf 32437673615379) (lf 32437673615379)) (lf 103916265447589) (lf 15906480325) (lf 69826438324327)) (node (node (lf 2886000675) (lf 14630838362) (lf 2886000675) (lf 2886000675)) (lf 1531963) (lf 6376054855) (lf 208915598770236))) (node (node (node (lf 1122313) (lf 3375401) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 126455917625396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691323553) (lf 140202699612367)) (node (node (lf 46731190509587) (lf 3277151) (lf 46731190509587) (lf 46731190509587)) (node (lf 11215841098488869093392) (lf 128657491050586) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12101424440460528091144) (lf 1925227)) (node (node (lf 4093878299) (lf 12214255621) (lf 4093878299) (lf 4093878299)) (lf 11437260579666835947558) (lf 16040730831) (lf 140203773485263)) (node (node (lf 3020234789) (lf 11275477032) (lf 3020234789) (lf 3020234789)) (lf 102816351084699) (lf 8120885333) (lf 140203706269886))) (node (node (node (lf 1679517) (lf 3391797) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 138550679928886) (lf 129204361715875) (lf 129204361715875)) (lf 97322144410151951708749891) (lf 7181492323)) (node (node (lf 84023517438318590189256710) (lf 3441003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 139654083887216) (lf 3691421747) (lf 3691421747)) (lf 58829979639883) (lf 1941613)) (node (node (lf 4228128799) (lf 15704342533) (lf 4228128799) (lf 4228128799)) (lf 31339772813337) (lf 16174948559) (lf 1657386792527724592)) (node (node (lf 56628540153895) (lf 14630920282) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187765) (lf 12765570287955625000986) (lf 1974465)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 14832853197)) (node (node (lf 270353) (lf 3178821) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 16644571256) (lf 12684992677) (lf 12684992677)) (lf 109964384813188) (lf 1612349146650951718)) (node (node (lf 84122774184073) (lf 3187075) (lf 84122774184073) (lf 84122774184073)) (lf 31339638579237) (lf 5436448837) (lf 1135039063399415980)) (node (node (lf 106113677910169) (lf 12214919222) (lf 106113677910169) (lf 106113677910169)) (lf 106115288703129) (lf 14698569875) (lf 16712114357))) (node (node (node (lf 1122437) (lf 3227927) (lf 1122437) (lf 1122437)) (node (lf 101716168335497) (lf 128654135607336) (lf 101716168335497) (lf 101716168335497)) (lf 140200551866527) (lf 14967070935)) (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 16107044948) (lf 12819243183) (lf 12819243183)) (lf 127007486173379) (lf 136904835915977)) (node (node (lf 10404368998033204142098) (lf 1089543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6936804533563976614036) (lf 5436465227) (lf 69826438291503)) (node (node (lf 11208532131) (lf 15704580202) (lf 11208532131) (lf 11208532131)) (lf 34638576115755) (lf 47834326425623) (lf 1139544861982818492))) (node (node (node (lf 7379382255801213173892) (lf 3162411) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (lf 12953559217) (lf 9371950412022486253726)) (node (node (lf 46732801187861) (lf 3375461) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 139652607492186) (lf 132503030849709) (lf 132503030849709)) (lf 128106595147913) (lf 13355938164705535475754)) (node (node (lf 6241624093) (lf 1572869) (lf 6241624093) (lf 6241624093)) (lf 11437260579116744491030) (lf 14966972615) (lf 9372026984762366017742)) (node (node (lf 95119098552483) (lf 12215001142) (lf 95119098552483) (lf 95119098552483)) (lf 846779546229620890) (lf 8120868937) (lf 2089201))) (node (node (node (lf 385041) (lf 3359031) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 12482936890) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235326147) (lf 15504007363)) (node (node (lf 100615985504407) (lf 3375473) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 120410416455883) (lf 8389501035)) (node (node (lf 6375596059) (lf 16643981317) (lf 6375596059) (lf 6375596059)) (lf 66524279136281) (lf 16174948553) (lf 16175145169)) (node (node (lf 88859811084653856798556166) (lf 16107044881) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 103916399665325) (lf 121510733439131) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 136349643374616) (lf 31339370061861) (lf 31339370061861)) (lf 106115691405495) (lf 139103053766813)) (node (node (lf 1319057) (lf 3211591) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 131407277777063)) (node (node (lf 101715631349897) (lf 3416479) (lf 101715631349897) (lf 101715631349897)) (lf 33538930286613) (lf 7315628109) (lf 1957999)) (node (node (lf 10805813401) (lf 1572999) (lf 10805813401) (lf 10805813401)) (lf 136901614280857) (lf 46734814781461) (lf 25233924152))) (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (node (lf 128104984289445) (lf 139649252048936) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751548590) (lf 14967038159)) (node (node (lf 12013723795) (lf 3424599) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 119861129461846) (lf 16040452267) (lf 16040452267)) (lf 8486430125394151096454) (lf 136905372803241)) (node (node (lf 120407060603027) (lf 1089553) (lf 120407060603027) (lf 120407060603027)) (lf 9002857884217955877012) (lf 5302214727) (lf 132507192090831)) (node (node (lf 12013854883) (lf 16644104312) (lf 12013854883) (lf 12013854883)) (lf 11584825526706189451290) (lf 118211661586583) (lf 210015244632126))) (node (node (node (lf 630801) (lf 3326251) (lf 630801) (lf 630801)) (node (lf 10994520702001000833058) (lf 109963377180726) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7121298999747529801888) (lf 1810641)) (node (node (lf 99516339658901) (lf 3506533) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833321) (lf 138553901154406) (lf 132503030833321) (lf 132503030833321)) (lf 1044949476249747652) (lf 131407411765419)) (node (node (lf 14832345243) (lf 688133) (lf 14832345243) (lf 14832345243)) (lf 105015642742935) (lf 1712209) (lf 9372026984762097385646)) (node (node (lf 6641602578041397330052) (lf 1573009) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 33539064504349) (lf 1549285556453179416) (lf 2072825))) (node (node (node (lf 1302673) (lf 3359035) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 128655343566906) (lf 7315234859) (lf 7315234859)) (lf 14161633475) (lf 1053968771877191842)) (node (node (lf 118208171532435) (lf 3482023) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 129207314784459) (lf 7584194637)) (node (node (lf 86441664369572614550798358) (lf 17046683653) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524279021593) (lf 6107603027) (lf 811091)) (node (node (lf 127004935774371) (lf 16912449553) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021021) (lf 999920078253867210) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145800) (lf 100066832859176) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691372719) (lf 1826911)) (node (node (lf 1543675923) (lf 3162443) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 131954818023496) (lf 3154468903) (lf 3154468903)) (lf 98531217821735768226848774) (lf 1071984270166999238)) (node (node (lf 828750302635278472) (lf 3359103) (lf 828750302635278472) (lf 828750302635278472)) (lf 11363446580124630417428) (lf 15906480331) (lf 62129856897103)) (node (node (lf 1335331) (lf 1106004) (lf 1335331) (lf 1335331)) (lf 136901614182553) (lf 12544200348022960848916) (lf 16712016057))) (node (node (node (lf 1122439) (lf 3227941) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 109963242962996) (lf 128105521225897) (lf 128105521225897)) (lf 9371806279240076607646) (lf 17114587295)) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 136353804124246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 4899528773) (lf 1117024664621465768)) (node (node (lf 120409073901723) (lf 11274616837) (lf 120409073901723) (lf 120409073901723)) (lf 31339772796967) (lf 7449731143) (lf 140203907735759)) (node (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (lf 103916399648923) (lf 118211594469526) (lf 17114718431))) (node (node (node (lf 9887797121271134814212) (lf 3326257) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102815948431523) (lf 126456051843126) (lf 102815948431523) (lf 102815948431523)) (lf 5033746499) (lf 843875)) (node (node (lf 47832447000599) (lf 3424615) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855301943827497320592) (lf 138554169589866) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1044949476249731208) (lf 8781713157805590528170)) (node (node (lf 14832345237) (lf 14630469637) (lf 14832345237) (lf 14832345237)) (lf 855785096552431766) (lf 114912858317001) (lf 1657386792662171696)) (node (node (lf 810742502202318980) (lf 1187924) (lf 810742502202318980) (lf 810742502202318980)) (lf 68723570810925) (lf 51133398278171) (lf 2072769))) (node (node (node (lf 1433735) (lf 3195197) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 139650460008506) (lf 7315365933) (lf 7315365933)) (lf 5167947843) (lf 195720318304292)) (node (node (lf 7895918115861830975622) (lf 3473779) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148170915) (lf 129207314768067) (lf 8389501005)) (node (node (lf 10671579287) (lf 1187975) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 5839151171) (lf 2007267)) (node (node (lf 100617059360931) (lf 92369177608216) (lf 100617059360931) (lf 100617059360931)) (lf 139100905971885) (lf 999919527894007962) (lf 3449251))))) (node (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 109961363914776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1564735) (lf 68725718556749)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 15436611686) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 1612349146651181126)) (node (node (lf 1677910037) (lf 3449251) (lf 1677910037) (lf 1677910037)) (lf 12550824099) (lf 5167996997) (lf 139104127639725)) (node (node (lf 14966841503) (lf 12080021511) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 14430134467) (lf 1728691))) (node (node (node (lf 172037) (lf 3195157) (lf 172037) (lf 172037)) (node (lf 128104447402149) (lf 117659019165736) (lf 128104447402149) (lf 128104447402149)) (lf 105015911309471) (lf 69825364418591)) (node (node (lf 3422773267) (lf 3178833) (lf 3422773267) (lf 3422773267)) (node (lf 7449600047) (lf 14630469716) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 136905372803303)) (node (node (lf 50031738740763) (lf 3506559) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447573) (lf 15906611405) (lf 69826438324303)) (node (node (lf 3422871587) (lf 15435874311) (lf 3422871587) (lf 3422871587)) (lf 34638710399027) (lf 6376054807) (lf 208915598639164))) (node (node (node (lf 79791760533807327459983364) (lf 3424553) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 128654940913716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953575601) (lf 140202699612319)) (node (node (lf 46732801122323) (lf 3318163) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124826914660876304) (lf 131956025983066) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 128106595147973) (lf 59930565173291)) (node (node (lf 6241361947) (lf 12214902838) (lf 6241361947) (lf 6241361947)) (lf 11437260579666835947542) (lf 13893198023) (lf 140203773485231)) (node (node (lf 3557105701) (lf 12080021521) (lf 3557105701) (lf 3557105701)) (lf 855787295844221098) (lf 5839167513) (lf 2089213))) (node (node (node (lf 1679533) (lf 3424565) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 139650191573046) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 7181459523)) (node (node (lf 87421443301523) (lf 3457387) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959857203) (lf 138555109113976) (lf 3959857203) (lf 3959857203)) (lf 58829979607107) (lf 7584194667)) (node (node (lf 6375612447) (lf 15704563818) (lf 6375612447) (lf 6375612447)) (lf 66524279136309) (lf 14027432137) (lf 16175194345)) (node (node (lf 56628540137507) (lf 15435874321) (lf 56628540137507) (lf 56628540137507)) (lf 106115557187757) (lf 12765561280206010400794) (lf 1144052860462170304)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 126454038577176) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672815) (lf 16980353243)) (node (node (lf 401425) (lf 3195205) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 16913006716) (lf 15906218149) (lf 15906218149)) (lf 112163408068740) (lf 128108608643271)) (node (node (lf 101715094462613) (lf 3219847) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834789) (lf 6241787981) (lf 1080994218401956012)) (node (node (lf 10805829785) (lf 12482723847) (lf 10805829785) (lf 10805829785)) (lf 136902151184565) (lf 5704933445) (lf 16980549813))) (node (node (node (lf 1220741) (lf 3277079) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 131952670539816) (lf 128105521160359) (lf 128105521160359)) (lf 140200551833775) (lf 14967070927)) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 16643981396) (lf 16040468655) (lf 16040468655)) (lf 127008023044291) (lf 136904835915945)) (node (node (lf 10404369013426501156891) (lf 1106053) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9002857885867424759972) (lf 5436465223) (lf 110620845065368920025317422)) (node (node (lf 11476967587) (lf 16107044871) (lf 11476967587) (lf 11476967587)) (lf 34638576115739) (lf 52232641372183) (lf 2089087))) (node (node (node (lf 7379454313395251101828) (lf 3195179) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 139650057355316) (lf 58827831877675) (lf 58827831877675)) (lf 12953559201) (lf 1827037)) (node (node (lf 83418980732527781374738436) (lf 3391845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783081) (lf 128658296356966) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035269) (lf 13355938164155175485482)) (node (node (lf 10805813403) (lf 1572997) (lf 10805813403) (lf 10805813403)) (lf 105015777091751) (lf 16040714439) (lf 9372026984762366017710)) (node (node (lf 99517145063587) (lf 12482723857) (lf 99517145063587) (lf 99517145063587)) (lf 855786745484361882) (lf 5704851481) (lf 17114734785))) (node (node (node (lf 647185) (lf 3408183) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 15504007331)) (node (node (lf 118208171548823) (lf 3408241) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 129206509478091) (lf 7315742797)) (node (node (lf 4228112407) (lf 16644087928) (lf 4228112407) (lf 4228112407)) (lf 31339638497305) (lf 8855378520966094717072) (lf 16175145137)) (node (node (lf 88859811120685952352403462) (lf 16107315312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 103916399665309) (lf 122610245066907) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145828) (lf 138548666662936) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691405487) (lf 16980353229)) (node (node (lf 1450129) (lf 3227975) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 119860189937736) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 128108608413863)) (node (node (lf 720660063086346376) (lf 3441021) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339638464533) (lf 14027432139) (lf 62129856929895)) (node (node (lf 12953329821) (lf 13422362631) (lf 12953329821) (lf 12953329821)) (lf 106115288604825) (lf 6241820741) (lf 16712114409))) (node (node (node (lf 188423) (lf 3408159) (lf 188423) (lf 188423)) (node (lf 101716168319113) (lf 100067638165556) (lf 101716168319113) (lf 101716168319113)) (lf 9371810785588751548574) (lf 17114587351)) (node (node (lf 14161207443) (lf 3342681) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 126458199326806) (lf 12819226791) (lf 12819226791)) (lf 8486466157489704943750) (lf 132506789159081)) (node (node (lf 120409073885339) (lf 1187973) (lf 120409073885339) (lf 120409073885339)) (lf 9002857885867424645268) (lf 6375989323) (lf 132507192090799)) (node (node (lf 15235080355) (lf 16912449543) (lf 15235080355) (lf 15235080355)) (lf 11584834533905444192282) (lf 122609976533143) (lf 210015244501054))) (node (node (node (lf 368669) (lf 3211569) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 12214501430) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1597507) (lf 1810593)) (node (node (lf 702645114753925252) (lf 3539301) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 132504104607913) (lf 139653412798566) (lf 132504104607913) (lf 132504104607913)) (lf 936859236700815496) (lf 129207851638955)) (node (node (lf 10805813397) (lf 1089620) (lf 10805813397) (lf 10805813397)) (lf 855785096552530086) (lf 62127843434569) (lf 1974385)) (node (node (lf 774711505958748292) (lf 13422362641) (lf 774711505958748292) (lf 774711505958748292)) (lf 68723570860085) (lf 1794139) (lf 16980582593))) (node (node (node (lf 1433745) (lf 3391803) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 131953878499386) (lf 4094042157) (lf 4094042157)) (lf 8338874188302428700867) (lf 7315677221)) (node (node (lf 118209782145171) (lf 3359091) (lf 118209782145171) (lf 118209782145171)) (lf 92484965266054652776169490) (lf 120410416439491) (lf 7584194605)) (node (node (lf 10805829787) (lf 17046741118) (lf 10805829787) (lf 10805829787)) (lf 11511025036863824265240) (lf 5704933443) (lf 811059)) (node (node (lf 100617059377319) (lf 16912621692) (lf 100617059377319) (lf 100617059377319)) (lf 106115557138605) (lf 999920078253867162) (lf 3326211)))) (node (node (node (node (lf 1597603) (lf 3293455) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218129416) (lf 102265856147496) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691372703) (lf 69825364451415)) (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 136352864600136) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 1071984270166999206)) (node (node (lf 828750302635262088) (lf 3383707) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363464594523139899412) (lf 14027432133) (lf 62129856897071)) (node (node (lf 2617548835) (lf 14362001415) (lf 2617548835) (lf 2617548835)) (lf 7084382990303170461848) (lf 1761367) (lf 136905574121656))) (node (node (node (lf 1237127) (lf 3211559) (lf 1237127) (lf 1237127)) (node (lf 128104984289417) (lf 12080283700) (lf 128104984289417) (lf 128104984289417)) (lf 106115691421881) (lf 122610245099727)) (node (node (lf 1220629) (lf 3490139) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 138552827412566) (lf 1450033) (lf 1450033)) (lf 5436416071) (lf 1080992019110232232)) (node (node (lf 120409073868947) (lf 11275378728) (lf 120409073868947) (lf 120409073868947)) (lf 34638441930791) (lf 7449862223) (lf 140203773485287)) (node (node (lf 29139809902627) (lf 10200743953) (lf 29139809902627) (lf 29139809902627)) (lf 103916399583387) (lf 122060220711062) (lf 17114718399))) (node (node (node (lf 1286289) (lf 3195187) (lf 1286289) (lf 1286289)) (node (lf 129204227498147) (lf 128655075131446) (lf 129204227498147) (lf 129204227498147)) (lf 5570617411) (lf 876643)) (node (node (lf 47832446984211) (lf 3457383) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827497287824) (lf 139653681234026) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1663051) (lf 1071986469458493610)) (node (node (lf 14832607389) (lf 14630821978) (lf 14832607389) (lf 14832607389)) (lf 855784546461073558) (lf 14027448525) (lf 13577312605488510795824)) (node (node (lf 1368103) (lf 14362001425) (lf 1368103) (lf 1368103)) (lf 68723570810909) (lf 52232909905995) (lf 2040049))) (node (node (node (lf 1695879) (lf 3277117) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 13423345736) (lf 11879686315) (lf 11879686315)) (lf 5704818755) (lf 195719646969892)) (node (node (lf 7896026202252887867526) (lf 3252619) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12148170899) (lf 981897982156300482) (lf 8389500973)) (node (node (lf 12819095707) (lf 10200743943) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 5839151123) (lf 2007251)) (node (node (lf 127005338427555) (lf 98966247473176) (lf 127005338427555) (lf 127005338427555)) (lf 139100905971869) (lf 1810525) (lf 3482023))))) (node (node (node (node (node (lf 548883) (lf 3227913) (lf 548883) (lf 548883)) (node (lf 8486322021408760414342) (lf 10201235480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216705591) (lf 68725718556701)) (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 15705047146) (lf 12685025453) (lf 12685025453)) (lf 112713432342723) (lf 1612349146651181094)) (node (node (lf 3825410069) (lf 3473785) (lf 3825410069) (lf 3825410069)) (lf 12550824083) (lf 6241755211) (lf 139104396091597)) (node (node (lf 8191210140627843104918) (lf 12080701492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 14430134419) (lf 134155586912434))) (node (node (node (lf 303109) (lf 3277077) (lf 303109) (lf 303109)) (node (lf 97318121824393) (lf 119858042454056) (lf 97318121824393) (lf 97318121824393)) (lf 140200551866551) (lf 12913148743045081579550)) (node (node (lf 5570256915) (lf 3211601) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 15435874388) (lf 11879702699) (lf 11879702699)) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 50031738707987) (lf 3539327) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 8707854109071898132676) (lf 69826438324271)) (node (node (lf 6644097059) (lf 15436144742) (lf 6644097059) (lf 6644097059)) (lf 34638710399003) (lf 52232641470535) (lf 16980549869))) (node (node (node (lf 110512261243017) (lf 3457321) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 131953475846196) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12953575585) (lf 140202699579599)) (node (node (lf 29139004497941) (lf 3342687) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524526761) (lf 136354072559706) (lf 97318524526761) (lf 97318524526761)) (lf 128107132035271) (lf 61030076801067)) (node (node (lf 4093878293) (lf 12482723845) (lf 4093878293) (lf 4093878293)) (lf 11437233557518980268054) (lf 14966972619) (lf 140203773452495)) (node (node (lf 3557138469) (lf 12080783412) (lf 3557138469) (lf 3557138469)) (lf 855787295844221082) (lf 8120885321) (lf 2089209))) (node (node (node (lf 918828892453732484) (lf 3473717) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 12886425658) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 7181459491)) (node (node (lf 100615582834835) (lf 3285391) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187619) (lf 139654620758136) (lf 3557187619) (lf 3557187619)) (lf 12175256455500821782594) (lf 68727060930667)) (node (node (lf 2080595991) (lf 16107044869) (lf 2080595991) (lf 2080595991)) (lf 31339772715033) (lf 132505178579145) (lf 16175177961)) (node (node (lf 56628540203047) (lf 15436226662) (lf 56628540203047) (lf 56628540203047)) (lf 106115557187741) (lf 12765570287405265141786) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 128653061865496) (lf 31338833174565) (lf 31338833174565)) (lf 69823216672799) (lf 14832853149)) (node (node (lf 663569) (lf 3227973) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 17047224446) (lf 15906349229) (lf 15906349229)) (lf 112163609419908) (lf 128108608643239)) (node (node (lf 101715094462601) (lf 3375485) (lf 101715094462601) (lf 101715094462601)) (lf 29140480991253) (lf 6241755205) (lf 1135037413930401964)) (node (node (lf 12953329823) (lf 12483354682) (lf 12953329823) (lf 12953329823)) (lf 101716973658265) (lf 51132995625029) (lf 138555110105268))) (node (node (node (lf 1351813) (lf 3195163) (lf 1351813) (lf 1351813)) (node (lf 128104447402121) (lf 136350717116456) (lf 128104447402121) (lf 128104447402121)) (lf 140200551833759) (lf 17114587355)) (node (node (lf 14161191059) (lf 3424597) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 16912449620) (lf 11745452199) (lf 11745452199)) (lf 127008023109831) (lf 128108608430249)) (node (node (lf 120407194837147) (lf 139269) (lf 120407194837147) (lf 120407194837147)) (lf 9002857885867424759956) (lf 6376005711) (lf 132507192090855)) (node (node (lf 15235063971) (lf 16107233392) (lf 15235063971) (lf 15235063971)) (lf 11584834534455804051498) (lf 12617996332616565440534) (lf 69826438225983))) (node (node (node (lf 237585) (lf 3244331) (lf 237585) (lf 237585)) (node (lf 58827831894059) (lf 102266795671606) (lf 58827831894059) (lf 58827831894059)) (lf 12953526449) (lf 1827025)) (node (node (lf 86321931657363) (lf 3424613) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849705) (lf 131956831289446) (lf 132503030849705) (lf 132503030849705)) (lf 128106595131529) (lf 131407546245323)) (node (node (lf 10537361557) (lf 13422362629) (lf 10537361557) (lf 10537361557)) (lf 105015777091735) (lf 16040845519) (lf 8855513644349823500462)) (node (node (lf 99517413499043) (lf 12483436602) (lf 99517413499043) (lf 99517413499043)) (lf 1548349) (lf 8120868889) (lf 2089153))) (node (node (node (lf 385055) (lf 3424567) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 119859250413626) (lf 3020251173) (lf 3020251173)) (lf 14161600707) (lf 15772442819)) (node (node (lf 118209782161559) (lf 3441009) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 120410282221763) (lf 7315742765)) (node (node (lf 6375596055) (lf 16912449541) (lf 6375596055) (lf 6375596055)) (lf 66524279119913) (lf 1728595) (lf 132506789224625)) (node (node (lf 96218610196643) (lf 16643981329) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021045) (lf 122610245001371) (lf 3227907)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 10920688686960707141640) (lf 139648178307096) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691405471) (lf 16980353181)) (node (node (lf 1712273) (lf 3342663) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 126457259802696) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 131407143526599)) (node (node (lf 828750302635278484) (lf 3473789) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464596172608782372) (lf 13758980293) (lf 69826572574827)) (node (node (lf 12953329817) (lf 13422878792) (lf 12953329817) (lf 12953329817)) (lf 136902151184553) (lf 6241820693) (lf 16712114361))) (node (node (node (lf 319495) (lf 3211553) (lf 319495) (lf 319495)) (node (lf 128105521160357) (lf 102266661453876) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751483038) (lf 14967038111)) (node (node (lf 12013756563) (lf 3359067) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 128657222615126) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 136904835670185)) (node (node (lf 102815008776339) (lf 10200743941) (lf 102815008776339) (lf 102815008776339)) (lf 1499191) (lf 7449731147) (lf 132507192058063)) (node (node (lf 15235113123) (lf 16912539772) (lf 15235113123) (lf 15235113123)) (lf 105016045559963) (lf 122060220809414) (lf 1720444884026638398))) (node (node (node (lf 630813) (lf 3244337) (lf 630813) (lf 630813)) (node (lf 102816082665643) (lf 117659958689846) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 122060556337312)) (node (node (lf 810733704834072708) (lf 3359079) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7084346957107568115856) (lf 131957099724906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044945627757707400) (lf 1071986469458690250)) (node (node (lf 12684894365) (lf 14362001413) (lf 12684894365) (lf 12684894365)) (lf 855785096552530070) (lf 62127843418185) (lf 62129856946225)) (node (node (lf 810740302977712260) (lf 13422960712) (lf 810740302977712260) (lf 810740302977712260)) (lf 68723570860077) (lf 52233044189259) (lf 2072817))) (node (node (node (lf 1695889) (lf 3522875) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 136351925076026) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 6644342821)) (node (node (lf 118209782210711) (lf 3391859) (lf 118209782210711) (lf 118209782210711)) (lf 12282405043) (lf 129206509461699) (lf 68727060930637)) (node (node (lf 10805829783) (lf 139271) (lf 10805829783) (lf 10805829783)) (lf 106115288719541) (lf 5704933395) (lf 679987)) (node (node (lf 127005338443943) (lf 17046683665) (lf 127005338443943) (lf 127005338443943)) (lf 106115557138589) (lf 999920078253801626) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3326223) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824421) (lf 12886278184) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117047) (lf 69825364451407)) (node (node (lf 5570207763) (lf 3244363) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 138551887888456) (lf 7449468971) (lf 7449468971)) (lf 118210990497987) (lf 1044962122311188646)) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (lf 11363464596172608667668) (lf 15906513101) (lf 69826572574799)) (node (node (lf 2885984291) (lf 14362402902) (lf 2885984291) (lf 2885984291)) (lf 9150449853405433495704) (lf 6376054867) (lf 2072701))) (node (node (node (lf 1368199) (lf 3227943) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 117659824472116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953575613) (lf 140202699612375)) (node (node (lf 29138736029715) (lf 3195229) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688745) (lf 139652339056726) (lf 62125695688745) (lf 62125695688745)) (lf 5436416069) (lf 1117020816129196200)) (node (node (lf 837756402579759250) (lf 12080021509) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638441930775) (lf 14027448523) (lf 131407411994831)) (node (node (lf 3557072931) (lf 10201735192) (lf 3557072931) (lf 3557072931)) (lf 105015911276699) (lf 999917328870719638) (lf 17114587327))) (node (node (node (lf 1679505) (lf 3277107) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 131953610063926) (lf 129205167038635) (lf 129205167038635)) (lf 6644359235) (lf 811075)) (node (node (lf 47832447049751) (lf 3359083) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827363070096) (lf 136355548954736) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 50033081294923) (lf 1062978719843958954)) (node (node (lf 8117414157133615939732) (lf 15435874309) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1515577) (lf 14027448521) (lf 13577312605488510795824)) (node (node (lf 56627600613411) (lf 14362484822) (lf 56627600613411) (lf 56627600613411)) (lf 11658617006051033448476) (lf 52232909905947) (lf 16712081601))) (node (node (node (lf 1433759) (lf 3309885) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 1572948) (lf 11611234469) (lf 11611234469)) (lf 5167980613) (lf 1603340847549022244)) (node (node (lf 7896026205551489900678) (lf 3375481) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12550856883) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 14966579355) (lf 10201653272) (lf 14966579355) (lf 14966579355)) (lf 106115288719529) (lf 6107586627) (lf 2007219)) (node (node (lf 127005875298467) (lf 100065759117336) (lf 127005875298467) (lf 127005875298467)) (lf 7084401006900703232156) (lf 68725718605909) (lf 3514795))))) (node (node (node (node (node (lf 548899) (lf 3178765) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 117657945423896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705583) (lf 12839352759550854397980)) (node (node (lf 139273) (lf 3391811) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 16107700336) (lf 15906250925) (lf 15906250925)) (lf 918844288368394372) (lf 1612345298024710182)) (node (node (lf 88520954929301) (lf 3539321) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 7315497035) (lf 1135039063399416012)) (node (node (lf 1297054836638056464) (lf 12214255623) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 106115288703145) (lf 14698569923) (lf 16980582645))) (node (node (node (lf 565253) (lf 3211543) (lf 565253) (lf 565253)) (node (lf 128104984289447) (lf 126455112319016) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866543) (lf 12913288357382309134366)) (node (node (lf 82814444134824463330082835) (lf 3244369) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702695) (lf 15704342612) (lf 11879702695) (lf 11879702695)) (lf 118211393151171) (lf 132506789404841)) (node (node (lf 10404224882845128286226) (lf 1105925) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 134702322458773) (lf 1695823) (lf 69826438291535)) (node (node (lf 6644129827) (lf 15704342535) (lf 6644129827) (lf 6644129827)) (lf 33539064487979) (lf 52232641470487) (lf 16980484285))) (node (node (node (lf 6198790635083801870468) (lf 3522857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 136351522422836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12953559225) (lf 140202699579551)) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 138553095848026) (lf 106114751783085) (lf 106114751783085)) (lf 114912455614601) (lf 13355938164705535475786)) (node (node (lf 6241361941) (lf 12483338298) (lf 6241361941) (lf 6241361941)) (lf 11437260579666835849238) (lf 16040714443) (lf 140203773452463)) (node (node (lf 88253503491431971867082756) (lf 12214255633) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855787295844155546) (lf 8120885273) (lf 17114800321))) (node (node (node (lf 253969) (lf 3522869) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 109963645616186) (lf 837765199746654370) (lf 837765199746654370)) (lf 14161584323) (lf 15772475619)) (node (node (lf 118207768879251) (lf 3309935) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187603) (lf 139654889193596) (lf 3557187603) (lf 3557187603)) (lf 12175328513094859710530) (lf 62129722712141)) (node (node (lf 4228112411) (lf 16107217008) (lf 4228112411) (lf 4228112411)) (lf 66524279136297) (lf 16174948557) (lf 16175177937)) (node (node (lf 88858040197222780681601030) (lf 15704342545) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472891) (lf 121510733439179) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 131951596797976) (lf 31339370061863) (lf 31339370061863)) (lf 11732412989545260630046) (lf 139103053766861)) (node (node (lf 1187977) (lf 3162439) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 13422461000) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 131407277777095)) (node (node (lf 88520954912905) (lf 3391869) (lf 88520954912905) (lf 88520954912905)) (lf 33538930286629) (lf 7315497029) (lf 1135039063399170220)) (node (node (lf 106113677893785) (lf 1572871) (lf 106113677893785) (lf 106113677893785)) (lf 136901614280873) (lf 51132995624981) (lf 2039929))) (node (node (node (lf 1613957) (lf 3244315) (lf 1613957) (lf 1613957)) (node (lf 97318121808009) (lf 138549740404776) (lf 97318121808009) (lf 97318121808009)) (lf 7084410014100092207262) (lf 14967070879)) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 17046683732) (lf 12819226795) (lf 12819226795)) (lf 7896134315035445444742) (lf 136905372803273)) (node (node (lf 102814874558611) (lf 1187845) (lf 102814874558611) (lf 102814874558611)) (lf 9002839869819446395028) (lf 7449747535) (lf 140203907735787)) (node (node (lf 11476983971) (lf 16643981319) (lf 11476983971) (lf 11476983971)) (lf 11584834534455804051482) (lf 122609976631447) (lf 210015244632158))) (node (node (node (lf 368657) (lf 3309867) (lf 368657) (lf 368657)) (node (lf 58827831861283) (lf 12886392886) (lf 58827831861283) (lf 58827831861283)) (lf 12953460897) (lf 1826977)) (node (node (lf 99516071190675) (lf 3457381) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766697) (lf 136354877866086) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035209) (lf 131407546245291)) (node (node (lf 12684861595) (lf 13422862408) (lf 12684861595) (lf 12684861595)) (lf 105015642841239) (lf 8781650092566125297862) (lf 9372026984762365821102)) (node (node (lf 99517413531813) (lf 1572881) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504365) (lf 8120770585) (lf 16980582641))) (node (node (node (lf 9961593105864873607174) (lf 3178809) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 126456320278586) (lf 4094009387) (lf 4094009387)) (lf 15235342531) (lf 15772442787)) (node (node (lf 100615985488019) (lf 3457393) (lf 100615985488019) (lf 100615985488019)) (lf 3959840803) (lf 129206375243971) (lf 8389533805)) (node (node (lf 6375858207) (lf 16912523388) (lf 6375858207) (lf 6375858207)) (lf 66524279119897) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 100616656707747) (lf 16644186232) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021037) (lf 120410684874907) (lf 3260675)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 10920724715757726105608) (lf 98967321215016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200686117051) (lf 1135028616763637916)) (node (node (lf 1204243) (lf 3490121) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 128656283091016) (lf 7449485359) (lf 7449485359)) (lf 98531217785703672605851654) (lf 131407143297191)) (node (node (lf 828746454143238280) (lf 3539325) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363464596172608782356) (lf 14832738507) (lf 69826572574823)) (node (node (lf 7084274890716363292816) (lf 688135) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 136902151184537) (lf 5704818709) (lf 136905641238713))) (node (node (node (lf 581639) (lf 3195173) (lf 581639) (lf 581639)) (node (lf 128104447385737) (lf 12886376500) (lf 128104447385737) (lf 128104447385737)) (lf 9371810785588483047582) (lf 17114587343)) (node (node (lf 14161240211) (lf 3391835) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 131955757547606) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 1117024664621465800)) (node (node (lf 120407194820755) (lf 10201636888) (lf 120407194820755) (lf 120407194820755)) (lf 34638441930803) (lf 6375989319) (lf 132507192058031)) (node (node (lf 8338730055520019054755) (lf 17046683655) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399648939) (lf 122060220809366) (lf 1720444884026638398))) (node (node (node (lf 630829) (lf 3309873) (lf 630829) (lf 630829)) (node (lf 129204361732267) (lf 119858981978166) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 1859683)) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 136355146301546) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1044949476249747592) (lf 1071986469458690218)) (node (node (lf 12684861589) (lf 14362386518) (lf 12684861589) (lf 12684861589)) (lf 828762948696850582) (lf 12396576851988690042896) (lf 1657386792662171728)) (node (node (lf 810742502000967812) (lf 688145) (lf 810742502000967812) (lf 810742502000967812)) (lf 68723570860061) (lf 52233044189211) (lf 16980517057))) (node (node (node (lf 1302663) (lf 3178813) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 138550948364346) (lf 7315234853) (lf 7315234853)) (lf 4899512387) (lf 195720318304324)) (node (node (lf 6715326495144419672198) (lf 3424627) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550840499) (lf 129207314800843) (lf 68727060930605)) (node (node (lf 12819112095) (lf 1187847) (lf 12819112095) (lf 12819112095)) (lf 101717107974313) (lf 6107619411) (lf 203416228479026)) (node (node (lf 127005875314855) (lf 17046839422) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472885) (lf 990912328639266970) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 3358995) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 109962437656616) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117039) (lf 69825364451359)) (node (node (lf 1812127763) (lf 3293515) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 139651399532616) (lf 4228243495) (lf 4228243495)) (lf 127007083520195) (lf 1071984270166769830)) (node (node (lf 50031738724379) (lf 3441023) (lf 50031738724379) (lf 50031738724379)) (lf 99517816152213) (lf 14832738501) (lf 69826572574767)) (node (node (lf 3422855203) (lf 14630469639) (lf 3422855203) (lf 3422855203)) (lf 9150449853405299277976) (lf 5839151175) (lf 208915598770268))) (node (node (node (lf 1630343) (lf 3309863) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 119858847760436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12953575609) (lf 122610245099679)) (node (node (lf 29139004465171) (lf 3277149) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695672361) (lf 126458467762266) (lf 62125695672361) (lf 62125695672361)) (lf 44535120437257) (lf 1117024664621220008)) (node (node (lf 981871590655615122) (lf 12080685108) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307680295) (lf 14966989007) (lf 131407411994799)) (node (node (lf 29140078370853) (lf 11274616849) (lf 29140078370853) (lf 29140078370853)) (lf 105015911211163) (lf 5839167561) (lf 140203773386943))) (node (node (node (lf 1417373) (lf 3375413) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 136351656640566) (lf 102816082649251) (lf 102816082649251)) (lf 5570650179) (lf 811043)) (node (node (lf 84022336846697872777953286) (lf 3391851) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 138554572243056) (lf 1466419) (lf 1466419)) (lf 58829979623499) (lf 1071985919098699946)) (node (node (lf 1302559) (lf 15436128358) (lf 1302559) (lf 1302559)) (lf 31339772813353) (lf 132505178595529) (lf 1657386792661942320)) (node (node (lf 56628003282983) (lf 14630469649) (lf 56628003282983) (lf 56628003282983)) (lf 11658900734477227884572) (lf 12765570287955625001034) (lf 2040001))) (node (node (node (lf 1695903) (lf 3277119) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 14362869846) (lf 12684992683) (lf 12684992683)) (lf 5704851525) (lf 195720318058532)) (node (node (lf 7896026205551422750854) (lf 3408249) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282388643) (lf 1053962173398221003) (lf 132507057873069)) (node (node (lf 12819095703) (lf 11274616839) (lf 12819095703) (lf 12819095703)) (lf 106115288719513) (lf 6107586579) (lf 1859795)) (node (node (lf 127005875364007) (lf 102264782405656) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808194401632412) (lf 68725718605901) (lf 3547567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ba65278363146d 0x1a72575c35d0656 0x3b42dc4aed83ee 0x2bc60f8869c95df) (w 0x2bce2c185850039 0x1b5257ac3810231 0x23f257bc46908ca 0x1ddc3c888f31236)) (q (w 0x2bee3fc891295f3 0x20540374afd8f3e 0x1fa4485881495ff 0x794580c00900de) (w 0x13cc2394b0383c6 0x2c1e25285b4960b 0x2bb2584c4050f61 0xf841e24aed8f02))) (q (q (w 0x19042f84b0b85ee 0x1c040324b0d89ee 0x242445147018e06 0x246c4344b0f9026) (w 0x2c4e1a088fd1623 0x1643f28909100d 0x19bc00e4b158012 0x13e436e4b178cda)) (q (w 0x1f940044b198cda 0x2c6e38986848fcb 0x16458ec7eb1011 0x19240ac815163f) (w 0x1b5c36f828d0a32 0xc0c182801c9643 0x2c961f887009647 0x72307c60f00c9)))) (q (q (q (w 0x22593c5890b0e 0x2ca63f580c30fd2 0x233a595c6670f09 0x241433b88cf8ff6) (w 0x2cbe20a83c4965b 0xc62598c13b0be5 0x23c446d4b338176 0x2cde48888fe966b)) (q (w 0xee42f94b399196 0x14642fb4b3b8f06 0x14641408064967b 0x2d0632d86ca967f) (w 0x23725a1c2b70105 0x2d1648688dd9236 0x2d1e32d86e90d8d 0x1a725a4c7890f09))) (q (q (w 0x1b225a5c1f10d56 0x1b7a5a6c65b0dc6 0x152c5a14b4f84ca 0x1fa432e80089687) (w 0x196433c47eb8fd6 0x2d4e23f867a96a3 0xc525aac91b11a9 0xd5a5abc2e307a6)) (q (w 0x21825acc2f506f6 0x23ec4494b37966e 0x1a725adc8171127 0x240c48f4b5d894a) (w 0x1ff63fe889696bf 0x225e01280230631 0x20f2438c80110e1 0x23c4482483d91f6))))) (q (q (q (q (w 0x2d8e32c867a96c3 0x2d9647f87f71196 0x23b25b3c63d0b79 0x23f25b4c9011206) (w 0x246c48c4b6b96aa 0x1ec45b7c8fd16db 0x2196467886496e3 0x2dce3c4838f0f35)) (q (w 0xc625bac9111155 0x2dde47f891110c2 0x16f2433c7ff10cd 0x2d844224b798c7e) (w 0xbd41ba835496c3 0x2df630c85b696f7 0x85a5bfc4171615 0x210643488011082))) (q (q (w 0x243a5c0c6350b6d 0x2e1647f8b839222 0x17e25c3c4ab0b79 0x21125c4c63b09ee) (w 0x2cd43424b8b8ff6 0x23a43ac4b8d920a 0xd525c7c9191002 0xfb41e24b9185fa)) (q (w 0x200448c87b29727 0x2e5e38e87ae972b 0x2d425cccb6f0f65 0x242c4164b9b8dde) (w 0x1ecc29d87b0905b 0x2e7e2e68950973b 0x1e425d0c6b516e5 0x1e425d1c7f91202)))) (q (q (q (w 0x2e9e4008ba591fa 0x2eae3d88ba99232 0x16ea5d6c7f91201 0x1c5c3d84baf894a) (w 0x2ece5af87b09763 0x2ed63c8871716e1 0x25a25dbc9111195 0x18a42db4b9f973e)) (q (w 0x2ea65d487ae9773 0x1e425ddc91110c1 0x21dc1ef4b7796ee 0x14be29787ae90ef) (w 0x20a5dec48f0d05 0x129434c4bbf8566 0x2f0e0fb869a9783 0x1a125c8c4111721))) (q (q (w 0x1a1a5e2c6590e2e 0x19643414bc78cb2 0x218a5e5c7171793 0x945b14bcd95f6) (w 0x2db44644b63804e 0x210e4818842979f 0x25225e8c7270f5d 0x1ffc4234bd38fbe)) (q (w 0x200446a8bc68fff 0x2f4c5cf4847974a 0x2f5609d83ca973f 0x25725ebc6ef0f3d) (w 0x16045dc4bd996c6 0x2f6e3c086d69773 0xeba5eecbcf0f5d 0x1fd440e4bdf87a6)))))) (q (q (q (q (q (w 0x2316462881d80de 0x2f8617b83e10655 0x2f8e1328af30f09 0x1e82297c52d0a5d) (w 0x12443414be58dde 0x242c43c4be78cc2 0x2064472887e90f3 0x232243fc06f081e)) (q (w 0x1e243cd4be996aa 0x246c4574beb8722 0x22c648188b0915f 0x24325e9cbd312d1) (w 0x2fbe3cf8bed96da 0x1e425f8c6670d31 0x2fd63fb8bf391fe 0x8c2fe85991156))) (q (q (w 0x22ae2b88bd3004e 0x22ac4b687d91291 0x35c4a88bb912b2 0x25542e089509157) (w 0x22ae5e988ab17ef 0xd5a5fcc64f0231 0x76c3504bfb83fa 0x2fd65fa886097fb)) (q (w 0x25225ffc7111751 0x35c0228119032a 0x22ac1ae8b9f126a 0x2f4c4a885c9129a) (w 0x300625085ba973f 0x10640418c038c62 0x24f44a48b7b0836 0x24e41b3836d1282)))) (q (q (q (w 0x17244aa894d173e 0x24bc49389510b82 0x22ae4558bd301ae 0xd5a493c78306a9) (w 0x7b41214b9f83de 0x1fec4828790980b 0x128c34c47fb908a 0x301e1fb832c908b)) (q (w 0xe4c604c1950231 0x183e308860e9817 0x802308c51f0915 0x12ac34c869d0e6e) (w 0x7ec34d4c0d8036 0x185a608c737181f 0x7dc1224c138b02 0x305e05880f6982b))) (q (q (w 0x243440089191611 0x14542454c198f46 0x242444c4c1b88ca 0x138c26f8b149133) (w 0x17842ef811f024a 0x239a127c24b049e 0x1bc395881b1186 0x239e2c08b888e57)) (q (w 0x19dc5c4cafd1199 0x307e0638316983b 0x1f92610c6e90f3d 0x100c1e147e58fce) (w 0x308e23f86768fcf 0x16257ecafd1201 0x31418b4807900e 0x309e1708342984b))))) (q (q (q (q (w 0x214427287f51141 0x205640a806e8feb 0x19da3f4c90b0fd1 0x30a632d88518dc6) (w 0xcba615c6e90f41 0x120433b4c2d8176 0x1a1a617c65b0dd6 0x1c843424c3183c2)) (q (w 0x2bee57d88cc9867 0x30aa105c20b0eb1 0x1c843414c3595f6 0x20044648678986f) (w 0x13f42fc4c399232 0x30f632d86789877 0x23fc3fb88cb0cf1 0x310661c87ae987f))) (q (q (w 0x1a82621c1fd0d39 0x162409e4c4583fa 0x312638a87ae988f 0x2772625c5c31379) (w 0x70c18c4c4d8b82 0x314624784d2989f 0x314e00b80190ce1 0x23ce40088f30eed)) (q (w 0x78e32c81e30d09 0x166262ac5cd1379 0x199c36a4c578176 0x3b41bf811898b3) (w 0x31761b1879098b7 0x70c18a886516a5 0x317e48188d890cb 0x172c4ea4c61923e)))) (q (q (q (w 0x3196481886c98c7 0x135a633c0c70631 0x25404784a50d52 0x2d6e5ad806e98d3) (w 0x1eba635c6e10ced 0x1fe646c87f9123e 0x1e12636c47509a5 0xbf41e14c6f98a6)) (q (w 0x2d3e3378b4e98e3 0x31ce38986610d05 0x31d63fb890f17ad 0x1e8c5d1cba31225) (w 0x31e657e879098ef 0x1e7c63dcbed0f5d 0x31fe5f687a298fb 0x1b52640c2f70789))) (q (q (w 0x246c4744c838ea2 0x321e3ab8919190b 0x2bf2618c6591861 0x1e7a57ec7910dde) (w 0x1e7a3fbc7f7121e 0x200646a8801121a 0x19da644c3d30f45 0x17ec57e4c8b8dde)) (q (w 0x6409d8c3a991b 0x323e372879e9877 0x324647888db0d05 0x30f240bc81700dd) (w 0x23c44774c938dc6 0x325e25585b4992b 0x1ec264cc40306a5 0x7c434d4c9b8e22))))))) (q (q (q (q (q (q (w 0x1ebc5af88f6993b 0x2dbc3d74b5f8eee 0x2c5e58b878496df 0x185c64fc7d913a1) (w 0xf1202ec05b00ba 0x3dc60b8ca1815e 0x329603889791947 0x16da653c60b00b9)) (q (w 0x32a602e85810c96 0x76c3448c7511ad 0x127400e81cb047a 0x27142e480e713aa) (w 0xd8c4ec89c1137a 0x1e441ae836706d2 0x24c047893312f2 0x11424bcc717091e))) (q (q (w 0x32944e88c758726 0x78420189cd1382 0x1a243d88b09079a 0x243c46d891f0f46) (w 0x240448888f11206 0x1c5c4bc88ff120a 0x123c4e480930122 0x27dc3e689d092f3)) (q (w 0x192c2fd85b512f2 0x329c4f9805d0b02 0x17244ec49799952 0x16042da84a513aa) (w 0x174325897913ca 0x26f42e689d892f3 0x192c4bc85b701da 0x308a02ec05d0b02)))) (q (q (q (w 0x4f24bcc6590dde 0x1b4c1e549c1816a 0x308e37787568da7 0x17602e87e113d5) (w 0x27425d3cba710d1 0x2f2a02ec9dd00ba 0x2742400c6ef1002 0x17602e89ef0fbe)) (q (w 0x2332648cc911241 0xbf43c24ca59206 0x1d5c3fb88ea994f 0x22b648188ac8fef) (w 0x19e2654c6591915 0x2a407f4cab8de6 0xd6a656c1190236 0xb8c18a4caf884a))) (q (q (w 0x2064472882a9963 0x276206fc06f01be 0x32ce02e882b8b82 0x2fa63418be90ced) (w 0x204a65ac46509f9 0x196c56548139212 0x11c427e4cb78cb2 0x16f265cc5f30bea)) (q (w 0xb845264cbb82fe 0xf45df4cbd85c6 0x32fe0bf85b6977f 0xd52660c8f50eed) (w 0x34a661c41b01d2 0x3316197832b02ae 0xff2663c1830869 0x192664c06100c6))))) (q (q (q (q (w 0xc52309c6130c2a 0x19ac6214b37966e 0x321e6438b089887 0x332e20686230f65) (w 0x10c6219807d0861 0x10ce030805f0e15 0x293a666c1fd06b5 0x10141d74ccf9612)) (q (w 0x2c5c5534cd185d2 0x2c5e4cc89530dc6 0x120a669c1f706a5 0x335633c867f0cba) (w 0x5643d487650865 0x2dc6374cd78ef6 0x1c1c0318708816f 0x28ec1f084508e0f))) (q (q (w 0x2c82384c35d06c6 0x31be1e583c3029e 0x33663d08b8311d5 0x4bc1e24cdb8eb2) (w 0x13d4032801d07ca 0x1964342412f89d6 0x1b842b2876e99bb 0xf8c55687a100ca)) (q (w 0x11443eb83cd07ca 0x2a8a2b2c9d912a6 0x1bbc5544cdf8aee 0x15340c0808299c3) (w 0x129c31885b499c7 0x3d40798083003a 0x26644ec895315e6 0xf841f280d499cb)))) (q (q (q (w 0x135c113845119cf 0x46c041849b0aba 0x1146618195003a 0x171c5478a0501ca) (w 0x254c6728aa10b8a 0x7cc5c8899913b2 0xdf417e835303de 0x321664288d499cb)) (q (w 0x339667287df1555 0x8f2674c3cd0f41 0x19e43ac81b90576 0x244448d88cb11d2) (w 0x134a675c8d711aa 0x1d5c23a8ced8aa2 0x23c446688ef0cee 0x1ebc48f89211206))) (q (q (w 0x33ac5e5848f0b42 0x281455680450dde 0x17142e387d9151e 0x196438b8aab1542) (w 0x33c63f08aa899df 0x2a84679c5c71409 0x33de0228c0a99eb 0x2aac55085c7140a)) (q (w 0x30260228c0899f3 0x1d5c28484550905 0x236447786771796 0x248448188f1119a) (w 0x33ee38b8659123e 0x11d4676c48f19d9 0x23bc33b8bcb0eae 0x240c47888cd11b2)))))) (q (q (q (q (q (w 0x1c5c32c891f1242 0x740f68cea99fb 0x128424e8bcb0106 0x1ebc30c85b5091e) (w 0x3ac02280e719fa 0x1252675c7170cb2 0x1d5c44784550a56 0x23bc48486771796)) (q (w 0x23c444488cd11b2 0x247c4908cfb1206 0x1e12447c7170cb2 0x76c11e4cfd8b02) (w 0x18f43e04cff8576 0x1a140dc8cfe9a03 0x23bc46d86790eb2 0x241448888f11196))) (q (q (w 0x2072681c65911fe 0x103420588b30c3a 0x1ec43d785d11546 0x1bbc675888f0b02) (w 0x25444cb89d912a6 0x40425a899913ae 0x174655787171542 0xbdc4808c5d1475)) (q (w 0x33ac48f8b171206 0x254c30c85af0f5e 0x1c5c073899913b2 0x254c58b8cea9167) (w 0x2c5e073899913b2 0x90c66b818f0235 0x9940d781ab027e 0xf1458b8af30b02)))) (q (q (q (w 0x3ac4cc89530786 0x31761f380e7008a 0x2c8c66bc49d0b69 0x254c4598c5d0f06) (w 0x22ce6728a531332 0x16d42a6812f0da9 0x98c12e848f0106 0x236c5538bcb04ca)) (q (w 0x241468188f10dc6 0xf0c51d83630f22 0x1dec3be878b0f4a 0x2ab41f388b30ef2) (w 0x26644ec89530ba2 0x339452987df1556 0x1c5c0228aa101d6 0x1a12097c7cd155e))) (q (q (w 0x2a9c48d872111aa 0x1d9c33d86d91192 0x135c23a8c1b08d2 0x127415682b509aa) (w 0x76c0d4801d040e 0x1acc12382450372 0x39c0978aa905a6 0x2a844cc8953008a)) (q (w 0x2abc67286590d02 0x18642da412f8f9a 0x17463bb87af0ada 0x174236cc3051941) (w 0x1ec419f8767891e 0x196438b8bc51796 0x236c47f891111ea 0x240c48f890511e2))))) (q (q (q (q (w 0x28141b487911202 0x2aac5578ce514a6 0x5d42258ca28f4b 0x4bc3d28cf09167) (w 0x4be3ef87cd1542 0x113c0dc8b330235 0xd140ed82450486 0x244448d886110d2)) (q (w 0x1e4417088ff11fa 0x215416047a586c6 0x22342a888fb0ebe 0x11d422a848309a6) (w 0x123c11e81b90cf6 0x2f145e581db03ca 0x1bcc46588ef11b6 0x340c48888f10de2))) (q (q (w 0x12d410488ff120a 0x134a0f2c7170cb2 0xbdc1e148558a3a 0x23560978c0890c3) (w 0x223c599c6190f5d 0x1dec38b86ef0b6e 0x1e6c5578aa9155a 0x1ad43e387dd0fa6)) (q (w 0x2a8425a8951132e 0x1ec419f85d0911f 0x247c47f891111ea 0xda43c889011206) (w 0x2aac5028ce514a6 0x9941e145d1955e 0x31763c18af31813 0x2f145e5848f0ba1)))) (q (q (q (w 0x2aa43e68aaf0e2e 0x23c446d86590d66 0x28141b48791120a 0x17465558ce514a6) (w 0x1bbc650c7d91559 0x8fc0dc86791947 0xaec651875899d7 0x1c5c5e281db19d6)) (q (w 0x23fc48888cb0cb2 0x241447888db11de 0x294c50283690f22 0x2c3c03748cb99ca) (w 0x328e39087ae961f 0x1f3455788cb19e1 0x2a844478aab0ba2 0x4fa097c8d5025e))) (q (q (w 0x17465dc85b70b0a 0x155c0b7840b161d 0x265c3d787b10a5e 0x1142447caaf13ae) (w 0x20a465c8b319d2 0x16e42da80eb0a7e 0x135c0d481f515e6 0x12940228247048a)) (q (w 0x7d467148d58d5a 0x1dec34e86990b6a 0x1ab4252879b0ef2 0x338e4598450961f) (w 0x266455686ef1195 0x338e1f38ce29197 0x1cb41e68c2b154d 0x2aa4459856508a2)))))))) (q (q (q (q (q (q (q (w 0x23fc488890f1196 0xda46718791155a 0x294c3568b0f1556 0x2a9446a8a0519ca) (w 0x27644cc8aa1025e 0x1dec2dc456592a6 0x193c22848cb8f36 0x1e842dd83cd19c7)) (q (w 0x243c6788aad0dde 0x1f643c888ff1222 0x15944658aab06d2 0x27644a988d5140a) (w 0x12946728a531332 0x2a840978aa50d5a 0x122c2c185b48acb 0x1354041851b0a7e))) (q (q (w 0x254c02280eb09ae 0xd12465c99913b2 0xb7c34e88d583b6 0x3dc0bc83c50f02) (w 0x23f448d88690db2 0x232c50283690f22 0x276406b8b0f1556 0x12946728a531332)) (q (w 0x2a840978aa50d5a 0x15962b284490596 0x21a63bf8af115e5 0x16e2465cbf1154d) (w 0x129435688690aca 0x2664550812f154a 0x1c54465412f92a6 0x7943c845658e22)))) (q (q (q (w 0x254402281950e12 0x2a946728a5313ae 0x2aac3598aa90d5a 0x2aac0978cf30d6a) (w 0x1f3455748698d6a 0x33ba434c8691197 0x5e41e24b0f8b36 0x89c58788ca99d3)) (q (w 0x1acc5528aa910d2 0x21a609786ad0d6a 0x1df4144827d0785 0x2dcc3cd81a903ae) (w 0x232e0228247048a 0x240c0ed886d0689 0x1e840eb8913047e 0xf341f182e106c2))) (q (q (w 0x5d458584511476 0x3ec07e8017015e 0x2ab437788cb140a 0x254c3ee87d31552) (w 0x35c6728a531332 0x11440548ce681fb 0x33cc02281950236 0x3f4555812f12a6)) (q (w 0x3f6434812f0b36 0x1e6c656877d19d1 0x1e9455548cb808a 0x21a406b8a531196) (w 0x28ec07d8045089e 0x1b6407f81791616 0x2664097859b19ca 0x1e8207dc0fd0892))))) (q (q (q (q (w 0x11450240fd97da 0x1e9602281188db3 0x4bc2cd87df19f1 0x6bc1e140fb81f6) (w 0x6ac0eb412f8362 0x2ac0a680d48363 0x232e3718aa690d3 0x222a587c5c71555)) (q (w 0x1c5c3b3488b9216 0x2aa43e68aaf1796 0x98c1e147678cb2 0xb843b38aa0995b) (w 0x236c47f891111ea 0x240c48f890511e2 0xe1c51d87911202 0xe545558ce514a6))) (q (q (w 0x1ab455280fb06ba 0x2c3c50247678d66 0x3ec1ca83930ece 0xa5414983408ecf) (w 0x2a9c2528bf091b7 0x1c4438b8715154a 0x2bf4285888e91eb 0x2aac55686ef0eae)) (q (w 0x1f3455788f50fb2 0x241447888ef096a 0x1e444808903123e 0xe545558ce514a6) (w 0x2a843b380fb06ba 0x223e47d888c8ecf 0x33c247acbdb0785 0x2c7442947678ece)))) (q (q (q (w 0x1d9a587c2c100b2 0x2aac1c98a050b8e 0x16ea07dc0fb072a 0x221cac0d7091e) (w 0x2fb464747678fd2 0x33643ab47e99892 0x19dc25b8bca963b 0x2f6e48188cd11b2)) (q (w 0x16da5f8c6e50f41 0x114432781951166 0xedc5f14c5d98ba 0xf841f2878d1642) (w 0x2f8e4cc89d912a6 0xf1413281350039 0x12ac0418b2318de 0xb2c11386a1095a))) (q (q (w 0x2a9c3338be318ba 0x1c4438b8715154a 0x33944cc89d912a6 0x17443c183c49647) (w 0x6540c688b30b6e 0x64e228864f0326 0x1746488890f17c9 0x112c384879111fe)) (q (w 0x294c4cc8193079a 0x22ce3ef8aab19ca 0x3ac032855b0105 0x302c08d865501a2) (w 0x17ec30c8a3b140a 0x1e7c3d7836306d2 0x240448789190f22 0x23a448189111236)))))) (q (q (q (q (q (w 0x1bbc3ac88ed11d6 0xb2c167844f0476 0x27644a988b30576 0x2aac6728a531332) (w 0x1f34557879d1646 0x173c502444f8fbe 0x1e843848ba28ab7 0xb02384c3cd0896)) (q (w 0x22ce3d0875904e6 0x113c591c5c51541 0x1f7c55580fb151e 0x164461880e889f) (w 0x113e2278ca0901f 0x63409a80f10309 0x7c4041801d0c6a 0x1a6c25684ab03ea))) (q (q (w 0x2a9455386670d32 0x254c38887170e2a 0x64a5f1c99913b2 0x64e52989990e12) (w 0x16dc25680eb0105 0x6ac1e147098b6a 0x1c243bd8af317c2 0x281417b8bc5154a)) (q (w 0xda419d86191476 0x1e443d887af06c6 0x246c46c89011232 0x1d6447688e91206) (w 0x64c15d82cb0892 0x294c4cc89d912a6 0x1f7c5f18aab19ca 0x1bbc22787cd155e)))) (q (q (q (w 0x1ec419d8bc48327 0x236448089190f22 0x23b447489031236 0x64e0c98ca0889f) (w 0x2c8a48cc147062d 0x2aac07d8a8f0326 0xf6c18b41938fbe 0xe4c2ad4be3818a)) (q (w 0x2aac07d8a8f0326 0xa841a040fb8fbe 0x3ec67841938546 0x156e140826881f7) (w 0x192409c81300dd 0x2a8262ec6fd0dfe 0x5f41e24ca18aee 0x339612a82b899b3))) (q (q (w 0x2a8a46fc91111bd 0x240c4314ce78c36 0x33a6022811a90c7 0x1342675c6190ca9) (w 0x23c44714cf1894a 0x1e7c286855691c7 0x233448788a70cee 0x2234481891111f6)) (q (w 0x1d5c67d891f123a 0x254437787b1089e 0x20c293840313ae 0x26644ec8413082a) (w 0x1964555841114a6 0x105c5578aa90e2e 0x2c5c08c48a781f6 0xda46778a0515e6))))) (q (q (q (q (w 0x88c11b81e50f22 0x254c17b8be10396 0x2abc4cc89d712a2 0x110c2088a53082e) (w 0x2aac07d843f088a 0x2eaa0f2caa50fbe 0x79458bca3b06c6 0x2aac2088a530806)) (q (w 0x105c55787170fbe 0x2c5a0f2caa501f6 0x16d258bc7170f16 0x1b641224bab8b02) (w 0x2f143c881db06d2 0x7945d988d91202 0x12d44538aad162e 0x110c2088a530806))) (q (q (w 0x1c5c21f87df1556 0x3ec20b8aaf1552 0x2f6c3ab41e5954a 0x1bbc3d8844f123e) (w 0x79454787d9155a 0x2abc2018aa90e2e 0x3ec2088a53082e 0x2a9432c87df1556)) (q (w 0x110e27b854e83cb 0x792227c04509ad 0xc3c46d41e58fc2 0xf744598cd505c2) (w 0x23ec43d8853111a 0x202440588e51216 0x1d641398059101a 0x1bbc3cf87a10292)))) (q (q (q (w 0x20262fa8aa28db3 0x1b52446cb270be1 0x229e27b86670e7a 0x1b64459c50b0ead) (w 0x21b448788ef0f3e 0x240c48888f1119a 0x1ec448f891d1242 0x12d425186ad0aca)) (q (w 0x1bbc10489d712a2 0x254c57985b48acb 0x13dc44646d99332 0x1b64550861b1546) (w 0x26644a986a103e2 0x202236cc6190cce 0x1b7c55083bf0c36 0x186436c8543095a))) (q (q (w 0x247c3cf87b30bf6 0x105404184031226 0x2ab44cc89d90826 0x3ec20b8aaf0fb2) (w 0x2bca36cc1e50cce 0x12b438486a103e2 0x17145028aa10c62 0x27644a9879106d2)) (q (w 0x240c36c47099332 0x2a9c33387091202 0x2a3c37787110e2a 0x2aac3ec8aad0aca) (w 0x105c55781e50fbe 0x276420984150106 0x100c2088a531332 0x195236cc3a101f6))))))) (q (q (q (q (q (q (w 0x17ec2a88aa10c62 0x23bc3cf87570b8a 0x248448888f1121e 0x2a3c36c87b1123a) (w 0x1f6455686ef0aca 0x105404184030742 0x2abc4cc89d90826 0x11142088a53082e)) (q (w 0x3ec3ef8aab03ca 0x2c8c54740fb9552 0x3ee3f080fa83cb 0x17c225bc4b70ead) (w 0x12b435045658ef6 0x1c262ac84d28db3 0x1002404c4f70db9 0xbf4669486d80c6))) (q (q (w 0x233613d82d8911b 0x32d246cc02f1835 0xac43448db8a2a 0x74601681d090d3) (w 0x74a0eac02d03a9 0xb40eb41d3805a 0x1236017848c83af 0x122a243c02f090d)) (q (w 0xf4101448b805e 0x81e01e82068407 0x762102c03d0409 0x24c16c41d9805a) (w 0x3fe01d80fe85b3 0x3e2100c03d0401 0xec07b40f98076 0x23be01f8b4281ef)))) (q (q (q (w 0x11a024c0390091 0x2440cb40478072 0xb7604982dc832f 0xb5216dc09305b5) (w 0x24c16b42d58126 0x35601580d485af 0x15aa069c02b01a5 0xe4025456b812a)) (q (w 0x122601784888097 0x12ba258c03f0961 0xfc25944af807e 0x23c601d8c168967) (w 0x2332308c02f0c21 0x9f40d840938126 0x8601080428363 0x155a021c66b1695))) (q (q (w 0x9c2414557811a 0x125e01b84968907 0x125224cc0370931 0xd40f54495806e) (w 0x79e01a81e683d7 0x71a0f4c03503d1 0x22c16041c7804a 0x32e01180ca8583)) (q (w 0xb0a044c089030d 0xcc07041878116 0xb0e3358c1081c3 0x330a466c2f71725) (w 0xe643d2490186fe 0x2bce17f8ccc921f 0x30ea58bc71317cd 0x2d405b4b238b12))))) (q (q (q (q (w 0x2de01a8b02816b 0x2fa2581c0151819 0x1fb40044b278cb2 0x1fbe3f780088fdb) (w 0x223f8c7f10011 0x203402c40098fe6 0x202e40580588fe7 0x1ba02cc81100b1)) (q (w 0x206c037480d9032 0x204641080a680df 0x5c2053c81f014d 0x216c17941719066) (w 0xbce42e82f29033 0x1dda230c88708c1 0x23dc3bb481b91f2 0x207e46388ba8eef))) (q (q (w 0x22d2410c88510e9 0x246c05348339236 0x216e4888872814f 0x118242ec911116d) (w 0x244466044619222 0x1dde481877690e7 0x208a424c9091091 0x242c41b48239216)) (q (w 0x212e485884a906f 0x22f243ac90b1135 0x242c40c48859216 0x201647d88049033) (w 0x20e2414c8fb1051 0x23ec3f6483991f6 0x1fbe47287ee8fdb 0x20323f9c8e50fe5)))) (q (q (q (w 0x230c44f480d91ca 0x1fc646187f0910f 0x2162037c8c300dd 0x220c00448599106) (w 0x16644180588013 0x7201dc03b0039 0xe400e407b80f6 0xf601e801c8073)) (q (w 0x7201fc03f0039 0x1e400e407780ee 0x220e4d0801c80f3 0x7244dc98d0039) (w 0x269400e489f9302 0x22de4be801c916b 0x7245dc9850039 0x26a400e48bd932a))) (q (q (w 0x231e4dc801c9187 0x72472c9b10039 0x262400e48f7936a 0x23ee4c8801c91f3) (w 0x72481c9990039 0x26b400e4909933a 0x460088082803b 0x20a009c0130105)) (q (w 0x24ac0414015802a 0x21c01880208107 0x12601480488043 0x12a023c029008d) (w 0xa94049404b8052 0x6c601681b08127 0x20a01cc0290071 0x256c44140839266)))))) (q (q (q (q (q (w 0x226e4a3889a9107 0x22d244fc93b113d 0x24dc45b48b592be 0x22ee49f88ba916f) (w 0x230a45ec94f1179 0x25cc46348c392c6 0x23964b588e4918f 0x23e247bc96f11ed)) (q (w 0x252c47d48f99286 0x240e4a9890291f7 0x72484c9571211 0x19a4581401d92ce) (w 0x24460e08b509217 0x1b7a0e8c27d03a1 0x11ca48dc6d50502 0x1aa43cd492b89f2))) (q (q (w 0xcb414481d29267 0x70c5ab493b865e 0x7460d581d0929f 0x256e36a891b0e1d) (w 0x1a822d4c5a90689 0x4f24afc03f007a 0x2f343d0496f80c2 0xf4c377894f12fb)) (q (w 0x261607983549303 0x2626336866f0039 0x291a4a7c94f1465 0x26365168a751302) (w 0x26464b589ef00c9 0x74a4cac08f0095 0x2666196833305f2 0xbe43c281ad0655)))) (q (q (q (w 0x26863348698933b 0x3e24d2c18101fd 0x1d9436a49a98302 0xbe43c249ad8ec6) (w 0x30c453149b18cde 0x1eca4daca3115a6 0x1ba456a49b9880a 0x196c33b4b038dde)) (q (w 0x19da5a5c8c31687 0x2ece65b8b938dd2 0x4f25edcb4315b5 0x1c4c3634be782fa) (w 0x29746248a5a97d3 0x1ba456d4c0d9372 0x293a5edcbdb1823 0x10145274c179372))) (q (q (w 0x30c660b8a649837 0x27f2619c6611865 0x16e261dc9ff1372 0x99a65ac03f0076) (w 0x2042a286df1236 0x330e62e86d49983 0x33361328c5d0dad 0x6da677c1fb0d41)) (q (w 0x296a679c2b1056a 0xd9c4fc4cf98dd2 0xdc44fe4cfb86d2 0x31ba67dccfb1432) (w 0x11bc2dc4d0384ca 0x95c36d4d05996a 0x342617483409a0f 0x342e50b83631431))))) (q (q (q (q (w 0x342c1b3836d1465 0x28da686c7911a17 0x2c02687ca1d06da 0x31c6274d118cbe) (w 0x344632e8d10989f 0x344e47f865910e5 0x26e468ac8731239 0x20a641488169a2f)) (q (w 0x1b2206fc40701bd 0x93e41988dd049e 0x220a68cc2e310e5 0x278400a80110026) (w 0x14e45ad849693c3 0x125e01b84070f5e 0x34525adc1251629 0xdb43c84d1585d2))) (q (q (w 0x102420388149a37 0x347e2a584ae9a3b 0x2d7e330872116bd 0x201a690c4050685) (w 0x7846194d239132 0x8640cd81ea9a4b 0x6fc18a4d278436 0x3b41aa43cf879e)) (q (w 0x34ae3908ba89a53 0x34b60ef81dd1601 0x2052697c0ed0b6d 0x1eca698c9e31346) (w 0x343c3c84d338812 0x34de29a88149a6b 0x4522bfc57f0fd9 0x15d43f24d3981da)))) (q (q (q (w 0x123c5e54d3b8ae6 0x1dc42c8867a9a7b 0xb8c1e745918632 0x1d7a69fc36d079f) (w 0x1c545844d418576 0x351639686989a87 0x19fa6a3c54511b5 0x2fd46584d498386)) (q (w 0x1bac3644bf58386 0x352e1e68bf48dd7 0x94c1d8809b0251 0xf26a6c82d1096) (w 0xc5a6a7c0150022 0x354617183d10192 0x354e337825b0dad 0x198e2b986630eed))) (q (q (w 0x2a1a6aac65b1569 0x2a0a6abca850e2a 0x11fc33f4d598e2e 0x357633386d69ab7) (w 0xd0c0c9882901c1 0xa5c15082129053 0xa8632d8ad6852f 0x357e043808b0435)) (q (w 0x35860fe84ad1a9d 0x2f226b1c4a50b71 0x18ec6a74d65891e 0x16046b081fd0b7a) (w 0x35a60768d629acf 0xd0c3d980d716f9 0x37a5bec86b123a 0x6bc13340df8812))))))))) (q (q (q (q (q (q (q (q (w 0x15cc2ba87669ad7 0x35be32f81ea9adb 0x1a823f5c65f0fd5 0x1a945e04d71894a) (w 0x35d612983b09ae7 0x34ba6bbcb351035 0x32418d4d798b02 0x35f636282529af7)) (q (w 0xc6a6bfc36d17e9 0x6fc0948d818186 0x69c362825300a6 0x1ddc43883af075a) (w 0xb8c489890d10c6 0x26c41881289b07 0xb8c1e783170fe6 0x1ddc36283b09b0b))) (q (q (w 0x3534065809d0136 0x1b164068aff104a 0x32a361c6c304a5 0x203436288250006) (w 0x361e0e1831a8d8b 0x23926c4cafb0f41 0x4c44f4d8b8026 0x181c3f988be9b1b)) (q (w 0x36160b38d84917f 0x363e0b2809f0251 0x364607689271ad1 0x4400a80131175) (w 0x34443bb49c5938a 0x177c09283ab0a6a 0x244c48688330bc2 0x78458987908a6b)))) (q (q (q (w 0x344637d87a09627 0xba46904d9387aa 0x244637d89109a43 0x3656204840715fd) (w 0xf543d082710759 0xb8c1e88c249b2f 0x24661e88918984b 0x249e07689271a5d)) (q (w 0xd4a48cc2e31231 0x70c10b4d9983f2 0x1a826cdc031006a 0x5f42fb4d9d83fe) (w 0x368627385e49b3f 0x368e2f085050bc9 0x1e126d2c11f0bc1 0x1b9c3ab4da78cde))) (q (q (w 0x2e9c1a146e78aaa 0x36a668d8ae2974f 0x17c25c2cb851911 0x130c2434d9f9b3e) (w 0x2f9c2fb4dab88c6 0x36be3718a849b5b 0xdac61283cf163d 0x36ce2c08b069b63)) (q (w 0x293a6dacc4f14f9 0x224424a4db79a12 0x36ee1e98be49b73 0x36f61d881bb04a5) (w 0x203c4f38d5d13c5 0x1c4438f8253109e 0x37c2d64d5d8492 0x1ecc20489b9092e))))) (q (q (q (q (w 0x8c012831a892f 0xafc37b87589b7f 0x370e108875e9b83 0x36165ab8d851b79) (w 0x307a5e6cbcd062d 0x6ec6bd4c1f86d6 0x360c2ba8d6d0252 0x203457f884f1062)) (q (w 0x244c4318dbf00de 0x21c41d6829d075e 0x247214ec2e3121a 0xb043b045d18ba2) (w 0x36f61e985d09b07 0x213c1e982e31b09 0x36043f54d85901e 0x17443d94d818386))) (q (q (w 0x1b0e0d386c28ba3 0x35fa6e2c65915a5 0x70466a4dc787a6 0x121a6e4c88b163e) (w 0x2d426e5c4650a2a 0x82e5e286ef0416 0xf546e6c6f70f41 0x366617f8d989b9f)) (q (w 0x1faa6e8c3d70f45 0x1bc418c8679017a 0xb8c6d88dd38386 0xdb44b689f11366) (w 0x11426d8cbbb176e 0xdfc69382bb1a96 0x36c45098021032a 0x2414402883d1716)))) (q (q (q (w 0x1e446ca881711fe 0x29841b687170e3a 0x26cc4f88ae315be 0x102420184b50fb2) (w 0x352e3d78407080a 0x8433c8d6f042d 0xf4468e8dd30de2 0x2e2c69f81c317ea)) (q (w 0x201441e8bb71776 0x365440b88ff120a 0x263c38b871d0f22 0x343c5438949139e) (w 0xb8c3d78d4b1512 0x101c2028409096a 0x1f6469a8a88900b 0x201448f8bad1b52))) (q (q (w 0x1f6468d8a88900b 0x1ecc48f8bad1b52 0x36cc55d4805900a 0x186430e8621158e) (w 0x36546e98d1c97eb 0x26cc1718bf51a97 0x309469f896d13e2 0x14dc5e54bf586da)) (q (w 0x30945fa8ad11a96 0x25b44f889b305c6 0x34fc59a8bb706da 0x17045564bf59776) (w 0x30944938aba984b 0x29845fa8a1306fe 0x2fd630c8403080a 0xdb41718c4f1559)))))) (q (q (q (q (q (w 0x3b46848a60989f 0x129435085bb03b6 0x313c5098c251576 0x1c5c56c8ad10cce) (w 0x2fd43d887110e2a 0x23f45dd8b1116da 0x36a41b688ff120a 0x18643ec8ae315be)) (q (w 0x23fc5dd8db497eb 0xdac1718a890f22 0x34fe3c88a88989f 0x2a0a6a5c5c114f9) (w 0x76c24784a50d12 0x3b43c1835b0b76 0x2cd46a58a7f1a5e 0x28041b68791120a))) (q (q (w 0x100c3d68c1b1512 0x352c54446898c32 0x247c5d68d3e9adf 0x3b46db4da98f62) (w 0x129435085bb03b6 0x2a145418a7f0cce 0x34fc47e8b111402 0x36a438887150e2e)) (q (w 0x313c34486191ade 0xdb45444689950e 0x20145fa8689189f 0x2016278856a8d13) (w 0x2fd654e85c91559 0x29f269fc7d915c6 0x2a246b7ca7b0b92 0x3522344c6891a7e)))) (q (q (q (w 0x35ea69fc4810de2 0x2aa21e8c2e307a2 0x19844394d7b8b82 0x36c638a87b09b53) (w 0x256a6d9c77b0b69 0x65462d4db589f6 0x2a642e48aa898b7 0x374e2df8aaa9b6f)) (q (w 0x316c52f4dd59536 0x375e1b5835f1422 0x30a26ecc1c31abd 0x1c7c3d84ddb88fe) (w 0x1d7a6efc4071bbb 0x206a6f0c08d0116 0x17045104de3919e 0x379e5e78c489bcb))) (q (q (w 0x18c46a74de99852 0x228c2ab4deb8c6a 0x1a243ec8a2e9bdb 0x2b2a344c689143a) (w 0x37be3d78c490e2e 0x1a22649c1c31925 0x150c2574df18fbe 0x1f445454df388d6)) (q (w 0x1a263448df11beb 0x5b4462c8c50c49 0x37de6528c929be3 0x37d26fcc5bf1539) (w 0xdfc69c4df58fbe 0x371e6e38adc9a73 0x37ee092811f0195 0x27b43c88b610431))))) (q (q (q (q (w 0x26326fec0870116 0xe8443389070f22 0x322448c8d4c920f 0xf4c18b8b8310b6) (w 0x208448b4dff85c6 0x23fc6ff883a9c03 0x27b46fe879103d6 0x2d5e5ab81bb079e)) (q (w 0x37f648688330bbd 0x275c3c885fd1709 0x180468e4b8593da 0xb8c6c34dff8bfe) (w 0x180c68e4d8787a6 0x380e6448dcf0c0a 0x1ddc2d6845d092d 0x12d470189131162))) (q (q (w 0x30c08d80df0096 0x1c5c38e8d870176 0x37e2b782e30f5e 0xec42958d8f0b59) (w 0x6ec10882530ebe 0x16542fe831b05c6 0x1fcc4078831109e 0x181430186e50e3a)) (q (w 0x32243d08dcf1c06 0x22c45c1885b192a 0x37c48f891d1242 0xf4c1718aab0ade) (w 0x27bc4b4835f06ba 0xdac50889ed135e 0x37e203898106da 0x37c433891717c9)))) (q (q (q (w 0x28440ca85d107a6 0xf4c4c0836d06d6 0x349a06fc6891b8e 0x202c68e883d0062) (w 0x1e8448c86f50eaa 0x24145c18b8b1912 0x10141e9879111fe 0xf3c1718897080e)) (q (w 0x263422ec71d0e2e 0x2e145ab44978742 0x1ebc6248717092e 0x241c20384050812) (w 0x36142fe8aaa892f 0x27b448c86f50dca 0x216c3c88c890f42 0x247c48e8bad1706))) (q (q (w 0x241c44b83cf092e 0xf3e20383d305c6 0xc042dc849d0079 0xd541ac878305fe) (w 0x28446eb80ed0096 0x25ac4f78ab914be 0xf3c1ae836d06d6 0x37c2e88403080a)) (q (w 0x37e34483d31b8e 0x1e321e7c1951a71 0x11743d744978f3a 0x1e4447e8b6d0f66) (w 0x2a1c4838a89139e 0x37e34480df189e 0x361442485d71ae9 0x36fc3d68de1100e))))))) (q (q (q (q (q (q (w 0x117648c82e307a6 0xeb43d887171ab9 0x1bd437281bb08ba 0xc546ef89190dc2) (w 0x32243d08dcf1b7e 0x2eec42d8c9516da 0x23fc48288fd1706 0xf4c171836d0f22)) (q (w 0x6ec1d0898c8377 0x1544611445d9b8e 0xec23aac5fb0caa 0x30c6a68129034e) (w 0xb8c02a85090b32 0x16fc2ab48b1905a 0x101c20488131146 0x198c3328b28920f))) (q (q (w 0x241c28488b10b32 0x1834304899104d6 0x25a417185510caa 0x2b1445684070812) (w 0x15bc4d789ed1b2a 0x34746e183d08cc7 0x198c3ab86f50dee 0x1d54555856f11e6)) (q (w 0x2b146bc8ab90c42 0x25a430c83d305c6 0x297c3d689ed135e 0x244c5448195080a) (w 0x24344388915192a 0x6ec1b58a111b76 0x218c55c861b1b8e 0x28446dd8913124e)))) (q (q (q (w 0x297c22e835d06d6 0x6ec30c8403080a 0x24946ef46639b8e 0xebc58f882115fe) (w 0x373c2eb85ff0c02 0x18741e982e31912 0xa7455546658c3e 0x36ec4868b6d0f62)) (q (w 0x35e455c86230c42 0x26bc30c83d3158a 0x297c1b58a1113da 0xa766e381bb06be) (w 0x16ec47284a10025 0x106c20c85850b06 0x249c69780ed0096 0xa7430d8ab91bae))) (q (q (w 0xd7c6278a1114be 0x198c22e835d06d6 0x371c0dd89ef0c32 0x2a1a025c68901be) (w 0x12fc10a40df8fbe 0x15c15f84830ec2 0x20f405f81eb0d8a 0x2bfc40b888b0fd6)) (q (w 0xb8c18d8dbf1086 0x197432f8d4910c6 0x6ee65281c30cf2 0x14d46fd850d1b41) (w 0x2bfc0dd882310ea 0x20cc4388915192a 0xb8c18d8dbf121a 0x19743b88d4910c6))))) (q (q (q (q (w 0x244c65281c30cf2 0x23404587608377 0xf4c37789970376 0xdac20384050812) (w 0x312448a8c951302 0x2db43d7871d0e2e 0x360433c41bb921a 0x102457f81c30dde)) (q (w 0x218c6df8ca5080e 0x1c7417183d31226 0x6ec4868b6d0f5e 0x1f7c4c741bb9b76) (w 0x6ee06f81bb03d7 0x23404586ef0ec1 0x36ec48a8c950376 0xf4c06f85d101be))) (q (q (w 0xa763ef8a7c8377 0x365458f80bf0fd5 0xc6c3ab852f0a12 0x2db433c8d491b7e) (w 0xafc6528863192a 0x336c4898915121a 0xb8c0e186ef0f42 0x275c4cb87ad07a6)) (q (w 0x155a05fc0df0376 0x2c7c297847f114a 0x34fc6e087571a92 0x70c37783d11bc2) (w 0x218c64a8b6d1b7e 0x244c48a890d194a 0xf4c17180bf1b76 0x2fe0dd87ad01be)))) (q (q (q (w 0xebc37a8143117d 0x32243d08dcf0cca 0xf4c1718b8310b6 0x5a404d8b00880f) (w 0xeb41d781a70cba 0x218c43886790636 0x1e84489890d194a 0x377c5ce81c30dde)) (q (w 0xf4c1718407123a 0x69e4a889d7132e 0x218c33f85970635 0x1bbc3d08913194a) (w 0x69c1e982e30386 0x12c0dd80df017e 0x2e8c6dd404b8d12 0x316c2e28a22817f))) (q (q (w 0x288a0d3c995143e 0x1c5c51385c11b22 0x24345b681a70f5e 0xdbc4fc8a211b76) (w 0x100c51580bf06ba 0x28b450e84051432 0x6ee3778a2a834f 0x249c203cde51445)) (q (w 0x2fc1ae836f13f2 0x101450c84031456 0x1f7c51681a70c32 0x9b412940bf943a) (w 0x1fac3bb41a7833a 0xf4406181290ae2 0x20c442781a70636 0x5a4406806f15fe)))))) (q (q (q (q (q (w 0x218c43883ad075e 0x1c546dd8913121a 0x1ecc6ef87b1173a 0xf4c1718a211b7a) (w 0x2fc4bf8939137e 0x2fe344804b1456 0x46a136c5710bc1 0x1eba1e8c19506fe)) (q (w 0x1cb434d445d8c3a 0x165e3f08a888a6b 0x46a2e8c61d17a1 0x5401d4663832a) (w 0x198458d46658026 0xd0c14f83448d13 0x1bde0b78afe8d8b 0x19ac46147558a6e))) (q (q (w 0x5e407b48218cd2 0x22c63a287c09047 0x1d62483c38917c1 0xa7c14a8bc5190a) (w 0x275a48bc7170dde 0x37844768ca512f2 0x249658f87549233 0x9d423e8149122e)) (q (w 0x2d8c3cf87a10f62 0x2e0c5b68b510cee 0x23b447588e9194a 0xdc38b86590dde) (w 0x249c25d8756924f 0x1c5c48c87170dde 0x325425b86768977 0x1ebc48f8921194a)))) (q (q (q (w 0x1c5c32c86ef0976 0xa4c0a48b0e896f 0x37843ac82750a1a 0x2f14105879f0f42) (w 0x32545a8867716c6 0x24846528c5f1706 0x1964377891f123a 0x14242ab420b8e2e)) (q (w 0x142c2ab44bb8a6e 0x19dc46789150f3e 0x1d5c40988a30976 0x5bc32c86ef1bc2) (w 0x12dc01b87b1122e 0x1c5c10587af0a6e 0x245e01b89248977 0x143444585930905))) (q (q (w 0x22442d084949233 0x19dc3cf84551232 0x23b44758ca51706 0x1bbc25b85370976) (w 0x1c5c10587af0cb2 0x22a425e8556896f 0x52413a80590a5e 0x2d443d08de10eae)) (q (w 0x14345db8b8311da 0x200446b8c5f004e 0x82c25b8683164e 0x82e37786590e2e) (w 0x12de32f82e510e5 0x351225dc3d91a21 0xb943bb48018cce 0x378c33b49198cbe))))) (q (q (q (q (w 0x249e21283c2924b 0x19e44bcc7730629 0x22924c0cca510c6 0x324a452c5571b92) (w 0x156a4c6c65b1bc6 0x156e64083c9055e 0x68614c81a104a1 0x1e4214cc1730ca9)) (q (w 0x2c6e3ab899196d2 0x2ca61e2827f0795 0x19da5abc1c31461 0x118c2594b69994a) (w 0x2e8e2b484d6970b 0xfe61fc83fb00c9 0x2432627c1c51879 0x1bbc00e4c8591e6))) (q (q (w 0x120423d8b149a23 0x1a8435484ae962b 0x82c45a4d278d36 0x351648987a09a73) (w 0x724bec97d062d 0x1f7c4a54d399a72 0x197432f87e49a9b 0x23042e086249abb)) (q (w 0x30fc3c84625901a 0x13626bac1c3187f 0x198c49b4d818ad2 0x361e2c688729b0b) (w 0x1ba432d879f1696 0x3c006800b12c6 0x23924b1cb83176e 0x340058d4d0f22)))) (q (q (q (w 0x98c36b4d91801e 0x102c0c987b09b2b 0x36f63f0894a9b43 0xa41ae83691b09) (w 0x35344728dbf8056 0x2c6de8d109b83 0x2bfa688c00f001a 0x2e741a18b1f02da)) (q (w 0x10146cb89b91bbe 0xb7c4988929003e 0x2db442d8dbd003a 0x1e840a488fd1622) (w 0x34443cf89530c06 0x2c6c888ff1706 0x198a6e1c00f001a 0xd62331c02b0052))) (q (q (w 0x240a6e3c1f30832 0x2c6a688e50b9a 0x372645b800f001a 0x3c0058dc111f5) (w 0xdbc6c24dc1801a 0x370447c82f51176 0x3534472802b0052 0x3c00588fb06ba)) (q (w 0x1f344b94dc1801a 0x23ec17a89431b86 0x2c3d083d3127e 0x3704688800f001a) (w 0x244c5d68d909b87 0xae26e0cdc11b86 0x375e0fa8dc38596 0x2c007800d1b91)))))))) (q (q (q (q (q (q (q (w 0x23fc16f89629b93 0xbf44a183631b22 0x370444d82f71176 0x2c6a688e511ee) (w 0xae24b1c00f001a 0xd1458d81db0e22 0x195422680d70aa2 0xac014811b0226)) (q (w 0xef447e8b1105be 0x220c3c185f30782 0x1e7c2fd89530bfa 0x2e0c47d8dc9032a) (w 0x250c1b18d9111fe 0x226c17b88bb05fa 0x36f400e8d111b82 0x3c0058d4d11ca))) (q (q (w 0x4e427b8083001a 0x17ec3c185f30be2 0x254c3cf85fd1106 0xd8c6c888ff1706) (w 0xbdc45d82fd1286 0x226c6a688e51a22 0x2c007800d1b82 0x1c742068afe8107)) (q (w 0x18643d787b30e3e 0x1f344b989630106 0x52430183d9163e 0x7c3cf87a111f6) (w 0x2e0c68889311252 0x364447e8b6d11fe 0xd8c4a98dbd003a 0xbdc45d8d4d11ca)))) (q (q (q (w 0x370444d82fd1286 0x2c007800d11ee 0x3400588fb0fb2 0xaac16b4083801e) (w 0x220e1f083c2889b 0x1e421c5c38b065d 0x258e0f08367171a 0x20c015802d0715)) (q (w 0xcbc22383308717 0x2e36041802b005a 0x21ee3f9887b07b9 0x13924a9c5cd12a5) (w 0x10ec1984d1188ae 0xd741b08d849b23 0x240a6c2c02b0052 0x3c006800b0b2a))) (q (q (w 0x5942d188288b2b 0x2e741d780990206 0x2db443883431372 0x3064489890d18ca) (w 0x24c449485951912 0x2661e9840505d2 0x204c2888143100d 0x365c64487a102da)) (q (w 0x2e741a18193075e 0x21c448987b11372 0x217c4318b6d1622 0xf4c6c28099062e) (w 0xba44988929003e 0x2e3200fc973080a 0x35c48485b70ef6 0x26e41a186190b46))))) (q (q (q (q (w 0x340058b6d1622 0x2e9420282e9001e 0x40e301879e8133 0x24fc4b98dbf0131) (w 0x2664a187cd003e 0x2644b587890715 0x1f344a1801f127e 0xe5c331401f928e)) (q (w 0x50e3e988f68133 0x2c007800d1205 0x3c3ec88f682cb 0x198a0c9c00b001a) (w 0x7c0c9438b8726 0x168e4a988b6803f 0x3c006800b0716 0xbc0148d808717))) (q (q (w 0x217e1ec8dcc8cc7 0x23fc5dd85950631 0xd8c0e182e10f22 0x2bf43f089668b2b) (w 0x26c093492986c6 0x16562ca8928824f 0x3524494c50d0f3d 0x5b43d949318df2)) (q (w 0x64a4a3c40d0686 0x1c8c40941938b2a 0xe2c0c9889e8b2b 0x250c007800d0016) (w 0xe2e10086a08327 0x168a391c7151699 0x24fc1f083290712 0x34005802d0326)))) (q (q (q (w 0x7c041802b001e 0xae04c8936803f 0x1aa469c402d8b96 0x3400586af0107) (w 0x129469c4099801e 0xa404c84d50cc6 0x3401688bd005e 0xaa016c00f0016)) (q (w 0x25cc01689570b86 0x240c00f896b0f9a 0x50c006800b001e 0x34005801f12d6) (w 0x2e74462401f801e 0x1aac3cd402b8f66 0xbe13483c8805b 0x26613184270795))) (q (q (w 0x1a0a0a1c2b7086d 0x109c1e141938a6e 0x198e2fe87a28b47 0x252a49fc3ed0661) (w 0x15d4439401f803e 0x20ec0f3494385da 0x6360c686549077 0x11424a9c2e710e5)) (q (w 0x259e1bf8957832a 0x2ee24b5c2b30405 0x3b45c8497381da 0x1d8c3e04b8d86fe) (w 0x34e615482d8974b 0x5860b081630f65 0x58e2f8854d0da9 0x19ea6c0c61b0f65)))))) (q (q (q (q (q (w 0x1ec223bc4770cba 0x82c00e4d858e42 0x36f63108bd09b2f 0x3161ed80c50639) (w 0x1eca6dfc0f506b5 0x18043d14dc18c3e 0x373631f85b69b93 0x3e26f1c61b1891)) (q (w 0x1cfc6ca4de582f2 0x316c4a54dfb8cce 0x7c2e089090052 0x23940b285cd126e) (w 0x3c006800b1a9a 0x3607a83548017 0xc62007c37d06b1 0x226a00fc1bd05ca))) (q (q (w 0xb8417188f9195e 0x2c01e803b05be 0xdf4208888c8053 0x77c14b868482cb) (w 0x24de33386a0911b 0x22d24a5c7831969 0x32be388871712be 0x1e4237bc52d0ded)) (q (w 0x2cde1b182e1166e 0x99a657c00b195d 0x1c443504d4d84fa 0x38160a7813c9c07) (w 0x1eba4a5c00b1295 0x171445e4e078c36 0x2c960058b249c13 0x2c82380c00b0e01)))) (q (q (q (w 0x2c0324b218016 0x2cfe0058b3e80cb 0x3312307c00b0c1d 0x2c62e4cc58016) (w 0x31be0058c6e98bb 0x3412309c00b0c25 0x2c4af4d058016 0xfe005803e92bf)) (q (w 0xf265ac00b1969 0x2c03d403d8016 0xee005803a80f7 0x330a03bc00b00ed) (w 0x2c03c4cc38016 0x340e0058d0280f3 0x359a666c00b1999 0x2c6a74d678016))) (q (q (w 0x35860058d609a9f 0x37aa332c00b0cc9 0x2c1fc4deb8016 0xcbc0568cc48017) (w 0x5400888b687f3 0x26a245bc9bd0026 0x1c445fe40b38166 0x101458483411353)) (q (w 0x1e4459c8c289c17 0x250c17587ec9c1b 0x9c012867e9c1f 0xccc3be83289c23) (w 0xbe417d894a8653 0x4400a88f88667 0x1a6a4a5c9c90026 0x1cdc6f54e1383ea))))) (q (q (q (q (w 0x11a44d085b50d3a 0x184470ac01b0b06 0x1a94252856919e2 0xa9c3b74e179392) (w 0x153a70cc7370d3e 0x387639a8e1b8c62 0x18d432a81750b75 0x148470c8e1d1296)) (q (w 0x385c70a848b11b2 0x1a944e484a519e2 0x15f42bf4e158ad2 0x148c0ad80648afb) (w 0x16242c388f88aff 0x29641058a629c2f 0x248a70cc73f0e86 0x19cc439481f903e))) (q (q (w 0xe3c1c880469247 0x1bd41eb88069c3b 0x2dca70fc79f0f46 0xa546ee4e218d56) (w 0x388e14680649bbb 0x38961f483eb00c9 0xcbc19581571c45 0x389e13286dc9c47)) (q (w 0xd52714c01901a5 0x29c2715c35712d6 0x38b65268a791a4a 0x1b1a2d4c7750b51) (w 0xfb44304e2f8dc6 0x74c10e84509c63 0xf0c1e281af0296 0x10441ba832906a6)))) (q (q (q (w 0x5345854e3380be 0x79a719c4111c66 0x38de0378e35907e 0x2e1626b8b8509b1) (w 0x46c08c80a901fd 0xbce3f782f29c73 0x1ed6205871f0f69 0x122a3f7c13b0bed)) (q (w 0x82c4fb4e3b88d2 0x38f63e887c513e6 0x307271fc5fd0f3d 0x1ba433c4e418dde) (w 0x391609d83c89c87 0xd52723cb390cf5 0x2762115c35b0456 0x2a46624c4d989a))) (q (q (w 0x18a46264e49865e 0x313604a80910caa 0x1d5a725c4f90be1 0xcc2726c52d0a76) (w 0x1e0c2c28e4f81a6 0x394e3778e3e9ca3 0x1f8462689eb13c2 0x174039807100ea)) (q (w 0x318a72acc9f13e6 0x27ac71e89e518d2 0x277462a89ef0fb6 0x1ca43d849bd937a) (w 0x2cc62c48b3093cb 0x1ec262ac37d19a5 0x26f2631c71f0816 0x18cc32a49bd9896))))))) (q (q (q (q (q (q (w 0x25404889dd00ba 0x1763e289ef0b82 0x352625c3850f35 0x16c08d81190152) (w 0x1e8a02dc091011e 0x1be44f94c698c0a 0x2c2c02d4e3d993e 0x100c08e835d139a)) (q (w 0x15c46d187911372 0x18644f089c90f66 0x277432a8c4d18b6 0x1f7c4f7882b1966) (w 0x24345d68b6d1066 0x180c71e879f1226 0x23c039807100ea 0x27dc4de80950122))) (q (q (w 0x274464f89f300ba 0x16cc636859880b7 0x23c08d81190176 0x34da4e6c0950122) (w 0x177c3d787b507b6 0x2c444a387a310be 0xb845c1885d16da 0x1e444e288ff11fa)) (q (w 0x24bc03a835d0712 0x25dc042807300e2 0x22b44898e54810b 0x17f42b88085139a) (w 0x316c30c89e11392 0x277432a8c4d13aa 0x27ac4158cb30b92 0x1d43ef87e113de)))) (q (q (q (w 0x244047807300e2 0x1744fb89bd012a 0x16c4e88c9f13e6 0x17600b813c80b7) (w 0x2c7a038c7510dad 0x2762039c6010bfe 0xbdc3c2405b80b6 0x21623584b080eb)) (q (w 0x74a047c6f3100d 0x6e419540918352 0x196c6158679079a 0x160465340958dd2) (w 0x24be0ec81b69057 0xd124bbcc7f0f61 0x1a9440048419082 0xa7c66e49bd894a))) (q (q (w 0x19e24e2c7290f62 0xd124e4c65f0336 0x7bc1a949cd85c2 0x201c69d887293a3) (w 0x27662c08b6693ab 0x134a4eec2650dad 0xfb43d449e1977a 0x6ac0e949eb8f16)) (q (w 0x27ce1e987a093df 0xc5a4fbc38d065d 0x25f25b3c0c706c2 0x2c7c37b4bbd87a6) (w 0x3b41bc8356989b 0x10941a94c6d85ea 0x10146844c9f85fa 0x34de38c8db89967))))) (q (q (q (q (w 0x2efa6a7c0131a9d 0x4c4af4bbf80b6 0x38f602d8011002a 0x38f26f2c0af1bc9) (w 0x5447d4845908a 0x395602d80130022 0x4c00880151169 0x199c4104e5780b6)) (q (w 0x208e05788229043 0x2126a6c1ab1a99 0xab46b540858a86 0x9c613886c29ad7) (w 0x371a361c2fd124d 0x1cec49b492786fa 0x389e3378e269b8f 0x1d52677c66b19dd))) (q (q (w 0x23437b4755806e 0x34163bf8d048def 0x330261bc661186d 0x196c7174cc18a9a) (w 0x34c64ae8d309c5f 0x39426bac36d1ae9 0xd46964e518ef6 0x2fe18380be9a5b)) (q (w 0x2292707c7731c1d 0x2043a548a5811a 0x53403247498e92 0xc044c2474b80b6) (w 0x313e3768c4e930b 0x12a5d9c6c11765 0xba4705404b8412 0x353e02d8d4e9c17)))) (q (q (q (w 0x353a72cc0f50b6d 0x1141234e5b856a 0x397e0bf88ee9cbb 0x135426b851b0915) (w 0x23da731c4b31cc3 0x16c00980150022 0x399e2508db29ccb 0xadc3a64e698c8a)) (q (w 0x39b60ab84009cd7 0x1df43bc826318dd 0x7cc1a94e6f80b6 0x35de6bb8c729ce3) (w 0x19da739c0eb0b6d 0x443324e758cb2 0x2bc09e4e7780b6 0x39ee3778a729cf3))) (q (q (w 0x4f273ec6ef150d 0x39fe2fc85f102a2 0x286a4a7c94f1431 0x32143cf4e818386) (w 0x3a0e2528db2990b 0x28ca742c51709f9 0x2c9a743ca3505d2 0x196c5c94e898922)) (q (w 0x3a2e3ef8a369727 0x1c845934e8d8f12 0x136c5a34e8f8922 0x3a4e63d8c209d23) (w 0x2c9a74ac5cb13f5 0x7c41214b2788fe 0xb5613d82d49d2f 0x1da74cc20b1489)))))) (q (q (q (q (q (w 0xba41a44e9b81c6 0x15443ab4e9d880a 0x3a8630685f29d3f 0x3c403b4ea3825a) (w 0x3a962e48a3881e3 0x27ea753c5c11479 0x1142694ea98b9a 0x177c0b481269d57)) (q (w 0xda451941278bc6 0x3ab625085b49467 0x35c2757c6191b65 0x4cc1e44d718ef2) (w 0x36ca759c77d1d63 0x5e473c4eb5895a 0x3ade3a387c09cf3 0x204257801901f1))) (q (q (w 0xc0c45d4eb980fa 0x3cc1ad4ebb860a 0x2d763568b5c9d7b 0x19275fc6ab0d35) (w 0x3a8e02d84f11d46 0x99a750c77b1d41 0x1b6c3378ec1855e 0x5444d4ec38daa)) (q (w 0x226e02d80130022 0x1b7436a82b104cd 0xdec054893a9d8b 0x2d66180801716b2) (w 0x2684763c2b50401 0x21da764c7810d3a 0x5ac13981451026 0x84c18a83190a72)))) (q (q (q (w 0x1a1c1a08345111a 0x2c443ff886719ba 0x19ec46488d316aa 0xd7c0f086590386) (w 0xd060c18cd882d7 0x109c1e182b10f81 0x17c40a88e788a73 0x219e2c085f913b2)) (q (w 0xd5c34e8e5f0d35 0x546c6487780b6 0x1c0436b488d80b6 0x1aa42684cd980b6) (w 0x3441c489989b1b 0xa3414583289cbf 0x389602d8e249d97 0x362e02d80151b15))) (q (q (w 0x122766c3811a51 0x3b3e02d823d16ba 0x390a768c28903ad 0xfc34f4e438cb6) (w 0x353c00880150026 0x128c34f4ed380b6 0x202a76ac6a50e6a 0xc6433d81450a1e)) (q (w 0x4cc0324315862a 0x1df41e183c504ba 0x15d405b4ed780b6 0x9e443d4ed98ae6) (w 0x2c9602d8b249db7 0x2c82380c05b0e01 0x16c0324b2180b6 0x23be02d88ee80cb))))) (q (q (q (q (w 0x11a024c05b0091 0x16c59f404780b6 0x183e02d860e967f 0x31ba62ec05b18b9) (w 0x16c3094c6f80b6 0x5602d80148c27 0x4a008c05b0021 0x16c661401380b6)) (q (w 0x340e02d8d029987 0x359a666c05b1999 0x16c6b04d6780b6 0x199602d86649ac3) (w 0x2a6f5c05b1bd5 0x16c711400b80b6 0x387602d8e1c9c47 0x2c1a02dc05b0afd))) (q (q (w 0x1cc4446457f8efe 0x3b7636a86dd0562 0x3b74336866f113d 0x1cc439980109dbb) (w 0xd741978d0a9dbf 0x3b8e12c83c29dc3 0x1cae3d88b9d0e55 0x22c2772c41106a5)) (q (w 0x152435046378c6e 0x22c63bf87450f82 0x2c9414685190e1d 0x2c963bf8b4f0dae) (w 0x192773c4df1029 0x1921f8c3f107de 0x2be21f2c3e507c6 0x9840094af98cc2)))) (q (q (q (w 0x2bfc0398e1e9dd3 0x1ecc5ce861f1026 0x377c47f8b831b9e 0x387a039c8fd16da) (w 0x10246e78dff1026 0x37fc38e845c9bff 0x2e0c5b68ddf00e6 0x1b22039c8ff11fa)) (q (w 0x247446f8777074e 0x347c34e43a7923e 0x72c195445d8d36 0x1c843fc8c329a3f) (w 0x37fe2158eb68ff3 0x3bae5008369149d 0x3bb62c385891169 0x1dfc36f891b1ad5))) (q (q (w 0x4cc27880649ddf 0x192778c5f30be2 0xfcc0324ef38a42 0x1d941474ef587ea) (w 0x17f42f14ef78ed6 0x3bee6018bbe9df3 0x31b40768d291202 0x7dc1ab4efd85ea)) (q (w 0x3c06068832c9dff 0xb5a2cac7250b29 0x65408a4725854e 0x1dba782c3931e07) (w 0x18bc7514f07859a 0x3c260e983289d47 0x23642694f0b81a2 0x786c55d0a9e))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,139101912670389),(6,7932955736791659724959),(7,7121298996997744017558),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,1387139475112747028),(16,145140366901257),(20,9408713264989821378611),(21,7748194932568920649095976520384518),(22,1121530463137497257),(23,579412764798963876194101248154),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,1121523314097201315),(35,11275534473),(36,13423018121),(37,8855247873136459685929),(44,15089778950057228369924),(45,130306960498860),(46,837759151493054619),(50,13691617436),(55,14942214005766452543494),(56,5152326321881675633144491138203818),(57,7646782895129759473395760938139652),(58,1099002567986733237),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,5050914272955468375551995766890621),(66,126457461932231),(68,158331889238044),(71,117269973957713831009583108),(72,94569275646117),(73,131954281685163),(74,940942033257674580739329335403),(76,9408897926320587399322),(83,124824616366432827151122451),(89,1004420378809008279),(90,1099006967375159443),(91,2089281327771555914135819929124868),(95,1080956278068961333),(98,93091900048575592447320089),(101,10182981046451145187346),(105,85772108734610),(106,98966516703378),(111,16712073328),(112,10256777031044749778962),(120,968380583385489559),(123,819742003801809042),(124,963857191877664914),(125,106115422822484),(126,210564866211900),(127,963870386419851410),(129,1711436585125978189),(147,7018411948854286449054533474811925),(151,855787295844130979),(161,9372022455321329320094),(176,210015244001311),(177,584378731273521082861757259978),(178,1040437629345521833),(181,20605123191232748948639371889385537542),(184,125731753507048062728749078),(195,1369155862660481064),(198,999920077515530399),(201,13208364209366475989071),(203,864779649745649816),(208,1342104577746755623),(211,1342130966160039973),(216,12080996517),(221,1080956277935153192),(227,10773132750418941878306),(232,98967523492005),(233,94569275629730),(234,98967322140834),(235,98967590576290),(236,98967590600869),(241,1612349146650828835),(242,117661166936148),(243,10846928735012546469922),(244,10847144907794660253730),(245,2039815),(256,819750800968704162),(257,1035923583082487970),(258,1035927981128999074),(259,1035927981531652258),(261,69827377897575),(277,8597038522895112151190),(295,37726237701609613682603340368872850858710633857028),(310,12765570287955625025562),(312,1342132618984276011),(331,10920972421984172711972),(332,999920077515251867),(334,2039892),(336,136355146301539),(352,1369121227842879528),(353,1085495069048692899),(362,864788446912536744),(363,1080961229026328744),(364,1080969475564880044),(365,1080969475564880040),(366,1080969475564863656),(377,1338782651207984607975840436764676),(394,4416032162577047661415277819287355162227769348),(404,846777897163456660),(409,118210520588467),(416,1004406083547447455),(453,589329282504743889796995547298),(458,122060219670551),(467,948295319537619351837998555195),(487,968380035038912660),(488,869295343665315976),(498,112163139592379),(504,139101912670395),(508,73752260351253334273065112),(515,117659019452456),(536,1144019871287689398),(537,131957302050973),(545,71939757236704607144108230),(550,1080995314088116392),(551,8560226109437932544153),(558,70126220951341722899071142),(560,126034132625999394608021571),(571,195717969240100),(577,11953868503918762827842),(579,112163609419970),(580,13423386818),(581,13691822274),(582,13691846853),(586,12027664488512367419458),(587,136355884990589),(588,12027736550504854519879),(599,963883583378350274),(600,1035941177416278210),(601,1035945575865442498),(603,229253677752355),(605,208915598319661),(663,210015244394575),(666,8892389116999288766630),(668,9408839380075791401135),(683,1513254010252525640),(685,586854307718535750471763902618),(690,1103503969262198986),(693,1080978823360118984),(702,14647124667723489001476),(703,1040456323392266441),(712,881506398395621404264207106084),(714,117572721930475793989894150),(715,16644972664),(721,9408686257138100986026),(724,93694961127440391994794022),(744,1720444883556851791),(775,139103053766828),(776,14832672962),(777,16980353196),(786,2454406797853283582677597009608710),(795,140203236384958),(817,1711436583985127484),(818,927837191354376338),(836,1612350796187099174),(865,1148521271623344298),(866,11437233557518980341782),(873,71032767638504118662086810),(876,8781690634858913194150),(883,13577312605488443662409),(885,13355938164155175510058),(891,14462675240287337824262),(896,139104127639708),(899,138554573168874),(900,7637875394953573073032),(913,1630372891680661546),(914,1080961228892078247),(917,63473212942080005790860637184259653638),(932,1144046262788374758),(933,112161730027669),(938,14462675234789779685392),(947,14499438098204019703812),(955,231453774987314),(978,7416419872882147139734),(986,14093884491595489140783),(1010,14351864145614343290884),(1011,846779546229620799),(1012,4686036006805235810396),(1013,1769969080590188548),(1014,14647012050793696116740),(1015,8117553796212875288723),(1016,14942159955973048942596),(1017,14794631044877875544068),(1018,11031558322930829582402),(1019,4612194985665668808784),(1020,572015983461122086),(1021,19932323896),(1022,3514697),(1023,3547433),(1024,1085496718383702214),(1026,72544220132995625156960456),(1027,14315015698961427202052),(1028,8707921672962852905130),(1029,14610163604140780027908),(1030,14794640053176776130566),(1031,14942204997467551956996),(1032,128149162370373057381564435),(1033,14351918195407746891782),(1034,1582216129875072045039775274549252),(1035,14610172612439680614406),(1036,118779101842672837326028818),(1037,233103042428978),(1038,15089787958356128956422),(1039,3137883),(1040,127008827916394),(1041,100065961246871),(1044,28317832031714857941190544562782150670487830790150),(1045,9003029041897000100023),(1046,3219739),(1049,3383643),(1051,3219749),(1052,3252517),(1053,14462490573459618586658),(1054,3252519),(1056,138665908974841367788668502024),(1057,3449129),(1058,71939646596776409353797790),(1059,544992184458739750),(1060,3186987),(1061,3219755),(1064,1603343596932317252),(1066,8744680039376146169992),(1068,3350833),(1069,3416379),(1070,3416411),(1071,1711436585461260333),(1072,855787295844245674),(1073,3449141),(1074,242661940067096226279310377001),(1075,77077212341207866380173498),(1076,12080865429),(1078,9298082356639026282652),(1080,3383611),(1081,229254751731762),(1082,3219787),(1083,574474002033287802400930152614),(1084,3219773),(1085,188185324230183448801647394820),(1087,193137688850243785514731831302),(1089,7121298999197572677802),(1090,3219805),(1091,3318091),(1093,3219781),(1094,7600842277073078861864),(1095,3252549),(1097,3252551),(1099,1387139475112869893),(1100,3187019),(1101,927843789497942074),(1103,873790697559441448),(1106,59152836520664360950450671564995395588),(1107,1062978720179642575),(1109,188421),(1110,3449173),(1111,3383639),(1112,9408879925118163730598),(1113,13577312605488510902349),(1114,1035934577795940454),(1115,927837191354384408),(1117,873797294629208116),(1118,900826588974825544),(1119,230284051237417362433687814148),(1121,1053948976305422442),(1122,235235811468354868127023104006),(1123,1144020968852832382),(1125,128650444644436),(1126,1139515171880214682),(1127,3481957),(1130,11437733457627709849622),(1132,1663173),(1133,128656686538949),(1134,3383659),(1135,3416427),(1137,3481963),(1138,1116999371088609400),(1139,1058466323385409690),(1143,131404995747998),(1144,819753549076562071),(1145,227055728476210),(1146,71939794188723605458084010),(1147,1135013769598091388),(1148,873798394140835894),(1149,106665514123410),(1152,869295345343127705),(1153,106663500726356),(1155,9002880405514828939417),(1156,963876983758012502),(1157,72846340961481333518287016),(1159,9187383865151929393302),(1160,1603350193733214249),(1163,1927017100693637863179502787624964),(1164,231452701007907),(1165,1071985919098699949),(1169,1878060973500547109),(1170,486442641329258546),(1171,869295345141883030),(1172,1711436585125912645),(1173,71032730817084561135534275),(1175,559603305986690145413538037923),(1176,14021128846211247677481),(1177,1121530463137636536),(1179,1071985919434211494),(1181,73751264213560905136619668),(1183,76473560944005913628672148),(1185,1878054926387961875),(1187,115463853326510728799469599),(1189,927841590474686518),(1191,762626076966171254961583095862),(1193,1878054926186618899),(1195,7121298999747529801881),(1197,76171182144862937689981130),(1199,8781690634857503539346),(1201,4464607518428148195369),(1203,7121298999747462693017),(1205,1035932928931324066),(1207,923340188796805266),(1209,120410953146521),(1211,4686036005154961473596),(1212,11363640238757300838436),(1214,37782916629923850497703956),(1216,15532644931812305838116),(1218,968378385838825619),(1220,1080993118420090992),(1222,4169446090902021226537),(1224,24764162104),(1226,13423149193),(1228,73751411801025943231070356),(1230,9002956967258451517603),(1232,1071984270166769859),(1234,1004420376862843026),(1236,1040455772024987687),(1238,1085496718450770122),(1240,1099007515789009059),(1242,108208232837426736717086790),(1244,1720444882952609847),(1246,1085496718316462281),(1248,837767947586076827),(1250,1720571878760570927),(1252,195720317820963),(1254,11437233557519181594646),(1256,7010591510958326489251),(1258,567607272791266720585911492469111528669188),(1260,1148538315932745878),(1262,8781713157805590405283),(1264,886427939687426135477235540066),(1266,1720444883556614191),(1269,1139540462862295221),(1271,94569476980901),(1273,1711436585125765173),(1275,73751153519580715926364308),(1305,6715425557287482589209),(1396,864791196093849657),(1397,604172774547402601065673072697),(1398,8560329690579088072873),(1399,968389381894627481),(1400,8560329705973257412771),(1401,1040435979809480854),(1402,6752269527285920612488),(1403,1071986469458452675),(1404,4464594007628192350258),(1405,3121509),(1406,563016481458847800),(1407,14462598659850004201478),(1408,1582191371073917402547305542893572),(1409,131957099831405),(1410,68312389428000567644946627),(1411,1040453574143393993),(1412,1720444884026351671),(1413,869299194237984922),(1414,9408897944465281007823),(1415,188181697009966716149051817988),(1416,3383607),(1417,36573806351875683616440361),(1418,1724175665335251888982071854546948),(1419,13208377722364716834889),(1420,1062978719374139562),(1421,4464621033075992297528),(1422,4612194985665668710460),(1423,14499483139698522718212),(1424,8781708649255677542556),(1425,70730351788226115544768659),(1426,594283158614169680468738654371),(1427,4058770141606411051078),(1428,855786745484386458),(1429,1099007517198532786),(1430,207265190395972),(1431,7121289991998116454554),(1432,999920078253678739),(1433,210021687222382),(1434,3481959),(1435,544968543952085028),(1436,3088741),(1437,8191345281054270775475),(1438,8744747603266966757530),(1439,130305752391836),(1440,1630363545428901930),(1441,195720318378052),(1442,3121515),(1443,1630371791967707210),(1444,1121520566123536562),(1445,107603031895715890569510980),(1446,1630365194897940522),(1447,1071985917487964323),(1448,195720318345252),(1449,1603335349118509092),(1450,3383655),(1451,1144006672784990245),(1452,75264635106376885273411731),(1453,123875410563966681466545386598760192196612),(1454,8523413693780588830886),(1455,4685954936513512489010),(1456,3088681),(1457,23891599365),(1458,207264854605860),(1459,93090424327065194845323289),(1460,231454446207044),(1461,3088743),(1462,3383679),(1463,207266465562718),(1464,207266465562686),(1465,136904768397481),(1466,3416405),(1467,4464364296557258113044),(1468,8080642293666678038678),(1469,869299193969549462),(1470,1030031100196445177233518551090),(1471,1148524020402397338),(1472,118211594150038),(1473,3416445),(1474,70126184003807081819349128),(1475,8523395679382683541654),(1476,196271215050844),(1477,3481897),(1478,968380035307593881),(1479,1724940787072729136),(1480,869297544769233046),(1481,195721459228740),(1482,227057674731582),(1483,1720444884227965007),(1484,207266465431614),(1485,1603350194404778020),(1486,210015244378174),(1487,6789226075724801400982),(1488,136902688022697),(1489,1085495067035615368),(1490,1148550411768807614),(1491,4464391319804625436694),(1492,572023680512278584),(1493,122060489285830),(1494,3449209),(1495,1040453574143320214),(1496,1720444884228038718),(1497,1603407919570575428),(1498,4686017992406457630776),(1499,3416421),(1500,14698602646),(1501,3416373),(1502,37782916625420250870333460),(1503,113262516822174),(1504,8781695141208057897161),(1505,8781695141208057634985),(1506,1612358493171146790),(1507,196819494158374),(1508,196819964190790),(1509,1612358493171146822),(1510,14056689230934203318292),(1511,3137893),(1512,1720444883556876367),(1513,983045),(1514,8080529691030267969683),(1515,208915598811228),(1516,23892639749),(1517,13135225823437870047300),(1518,196271349284958),(1519,94905288805022433649508378),(1520,9002880405515030405284),(1521,93091900048575593386844185),(1522,208915598811196),(1523,1004404981955256466),(1524,109411956125732189210689610),(1525,136904768397465),(1526,3137917),(1527,210564866211932),(1528,1711436585461702716),(1529,27918278712),(1530,138551887888505),(1531,14362288133),(1532,1004403882242261128),(1533,8523224525002509672598),(1534,1071983720075411495),(1535,1076430138050854968),(1536,999917328669417622),(1537,118211393167510),(1538,70124486727690471777525896),(1539,76473560971029160861778068),(1540,8670825501939333480611),(1541,869287647083937928),(1542,115461271264294843655635003),(1543,8781695141208057569443),(1544,1144042956669296749),(1545,9298154426878924521628),(1546,70126220762173494508462216),(1547,14094177263506634293307),(1548,38388006954229444257472567),(1549,864791192536604731),(1550,563009333626634308),(1551,93090424327064095132295193),(1552,208915598762076),(1553,1657393389933281360),(1554,138546787590231),(1555,11437260579666835972118),(1556,195720653922372),(1557,208915598762044),(1558,9002839869819446394901),(1559,195720251088973),(1560,14094177265709348806750),(1561,1612358492768493606),(1562,196271215042620),(1563,1612358492768493638),(1564,210563725279268),(1565,115459278781731209726378008),(1566,195720318378020),(1567,544994935116857380),(1568,4685968450061442203684),(1569,1044962120432017571),(1570,8781690634857772146851),(1571,8080624266071344644251),(1572,1720444884228071518),(1573,1121530463204597913),(1574,15786225513309700026372409321471393796),(1575,195720250826797),(1576,936859236566106183),(1577,128658297348243),(1578,8523265061247782371497),(1579,12544457057050213105732),(1580,1071986469458731210),(1581,968380035038912648),(1582,132507057873052),(1583,3449191),(1584,3137895),(1585,1720444884227645487),(1586,3449143),(1587,93090424309049696622772249),(1588,1711436583582269469),(1589,195728975347780),(1590,968374537346662553),(1591,71939757254703061325463722),(1592,855787295844262058),(1593,1612350796187099206),(1594,58337681405927365620793497),(1595,563016480049299512),(1596,563016481123303480),(1597,209465488818270),(1598,4686036005156035477596),(1599,210564866080828),(1600,855787295844245658),(1601,5152326321881675633144491138433198),(1602,4612172461069388365874),(1603,38387564232380472663433271),(1604,1711436584052023349),(1605,1603350194404737092),(1606,995364245246713912),(1607,1711436585461702748),(1608,1724939137335443526),(1609,1603343596931948585),(1610,3481969),(1611,1040453574143393987),(1612,828762948696850495),(1613,210022760964158),(1614,8781695141208057520291),(1615,1148520721666203814),(1616,117653851766867),(1617,1720444883825385566),(1618,3449189),(1619,1099002567986733239),(1620,1603350194404778052),(1621,1603343596327903268),(1622,8670825501939333480623),(1623,68311466874590560183525487),(1624,11363464597822077575204),(1625,11437553315291949621286),(1626,968389381626019986),(1627,15705358435),(1628,70730351792736862132076698),(1629,8191322758108935610527),(1630,102266795630643),(1631,999917328870662303),(1632,8670987650768714547362),(1633,8892402629447102578844),(1634,73751264213560904868102290),(1635,9371950397727291424942),(1636,923343489412317364),(1637,1720444882482815007),(1638,72846562340430663319314588),(1639,14094177263506634424379),(1640,11585127268431583174682),(1641,8523251547150365376681),(1642,881511234947454604767563907076),(1643,999917328870744259),(1644,9335124487216131555484),(1645,4612194985665668546608),(1646,196819964190758),(1647,119852606586963),(1648,131949784834132),(1649,8228117156068765139120),(1650,71938096872088344611627174),(1651,981854544131186772),(1652,7416419872882147139732),(1653,120960239009887),(1654,905331286368460871),(1655,1071983718196175011),(1656,8560329699926614810820),(1657,8818561578617231671459),(1658,117657945710676),(1659,905329639316201622),(1660,1053942376752324662),(1661,819747501359702073),(1662,1099002568590942386),(1663,6789163017631221293095),(1664,1148548761561784510),(1665,71939757254703061325463715),(1666,1022435323785953426),(1667,8781713157803979694253),(1668,11437260581316170539046),(1669,819754099503210553),(1670,1693453527530406009),(1671,864790095776915513),(1672,12175256455500821782597),(1673,207264854720562),(1674,1724932538856071223),(1675,38387010757986372278476850),(1676,1878054926186668085),(1677,206716306628649),(1678,21103076649220553042591711637287256068),(1679,73751411801025943633731747),(1680,11437553315291949621270),(1681,12212086874558538317828),(1682,13208440772759499759657),(1683,616566079173800140566827647142),(1684,7932955736791659724953),(1685,4686017989107923009592),(1686,2089281327771039405301756061679620),(1687,999917328870596761),(1688,569483248557709473859642834972),(1689,1720444882952609823),(1690,1693459025088544889),(1691,970579147049783351204070875202),(1692,1080969476504428716),(1693,14351949740946371952644),(1694,1612398076529352807),(1695,13134590733973505613865),(1696,1657421977235603536),(1697,14093884491596361588791),(1698,230905831325756),(1699,128657827389637),(1700,1603340845535633449),(1701,12885893207),(1702,102266259726501),(1703,113261375971486),(1704,11363577187812761837597),(1705,1071986469458256035),(1706,128657222557782),(1707,1080992566315311215),(1708,1035933475935232111),(1709,1603340846676647972),(1710,1751954682080706564),(1711,1333096278779002897),(1712,69823399079013472785457310),(1713,1040449725517078678),(1714,196825936937063),(1715,571994494771393794046346641558),(1716,8523364151435908800665),(1717,102266125508775),(1718,14499523693536048365572),(1719,13423345785),(1720,9039976579837017530534),(1721,8892402627248079429833),(1722,544994935116832809),(1723,34156102471269691221917746),(1724,999919528229396633),(1725,131949516423255),(1726,90069069184355891866329122),(1727,544968544220520489),(1728,1720444882751512638),(1729,911215751445781187544700256296),(1730,1720444883825385534),(1731,15385025961370243866674),(1732,196271215050812),(1733,9150512897751291936888),(1734,9187518994583979081924),(1735,1270064574820999191),(1736,604173076889551481614313488532),(1737,208915598368813),(1738,8781713157805590405295),(1739,72542707243241762295095399),(1740,855785096552505507),(1741,1333096279584350215),(1742,8781690634857772146863),(1743,990912328639266975),(1744,115463853326510728799469615),(1745,12765570287405265166362),(1746,104575551798932480008347677),(1747,1099007515788984483),(1748,1878059875398467634),(1749,128106796474565),(1750,552187756521978178479307587730),(1751,128655746277485),(1752,1720444884228071486),(1753,134705074331846),(1754,5111761503278835184085114667237570),(1755,131954818097264),(1756,14462634706242028232770),(1757,1711436585461309493),(1758,1720444883556819023),(1759,7932955736241568268447),(1760,1720444882751307807),(1761,71938207566063035659657382),(1762,139653412798563),(1763,1148547113099509926),(1764,1711436583984922653),(1765,13624737989),(1766,986406529988288662),(1767,1711436585461309485),(1768,1711436584052023325),(1769,136347495620681),(1770,136352864600151),(1771,71939609532131683140452521),(1772,1333096279584350225),(1773,1603343596932210761),(1774,1720444884227596335),(1775,1720444884227678255),(1776,202317723713553),(1777,14093884491596361850967),(1778,117658147291287),(1779,1607854893543809118),(1780,572019282264440900),(1781,1004420926081917090),(1782,1747441190875791432),(1783,14094366441079263076446),(1784,235235811468354868126553341958),(1785,117661368910023),(1786,2039932),(1787,1896077572711030825),(1788,1135017065582354517),(1789,1062978720179380399),(1790,14056842373115293614154),(1791,1148544913472151727),(1792,3121467),(1793,1040455772025438319),(1794,851282594758877330),(1795,1720444884026613847),(1796,7379571416881771257943),(1797,7748648061243099940566988172492855),(1798,544997684500004920),(1799,1032561981787847661557481783300),(1800,23891640325),(1801,8781695141208057569449),(1802,8892371093252916822070),(1803,986404329086009398),(1804,72241988511440084516347958),(1805,8781618567368733704390),(1806,136901614280841),(1807,7870515798429806254981881165643780),(1808,136904701288617),(1809,73753219672018809186042020),(1810,112162871140533),(1811,1062978718233223331),(1812,107212853936277),(1813,69520023853916902279889046),(1814,886441843551791801869598670889),(1815,1630365194897940554),(1816,1139515171880214698),(1817,58337607614451320251367581),(1818,14905212431228647825442),(1819,1582161660513195954890786157494278),(1820,64684320570944889677881480),(1821,15235383493),(1822,8781690634858308944030),(1823,1711436585126027349),(1824,563012082405703748),(1825,195721459228708),(1826,8080520683831013228691),(1827,207264519061540),(1828,73751264213560904868102295),(1829,8670969634721743126723),(1830,1657386792527847503),(1831,604171565363310547308937150610),(1832,64987548177061670326337688),(1833,1711436585461571669),(1834,113262583988382),(1835,1035941175671111782),(1836,999917328870596767),(1837,131405465313438),(1838,70125113957525223174865049),(1839,604173076778852997825073225881),(1840,1044945627757691016),(1841,70126184003805981972119688),(1842,1135020367473262716),(1843,1103503968926556361),(1844,1148552609583980745),(1845,8855513644349823500479),(1846,9298023808193998979221),(1847,9039976582034362949807),(1848,7010591510958326538409),(1849,999917328870400153),(1850,195720318345284),(1851,113261375897751),(1852,102265051635863),(1853,1080966173539803194),(1854,131954281259117),(1855,67103463608383188885553298),(1856,837761893560393765),(1857,1103508917198708937),(1858,1053963822665654466),(1859,837769598329061427),(1860,4058770141606545268804),(1861,16711581748),(1862,16712114228),(1863,38387379751426188376612932),(1864,1630414673927848043),(1865,4686036005155968368732),(1866,810731501515251764),(1867,70126220762165797121712264),(1868,8855247873140889280564),(1869,873787398823288983),(1870,11437553315291882373142),(1871,1657439569421647980),(1872,1103503969194582170),(1873,8670956118424228823199),(1874,900818889641467956),(1875,963869284424654900),(1876,810731503931269172),(1877,7674750867053080813721),(1878,999917328870793417),(1879,134704604430431),(1880,8080520683831013228701),(1881,9039890987802718191773),(1882,1103508917198708943),(1883,1148544913472209071),(1884,7896107292886314451095),(1885,873801144128135220),(1886,7932955736241568268435),(1887,9187550532427431878822),(1888,860289794953273506),(1889,71939794188730202729169068),(1890,71335294344902343740719266),(1891,1076460377775333538),(1892,574474001000288147571924598946),(1893,1067454278904684692),(1894,7932955736241568293017),(1895,4685796232327844858647966997840024),(1896,103915929772194),(1897,8781695141206715383966),(1898,1085494517682479270),(1899,74055377407511161772409019),(1900,2089298664070889265111775794298884),(1901,269893900405549592242462785540),(1902,596758434229790089760484769832),(1903,1085498917607686291),(1904,604169751863855624926106951737),(1905,7010609527555859259555),(1906,7121285486749557342374),(1907,145655974592827369775372087065332959723524),(1908,1058459173606678686),(1909,864791194214801465),(1910,1035948324979753062),(1911,8781708641010212880551),(1912,71032583247640519694049452),(1913,130305349746844),(1914,112163139592373),(1915,8892380085606885441700),(1916,104576695492558151838416922),(1917,7933005280234777591958),(1918,64987179264699844814872729),(1919,8523224525002509721750),(1920,73751411801025943633633433),(1921,869295893421146260),(1922,869287647083937940),(1923,72846562344937562890952873),(1924,56826302738952798155849876),(1925,465521072037501322492722258073),(1926,8781650092015966797960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475526,get4 s2475526 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475526 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39da603c78b180d 0x1a7a787c7450e8e 0xa0c16b4f118d5a 0x1a6c0ff88449e27) (w 0x34c02f81d29e2b 0x19a401d4f17998a 0x30ac54b4f198cd6 0x15ac32a4f1b953a)) (q (w 0xffc030815502b6 0xbd41bb8e709e3b 0x90c14182d89e3f 0x11c26b4f21848a) (w 0x7fc6b085bc9e47 0xbd41bb8efe9e4b 0x4400989089e4f 0x5540cb4f29802a))) (q (q (w 0x4c3a286d882ab 0xfa795c1fd0cd6 0x3cb625584ad0022 0x3cbe17a837719a5) (w 0x39da41cc8391015 0x39da798c7350e6e 0x1a82799c73f0e7a 0x4c7964f359e32)) (q (w 0x106473b83569e6f 0x106c5df82f506ea 0x3cc2c285bc9e73 0x60c15b80129e77) (w 0x544634f3d8a9a 0x21dc62a4f3f8022 0x3d0e20883c49e83 0x3cda7a2c4ab0d41)))) (q (q (q (w 0x3cde256841b0832 0x36fa7a3ce5b0d39 0x17245014dbf885a 0x3d1401d4f498b9a) (w 0x3af47878f4b9e32 0x3c3a6dfcdbf06b6 0x12ac01f4f4d81ea 0x10b4077835a9e9f)) (q (w 0x3d4e165823c9ea3 0x3d56356849f15d9 0x2fc27abc1f306b1 0xbfc03b4f5987a6) (w 0x27cc70083ae9eb7 0x7fc75e4f5d87a6 0x33ba7afc3010022 0x7fc1ad8dbf0b66))) (q (q (w 0xbfc7a786a09b7f 0x3d7c0ff8dbf0f02 0x1f026dfc6470c8a 0xe7a31cc42d0c72) (w 0xacc1004f5f81ca 0x3c462528f109ec3 0x16f208fc11f16b5 0x3ac73b4b5b81ce)) (q (w 0x3d960e783289ec7 0x3d9e3bc8781065d 0x23ca7b4c73b0f81 0x72c74b4f6b85e2) (w 0x19477a8f009d2f 0x1cc43998e769e03 0x1e2c17b893e9edb 0xb4c3538244927f))))) (q (q (q (q (w 0x35de3308d769edf 0x18c479fc0131e7d 0x161c7254f718c6a 0x17043148abc9c97) (w 0x33745b587909ee7 0x2b442fe8abe96d7 0x5e405780fe9eeb 0x3de615984369eef)) (q (w 0x3dee0bf81790795 0x252a758ce251d61 0x3df61ae836306ae 0x1c5c38a88211169) (w 0x130c2a74821995e 0x32be24584890a36 0x190400d87bb11b2 0x3e0634981b69eff))) (q (q (w 0x17d43bd83b50f51 0x13a42454f838be2 0x30a455a4f859f06 0x37a45544f87956e) (w 0x2b627c4caaf154e 0x3e2e56f8ae71bd2 0xcac198838d01a5 0x3e3e31585f09f1b)) (q (w 0x3e1432a84450fc5 0x3dfc00d848b0a36 0x2f3c33b4f858c56 0x19fa7c9c7b31f23) (w 0x35d27cac91f194a 0x2b745228f978cb6 0x153a7cccad51456 0x2b427cdce270e92)))) (q (q (q (w 0x3e765738ad90ff2 0x130c354862b1f35 0x122c46c84890a36 0x3dfe7c28f7f0036) (w 0x5aa7c2c66b0f09 0x28bc5308a4905c2 0x5ae4d989f115a2 0x1fe21c7c38f0655)) (q (w 0x35d45254f9f83c2 0x2b9c5728a311822 0x3e8e652867a9f43 0x3dfc46c8763195d) (w 0x1e42657c62b0036 0x2f3c5d94f7f9c8e 0x2b5c5678ae31b0a 0x2b5c5c98ae29f4b))) (q (q (w 0x290c0e18a289f4f 0x32dc7d4c67b1766 0x1eca7d6cca51f57 0x3e8a7d6cfad123e) (w 0x18ac2fa4fa3996e 0x3ec632085f49f5f 0x122c030813d1f5d 0x1fc46c80170036)) (q (w 0x130c2da4caf995e 0x29ac2b78a689f5f 0x3ed61ba832a9f67 0x2b44389866112c5) (w 0x2b7c56c8a2f14c2 0x15bc55b496395c6 0x19843424fb79552 0x4640a980d49f73)))))) (q (q (q (q (q (w 0x30a456c4153822e 0x2f7e1718bde9f77 0x19da7decbb71f55 0x3eec56f4fbf9606) (w 0x19527dfcfbf1f77 0x2db46c24fc18296 0x3f160a6813c9f87 0x4a7e3c20b14e5)) (q (w 0x6da7e4c42d0856 0x4f415785f70f06 0x3f2e00b8013177e 0x3f360c1817b0be9) (w 0x6c2444fcb9f96 0x3f4631685f49f9f 0x2b927e9c017027a 0x2db448287b30f22))) (q (q (w 0x3e927eac8c9119e 0x1ecc5464fd78b82 0x3f6633d88c916da 0x2b927edccb70c32) (w 0x3dcc5574fdd9f4a 0x23245b687b31fbf 0x3f747f0c6190cf6 0x6e42018fe3996e)) (q (w 0x1ae40e58cc89fcb 0x3f943d487d50fb2 0x100c20c8fd89fcb 0x3f943ef8431196e) (w 0x3f4c2fb877b19de 0xadc2fa86d50c32 0x6e400b8013027a 0x23647e680611f96)))) (q (q (q (w 0x130c00d84750916 0x291a7e5ccaf1f9e 0xabc36b4fcf8096 0x36b42f84fd3856e) (w 0x1dfc24588d900c2 0x36b600d80171f96 0x16845538c371549 0x2a343d98a7f1fae)) (q (w 0x19ec4648b6d16aa 0x2d543444fcb996e 0x298c5ed81e11192 0x2b9c5698adb15c2) (w 0x361456a4fd79462 0x23245b68a830416 0x3f0c5684fd98cf6 0x19ec7ec88c915b2))) (q (q (w 0x1ad43578fd7196e 0x6dc67781b91f96 0xadc20984270842 0x1dfc2c08013177e) (w 0x17d42f88139077e 0x389c18184031f06 0x3f662e08a889f87 0x1e447f2c35d0655)) (q (w 0x1ecc48f8bad1a1a 0x1dfc2fb83b5151a 0x3f6c0dc81b70ef2 0x389c7ee86190606) (w 0x6e47f04fe78806 0x2eb43c8835d047a 0x3f9c54687b3123e 0x32dc30c84031fba))))) (q (q (q (q (w 0xed42fb4fe19c4e 0x3f9e3bc877f0f52 0x1e42723ccb71c8d 0x170c5084fe99dd6) (w 0x391c7f48feb9572 0x18a407f81171f12 0x6e40ec82350d66 0x27ac06a8fe7036e)) (q (w 0x389c18180171fc2 0x104c12f8bbf0c32 0x4c21082a9084e 0x1b8c56f4e478306) (w 0x3efa7f0cb0315b2 0x3f5c3d9891f194a 0x3fb630c8fbf996e 0x3fb44f58fe7125d))) (q (q (w 0x33bc72386b50d5e 0x2efc12f84270842 0x3f0c0c18f3d0026 0x18c71384cd0986) (w 0x122c46c848900c2 0x32bc00d840308ea 0x4a497cdad0606 0x6da657c4270852)) (q (w 0x18b42f84dad84be 0x3f0e0ca8e389c8f 0x2b8453183631c19 0x10647eb4fe795b6) (w 0x2f3c7214fef951a 0x3fc65728ad70f66 0x2aea5cccb991fd1 0x2f6a7f9ca9d0b8a)))) (q (q (q (w 0x3fa47ea88fd172a 0x2e645734b959dd6 0x7341474b95972a 0x5ac7d68a8c9733) (w 0x2c0c7c98a8c82d7 0x1ecc3718f909f5b 0x3eb45738ad915be 0x5ae65b816b0d62)) (q (w 0x3fd626184630911 0x3fde030806307fd 0x12327fcc5c1154d 0x25ba7fdc4cb0a36) (w 0x3ff6244848d0032 0x23fc5db8fab1515 0x3f747d5cd0f0f22 0x40065ed8ae69fff))) (q (q (w 0x400e54b85c9154d 0x401655685c11575 0x1e82803c20b15b9 0x214456f50099606) (w 0x162403c500b95b2 0x3f1408d500d8b0e 0xd5c05780f9201f 0x247c5d6879106ba)) (q (w 0xbd43d986290c9e 0x18642188fff151a 0x3ffe20187bd1fba 0x403e057900f1045) (w 0x1acc35787e11ffd 0x133415984750d4a 0x402a7ffc07d1ffa 0x1ecc48f8ca51f5a))))))) (q (q (q (q (q (q (w 0x1aa435a8cb71fde 0x186420184750fc6 0x17c4316807d1ffa 0x3eb646c900d0bee) (w 0x3cd62dc80af1e69 0x32dc7ee8f931ee5 0x18647c58b031e6a 0x3e4e7c98fa09ee7)) (q (w 0x74c7c98d911275 0x38ec03c80630156 0x195c3bc87810cd2 0x3f126c8c40308ea) (w 0x3f9c5254f938156 0x36443504fa195ca 0x2c0c15982b71fea 0x3ff435684751f16))) (q (q (w 0x6e411e4d9180fa 0x10fc6c886b91fc6 0xaa4159840308ea 0x1f47fe84cd0c32) (w 0x1aa435a8fbe9b23 0x3eb420c8d911f7f 0x100c23a8fff0c5a 0x17dc7fe85f10c32)) (q (w 0x1f446c892f201a 0x2b6c6148ae09b23 0x3f547ec8f869853 0x1ea4664893b06ba) (w 0x1a843bc87811c76 0x3e247fa86ad1e6a 0x17045724f3588ea 0x214456e4fad957a)))) (q (q (q (w 0x32947c385c115ae 0x21467d687b3123e 0x3e2479a8629196e 0xadc20184750faa) (w 0x3e4c7fe86190566 0x17dc6c885f10f7a 0x1f446c892f201a 0x2d470287a89e6b)) (q (w 0x3ff479a86a90f0e 0x40342fb8d9100fa 0x36443ec88d9125e 0x444b7848a9b23) (w 0x162403d496f802a 0x19042f88f358b0e 0x3f644b78fd09fb3 0x10fc1ab4fd191b2))) (q (q (w 0x161c2c4803b007a 0x3f8e46c85f70f06 0x3f8c4b78f351f1d 0x3f347e88439086a) (w 0xbd46034fd191b2 0x24bc6c88fd09fc7 0x3f463c987849b23 0x247c5d687911f4d)) (q (w 0x3e9e7ea90010f66 0x265471c8b951511 0x17245484b9586ba 0x3f7453e8a918b82) (w 0x193c7d38b950d4e 0x2e5630c8fd10c52 0x32947c385c10541 0x2a3442887b3123e))))) (q (q (q (q (w 0x2d5458b4fd59f12 0x2af45698a9f1192 0x2c5e56d8ae12002 0xe3c48f81b91f45) (w 0x1aec0b587b30f12 0x18a47ea86a1162e 0x3f6a0b5c619172a 0x3dcc7ea438f8d4a)) (q (w 0x3fb258bc6191f12 0xe3c58b86a90d6a 0x1214032828f0372 0x11a47fa847502d6) (w 0xe3e5748a8882d7 0x1f5431488511f11 0x1ea43c386a1196e 0x186403c846902d6))) (q (q (w 0x4ec1da8133077a 0x108480685f70be2 0x104c21382af0552 0x100c23a82b70566) (w 0x23647e68ff5125e 0x1a220b5cd910742 0x744468e5703c2 0x362c35786a90d6a)) (q (w 0x2d2c4648b550b82 0x230c4ec86e91e52 0x39dc73284891206 0x3f644a580150022) (w 0x3f347fa8475084a 0x1704794468991b2 0x2d2e48188e5162f 0x17c42c385811e6a)))) (q (q (q (w 0x3dce46c8b959662 0x3e8e7b9862b1ca9 0x444618de90039 0x18ac79f8fd5802a) (w 0x10447d14fdb8c32 0x22327d1c8d91f9a 0x12247d386b306ce 0x540088d8b1296)) (q (w 0x11d47b986190c56 0x252c7ed8b949297 0x3f3420184751f46 0x3f424a5c68911b2) (w 0x161c23485f7077a 0x252c46c86af0912 0x2e564978d9102d6 0x122447b8083118d))) (q (q (w 0x2cc42f885870107 0xec7154f7391b2 0x17dc3c2813b0f2e 0x365c4634fa385fa) (w 0x3e8c2c48eed11ee 0x122435486b50ce2 0x18ac00a4fdb91b2 0x23647e68fdb1fcf)) (q (w 0x3f6e344894b1ee6 0x186423a8fbf0911 0xe2e355838a9f7f 0x3dcc7ed8fe71f7d) (w 0x100c344894b172a 0x364446c8fcd125e 0x252e3ea868982d6 0x18a43158fd51f59)))))) (q (q (q (q (q (w 0x3e0c3de86191f9a 0x24bc23a894b1f12 0x3e0c3de861902d6 0x1f446c888d90d12) (w 0xe34196416b8d12 0x29d47068a728d13 0x1c8456847bd94e2 0x2e5605780f89297)) (q (w 0x292a6c8c5c514f5 0x3a3a7b9ca6306c6 0x2ae45678e8f8dd2 0x3e0e56b8ae31536) (w 0x2b8c56e8f59148d 0x28d27acca7515ae 0xbd41974e819d02 0x3f567a785b89f7f))) (q (q (w 0x3f6e46d846500f5 0x2a0a217c081085d 0x27fa7f7ca851b0a 0x30da7ffca6b0b8e) (w 0x16fc55e501198c2 0x2fc51e5013953e 0xb8c1d7501594d6 0xcc280bca75148e)) (q (w 0x12c52450199dea 0x12e53b8ae7145e 0x28b2809d013155d 0x3f3e53a8ae51f9e) (w 0x240a80dc74f1c79 0x540088f290b82 0x38b450d501d8c56 0x34347e74e2d94de)))) (q (q (q (w 0x3d761718f5ca03f 0x29845688d25145d 0x3dcc3c84d2595b2 0x2a42dc502195ca) (w 0x1fbe2c487eea047 0x17c22a2c0110a8a 0x24227edcb311fb6 0x409647289030b82)) (q (w 0x3b0a813cc611b09 0x3b12683c2b71a0e 0x17dc245877f00c6 0x40a646c896f002a) (w 0x153471d80631d85 0x40a479a85f11982 0x341e46c8fcd1a0e 0x2b945719007159d))) (q (q (w 0x24bc683816a9d87 0x1dc2c485f29a0f 0x18f480e500782f6 0x1b72814c0111b16) (w 0x17c42fa877f077e 0xadc57b8078a057 0x1dfc1df85f6a05b 0x1d42817c6d50db6)) (q (w 0x4092818c6af0d52 0x122403d90310c52 0x40bc3df854d002a 0x3f343f7902b205a) (w 0x341c0b5892f11b2 0x2af42e38a1482d7 0x2e0c73e87a08b8f 0x5ec09e47bf923a))))) (q (q (q (q (w 0x1e7c805492f82a2 0x17e2683cbb71706 0x18442c38019125e 0x2b8a497c8d902d6) (w 0x40ae5568abb0b82 0x2ad260eccb71839 0x2492816caa70b82 0x192c497502f85d2)) (q (w 0x390456e492f82d6 0x236c2fc503395c6 0x341a81ac07f02f6 0x20421c4d079fc2) (w 0x40e66878a88a06f 0x2e281dc3d3146d 0x5fc0bd80770602 0x4c3378808a07b))) (q (q (w 0x1964819480984b6 0x153400a503f959e 0x410e1bc8fbea083 0x281a7f5cfeb1555) (w 0x1e2503c5cd0b82 0x1fc81b5045836e 0xcac1bc80d2a06f 0x2fc51d50478662)) (q (w 0x40a2824ca69155e 0xbec65a502980f2 0x1834032504b85f2 0x26c417d8076a09b) (w 0xd9c589504f8f0a 0x170480a8abc9627 0x414e0bf8e76a0a3 0x5aa82ac4f70ea1)))) (q (q (q (w 0x18f45d550578c22 0x3ef67de88fea0b3 0x2cb67f08b2d0f21 0x110e32087410885) (w 0x32d282dc30303a9 0x41763c283050606 0x121a81ac1832069 0x322c573505f8d66)) (q (w 0x1ce42a74c8b95c2 0x109c21480150c82 0x4186325816a8e73 0x52831c3bd0f09) (w 0x1f847e550658a9e 0x418c6d98ef70372 0xefc1da80651632 0x11d483085f90c1a))) (q (q (w 0x1ce423485870806 0x415c23284631ff6 0x147c24686a5125e 0x182c0b5473982d6) (w 0x97436e47398e72 0x109c3208014a0c3 0x2b7c6108ad4a0c7 0x2edc48a88eb0eb2)) (q (w 0x3f84833c677119e 0x1e340e7828f0576 0x1d143c286b9196e 0x109c00a854f0e22) (w 0x17e41de83b5077e 0x3e543d850698b0e 0xa3c38881b9151a 0x104400a82db1e1a)))))))) (q (q (q (q (q (q (q (w 0x3c367f084030842 0x245453f879f1849 0x30967f0867f119e 0x3e5656b865b2065) (w 0xaa414781b91849 0x462612cf95086e 0xca414780d30882 0x1e445b885c68883)) (q (w 0x1104193811719f6 0x153c38887850f1a 0x3094209843f002a 0x1ab478685b501fe) (w 0xed41df80190806 0x3e542c385f9077a 0x24745d8443fa0d2 0x341c5688adf15ce))) (q (q (w 0x41a421f8cb7183a 0x3f84325860d00ca 0x11942fd840308ea 0x3fec39c846908c6) (w 0x5ac28f848d099a 0x24bc82b8587206a 0x410221fc16b0c16 0x2bdc1df85f90306)) (q (w 0x11942c386dd1fa6 0x415c21f844188d2 0xbf4017443f925e 0x1b94543402f8842) (w 0xabc154828e8e73 0x2dc617b905a95ef 0xa3c3c2878903a9 0xefc1da83bd00ca)))) (q (q (q (w 0x418c16d85f902a2 0x161c00d8427082e 0x17e40178fec85b7 0x183c032813302b6) (w 0x2dc47e8402f8806 0x1f4c1f7843715ee 0x235c692415b994e 0x3f8465b8c1d1a0e)) (q (w 0x18ac2a743bd9fae 0xef2307c015077f 0xbc2fd8ca702b6 0xbe00d858705b6) (w 0x1e1c30784210779 0x1aa416d8749005e 0x12347fd86af0d6a 0x5ac28f85fb08ea))) (q (q (w 0x11a42318465087e 0x415c2208587206a 0x1c8456a402f925e 0x1c54565415b959a) (w 0x2a120adc15b0e2e 0x2364723416b9842 0x4409e42db8c22 0x10fe0e18a48877b)) (q (w 0x1106017862d1749 0x29d452f84051fb9 0x121c28f85f08c1f 0x40ec66847d39b96) (w 0x24be42d8bbb129e 0x1844565c8d90be1 0x296c67c8b429763 0x33e65c98a70984b))))) (q (q (q (q (w 0x2b6453087211611 0x3082723ca7715a2 0x2b6c573900115f6 0x30942028cf89e1b) (w 0x29dc2028a6099f3 0x391c67c87b29fbb 0x23fc47e8bb716da 0x40ce67d87909fdb)) (q (w 0xd6a307c60f1fda 0x199600886651a9e 0x33e281ac1ff06b5 0x1e447ee88ff176e) (w 0x2f3c5a14fa79f4e 0x2b8c52f86e91372 0x2a32820ca7515ae 0x252c3d750578fc2))) (q (q (w 0x23f45db8b6d1766 0x252e3c88a8511fe 0x252c1ae83291a1d 0x74c3f08ff720b7) (w 0x18645f38f93002e 0x122c2fb806300c2 0x18bc315905711b6 0x2f72831c4750c22)) (q (w 0x2b8c5678bb30e42 0x415c30c906315ae 0x16a43434bdd88ea 0xd9c4928b551622) (w 0x298c17488c903c2 0x40046088ad31462 0x29e45728abd15ce 0x1acc5ee45a9996e)))) (q (q (q (w 0x11045d884890d4a 0x1e14346835a97bb 0x40060be8f929823 0x294a831cfdf15c9) (w 0x1f545ee5069880a 0x41ae1c4811897bb 0x41b62fa82990279 0xd4c01d81f91ced)) (q (w 0x1f844a5506f86aa 0x3e41ad494b86ba 0x23946c5837f03f2 0x18ac837894b1512) (w 0xdfe30c90570c5e 0x6e46528cf91f95 0x2a2c618832b123e 0xd7408c81951fee))) (q (q (w 0x183c7f68fa71a1a 0x1ba481745a98b52 0x29d456b8ae314be 0x18641bf89a50b52) (w 0xdfe65b806120da 0xd6c1a983790165 0x1f541bf45a98f06 0x236426686a50d66)) (q (w 0x184424584891ff6 0x15b43c185810b12 0x11d42208bdd0ef6 0x32f4743437f805e) (w 0x74c7c983308883 0x23640318ff70bee 0x354c03b460f8916 0x1b6c6b5835a9297)))))) (q (q (q (q (q (w 0x2f9c4e08e791dbe 0x18c2f885f702fa 0x5f624588d900c2 0x372c35e872d18b1) (w 0x17c480085f6934b 0x31666878ba897bb 0x5f61bf802f02f9 0x40e43bb892f1f65)) (q (w 0x1104618891f123a 0x19bc2dc860f20c6 0x4744e08e790cae 0x17c42fb86d50c32) (w 0x2a2c24588d900c2 0x26943e4817d0986 0x7845b5417d86fe 0x1ccc3988e548c1f))) (q (q (w 0x5f61bf817d125f 0x5f465ec8d91b3d 0xd4c7af803a82fb 0x236436a4e8786b6) (w 0x24be49787791dbf 0x4b409b894b00c9 0x5f465e892e9297 0x1acc244417d86fe)) (q (w 0x96c36e417d82fa 0x18440be492f8cde 0x19bc77486d682fb 0x5f63f0817c997b) (w 0x26b27afc3d30761 0xdfc0be877f11b2 0x170480a417d8faa 0xdfe7e790491f5a)))) (q (q (q (w 0x418c8208ee11f4d 0x270400b8c1103a6 0x367c30c8be71cf2 0x18c2f885f717ba) (w 0x184424588d900c2 0x236a4d6c6b908ea 0xb6c4d64ee18a8e 0x2a924d6c17d005e)) (q (w 0x1eba7d9caa90416 0x3eb47c8c15b1f22 0x2d45f34fcb9f12 0x18435685f10bee) (w 0x2d6245848911b2 0x2a1a5e7cbcf19f1 0x3fb65458cf98416 0x82c52e50159506))) (q (q (w 0x40e630c8baaa05f 0x2d64d686110169 0x18b43e08ee10be1 0x40d63be9034935b) (w 0x3e9c1ae811719f5 0x18ac1de90352082 0x18642dc8f891f5a 0x17dc5ee8d9f1cf2)) (q (w 0x122c46c80610be2 0x2d401789ad08ea 0x1afc26184cd0d72 0xe045ca43bd82fa) (w 0x2e560f9835306b6 0x1eba838c6111359 0x32dc0ad8851179e 0x25bc3568fad1e3e))))) (q (q (q (q (w 0x3e2c244878d1f12 0x2e543324bcf88ea 0x236c5e785f68ccb 0x1864317862b0c52) (w 0x18441de90711762 0x2d60be802f016a 0x329482085c11f0d 0x1ebc0ec891f0b52)) (q (w 0x7ec7d6871119e6 0x406c7c4900d19de 0x1864316862f0c56 0x1e0c3bf86b920da) (w 0x3f2a1dec5890b02 0x32dc83686190c5a 0x18403183bd0d5a 0x12247fd88d91fea))) (q (q (w 0x16042c486110916 0xbc23a8fe1016a 0x3ba476240b582fa 0x236403186dd1b3e) (w 0x199c45386110916 0x2f3e12b8d6a877b 0x371c36b82ad1c79 0x199c45386430f72)) (q (w 0xc047ad4fcb9ed2 0x41c609b80769eb7 0x252a839c07d0ea1 0x724a5c07d0ea2) (w 0x399472b80131952 0xd8c18b4ca98022 0x6da83aca5d148a 0x41de12b807903da)))) (q (q (q (w 0x395c0098d971e7d 0x37146454d979cca 0x365e0088d969917 0x2edc5b687af1915) (w 0x29626e2c8ff11fa 0x29ca732ca6f1372 0x399438b8a5d1372 0x2edc5b68c8b1ccb)) (q (w 0x371647f88fd1b8a 0x27f61b1836f13f9 0x2d279fc2ad0d41 0xac436e5079877a) (w 0x365c46c907b8daa 0x281c7d98aaca0fb 0x1e447ef835d022e 0x2f7473c8b951b8a))) (q (q (w 0x122c46c80610bee 0x41f43c0861908ea 0x1ae47618d97099a 0x18ac31490790d6e) (w 0xb6c308802f1762 0xa625d8c17d016a 0x18bc3e985f30996 0x17d25d8c6111762)) (q (w 0x371609e8ee90a9a 0x41b27d9c387065d 0x3b146e290798c5e 0x18403186d50dba) (w 0x18442458ffb11b2 0x2d45d8877f0b12 0x296c6f48a5c816b 0x44c1ce893a9763))))))) (q (q (q (q (q (q (w 0x30443ec864f07fa 0x30343de4c118f52 0x3f3c47e8d0b16da 0x1e2c81a8fad203e) (w 0x4f473c80171822 0x18c26686ad1382 0x12247c4896f00c2 0x25be30c84750916)) (q (w 0x10145388de914e5 0x21467d688511762 0x32dc4e08bb18cca 0x3e244b780610d72) (w 0x236c2fb8bdd0916 0x1864316862b0c52 0x5f401784751596 0xea4b7c0b50c22))) (q (q (w 0x305c2e34c118152 0x3fa22e3cb6d1ffe 0x171e7f585c711fa 0x1f64332864f0226) (w 0x39e430c862b0c52 0x17dc5ee86b91382 0xef403084cd0be2 0xbc245848911b2)) (q (w 0xb6c05a861102fa 0xa642f942db92de 0x367c6e584cb0c5e 0x257a14cc61105b6) (w 0x21ca16dce3d19de 0xba452f43bd85d2 0xc8471c85c68997 0x396c8068cf30b52)))) (q (q (q (w 0x1e0c3bf82db2036 0x16a62c086190b12 0x32dc428837720dd 0x3e2466485a90d72) (w 0x18b432787d90c56 0x1e0c0be802f08ea 0x1dec7fa87a90b02 0x17d430c8489099a)) (q (w 0x16242458061027a 0x2d414c88d90c22 0x1b746e28ec4816b 0x1dfc30880b50daa) (w 0x18c03088d90b12 0x18483c82990916 0x16247fd88d90916 0x71a05ac6110532))) (q (q (w 0x1904814417d9072 0x16a60c781128533 0x171e3c18cf32019 0x94a41cc8971279) (w 0xebe1d883af0536 0x21467f58a0719e9 0x225e3e08ee10be9 0x1b5c72d90450ea1)) (q (w 0x25be27b8f8e927b 0x25bc317894b0be5 0x53e0a789c09297 0x281e17a83770655) (w 0x6da60bcd59150d 0xb1c1474cc99dd2 0x58e27b8162858f 0x1eba67acc4914e5))))) (q (q (q (q (w 0x5e42fa4d599cca 0x1a4e34985bc9b8b 0x2de26e2c1811b89 0x2bc01d4b798b02) (w 0x29c405f8a429c7b 0x29cc05f8a449f1f 0x352e6a58a7e9fd7 0x3ffe2c086291f5d)) (q (w 0x30366068cf514e1 0x391a67ac6e50eb1 0x1eba723cd2518c2 0x18a42f8501f982e) (w 0x1ce454250298b02 0x3a473b47398f3e 0x411681d8a64a06b 0x29fa824d0512091))) (q (q (w 0x170453550518b82 0x367c4e0507d94d2 0x34a4e0c7830bee 0x41fe198832b0722) (w 0x3efc3c281ad1275 0x2d21bdc2f506f6 0x16245ee4fbf8f8a 0x41fe4e0907f0662)) (q (w 0x320e83d81631905 0x2994840c0bf146d 0xae46cb5083951a 0x41e483687490c56) (w 0x6ac0d480170dba 0xb743c4907f03a6 0x122c03180611fee 0x74a836c61111b2)))) (q (q (q (w 0x41b43c4907f035a 0x3efc01787df1fee 0x18446c8ffb0c22 0x1ad4357848b00c6) (w 0x41b605a84890d52 0x2db46128b091c59 0x244c4868ca518be 0x1abc7df90829c5b)) (q (w 0x41b405a84890d6a 0xd4a7dfc0b50fbe 0x32945a1506d83fe 0x1ec03b8d96a0ff) (w 0x1f447df508380f2 0x41ec3a840b5816a 0x389c03d8fbf8daa 0xf844838e4ea10b))) (q (q (w 0x17145594e4f85ee 0x4e472a5087952a 0x18b431b85f51d6e 0x422632180128c6f) (w 0x422e16d85c72035 0x42226d6cdad0025 0xeec12f88971f62 0x41ec7138b4aa113)) (q (w 0x1704559508d8886 0x3374567908f954a 0x76c33b88c916aa 0x1dfc2e382d9047a) (w 0x32dc7f0838d0e22 0x40347ec874c8b8f 0x65c84685c70396 0x1dfc09c87cd0f82)))))) (q (q (q (q (q (w 0x18b42f885f50caa 0x65e81487ef13d6 0x171e6d681ed1b2d 0x3f6609c862f0be9) (w 0x56c7c58cdb150d 0xf3415d90630c32 0xf0c15c8e4f0be2 0x97c0f687790efe)) (q (w 0x1d241df8d970b8e 0x420c71381cb1fc2 0xbdc23a86b9032e 0x27ac7fa8ffb0fde) (w 0x1334245806300c2 0xbc46c8fd90912 0x389c8124197816a 0x42464e28814a11b))) (q (q (w 0x40a4849cd4b1511 0x65e46c81970fc2 0x2d2a61acc351765 0x1fbc4538e271bf6) (w 0x2d446c8fd92052 0x18de3e686369697 0x159284ac6a50fc5 0x6ac6d68e4f0c56)) (q (w 0x3f643f7866b025e 0x159617b83e10786 0xf0c2b2807904d1 0x2d2c31b909507c2) (w 0xbc46c87ef05ee 0x18c03080b513d6 0x65e24481970916 0xf2c2b2c1af0d41)))) (q (q (q (w 0x1fc03e81390e9e 0x2e0c8044b4b8cd6 0x1a1454588d71c9f 0x56c54182b903b6) (w 0xf341f08a8d05ba 0xefc6cb825f0786 0x420c7138cb70e92 0x27ac17b87c51fb2)) (q (w 0x190c44b42dd8fde 0x1aa416e48978272 0x18c0cb86af0d6a 0x122c2448ffb1fea) (w 0x65e05a802f11b2 0xb7600981ed1b59 0x3f6a0cbc611032d 0x1ba454250958c5a))) (q (q (w 0x42665d488c6a12f 0xb7284dc2650795 0xefa16ec7830efe 0x1dfc0978dad0ec6) (w 0x1f0284ecfd90f06 0xf2c0db85eb0d22 0x42263c1877f2112 0x422409788b11b59)) (q (w 0x22c63c1877f112e 0x6dc844c3bb0be9 0x1e0c3bf86910a9a 0x153c1dd8f80a13f) (w 0x427c3c1877f0bea 0x2d401786369f03 0x1dc80d463791b2 0x214284fc07900f6))))) (q (q (q (q (w 0x18ac32a87e3032a 0x3e5c56c50a18b02 0x422a7cbca2f1492 0x1dfc84f8b4b2142) (w 0x18dc84685890f06 0x16242c080b5005e 0x1a947fa88d91ff6 0x65c24486ad03b2)) (q (w 0x23ea31bc48b00c6 0x2d40178fcb1162 0x7647fa88d90b12 0x18c0cb84890d5a) (w 0x18ac7c048b18916 0x16243bf909f2116 0x2cdc70b4b4b9fb2 0x22ec01e8e870386))) (q (q (w 0x389c6fd888d11ca 0x22c47ec8b4b114e 0x18dc3d483cd07ce 0xbc35286ad03b2) (w 0x1e0c3bd80b5032e 0x23647fd84890b12 0x18de24580631fea 0xa44618f7d15f1)) (q (w 0xec03c807b1dda 0x15b447288bb007a 0x1002014c5890f06 0x1e0c0d883c30f9a) (w 0x8f41ae8b2c9163 0x1f3420082d9025e 0x2be63e68a8885b3 0x22c416e808105b2)))) (q (q (q (w 0x11d444b8029196e 0x4234245806300c2 0xa62c088d90b12 0x97c0f682310571) (w 0x3f641df8d9705ba 0xa484190850e92 0x65c05a802f0d72 0x23647fd85890efe)) (q (w 0x18dc24484cd1fea 0x16242c090248053 0x225e3f0840085b3 0x10fc51748b1a13a) (w 0x3fec45882d8887f 0x7640308ff511b2 0x18c0cb84890d66 0xbc05a80290916))) (q (q (w 0x230c7be8e0c8053 0x1ec03b82d9803a 0x22ec01e803b00f2 0x1f0c01448b191ca) (w 0x2d2e11182b8965b 0xb7400981b10462 0x2cb43a48fd9077e 0x65c01784751162)) (q (w 0x23647fd85890f06 0x18dc35c80b51fea 0x42143dc908885bb 0x1dfc16e86d50dba) (w 0x1ea431b88d90b12 0x1f543bd80b50052 0x1aa424440298052 0x17ac7cd8dac85bb))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c3bf83c5025e 0x22c63e280288c6f 0x3f6431b87df0801 0x23647fd80b5005e) (w 0x1ad40ec80611fea 0x420c2458063032e 0xa416e84890d5e 0xa43e888b10b12)) (q (w 0x1e1418182988053 0x18de181909e8533 0xf401d807905b1 0xb6a16cc8e51176) (w 0xb643358dad0d22 0x1e043be829885b3 0x231a14cc64105b2 0xb6600e88c31bd2))) (q (q (w 0x36b4320c1fb0025 0x18ac458c3030cd6 0x186414c82d9165b 0x1fbc6cf85f103b2) (w 0x23647fa80630d5a 0x65c23a848b0912 0x1a8214cc029016a 0x2e3a16cc5490a9a)) (q (w 0x3dfa6f4cc490e2a 0x227c32d81c306da 0x11d447288bb1186 0x3a1e374843e9c2f) (w 0x121c03181d91659 0x65c35387ef1c2e 0x1a943e98dcb1b3e 0xa6601480b50532)))) (q (q (q (w 0x12ba243c8211751 0x3f2c39d84c31a02 0x2ea2261c8a7005e 0x227c4108b2d86da) (w 0x239445d801d118e 0x3bb646c87ee9c2f 0x1ab42444e179c2e 0x17c428a848a9efb)) (q (w 0x3df470b4f7f8052 0x2d40cb8f7f0c32 0x269270bc2990986 0xf2a4d2c6a50d4e) (w 0x9940098f7d8272 0x37ec4d28e170606 0x2d40178299114e 0xd8c1ac88f88533))) (q (q (w 0x229e01d803d06ba 0x17cc28a813300c9 0x173450a4e178be2 0xa484a4f81955e) (w 0x34ac4634f9b816a 0x22d446188a71f36 0x351c3f788e51176 0x65c0178fdb0c32)) (q (w 0x34ae14c8029016a 0x3e6e56b8c3515c5 0x26b6014802f1359 0xf0c1f783e30fc5) (w 0x3f2e1818e1704b2 0x2f6c812c15b0f5d 0x244c4868ca516da 0x97c315801297b7))))) (q (q (q (q (w 0x40241e690858786 0xc0c23a8f8b17b6 0x54c4284bdb8c32 0x7b47bb82b90472) (w 0x18ac31480130cca 0x1d2435c8303002e 0x1adc6cf83bb099a 0x26b47e58d470bee)) (q (w 0xbc0cb82991a56 0x36b211cc0b50052 0x1de40d88dad8c56 0x8e43d483c3025e) (w 0x3f2c6a38d9f17b6 0xc0c0148197005e 0xa644d680b51a56 0xf8c7d58a888473))) (q (q (w 0x1acc12c83c307de 0xbc23a87d31c2e 0x34ac1818029032e 0x1f4e11c8299016a) (w 0xf343f08fab1f35 0x6d46d649ad88ea 0x26b41e1812f03a2 0xa646958303005e)) (q (w 0x1f4c6a38d9f0472 0x4be0cb80b50052 0x6d656d8c3515cd 0x351c2fb8133112d) (w 0x65c05a80290fa6 0x8e4097905f00c6 0x34ac181802f210a 0x2d43e98d471b3e)))) (q (q (q (w 0x1f5411c412f8052 0x70c5b2412f825e 0x22ec45a889f1a6a 0x2642a2423991ca) (w 0x1f4e32183050276 0x426a44bc1810171 0xeec36e49ad8606 0x1c445964b658bee)) (q (w 0x3b7447288bb118e 0x2cb63f78d9f0daa 0x7446388a7090d 0xf141828ebb11ca) (w 0x121e30c8fbf0bda 0xc141db807900e1 0x229c38b8ba880e3 0x22ec45a801d118e))) (q (q (w 0x225c2a243b791ca 0x98c0328157076e 0x186403883cb04ba 0x2d942f689ad02c6) (w 0xc143f0823880e3 0x11d459685ed078a 0x1f2c11c45458c32 0xbc23a85450fa6)) (q (w 0x4bc01480b5032e 0x407211cc2991efe 0x98c09d88e5196a 0x1e041e183c50682) (w 0xa405a802f0472 0x302211ccf7f025e 0x1f8447d43418606 0x8e482f85150fde)))))) (q (q (q (q (q (w 0x4bc05a802f0682 0x151646c8b648473 0x1b4e3c085ed0da5 0xd6c0e18b3711f1) (w 0x22ec01e803b113e 0x1e0436987ef11ca 0x26b22a2c3cd0a8a 0x15123e5ce270bda)) (q (w 0x3dfc3e58029032e 0x8e401780b5025e 0x1c4439790988a8b 0x22ec1dd88a70db6) (w 0x14543f785f711ca 0x65c11c854520be 0x3dfc3e586190052 0x8e601780b5025e))) (q (q (w 0x1f2c0cb862d090d 0x8e401780b51efe 0x4bc01481630532 0x1fbc31683b6890f) (w 0x18640cb84870da6 0x2d40978f7f0f96 0xede14c8239005e 0x2d9428a862d00e1)) (q (w 0x1b6c3dc875080e3 0x17dc03c807b0776 0xedc03886d30fde 0xbc7bf87cb0472) (w 0xa6401480b5032e 0x1abc2444071825e 0xc14841412f80e2 0x17b46e583c50d52)))) (q (q (q (w 0x20e3f780828473 0x2d41a080710472 0x1c43e2812f005e 0xa663c387a88473) (w 0x23d43e290311b95 0x3bc403c807b04ba 0xa6411c8b310be2 0xa405a802f0682)) (q (w 0x199c841423980e2 0xa446c87ef16ca 0xede01780b50f96 0x19643778d890ced) (w 0x1f4c45a801d11ee 0xf3423a83b70986 0x2d43e5812f0472 0x3dfc03887d1005e))) (q (q (w 0x3e8c7cf88f88473 0x230c46388b5113e 0x1a8c35887ef0ce2 0x121e1819084876f) (w 0x351c6cf8619076e 0x121c6a38082876f 0x1f146a38d9f076e 0x385c1818ee28107)) (q (w 0xbc14c80831fb6 0x8e40388029016a 0x2e0c804900a8107 0x1ebc48f891d194a) (w 0xede65b81b502b6 0xb7430c8475025e 0x1c40418239079a 0x18c3e38400825f))))) (q (q (q (q (w 0x1c40cb812f0916 0x8e46a385f70266 0x1f4405a80830052 0xa60148acb00e2) (w 0x367c0b1907b0029 0x1c8454240718b0e 0xe3c041cba91506 0xb62097c1b51f36)) (q (w 0xa9c35041978402 0xb662e28a7e8473 0x1e4447f8b831e36 0x293c1b38a1c85bb) (w 0x3f9a16ec2dd090f 0x19477b848984aa 0x6c35e81d5090a 0x9545a5828e8987))) (q (q (w 0x18a46a58f828a8b 0x1acc83186b18fc2 0x192261c4750986 0x3a3c55246d38912) (w 0x2a445568aa1151e 0x1b4c24286292006 0x1cbe17b83c308ea 0x1c8446488dd0d91)) (q (w 0x2b5c5678bb30dd2 0x32dc23a872f15c6 0x418c17b83c30492 0xae2261c02f0986) (w 0x4bc315801503e6 0x4be7cd86191f56 0x4bc1f284850d61 0x6d43b58763005e)))) (q (q (q (w 0x3e72097c475079a 0x400c15c81db186a 0x3894242862b002a 0xf341dd8f9b025e) (w 0x186401784750986 0x4be3b587630266 0x7540328489051d 0x3a1c33d41b58036)) (q (w 0x2edc801865b1686 0x1eba261cd0d11fe 0xf6c5b688070b2a 0x2194464840d07b2) (w 0x196c1af8e431fe2 0x28b452f81c305c2 0x2b8c56b8a9b1556 0x25a44d789ed148e))) (q (q (w 0x1e348318ca70986 0x161c23a81b50a02 0x9a20dac61908d2 0xf0c36980631e7e) (w 0x6c01781b505ee 0x1d8c099846908c6 0x4bc35386a50ed6 0x130e3c68784836b)) (q (w 0x161c2fb83b908d2 0xb74544459588ca 0x18a400a82b903fe 0xeec2ca83e10c56) (w 0x1a9435381b5079a 0xbc3b1876b025e 0x1c42c38d9f0bee 0x4be014846508d2))))))) (q (q (q (q (q (q (w 0x40947d0882b1f59 0x3f843c68b69123e 0xf0a0dacf89196e 0x6d417b82dd8912) (w 0x12141db8065079a 0x186401784750d6e 0x161c2fb81331b3e 0xa4232846900e2)) (q (w 0x95416341b5825e 0xede00d901c858f 0xeee5428c49150d 0xede00a863b076d) (w 0xedc244c3e3058d 0x343447e8b6d0776 0xb1c7f343b78c32 0xede1db8a8907c6))) (q (q (w 0x54163823519c5 0x2d0a2cac2cf0c56 0x18ee56b8add1bce 0x7543c68ca7076d) (w 0xf0a1dbc5870036 0x165412a82c716e2 0x18a4548863a858f 0xb1c032848520c6)) (q (w 0x18647c48fe1005e 0x11d4099862b002a 0xee41f084c2858f 0xb1e2348587058e) (w 0xedc17b8e250785 0x123412a86ad151a 0x54234802f00ca 0x40a454843b78c56)))) (q (q (q (w 0xedc2428a8d0c76 0x6d47f08f89058e 0x367c30c8475025e 0x1c42c385f70266) (w 0x4be014846508d2 0x4ba0dac2a7051d 0xb1e3ea812f8c5a 0x2b5c56e86e30c75)) (q (w 0x1ea43be82dc876f 0x367c017806507de 0x161c2fb8133025e 0x288216ec02908ca) (w 0x1a82261ca3b0386 0x9a42cac2ad0562 0x18ee3d4877d0786 0x2e54350838f17fd))) (q (q (w 0x540fa8fad076e 0x27ac6cf862b0c52 0x11d430c8f890d7e 0x1adc31d83e70772) (w 0x161c2fb8485058e 0x119403882dd00c6 0xa400d846308d2 0x4be316812f005e)) (q (w 0x247c2d48bad2065 0x4102163cc0d1eee 0x18424642dd9f4e 0x11942fb801917ce) (w 0xf9e014812f0b0e 0x2a340e9905b1511 0x1f841f386a50d66 0x2f7430c801b08ea))))) (q (q (q (q (w 0x2f9c02f8d9f1c0a 0x1c42c385f70032 0xa4097846508d2 0xdf416e8fa087cf) (w 0xb2c228835d070e 0xb7630c862b002a 0xdfc16383750651 0x3ffc7c48fad076e)) (q (w 0xb7435f81d3099a 0x381430c801b08ea 0x645f3814b00be 0x367c01783e70fc6) (w 0x4bc234807117ba 0xa423285870bee 0xd9c529414b8c5a 0x32dc5d886b8858f))) (q (q (w 0x3e3c38a8c5885bb 0xedc16e86ad1fd6 0x1f6431586291f5a 0x1f5430c8f890c32) (w 0x11d46cf85f71ffa 0x1ea43be878b0c5a 0x17dc6cf80711c0a 0x64017812f0296)) (q (w 0xa423484650b0e 0x52e3b48654825f 0x17c216ecb931515 0xa42328587025e) (w 0xede32d8ad8825f 0x4ba1f3cffd0bed 0x352451445a98fb6 0xaac11c463b9686)))) (q (q (q (w 0x1ac680a8fd68473 0x18ee31d8b431485 0x3f8448f86d3994a 0x1cbc1dd8a8c8e5f) (w 0x18643c282f70ed3 0x1dac3c487688ed7 0x1f1430c846908ea 0x3e4480947698b0e)) (q (w 0x1ad43558fe1196e 0x186423a87df0ed2 0x4bc3e286290b52 0xa4232846900e2) (w 0x1b4e36989128ed3 0x1dae315862f0029 0xf9a3dcc54d0e9d 0xdec39743e780fa))) (q (q (w 0x1ac454690250f26 0x1aa430c8bdd0fbe 0x161c23a83e70d6a 0x1c4097876b08ca) (w 0x16a4014846508d2 0xdee09787c50ed2 0x367c7e883b91c09 0x17c214cc2990bee)) (q (w 0x11a4097829906f6 0xa400c858708ca 0x2a92097c64b0053 0x411a14cca950b92) (w 0xab40da437b85ea 0xf9e357848c836b 0x16ea2d4c6a90919 0x4192357c03f0076)))))) (q (q (q (q (q (w 0xefa164c76d0592 0x3fe456b45618ac2 0x158467280148d63 0x161c2fc81390592) (w 0x15863588ab48593 0x80a358cc1b1519 0x1d8c16441b5836a 0x6c35982050593)) (q (w 0xfa41f2838e840b 0x543c882c50a8a 0x1d24683854f11fe 0x20ac1028ec30d72) (w 0x17ec01784751b66 0x4e42468ffb1b56 0x1948308cb70bf2 0x122c2c3812f0c1a))) (q (q (w 0xa428f8e3b11b2 0x2a247de8d34840b 0x6d41644545a056 0x389417b83c304fa) (w 0x36ac01784750a8a 0x183403290610036 0x38ec46c848b025e 0x147c24686b3040a)) (q (w 0x40120dac7e10052 0x6d47618fe1183a 0x17ec23a9061040a 0x183403288d91c76) (w 0x424a0dac0290a3e 0x302c42842058fc2 0x16d410286b90fc6 0x13346d581b51cf2)))) (q (q (q (w 0x183446c85f9091a 0x147c2458587025e 0x352c81f41b58052 0x6d482c87c90f9a) (w 0x147c6d585fb08ea 0xaec83341b58052 0x235c34281db0572 0x3c34683815b1506)) (q (w 0x1f7c3a48fe1196e 0x1d242a7801504aa 0x183409c806520c2 0x17ec01784750bf2) (w 0x38ec46c8dab025e 0xf9c24585871ff6 0x816014851f036a 0x391c0ad8e2d02d5))) (q (q (w 0x1e643ef8f0d06b2 0x1fc03e8fbf0406 0x17e43068e79027a 0x4bc2fd802f08ea) (w 0x6c00c8e3b11b2 0x1ad41f3848b0b0e 0xa428f848d036a 0x182c0da87c5040a)) (q (w 0x41fc48941b58052 0x41842b08fe10f3e 0x16d4815860d00ca 0x123424586a50b0e) (w 0x17ec23a88d91c76 0x147c6d581b5025e 0x41ac42842058052 0x1ab47ca87e32092))))) (q (q (q (q (w 0x11d424684cd0d4a 0x4f45bc81730bf6 0x17e40a88e790032 0x147c6d5858708ca) (w 0x11441c488508573 0x1234356837f0fc6 0x2c644d2827f04f6 0x1940b98b790572)) (q (w 0x17e40a88e79027a 0x2d400c858708ca 0x147c0178dab040a 0x182c0da812f0052) (w 0x4e42fc40b58052 0x184409ec587002a 0xae63e68d4a840b 0x81443384751f2a))) (q (q (w 0x2e9475b80290bf6 0x1f0477087450d1e 0x6d409780b51ed2 0xbe014860b005e) (w 0xbc014851f0b51 0x30dc56b4029836a 0xa24200402f959e 0x23f45b68fee816b)) (q (w 0x13cc00a412f9a6a 0x13dc39886d4840b 0xdfe304904c8593 0x36521f3cfd31959) (w 0x382479444658e66 0x158600980150022 0x3c022d4c0111b15 0x112c32a47698712)))) (q (q (q (w 0x1db65c18bf08897 0x4ec5988b2906fd 0x1f1e26d85f08f33 0x17c409984ed00c9) (w 0x1f4e2c387cb8be6 0x1952432c9731401 0x1e42b04897832a 0x19427684e90d5e)) (q (w 0x17cc2f881330272 0x11ca2b0c37f1662 0x2fbc3d8489f893a 0x1b542a58fbe914f) (w 0x22d62c384f908e6 0x20a45dc3051c89 0x108400940839a1e 0xbf47a148c78846))) (q (q (w 0xf8c14083c291ef 0x2b2e1f288f6934b 0x2cb650d83671499 0x2ae259bc5c914a5) (w 0xdc44fd4b4b9ba6 0xb8c1d64b6586da 0xd8c5294b6987a6 0xd8c5284b719476)) (q (w 0x17245b84b799472 0x2e563c88b9396f2 0x17c42fc860d1cf1 0x2eac2db8085174b) (w 0x2f6e3148bb18b02 0x14dc4768c5f186d 0x35ec55b4bdd9c9a 0x2fbe072803a97cf)))))))) (q (q (q (q (q (q (w 0x30263028603100d 0x32e260ec8e31241 0x299261ac07f0c5e 0x2c2452e4c59999e) (w 0x17245344ca794e6 0x3ce41aa4cad94ce 0xdc477e8a129973 0x338e1ba8a2f200a)) (q (w 0x3d2450285cf151d 0x24741d3876c99cb 0x14dc3fa8250874f 0x9d40cd8b470d92) (w 0x308461584550a1a 0x1eb43748c33186e 0x34947d489c51c86 0x20c60d8a851506))) (q (q (w 0x2e0c5db812f196e 0x241459a88ff11be 0x20e69a88fd16da 0x17c20cdc4750a89) (w 0x151661085fb1d22 0x11bc07a84a120dd 0x2ee42da839f18a6 0x160431489730f0a)) (q (w 0xe7c08684d28edb 0x76c247835306b6 0x1db40cd8c33186e 0x4bc20186bd0ad2) (w 0x174c0418905166a 0x34d45428a830f1a 0xb742c68a68825f 0xb7c17e8da902d6)))) (q (q (q (w 0x20c0978b83176e 0x23fc5428a830ba6 0x35fc51b40839a6a 0x20e041903b143a) (w 0x4be46f8b830a89 0x390a041c0831515 0x18a4097419b8386 0xd7464c42dd8e42)) (q (w 0x30cc3c88d8503b6 0xe7e46b88ff123a 0x1d5422a888b0905 0x2cd45d486830f62) (w 0x1e4447e8b6d120a 0x20e3f080828907 0x1b1c36586ed0341 0x68640c800509ca))) (q (q (w 0x6d2041c7d50105 0x143424145458a42 0x2ab44eb8bb31842 0x23fc5c18bb70e42) (w 0x212c0d044838f22 0x30ac54541a190ea 0x35b443981a10746 0x68646f8b83006a)) (q (w 0x174c0d089cf15fd 0x2d020d0c035060e 0xbc41d48d2d08b2 0x35b44408873081e) (w 0x77c01a875500de 0x14dc46f81dd03c2 0xdd41a943a382de 0xe8c4e386ed85ea))))) (q (q (q (q (w 0x76c3908c2f0342 0x2d8c0ee81e103be 0x5bc2018537176e 0x116c24a41a19b0a) (w 0x120a1d1c5370b4a 0x2dac0ef8ba90342 0x2cd461b88ff0e42 0x1e4447e8b6d120a)) (q (w 0x1dec3e341a18faa 0x308404a8b470bf6 0x116e5db8b8311be 0x293c1cfc2f5073e) (w 0x120e30c87211516 0x8347218ce31a49 0xea436545a59866 0xe8c24a881b08b2))) (q (q (w 0x205c4408893081e 0x14dc01b816f00de 0x139443a88908747 0x2d043758459092a) (w 0x14dc2d083a30536 0x164c0a488be8747 0x24446108c2b0a1a 0x338c530440f9766)) (q (w 0x2edc5c18b63081e 0xd741b384830ba6 0x233c46e83a2881f 0x30dc6c285a51192) (w 0x120c20788d7123a 0x1c8465b84b50ba6 0x2a2a1d1c36706ba 0x317c7218d2519c6)))) (q (q (q (w 0x1fe448f820d194a 0x27c2207c7210f5e 0x18641d189c7073e 0xd9c1ae8721081e) (w 0x18646bc8d4a873f 0x76c6368d4a8747 0x293c50083a30ff2 0xd9c1b8839f0fae)) (q (w 0x68665b84b50342 0x9d42868149122d 0x30ac61b89c51b0a 0x2db47218bb31842) (w 0x23f45db8b83166a 0x4ba1cfc8ff120a 0x288a097c45b0f06 0x30dc24785a11756))) (q (q (w 0x1e441ae812f11ae 0x24e43908a2f073e 0xe8e3ea8619137e 0x5242988d231a21) (w 0x30ac5a3850d04ea 0x32947498e431766 0x247446f8b83123e 0x1f5c50e440f8f5e)) (q (w 0x317c61b840f145e 0x26fc1d187af123e 0x174c39081a11272 0x2a0a041c0830d7a) (w 0x20e04181a18fc2 0x1a1c1a385ab1be1 0x1be433b43a383c2 0x125434344598902)))))) (q (q (q (q (q (w 0x2a12003c00703ba 0x27ba041c0830fc2 0x31ac0da41dd84fa 0xf6c63441b588ea) (w 0x120e278852488b7 0x18922d2c7e114f9 0x337434180350a6e 0x2cd44e287ad02de)) (q (w 0x196447e8b6d120a 0x1b2e2e68a008b57 0x1bae3f08a4f12e6 0x1c69d89530fd9) (w 0x201c405847b1122 0x70c22d867b163e 0x2d8c4828b351706 0x23fc5db84591222))) (q (q (w 0xd434340078cb2 0x24a473a4037806e 0x1d565c18bb70df2 0x13c43b6c6090a49) (w 0x97403247c78dfa 0xe8c3758a7e8faf 0xdc47e8b110ba6 0x1f8432c8905166a)) (q (w 0x1bae4328a4e8747 0xe8c1b3837114fe 0x16ac5ce85c10fc2 0x241459a89c50ba6) (w 0x273a1d1c8fd16da 0xe8c2d247f58fc2 0x20662e68a128747 0x337240dc5110ced)))) (q (q (q (w 0xe8a0efc1df0e52 0x1bac82843a38fea 0xd9c1b887e114fa 0xe8e1d187910dd7) (w 0x12740798cbd0d5d 0x16045d585b70942 0x2206336892a90cb 0x127479c898520dd)) (q (w 0x222e1ba82f50942 0x1d9443248919756 0x21965dc80f51eda 0x28722d5c5ab0f61) (w 0x170451148cf8fc2 0xe8e1d188ce9223 0x245e37e80290f8d 0x1ec414a829f0425))) (q (q (w 0xe8c0d04213852e 0xf0c09987d6852b 0x389417b8297878a 0x1c6188a370747) (w 0x245c25a859b10ca 0x241459a80370ad2 0x1ecc2018bd10cb2 0x2a2c82888fd16da)) (q (w 0x1fd42d287910fc2 0x1e04186bd052a 0x275c041c5c113b5 0x17043f08a7e852b) (w 0x1bac00386290b4a 0x1af63028dd0800f 0x1ea2003c007119d 0x1a0a375c78b0016))))) (q (q (q (q (w 0x44446452b8a56 0x6843ea80068faf 0x104417e8296800f 0x19b427c889e90cb) (w 0x227e12d8b98911b 0x233e21184210b51 0x1e62003c0070b2d 0xc0c6814929860a)) (q (w 0x98c008492b8cde 0x1e6447383cb0c7e 0xba49cc13b060a 0x25a420787af18c2) (w 0x2b3c56b872113da 0x9740e7828e805f 0x79654881e492a7 0x254e1f482d112a5))) (q (q (w 0x33923e3c5670f8d 0x41824f7cb9512e6 0x240a2f3c77f0bce 0x3ac40324b958b92) (w 0x119409e4b9985ee 0xb2633684f90592 0x11965cc84f10db9 0x2e6635780e70b6d)) (q (w 0x306e33684f91235 0x1acc5edcbdb03c9 0x96c1474c61800e 0x1de436b4c698392) (w 0x12ec4034c6b84ae 0x338e03d84fc9933 0x27da681c9d7117d 0x72c6d985bb020e)))) (q (q (q (w 0x1584042838f0606 0x1604814814b12e6 0x79467287e106fe 0x35ba042c6b30f22) (w 0x52e00386b30fc2 0x97445d8c6911c9 0x1bfe37f89528ac3 0xb442b083e31511)) (q (w 0x1b5a2b0c2c9000e 0x1dfc47282650ec6 0xb241bf8ef11662 0x52c30c87650ac2) (w 0x2a6c5d88b4a8593 0xb2400386b30c32 0xa7c61942c98296 0x5bc46488c516aa))) (w 0x3e945d98e890a6e 0x27b44d7847f164e 0x2b5c3908ae30dd2 0x561959e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,74962293196215708548399231),(4,15089733908562725355524),(5,139101912670389),(6,7932955736791659724959),(7,7121298996997744017558),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,1387139475112747028),(16,145140366901257),(20,129758010237125),(21,7748194932568920649095976520384518),(22,1121530463137497257),(23,614088990132070371943286292570),(27,196819494387719),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,1121523314097201315),(35,11275534473),(36,13423018121),(37,76776087785508279439130748),(44,15089778950057228369924),(45,130306960498860),(46,837759151493054619),(50,13691617436),(55,14942214005766452543494),(56,71335294344912241560207555),(57,7646782895129759473395760938139652),(58,1099002567986733237),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,117655865040913),(66,511825890805598445500760955576677494497401),(68,158331889238044),(71,117269973957713831009583108),(72,94569275646117),(73,131954281685163),(74,940942033257674580739329335403),(76,9408897926320587399322),(83,124824616366432827151122451),(89,1004420378809008279),(90,9298023808193998921884),(91,2089281327771555914135819929124868),(95,1080956278068961333),(98,93091900048575592447320089),(101,10182981046451145187346),(105,85772108734610),(106,98966516703378),(111,16712073328),(112,10256777031044749778962),(120,968380583385489559),(123,819742003801809042),(124,963857191877664914),(125,106115422822484),(126,210564866211900),(127,963870386419851410),(129,1711436585125978189),(143,15121510078609214046209153087049875460),(147,7018411948854286449054533474811925),(151,1032509096227498427315477397611),(158,67103463590368790980288686),(161,9372022455321329320094),(165,74962293196215708548063353),(167,851282596168188059),(169,6789212551180748734600),(170,864795043109781656),(173,1080992568865448047),(176,210015244001311),(177,71335294344912241560273103),(178,1040437629345521833),(181,1711496514147164252),(184,125731753507048062728749078),(190,1541591888941272553707278082113540),(195,1369155862660481064),(198,999920077515530399),(201,13208364209366475989071),(203,571996610686834115616328450210),(205,1603350194001715241),(208,16175120486),(211,1342130966160039973),(216,12080996517),(218,13135131245652913725538),(221,1080956277935153192),(227,10773132750418941878306),(232,98967523492005),(233,94569275629730),(234,98967322140834),(235,98967590576290),(236,98967590600869),(238,11476992165),(239,1612358492499599401),(241,1612349146650828835),(242,14362935417),(243,10846928735012546469922),(244,10847144907794660253730),(245,2039815),(256,819750800968704162),(257,1035923583082487970),(258,986399931912011934),(259,1035927981531652258),(261,69827377897575),(265,115463336817676664395079716),(277,8597038522895112151190),(284,1040455772025528495),(295,37726237701609613682603340368872850858710633857028),(310,12765570287955625025562),(312,1342132618984276011),(330,14362288145),(331,71032472495102539003814066),(332,126457259958374),(334,2039892),(336,136355146301539),(348,17114513529),(352,1369121227842879528),(353,1085495069048692899),(355,819721658272522281),(356,614091105937199577572943323231),(362,864788446912536744),(363,1080961229026328744),(364,117660630065225),(365,589329282504779927391449628818),(366,1032508189385676827657417613415),(377,1338782651207984607975840436764676),(394,4416032162577047661415277819287355162227769348),(404,846777897163456660),(409,118210520588467),(416,1058450378654703779),(445,73751411796522343066730642),(447,14832853164),(453,5050909321196418182810300444950690),(455,1116998272919437369),(458,122060219670551),(463,7647037911382757965479262369742852),(465,8670956115124821647541),(467,7768472397364624291697602515845179),(471,6369414459848786694579663816376346),(475,138554169589859),(477,14094393464880412745822),(478,1878054926186668087),(479,8781636581767243186374),(487,968380035038912660),(488,869295343665315976),(498,112163139592379),(499,71335294344894647226482863),(504,139101912670395),(508,73752260351253334273065112),(515,117659019452456),(519,38217881054354254337539384932663689220),(535,7637816842660053696670),(536,1144019871287689398),(537,131957302050973),(543,1135006073419169829),(544,102266796671027),(545,9408897943914786971846),(549,999920077515530429),(550,1080995314088116392),(551,8560226109437932544153),(556,1603350193397997645),(557,1711436583582212125),(558,70126220951341722899071142),(560,126034132625999394608021571),(562,584378731273516561667997401258),(571,195717969240100),(577,71335294317890093301997764),(579,864791195288543289),(580,8707732500335073534116),(581,13691822274),(582,13691846853),(586,12027664488512367419458),(587,136355884990589),(588,12027736550504854519879),(599,963883583378350274),(600,1035941177416278210),(601,1035945575865442498),(603,229253677752355),(605,208915598319661),(609,98967321477157),(613,1116992771199557683),(661,13208364209366475874383),(663,210015244394575),(666,8892389116999288766630),(668,9408839380075791401135),(674,1049465171713040581),(683,1513254010252525640),(685,586854307718535750471763902618),(688,41875712484232011916934350057838911561),(690,8781690634857772048547),(693,1080978823360118984),(702,14647124667723489001476),(703,1040456323392266441),(712,881506398395621404264207106084),(714,1040455772025512107),(715,16644972664),(721,9408686257138100986026),(722,1974356),(724,1117005968963780728),(725,63478283581623653654184166809597026320),(739,23204148713232390818313731837324182030141212614814),(744,1720444883556851791),(755,71335294322393693130547373),(775,4464607518425329623081),(776,14832672962),(777,16980353196),(786,2454406797853283582677597009608710),(795,5152326321277065131352594903883922),(796,140203705950367),(797,13135135721761327120452),(800,1040444774828761246),(817,1711436583985127484),(818,529900603504439915668638515355),(836,73751411787513494880067732),(841,70428452388231532109947030),(855,999917327796682898),(856,1144019870682701883),(862,1711436583582261277),(865,1148521271623344298),(866,11437233557518980341782),(869,105563317805141),(873,14057472925446804701252),(876,8781690634858913194150),(883,13577312605488443662409),(885,1139540462862434485),(886,869299193969549478),(891,14462675240287337824262),(895,8892389092256921264297),(896,139104127639708),(899,138554573168874),(900,7637875394953573073032),(913,1630372891680661546),(914,1080961228892078247),(917,63473212942080005790860637184259653638),(919,115763945468106458602471492),(924,14020606488585574522972),(932,1144046262788374758),(933,112161730027669),(938,229256563843149),(947,14499438098204019703812),(948,73752002137368698985742489),(949,122610244935854),(950,8707849605472270762180),(955,231453774987314),(972,8191340761511590510739),(978,7416419872882147139734),(986,14093884491595489140783),(988,9372026984762365960366),(990,74962256307206961366515768),(991,1725010611564159036),(995,1085496717511073988),(997,67103500542408131601719468),(1001,8191345281054673428652),(1003,927837192025522216),(1010,14351864145614343290884),(1011,846779546229620799),(1012,4686036006805235810396),(1013,1769969080590188548),(1014,14647012050793696116740),(1015,990912328102273171),(1016,14942159955973048942596),(1017,14794631044877875544068),(1018,1974289),(1019,4612194985665668808784),(1020,572015983461122086),(1021,19932323896),(1022,3514697),(1023,3547433),(1024,1085496718383702214),(1026,72544220132995625156960456),(1027,14315015698961427202052),(1028,71335294313361752313847966),(1029,14610163604140780027908),(1030,14794640053176776130566),(1031,14942204997467551956996),(1032,128149162370373057381564435),(1033,14351918195407746891782),(1034,1582216129875072045039775274549252),(1035,14610172612439680614406),(1036,1134990677303566421),(1037,1603335349655412804),(1038,15089787958356128956422),(1039,3137883),(1040,7158066364011812626543),(1041,100065961246871),(1044,28317832031714857941190544562782150670487830790150),(1045,9003029041897000100023),(1046,3219739),(1049,3383643),(1051,3219749),(1052,1387207645035118597),(1053,14462490573459618586658),(1054,3252519),(1056,138665908974841367788668502024),(1057,3449129),(1058,71939646596776409353797790),(1059,544992184458739750),(1060,3186987),(1061,3219755),(1064,16644751512),(1066,8744680039376146169992),(1068,3350833),(1069,3416379),(1070,3416411),(1071,1711436585461260333),(1072,855787295844245674),(1073,3449141),(1074,71032472495104188271255735),(1075,77077212341207866380173498),(1076,12080865429),(1078,9298082356639026282652),(1080,3383611),(1081,229254751731762),(1082,3219787),(1083,574474002033287802400930152614),(1084,3219773),(1085,188185324230183448801647394820),(1087,193137688850243785514731831302),(1088,8670956118423893475523),(1089,7121298999197572677802),(1090,3219805),(1091,3318091),(1093,64987179291726390381420702),(1094,71032472544653130893656259),(1095,3252549),(1096,549711574064338024337889468574),(1097,3252551),(1099,999920077515530393),(1100,3187019),(1101,927843789497942074),(1103,71335294173754012357468323),(1106,59152836520664360950450671564995395588),(1107,4686036005156035461182),(1109,188421),(1110,3449173),(1111,3383639),(1112,8523323606392395554974),(1113,13577312605488510902349),(1114,5152326321881675633144492010799299),(1115,927837191354384408),(1117,986391685037899923),(1118,900826588974825544),(1119,230284051237417362433687814148),(1121,1053948976305422442),(1122,235235811468354868127023104006),(1123,927846539149631651),(1125,128650444644436),(1126,1139515171880214682),(1127,9150512907099087233144),(1130,11437733457627709849622),(1132,1663173),(1133,128656686538949),(1134,3383659),(1135,3416427),(1137,3481963),(1139,1058466323385409690),(1143,131404995747998),(1144,819753549076562071),(1145,227055728476210),(1146,71939794188723605458084010),(1147,869298094726373530),(1148,873798394140835894),(1149,106665514123410),(1152,869295345343127705),(1153,106663500726356),(1155,9002880405514828939417),(1156,963876983758012502),(1157,72846340961481333518287016),(1159,9187383865151929393302),(1160,963862687354888232),(1163,8892389117548239126733),(1164,231452701007907),(1165,1071985919098699949),(1169,1878060973500547109),(1170,486442641329258546),(1171,869295345141883030),(1172,999919526551707795),(1173,1071985916682657955),(1175,1062978718233108643),(1176,14021128846211247677481),(1177,1121530463137636536),(1179,1071985919434211494),(1180,8670956121172135600275),(1181,73751264213560905136619668),(1182,23204014903317512612516392423234927468730744291474),(1183,1139513522209980564),(1185,1878054926387961875),(1187,115463853326510728799469599),(1189,345766766418777594156586245780629360230559),(1191,762626076966171254961583095862),(1195,7121298999747529801881),(1197,76171182144862937689981130),(1199,8781690634857503539346),(1201,623996742056138889707432247420),(1203,7121298999747462693017),(1205,1035932928931324066),(1207,1058466873409683663),(1209,120410953146521),(1211,4686036005154961473596),(1212,11363640238757300838436),(1214,37782916629923850497703956),(1216,15532644931812305838116),(1218,968378385838825619),(1220,1080993118420090992),(1222,4169446090902021226537),(1224,24764162104),(1226,13423149193),(1228,73751411801025943231070356),(1230,9002956967258451517603),(1232,1071984270166769859),(1234,8744625990132565426349),(1236,1040455772024987687),(1238,1058450378587398298),(1240,1099007515789009059),(1242,108208232837426736717086790),(1244,1720444882952609847),(1246,1085496718316462281),(1248,8117553791813754970268),(1250,1720571878760570927),(1252,195720317820963),(1254,11437233557519181594646),(1256,7010591510958326489251),(1258,567607272791266720585911492469111528669188),(1260,1148538315932745878),(1262,8781713157805590405283),(1264,886427939687426135477235540066),(1266,1720444883556614191),(1269,1139540462862295221),(1271,13872937949958900187257),(1273,1711436585125765173),(1278,819738703185780789),(1283,9002857885317668872356),(1305,6715425557287482589209),(1352,117661166936149),(1381,918840439406518426),(1396,864791196093849657),(1397,604172774547402601065673072697),(1398,8560329690579088072873),(1399,968389381894627481),(1400,8560329705973257412771),(1401,1040435979809480854),(1402,6752269527285920612488),(1403,8707723493685574607012),(1404,17114792056),(1405,3121509),(1406,563016481458847800),(1407,14462598659850004201478),(1408,1582191371073917402547305542893572),(1409,131957099831405),(1410,68312389428000567644946627),(1411,1040453574143393993),(1412,1720444884026351671),(1413,869299194237984922),(1414,9408897944465281007823),(1415,188181697009966716149051817988),(1416,3383607),(1417,4464575970687882510377),(1418,1724175665335251888982071854546948),(1419,7896134300739042222165),(1420,1062978719374139562),(1421,4464621033075992297528),(1422,4612194985665668710460),(1423,14499483139698522718212),(1424,8781708649255677542556),(1425,70730351788226115544768659),(1426,594283158614169680468738654371),(1428,855786745484386458),(1429,1099007517198532786),(1430,6863008542919232012345),(1431,7121289991998116454554),(1432,999920078253678739),(1433,210021687222382),(1434,3481959),(1435,100063678898230),(1436,3088741),(1437,8191345281054270775475),(1438,8744747603266966757530),(1439,130305752391836),(1440,1630363545428901930),(1441,195720318378052),(1442,3121515),(1443,1630371791967707210),(1444,1121520566123536562),(1446,1630365194897940522),(1447,1071985917487964323),(1448,195720318345252),(1449,1603335349118509092),(1450,3383655),(1451,1144006672784990245),(1452,75264635106376885273411731),(1453,8191322758108935299219),(1454,8523413693780588830886),(1455,4685954936513512489010),(1456,3088681),(1457,23891599365),(1458,810731503931039785),(1459,93090424327065194845323289),(1460,11585118262331840045098),(1461,544996034964029478),(1462,3383679),(1463,207266465562718),(1464,819754096348790841),(1465,136904768397481),(1466,3416405),(1467,4464364296557258113044),(1468,7379517383580169338937),(1469,869299193969549462),(1470,1030031100196445177233518551090),(1471,1148524020402397338),(1472,118211594150038),(1473,3416445),(1474,70126184003807081819349128),(1475,8523395679382683541654),(1476,196271215050844),(1477,3481897),(1478,968380035307593881),(1479,1724940787072729136),(1480,869297544769233046),(1481,900819993112813625),(1482,873787397950611529),(1483,1720444884227965007),(1484,8191322758108666937497),(1485,1603350194404778020),(1486,210015244378174),(1487,6789226075724801400982),(1488,136902688022697),(1489,1085495067035615368),(1490,8191340772507713486999),(1491,4464391319804625436694),(1492,572023680512278584),(1493,122060489285830),(1494,3449209),(1495,1040453574143320214),(1496,8486502193434623279290),(1498,4686017992406457630776),(1499,3416421),(1500,14698602646),(1501,3416373),(1502,37782916625420250870333460),(1503,113262516822174),(1504,8781695141208057897161),(1505,8781695141208057634985),(1506,1612358493171146790),(1507,196819494158374),(1508,196819964190790),(1509,1612358493171146822),(1510,14056689230934203318292),(1511,1058448178758901927),(1512,1720444883556876367),(1513,983045),(1514,8080529691030267969683),(1515,208915598811228),(1516,23892639749),(1517,1035948324241752185),(1518,38387564223372725196677199),(1519,11585118262331840045082),(1520,9002880405515030405284),(1521,93091900048575593386844185),(1522,208915598811196),(1523,131955757621360),(1524,109411956125732189210689610),(1525,136904768397465),(1526,3137917),(1527,873798943896707223),(1528,1711436585461702716),(1529,27918278712),(1530,138551887888505),(1531,14362288133),(1532,1004403882242261128),(1533,8523224525002509672598),(1534,1071983720075411495),(1535,1076430138050854968),(1536,999917328669417622),(1537,118211393167510),(1538,70124486727690471777525896),(1539,9334921797192333541524),(1540,117270416607518954876960772),(1541,869287647083937928),(1542,115461271264297046370148446),(1543,8781695141208057569443),(1544,106663500767381),(1545,9298154426878924521628),(1546,70126220762173494508462216),(1547,1080990367292055663),(1548,38388006954229444257472567),(1549,1071985918628880557),(1550,3137899),(1551,93090424327064095132295193),(1552,208915598762076),(1553,1657393389933281360),(1554,13135135722857952739382),(1555,11437260579666835972118),(1556,13135225826743652696132),(1557,208915598762044),(1558,9002839869819446394901),(1559,195720251088973),(1560,14094177265709348806750),(1562,8634067138824306417818),(1563,1612358492768493638),(1564,210563725279268),(1565,115459278781731209726378008),(1566,195720318378020),(1567,544994935116857380),(1568,4685968450061442203684),(1569,1044962120432017571),(1570,8781690634857772146851),(1571,8080624266071344644251),(1572,1720444884228071518),(1573,1121530463204597913),(1574,15786225513309700026372409321471393796),(1575,195720250826797),(1576,936859236566106183),(1577,128658297348243),(1578,8523265061247782371497),(1579,12544457057050213105732),(1580,14094177265709348806766),(1581,968380035038912648),(1582,132507057873052),(1583,3449191),(1584,614091105863399084429694460025),(1585,1720444884227645487),(1586,3449143),(1587,93090424309049696622772249),(1589,9039976582587138564269),(1590,968374537346662553),(1591,71939757254703061325463722),(1592,855787295844262058),(1593,1612350796187099206),(1594,58337681405927365620793497),(1595,563016480049299512),(1596,563016481123303480),(1597,209465488818270),(1598,4686036005156035477596),(1599,210564866080828),(1600,855787295844245658),(1601,42207857228854686786719679103767298250),(1602,4612172461069388365874),(1603,38387564232380472663433271),(1604,1711436584052023349),(1605,107603770026730503929839684),(1606,995364245246713912),(1607,1711436585461702748),(1608,1724939137335443526),(1609,1603343596931948585),(1610,3481969),(1611,1040453574143393987),(1612,960756323050346804231322861572),(1613,210022760964158),(1614,8781695141208057520291),(1615,1148520721666203814),(1616,117653851766867),(1617,1720444883825385566),(1618,3449189),(1619,115461271048122061541998702),(1620,7221161813223830109583615036997700),(1621,1603343596327903268),(1622,109963646017594),(1623,1148531167496462499),(1624,11363464597822077575204),(1625,11437553315291949621286),(1626,968389381626019986),(1627,15705358435),(1628,62266800982128803282567318),(1629,8191322758108935610527),(1630,8781713157804248031390),(1631,999917328870662303),(1632,8670987650768714547362),(1633,8892402629447102578844),(1634,73751264213560904868102290),(1635,9371950397727291424942),(1636,581900130373797246123438792862),(1637,1720444882482815007),(1638,72846562340430663319314588),(1639,14094177263506634424379),(1640,11585127268431583174682),(1641,8523251547150365376681),(1642,881511234947454604767563907076),(1643,999917328870744259),(1644,9335124487216131555484),(1645,4612194985665668546608),(1646,196819964190758),(1647,119852606586963),(1648,131949784834132),(1649,8633995072433504403602),(1650,13423018105),(1651,981854544131186772),(1652,7416419872882147139732),(1653,120960239009887),(1654,905331286368460871),(1655,1071983718196175011),(1656,8560329699926614810820),(1657,8818561578617231671459),(1658,13577366650333441122352),(1659,905329639316201622),(1660,1080969472209035367),(1661,819747501359702073),(1662,1099002568590942386),(1663,6789163017631221293095),(1664,1148548761561784510),(1665,28110846098317549125206020),(1666,1022435323785953426),(1668,11437260581316170539046),(1669,819754099503210553),(1670,1693453527530406009),(1671,864790095776915513),(1672,12175256455500821782597),(1673,207264854720562),(1674,1724932538856071223),(1675,38387010757986372278476850),(1676,1878054926186668085),(1677,206716306628649),(1678,21103076649220553042591711637287256068),(1679,73751411801025943633731747),(1680,11437553315291949621270),(1683,616566079173800140566827647142),(1684,7932955736791659724953),(1687,999917328870596761),(1688,569483248557709473859642834972),(1689,1720444882952609823),(1690,1693459025088544889),(1691,970579147049783351204070875202),(1692,1080969476504428716),(1693,14351949740946371952644),(1694,1612398076529352807),(1695,13134590733973505613865),(1696,1657421977235603536),(1697,14093884491596361588791),(1698,230905831325756),(1699,128657827389637),(1700,1603340845535633449),(1701,14362869881),(1702,102266259726501),(1703,113261375971486),(1704,11363577187812761837597),(1705,1071986469458256035),(1706,128657222557782),(1707,1080992566315311215),(1708,115461271246282647860666462),(1709,1603340846676647972),(1710,1751954682080706564),(1711,1333096278779002897),(1712,69823399079013472785457310),(1713,1040449725517078678),(1714,196825936937063),(1715,571994494771393794046346641558),(1716,8523364151435908800665),(1717,102266125508775),(1718,14499523693536048365572),(1719,13423345785),(1720,9039976579837017530534),(1721,8892402627248079429833),(1722,544994935116832809),(1723,4169446102448839639090),(1724,999919528229396633),(1726,90069069184355891866329122),(1728,1720444882751512638),(1729,911215751445781187544700256296),(1731,15385025961370243866674),(1732,196271215050812),(1734,9187518994583979081924),(1735,1270064574820999191),(1736,109964048670807),(1737,208915598368813),(1739,628949711139081997844359790750),(1740,855785096552505507),(1741,1333096279584350215),(1742,8781690634857772146863),(1743,990912328639266975),(1744,115463853326510728799469615),(1745,12765570287405265166362),(1746,104575551798932480008347677),(1747,1099007515788984483),(1751,128655746277485),(1752,1720444884228071486),(1753,134705074331846),(1754,5111761503278835184085114667237570),(1755,131954818097264),(1756,14462634706242028232770),(1757,1711436585461309493),(1758,1720444883556819023),(1759,631421359645211193615417008303),(1760,1720444882751307807),(1761,71938207566063035659657382),(1762,990912328102043799),(1763,1148547113099509926),(1764,1711436583984922653),(1766,986406529988288662),(1767,1711436585461309485),(1770,136352864600151),(1771,71939609532131683140452521),(1772,1333096279584350225),(1773,1603343596932210761),(1774,1720444884227596335),(1775,1720444884227678255),(1776,202317723713553),(1777,14093884491596361850967),(1778,117658147291287),(1780,4685981960860928294960),(1781,1004420926081917090),(1782,1747441190875791432),(1783,14094366441079263076446),(1785,117661368910023),(1786,2039932),(1787,1896077572711030825),(1788,1135017065582354517),(1789,1062978720179380399),(1790,14056842373115293614154),(1791,1148544913472151727),(1792,3121467),(1793,1040455772025438319),(1795,1720444884026613847),(1797,7748648061243099940566988172492855),(1798,544997684500004920),(1799,1032561981787847661557481783300),(1800,23891640325),(1801,8781695141208057569449),(1802,8892371093252916822070),(1804,72241988511440084516347958),(1805,8781618567368733704390),(1806,136901614280841),(1807,7870515798429806254981881165643780),(1808,136904701288617),(1809,73753219672018809186042020),(1810,112162871140533),(1811,1062978718233223331),(1812,107212853936277),(1813,69520023853916902279889046),(1815,1630365194897940554),(1816,1139515171880214698),(1817,58337607614451320251367581),(1818,14905212431228647825442),(1819,1582161660513195954890786157494278),(1820,64684320570944889677881480),(1821,15235383493),(1822,106663500800151),(1823,1711436585126027349),(1824,563012082405703748),(1825,195721459228708),(1828,73751264213560904868102295),(1829,1058467972988494019),(1830,1657386792527847503),(1831,1878133001713328188),(1832,64987548177061670326337688),(1833,1711436585461571669),(1834,113262583988382),(1835,1035941175671111782),(1836,999917328870596767),(1837,131405465313438),(1838,70125113957525223174865049),(1839,604173076778852997825073225881),(1840,1044945627757691016),(1841,70126184003805981972119688),(1842,945858734049547451274579796062),(1843,1103503968926556361),(1844,1148552609583980745),(1845,8855513644349823500479),(1846,9298023808193998979221),(1847,9039976582034362949807),(1848,7010591510958326538409),(1849,999917328870400153),(1850,195720318345284),(1851,113261375897751),(1852,102265051635863),(1853,1080966173539803194),(1854,131954281259117),(1855,67103463608383188885553298),(1856,837768498012176421),(1857,1103508917198708937),(1858,1053963822665654466),(1861,16711581748),(1862,16712114228),(1866,810731501515251764),(1867,70126220762172394527023240),(1868,8855247873140889280564),(1869,873787398823288983),(1870,11437553315291882373142),(1871,1657439569421647980),(1872,1103503969194582170),(1873,8670956118424228823199),(1874,900818889641467956),(1875,963869284424654900),(1876,810731503931269172),(1877,7674750867053080813721),(1878,999917328870793417),(1879,134704604430431),(1881,9039890987802718191773),(1882,1103508917198708943),(1883,1148544913472209071),(1884,7896107292886314451095),(1886,7932955736241568268435),(1887,9187550532427431878822),(1888,860289794953273506),(1889,9372081032906099441784),(1890,71335294344902343740719266),(1891,1076460377775333538),(1892,574474001000288147571924598946),(1893,1067454278904684692),(1894,7932955736241568293017),(1895,4685796232327844858647966997840024),(1896,103915929772194),(1897,8781695141206715383966),(1898,1085494517682479270),(1899,74055377407511161772409019),(1900,2089298664070889265111775794298884),(1901,269893900405549592242462785540),(1903,1071986469458690245),(1906,7121285486749557342374),(1907,145655974592827369775372087065332959723524),(1908,1058459173606678686),(1909,864791194214801465),(1910,990912327766728851),(1911,8781708641010212880551),(1912,71032583247640519694049452),(1913,130305349746844),(1914,112163139592373),(1916,104576695492558151838416922),(1917,7933005280234777591958),(1918,64987179264699844814872729),(1919,8523224525002509721750),(1920,604176401509337894539754832025),(1921,869295893421146260),(1922,869287647083937940),(1923,72846562344937562890952873),(1924,56826302738952798155849876),(1925,465521072037501322492722258073),(1927,1148549312122437783),(1928,8781690628810659405990),(1929,1080961229026295973),(1930,71939646596776409353871518),(1931,4949363559935925738530310989193362),(1932,127008827957394),(1934,5111761498442061877362437710626988),(1935,855784546662473897),(1936,594281343638898662748470952072),(1937,8560226109437932535960),(1938,571995401465880107155968999574),(1939,1040432131384615062),(1940,963883581633183830),(1941,77077544364569200577241246),(1942,8523364145386782736542),(1943,1040435979809628329),(1944,1085498917339250839),(1945,1076489519061254295),(1946,120410684907682),(1947,8523364145388058042551),(1948,927847638929694901),(1949,999917328065290387),(1950,131406606360739),(1952,4706091024656767464244714648445094),(1954,8781690634858913095846),(1955,72241878051680066983215262),(1957,71939609631197679930499218),(1958,9408915964910835785879),(1959,1040449724778561682),(1960,9408663734191356371091),(1961,58337459986447837458366600),(1962,8523301092793580413097),(1963,7010591510958125162646),(1964,940910601334190783687191593080),(1965,106664910282911),(1966,4612172441275964235802),(1967,94905288791508336031121434),(1968,860287595661549730),(1969,968387181260513431),(1970,6936804533563641110676),(1971,1022418282630906004),(1973,1860040527677186067),(1975,72846303896839356083912840),(1976,1144036915328434302),(1977,9371765743541136859193),(1978,9298194960917522522197),(1979,117659959255191),(1980,9371810785588482990238),(1981,842270998262964375),(1982,8080529691030267969695),(1984,139648178307193),(1986,1099005316765728931),(1987,13135162773048992120900),(1990,604171565363310550058253123730),(1993,102265185853589),(1995,76170960522688434302558316),(1996,74962256307203669542961260),(2007,8597182655677521797317),(2008,9408830389920309264538),(2009,73751596254954231975674004),(2010,73751596286482178951757988),(2011,131955757547603),(2012,1612349146919657510),(2013,13135216819544397938756),(2015,628946084214071732561583390922),(2016,999920077515235483),(2017,64684652621357510332457096),(2018,837756402512601234),(2019,8855274894738653503546),(2020,1148531167496429731),(2022,990912328102305951),(2023,76775940211555689762717816),(2024,1121524415488213170),(2025,1062978719843868847),(2026,8523364151433291284626),(2028,990912328102273183),(2030,9297996782744386895935),(2031,1144036915596476537),(2032,138554573144173),(2033,9334921797192467783828),(2034,9002857884217955876921),(2036,1693459025222631545),(2037,8855274923878597517424),(2038,1135039060378640487),(2041,1135024767264325753),(2042,15637995717),(2043,1135019818925662394),(2045,15638077637),(2048,122608030015637),(2049,128656283213930),(2050,138552827412601),(2051,67103500542399335240056991),(2052,1711499815500619836),(2054,120410684645538),(2055,460569311917199240846988468360),(2056,1724948483452756038),(2058,1135039062929309823),(2059,777501304935034428973220593690),(2060,73752002137368698985676948),(2061,628946084140266739667870007454),(2063,14094393462681389490270),(2064,13873095594086592053374),(2065,968389381894348947),(2066,14094393464882962882654),(2067,1616862092395864126),(2068,120960977658058),(2069,138555109851260),(2070,128657222738026),(2071,8855256880340144021558),(2074,927842140230459543),(2075,1144028117624897718),(2076,120410953269343),(2077,864790092890742843),(2078,63475763726756775992746132),(2081,9002835366218879410324),(2082,864793395117137981),(2085,968389381626175667),(2087,73753145984136000673587359),(2089,113262516879511),(2090,628946084324752197003370913966),(2091,17047625854),(2092,140202431144134),(2094,9003029039697641357499),(2096,8707921672961711890605),(2100,819724956807454779),(2101,7121258451955640090760),(2102,8523251547150365376687),(2103,510089936098419493731738828946),(2104,986394981894971547),(2105,9372026984762097385631),(2106,6247576424156337638436999453360148),(2107,4766925864395369621936667918368914),(2108,544759813648946585956085104786),(2109,1062978719843958959),(2110,117660227412026),(2112,8855301945476361740347),(2113,76776087785532469634416786),(2115,1035945575462150246),(2119,126458199482470),(2120,4259929638372363518329334689455885696635027460),(2121,16644751552),(2123,128655746375789),(2127,628946084140266739667064602770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475526 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8e6278afb0975 0x2a6c16485611555 0x1c35985d30296 0x100c3e383a28297) (w 0x2edc5b681b50f66 0xb2632c88ff11fa 0xb240f286290109 0x1c37f814b0d66)) (q (w 0x21600386b30532 0x3182164c567122d 0xbf45284085810a 0x204c1f2840d052e) (w 0x12ec22d880714f6 0x264c4a68b830eaa 0x79214bc40313a6 0xa5c51c43a393de))) (q (q (w 0x3ec53e4297951e 0x2f443d982970b92 0x23f459a8b6d138a 0xb241d188ff120a) (w 0x2f6c3598bf50d66 0x1c35980850532 0x2742042c5970296 0x1c84801429785fe)) (q (w 0xb7480142c98f5e 0xa642c082c9123a 0x52c00386b317ea 0x103c80842c9810a) (w 0x2a5c16ec7210f5e 0xb721d1c94d13a6 0x171455a895513b6 0xb247f990870746)))) (q (q (q (w 0x1c359814b010a 0xbc57140078ba6 0x174c0a58085000e 0x17244eb40078faa) (w 0xe1c0e7823c805f 0x52e00b80d2810b 0x2edc5dd859110e5 0xb7646e88c88593)) (q (w 0xe8e2f88c470be9 0xf12207c2e311e5 0x3acc0998561855e 0xc0c1e445678efa) (w 0x2a7c2e48aae8b23 0x1e0038a8c8b2f 0x21cc17882ef0fc9 0x119237fc47b0b1a))) (q (q (w 0x11960e981ad0356 0x1f92003c7e1000d 0x2aea3b2cd3b1ed6 0x2ab23e3cab70416) (w 0x420a472caa90416 0x72c1bf87cb1662 0x41dc82a4917839e 0x5c337892f1aa6)) (q (w 0x22348258b991c46 0x412a497c1cf0b02 0x17043e3495399ae 0x27be00387e293a3) (w 0x6da4fbc9d111c9 0x72c53981db04ca 0x304469083471312 0x302c08d8a5d01ce))))) (q (q (q (q (w 0xe1c0ca80451dfa 0x2c9e2e68a0e956b 0x171a55ac16d156a 0x33222e3cb4f09ee) (w 0x3f1474e88e703b6 0x26240e585c714e6 0x46c52e80e71822 0x6540228efd1816)) (q (w 0x224452e4b4b870e 0x2ad45a58a0f06d2 0x2234462815f02da 0x174c2cd858112a6) (w 0x274430c89ab13d2 0x82c38887270f5a 0x23f45b685aa9123 0x27461b18c268b57))) (q (q (w 0xbf420887991311 0x29cc4e88a5d1056 0x5a40b687c717be 0x1e3452286250b82) (w 0x16ac39387ad1122 0x2c4456a81b5138a 0x2edc42d8b3516da 0x23fc48288fd073e)) (q (w 0x3b0c35b86b90ba6 0x25944f4865913de 0x1c472820b1356 0x3ebc446439f8c32) (w 0xf5c4ea45ab8b02 0x29cc6c98cd105d2 0x171c5c1885b0eaa 0x2d2c0cc81cb10d6)))) (q (q (q (w 0x18940b485ab1822 0x56c39387291312 0x27a432c85d30e22 0x3ac06b89ab12ca) (w 0x18644a98c0b01ce 0x29741b18a450b02 0x65408d8be712e6 0x283c3c8835d008a)) (q (w 0x189610588e50b9a 0x2d543d8833b19b9 0x1f2c6cb433b96da 0xb3c165852706fe) (w 0x102c1f08451118a 0x1ec4653840302de 0x18644d589e90ba6 0x33cc654472994ba))) (q (q (w 0x2d2c2c5855d0396 0x22343bb84d31822 0x2b5419c848f1312 0x317c0978cdd0d06) (w 0x247c48e812f98ca 0xcec46481b50e52 0xd8c52289530c4a 0x297406b80eb01ce)) (q (w 0x1144b98c0b0236 0xd742c08a0f032a 0x1e442e08be70b9a 0x1adc35c8619073e) (w 0x82c32c89ef1d86 0x420a1cfc00711ca 0xfa312c92b1272 0x39945d58985052e)))))) (q (q (q (q (q (w 0x1604314888d0c4a 0x189473247298e22 0x1604394888d06fa 0x1ecc388840313ee) (w 0x2db40da87af204a 0x196447f88fd176e 0x171c48f8e648e53 0x30445a581cb18ca)) (q (w 0x1c440ad89890b56 0x39c07580d712e6 0x1e662c0862912a6 0x247c48e81b5025d) (w 0x1e6419d87af1192 0x39c1b18a4512a6 0x46452e80d701d6 0x65402289730236))) (q (q (w 0xd742c08629141e 0x1ca43c88be70b9a 0x1adc35c88e5073e 0x19644f780071d86) (w 0xaec042412f8416 0x15442b1875f00ca 0x11408d84d301a2 0x2da19dc387032a)) (q (w 0x68c71b40b79286 0x2dc3d88873053e 0x1f1c2b786230926 0x2f1424785372072) (w 0x23f459a8b6d1796 0x1ae410488ff120a 0x27c44d9896d0cb2 0x23940978adf0e2e)))) (q (q (q (w 0x7b47a940b7800e 0xfc48b8e770347 0x2eac53b84a1093a 0xcea0f6c5811612) (w 0x2f2c5e2848f03b6 0x329462f8c95036a 0x29240f6891f1242 0x298405480eb06c6)) (q (w 0x1144b9811b0232 0xd7450981ed832a 0x2dc3c890050b9a 0x3b0c35b86b911ca) (w 0x2b7c38b865913de 0x2de30c8007025e 0xa7e56f871716dd 0x2b7c38b865903d9))) (q (q (w 0x2ab20f6c62906ba 0x7b419dca130b9a 0x2dc14f8791200a 0x3b0c35b86b9025e) (w 0x3e4a05bc9ef000e 0x11408d84510826 0x282a097c2cb032a 0x395c552812f0b9a)) (q (w 0x25bc46285f302be 0x278c2e9815b0e3e 0x16042cd86191346 0x17ec4828c951c9a) (w 0x2e0c3d083cd0f3e 0x2b4456686ef11fe 0x142c62641ed870e 0x1d5c3d882731bba))))) (q (q (q (q (w 0x296214fc1490eb2 0x27442788a6f10ca 0x2904814816d13e6 0x1c7c3d681ed118a) (w 0x17ec1e6829f02b6 0x2c443cf87a11c9a 0x23f45c18c9516da 0x278c2e988ff120a)) (q (w 0x2b34377895d1346 0xdfa0b6c59b15a2 0x239c2f98e5720ee 0x72c33785c71cf2) (w 0x3442d585811822 0x11408d8119019e 0x56c2c08953032a 0x65408c80eb0e22))) (q (q (w 0x4bc72b41ed808a 0x23141f085271616 0x2c24201816f14de 0x278c2e98c630f62) (w 0x154432a412f9346 0x32543cf87570bf6 0x4bc48e89211706 0x46452c80eb03da)) (q (w 0x282c0ca804512e6 0x2b445668aa50b9a 0x2962097c59b0c32 0xdbc1b18a0b12e6) (w 0xd740978a41053f 0x2b34377816d0f22 0x3a7a097d08f15a2 0x17ec4908655192a)))) (q (q (q (w 0x6540f68c7d0f5e 0xe1c55285cd1416 0x5b63148ad1159a 0x1c4472584030c49) (w 0x37bc3d985fb14de 0x2db43cf89f30f5e 0x2b3447f88fd1706 0xa7c3c841ed95a2)) (q (w 0x18a40b68a4103da 0x2b34377812f211e 0x2dc35b8ec315a2 0x2de00386b913de) (w 0xcac32a84c51b65 0x1e843cf83cd0bf6 0x21ec37f8806825f 0x1e843cf82750c0a))) (q (q (w 0x2abc22c816d9706 0x26dc4b889f5060e 0x2e6c32c8c8b0dde 0x2b9c5698ae1176e) (w 0x22fa0f6c007016e 0xf6c185850d1b0e 0x7145c187a10f3e 0x174c0f68a4b053f)) (q (w 0x322c377897113ea 0x2b9c0038ae11736 0x2b4c32c88ff176e 0x158c780439f816e) (w 0x17ec0e783270caa 0x65408d879f025e 0x1d9c69b412f808a 0xce41768685178e))))))) (q (q (q (q (q (q (w 0x162c23d8777033e 0x244c6528c8b1736 0x26dc4b884b5025e 0x2b9c3778ad30cb2) (w 0x2af477e8a6315c2 0x7b44a988d706ba 0x3f7c2e08abd0b02 0x2a343c886b9155e)) (q (w 0x1adc76180b7073e 0x3b0c05b8f81000e 0xa7c5cd412f800e 0x27d42e98bb71916) (w 0x1bbc569865912e2 0x67e5258ae115ce 0xf0c228827b0e95 0x104417e88f70a02))) (q (q (w 0x29e41e683db117e 0x27cc25d87a10f3e 0x20ea0f6c97113ea 0x2f1c34187670e36) (w 0x1ddc2cf857b0af2 0x32945cd81bd0612 0x26dc4b881ed1226 0x235c1ae86ef0cb2)) (q (w 0x46c55e85c1033e 0x28540ca804512e6 0x292c810836f06c6 0x1e441ae8a8d025e) (w 0x82435b85d3073e 0x2b845698ec30d72 0x2de05b8ae7000e 0x2c497874b0d11)))) (q (q (q (w 0x17cc814878b09e2 0x160431489530c16 0x4cc59f412f871a 0x31642018e3113d6) (w 0x38bc47189210f62 0x67e0ad84db150a 0x40a44b9812f150e 0x1604314860b0be6)) (q (w 0x7b65938aa8825f 0x4c419881cb0d5d 0x1bac38187010e96 0x1e2c44684f10016) (w 0x254c30585f32052 0x331214fc5810c52 0x314c2378671035a 0x1e2c67e83771756))) (q (q (w 0x4bc0f6829f033e 0x182c2f9902911b2 0x1ae42c0862912a6 0x4be05b80070d6e) (w 0x1e9c0cfc5630905 0x33a20d6c60b0016 0xa7e1c680d10322 0x1c0401481ad0f51)) (q (w 0x423a0d6c60b0f16 0x2d542698be71a7a 0x19e403288c90ac6 0x40b2184c1b9039e) (w 0x136c48e88df1c5e 0x2a1c17b89c118b2 0xe7e0ad8a070656 0xe7c0e78ef30611))))) (q (q (q (q (w 0x182c3c587a90dc2 0x13a427684b28613 0xe7c3d38524873f 0x158c022860b09a6) (w 0xc2400585450016 0x11414f81ad196e 0x1adc35c8851071a 0x1f6405b812f000e)) (q (w 0x182c05b412f816e 0x1f640978a88835b 0x151c3a8412f816e 0x24c1628cd90dba) (w 0x78c3f640938e06 0x2d4418a867b08f6 0x28d45348a4d0cb2 0x3784667898b14de))) (q (q (w 0x325459a8b6d1072 0x241447e8bb71776 0x110404b879111fe 0x7241a98079071e) (w 0x1941f38fd304d6 0x336427887110ea2 0x1dec3be8c8302c6 0x1c043d48b190ef2)) (q (w 0x366471c40978372 0x1d4475186291e7a 0x1b743bd8ea10a8e 0x19bc02f87a90dae) (w 0x58e0c8811b029a 0x23ac3418ced0ead 0x2d444648bb716aa 0x1b8454186590e2e)))) (q (q (q (w 0x75c00d848b02c6 0x8d404b806100be 0x1140dc81b10446 0x4bc0d68a870d6e) (w 0x25e00386b9016e 0x24c14782571ca9 0x320c27880651296 0x1de43bd88b512de)) (q (w 0x24e38080290f52 0x3b5c73b8af5086d 0x24f20b1c0610ace 0x39dc0668c1104c2) (w 0x31620d8c1190236 0x23f45b68a830e2e 0x6c41ae83810f22 0x22d44b7894b02c6))) (q (q (w 0x1ea43bc877b0efa 0x64403080450052 0x6d44f040938126 0x1d5c2a886590e2e) (w 0x24145db8c95166a 0xe3a0b1c71711fe 0x6c63c88d4b12e6 0x1ae4022812f02c6)) (q (w 0x2a0c0b1c0070d6e 0x25c04981c98dc2 0x1c35b86b9150e 0x2a1a049c1ad016e) (w 0xe0462c4097800e 0x2db45e281db047a 0xa2448288fd166a 0x6c60d88717050a)))))) (q (q (q (q (q (w 0x1e4447e8b6d18b1 0x55c08d835d0702 0x1c5c0d883fd0322 0xa40cf83f11506) (w 0x1ae4022812f016e 0x1adc04b8093035a 0x2a2404b81c9000e 0x2a1c6d781628127)) (q (w 0x2a2454180070126 0x24e09d807a800f 0x1e05b87d9000d 0x27fa04bc25d1175) (w 0x134a097ca3506de 0x173453e41578c9a 0x28ea0cfca0102c7 0x1f640cf41ad9d52))) (q (q (w 0xb02003c007016e 0x2a220d8c8a910b2 0x1c05b81c98fb2 0x95e4438856800f) (w 0x2dc3ec80071519 0x33741498758800f 0x2de59a8c950e36 0x2e62130c7c9000d)) (q (w 0x39c01d42858c7a 0xb162c388808527 0x1c633684f900e1 0x1e2184d03b0f41) (w 0x32fa18ac4271256 0x172454e439f8c7a 0xff6707881687e3 0x1da237c5170bf1)))) (q (q (q (w 0x2aea241c4291252 0x2142259caad0b86 0x16dc26484ed8226 0x39e47c983bf0ca6) (w 0x2c342fc805f0ca2 0x1b6c3bf866f04ce 0x20403f86b70daa 0x98427b80070e82)) (q (w 0x39e47c984ec877f 0x2c342fc860d0ca6 0x13b603f84f70efe 0x151603085230745) (w 0x110c26484a109d9 0x15144ad86b70aba 0x1d04130807f077e 0x3ab21dfc00709ee))) (q (q (w 0x11462844438b02 0x40b4847885118e6 0x5ac4898c5f17ce 0x1c4c543416b8bf6) (w 0x13b646f8a850d8e 0x15162a18eab10a1 0x1fc7d88fc10745 0x40140b585450aba)) (q (w 0xefc38380290d72 0x1adc221855d0f9a 0x11420b5c00704c2 0x5ec3e043a3859e) (w 0x3edc1de8a5c877f 0xe1c0e58328877b 0x15167b185b68887 0x1e7a12bc2570581))))) (q (q (q (q (w 0x64441145679cfa 0x6462f986551cf2 0x15e647f8b830acd 0xe3c14281cb0479) (w 0x15e43c88fe906ba 0xaa421581910bf6 0x2efc73b84c9098a 0x22341cf85b720b2)) (q (w 0x1ae400385811f5e 0x293a142c2610d6e 0x5b453e457985d2 0x39d44f9850d139e) (w 0x29941de86ef1736 0xef62158e5482db 0x15ee0bb817f0231 0x5ac3e082851a95))) (q (q (w 0x5b2142c0070f9a 0x19645b18567006e 0x241459a8b83176e 0x9fc1ff403791fe) (w 0x359482c416d9642 0x371213fc905166a 0x6dc368825b06fe 0x3d4411a803b0cde)) (q (w 0x39547ad83530456 0x1a0c0ed848f058a 0x1c4432c8cdd036a 0x2cd413f80370e86) (w 0x1c4447f8905176e 0x3d40758fe8836b 0x8ae2c085b71cee 0x8d652985c114a9)))) (q (q (q (w 0x1eec0da822b1a95 0x98435c82850e86 0x6d600387cd02d6 0x9fe31c83bd0f81) (w 0x39ac3a6807d0cc9 0x17d401b878304fe 0x136c2fd90290be2 0x23fc5c184ed0e72)) (q (w 0xdfa01bccb71506 0x64411e838f039e 0x132426282a90856 0x41642db822b177e) (w 0xd740038581073e 0x1c3e68d4b0f22 0x2edc5cd8a868323 0x1a0c11e88d70372))) (q (q (w 0x352a115c48f0992 0xaac15a822b20b2 0x6443e087110e9a 0x1e441ae8cb71506) (w 0x1ae435b87cd006e 0x6d47f0800704c2 0x1f340b582611506 0x1c3e68a8b000e)) (q (w 0x5ae27b891a806f 0x41620c8c66117d1 0x1f43a641b58942 0x143440d422b80fe) (w 0x9fe01d85b684c3 0xde01b87c3000d 0x10ba142c42b0f81 0x319c50042c580fe)))))))) (q (q (q (q (q (q (q (w 0x2a221cfca7d146e 0x1f340034037806e 0x2e945dc4037806e 0xffe1af8a46877b) (w 0x2aea217d06914d1 0x2e0c04a44c99bf2 0x1f6c01b4095976e 0xbd479c906e8a1b)) (q (w 0x171e30680d48b57 0x1896543820b1519 0x3f1c53c46398fbe 0xdc28686388ccb) (w 0x18e637787f68a1b 0x143601b87c50a19 0xdc338c7df1515 0x11fc54f450d8a1a))) (q (q (w 0x24ea344caaf0d0b 0x144c2b546b79822 0x285237fc53d0da3 0x1c6e5578abd0b86) (w 0x284a394c5230e1d 0x132455644b38966 0x1d2e03f90728993 0x2b9a329c6530229)) (q (w 0x2a0a3a6cadf0e2e 0x143401b87518fbe 0x14343e880368a1b 0x29ec2e58a00806f) (w 0x1d7e1cc879a8a1b 0x2ae055814d01a5 0x1e6653f85c31401 0x18923ddc3611401)))) (q (q (q (w 0x1f7c54187db0f8a 0x1f2e4728aae8c4b 0x18963ef86251515 0x1b72162c2c50f81) (w 0x1ec240dd07b1a9a 0x16fc53d482b923a 0x1c2a41dca7f1073 0x1f4431248598a32)) (q (w 0x219604d83ae8c4b 0x16a440c3931cb9 0x16bc059405b851a 0x53e1dc814e8167) (w 0x3dc2443c5031a21 0xdd47f1488d8c66 0x22d63378ccc9123 0x38ca472c1ff1ac1))) (q (q (w 0x19ac62248e785ea 0x24be1718f5e922f 0xc52042c2cf0109 0x1e0c4a943158e86) (w 0x24f60ff8d669273 0x2d624a1c2e31779 0x18f4433494b8f12 0x254e00d8ec890cf)) (q (w 0x401a4b7c3791df9 0xbdc2ad49898306 0x270602f8e5e8ab7 0x36fa4eac2651649) (w 0x5e480747478e8e 0x18de3c0863693c3 0x33522d5c3750b55 0x3f6483c49e39c22))))) (q (q (q (q (w 0x229670888a493df 0x3af2473c3eb11cd 0x15c477c49f78602 0xfd61fa89c0940f) (w 0x18da3a3c42b0e8d 0x160c64b4637860a 0x2ad66e78e1e9383 0x2d421d3c6e5074d)) (q (w 0x113a56ac6f3038a 0x4c481444f8ad2 0x5400988bc95eb 0x5457a4b0d8022) (w 0x2fb44dc4af58022 0x2c963328a769633 0x3d5a593c6ef15c1 0xa9c1034b3f8702))) (q (q (w 0x345a5a5c2470486 0x40bc5304b5585d2 0x100c388892a96b3 0x1b7a5b1c7b30f5e) (w 0x98c18a866d09f2 0x13e409e43158e86 0x2e6e35a875e96df 0x1f43218b6f0905)) (q (w 0x262241c139135a 0x26618a83050276 0xf2a18ac4290905 0x6fc10d46438266) (w 0x8640188070042 0x9a20dfc2fd06a5 0x1ca459e48039652 0x1f2c5524b3d8e1e)))) (q (q (q (w 0x4c65784828f97 0x38c05c44838132 0xbb43f64bab819e 0x2ef65e687a29767) (w 0x12325e3cbbf06ad 0x3b45cf4bcd8a42 0x2cf61468b3c973f 0x912200c28d0801)) (q (w 0xa240ec4bdb8556 0x2fa68138c3683b3 0x2fd617e84211ce1 0x302e26a84691cc1) (w 0x309e2fc8e850be5 0x369a619cd4f1e41 0x3d473b4c378606 0x311e07385b8988b))) (q (q (w 0x9122b0c5610791 0xb361668c5183e6 0x3b41c28bc71a51 0x314e76883c2978f) (w 0x25844d389e71029 0x18402f870e902b 0x292c74c8a4892c3 0x144c61a49a79482)) (q (w 0x1fc5b749e78caa 0x26b403b4a4180fa 0x2dbe52081391252 0x30d65318b5914b1) (w 0x1fc7e688050ca9 0x27541e4480582ee 0x4e44f38fd898c3 0x319e67c8a8293cf)))))) (q (q (q (q (q (w 0x283a634c37f1de1 0x2d9a641ca0b0416 0x1f1c5594b6785c2 0x2ace1cb8f028f8f) (w 0x29ba645c6e51bd1 0x1f4c03c4b25964a 0x325e598825f04aa 0xf0c12081330169)) (q (w 0x2041588e5b0796 0x364500424180fa 0x15bc439886b068a 0x32a61bf87d281b3) (w 0x22dc58685cb15e9 0x2a742e58a12995f 0x16fc51e4cbf955a 0x3f607e87b2998b))) (q (q (w 0xed402d85190be9 0x190c05a43b59c4a 0x2f561828bd48c87 0x2a32666c62f16dd) (w 0x1e2667ca8b18ce 0x22ee2b088bb0606 0x279e317817713cd 0x284a66ac6610d91)) (q (w 0xe640a94cdd9906 0x18247784153808a 0xf434e4ced80c6 0x152c34e4cf9895e) (w 0x150c34c454b8d36 0x10c67c4d078a8e 0x1a62021c6ab095e 0x29f267cc69d1cb6)))) (q (q (q (w 0x6bc7be47998f32 0x3b4a688c6a105b6 0x1a6c0fd81af1efa 0x348e38a8aa69a2f) (w 0xe2a692caa9155e 0x127c4a94d2b8e9e 0x34b67a382da92a7 0x34de495873f0025)) (q (w 0x1a7434c82b50e9d 0x4c01f8d2c9a7b 0x24a45b78dfb002a 0x35366ad8a969a5b) (w 0x9fa6a9cf4f0b69 0x22c26b0c6690cd6 0x12b42da4d65816a 0x54009827e9acf))) (q (q (w 0x2d2617b8b4884ff 0x3632582c4a91609 0x11ac01f4d7b8946 0x17c42f9813919f2) (w 0xf401f869c9aff 0x1b1c60e87b09b0b 0x307638a86e30cb6 0x1a6a6c3c2b70e9d)) (q (w 0x362e67c8bbf11de 0x36362c385891b09 0x36562c38589213d 0xf22237c46f1645) (w 0x150c48b4b2384b2 0x1cf45a74d978a8e 0xd2c3cd4d9989ee 0x184436434b8d3e))))) (q (q (q (q (w 0x4ec2378b3090db 0x2a2c4bb8a8c88df 0x17ec1e68b210e22 0x2624201809712ef) (w 0x9745208ccd00ee 0x1f446c68c6900be 0x1cfc4ad49898c4a 0x24a46c284f9002a)) (q (w 0x10544c44b219b16 0x36346768b21199a 0x3f424c4c7d10c4a 0x29065208077060a) (w 0x257e4af84f912b5 0x2c864af873f1ca9 0x25c008805b1bf5 0x2acc65740979662))) (q (q (w 0x257c590873f1e66 0x17c520809701aa 0x1f446768c691692 0x25e31289890d52) (w 0x240c48485bf1179 0x25c2c385890b02 0x25e31289890d52 0x2dbc696828b1161)) (q (w 0x17cc4bb83c8917b 0x100c6c584150272 0x1894634805f117a 0x25c13283030fa2) (w 0x24265b78d36917b 0x24246c5813918c1 0x1ec24afc2650606 0x32fc3dfca8d0f7e)))) (q (q (q (w 0x20142e3811292ef 0x1894021899512ee 0x10e0bb817f0806 0x1c4420187bf1515) (w 0x4e41e483cd12be 0xc0c45e8d8b082a 0x1f4404b890904ca 0xc0c7e845c78c4a)) (q (w 0xed41f48464900b 0x1c443488043036e 0x10541e483cd13aa 0xc0c00d80170272) (w 0x1aac3e8890904ca 0x171c40285810d52 0xb6a021c625012e 0x12bc02180130e7e))) (q (q (w 0x171c35488050b02 0x189404b80170036 0x2a5c4c68a1e8087 0x15bc52785bf05c2) (w 0x25e53e8a8714fe 0x2a641dac715152d 0x29f423f8a9f07d3 0x25c74644658c76)) (q (w 0xa3c244814f0f0a 0x7fc0fa870703aa 0x95403e8b49054e 0x8fc1cc80488b8f) (w 0x3ae2402c2ab0482 0x25c1ad8353070a 0x2d43c28e8d100a 0x1a6c03e8b49029e))))))) (q (q (q (q (q (q (w 0xe6432940b58c4a 0xe7e431839e829f 0xd74259879f1226 0x3ddc0a78049048a) (w 0xb7c17e81b903aa 0x2d2405a83c3051e 0x95430685fb1b1a 0x189434d82ab06fe)) (q (w 0x1f7c3e887071fc2 0x35403e8d8b0b8e 0x18341bf813d0bf2 0xfc6bf846b093e) (w 0x34f45a4846f1e9e 0x10c3e886251b1a 0x4f65a38a84816b 0x245465288e308ca))) (q (q (w 0x136c54587a31226 0xee459d85f90bf6 0x1aa435583cd1fa2 0x18945a480431fc2) (w 0x2bdc1e3414f8fa2 0x11ac1bf8d2b04aa 0x1f4438385f90be6 0x427c3558b4903aa)) (q (w 0x11ac11c425588de 0x8e63e985f1051e 0x29f423f83b5153d 0x244c65287590c76) (w 0x2a1c3cf8915192a 0x17ec1bf828f0576 0x4e41e0901b0472 0x3f4417e8a8b04aa)))) (q (q (q (w 0x1c1c7f086a9029e 0x2d43558b4903aa 0x1894021846f213e 0x2b2c12a414f8fa2) (w 0x12241f1901b0272 0x427c0a78ca900c6 0x1aac5a4846f03aa 0x10c31280b50e0e)) (q (w 0x10c3128d950fa2 0x183409c8d64816b 0x21b427e85f10bf2 0x362c1e187df0036) (w 0x97c1818b490fa2 0x6c61381390026 0x29f47218d4c829f 0x18947e8814e8473))) (q (q (w 0x53e05a83030086 0x33cc6c382330481 0x7c475f874f0556 0x355c54642418606) (w 0x100c54587bf04ab 0x22c403e874f1a2e 0xf34181824103b2 0x27bc46d84d883b3)) (q (w 0x387430485631162 0x76471283eb0642 0x12bc3cd80170fa2 0x2d400d80431a7a) (w 0x53c3bd86250b02 0x9066c383c283b3 0xc0c0d481ab0d36 0xf240d7869a8643))))) (q (q (q (q (w 0x22c403e81390e9e 0x10c31281d90642 0x8e20ecc0b50606 0x2a2c3d08913194a) (w 0x1f440218fe10372 0xf3431281d90d52 0x355c342863a876b 0x18244f343c18f7e)) (q (w 0x244c65283c11c4a 0x100c53e8a8b0f42 0x22c403e874f1a22 0xc0c00b83cd076a) (w 0x10c3e88fe10d56 0x18940ec86a9095e 0x53c2c080b50036 0x6ac12086a0876b))) (q (q (w 0xf22120c3030352 0x1f409c874f0aca 0x12bc1da82411162 0x10c31281d90d52) (w 0x160405a83030036 0x10e3ed87df029e 0x5ac79a837f0be1 0x2d66cc84f70e7a)) (q (w 0x329433e830d0eed 0xb843dd80d8829f 0x29fc5428a4f0cb6 0x3a34246815314fa) (w 0x1e6a06cc1f703b6 0x36424684d70452 0x1e7a06cc1f701fe 0x3645458fe10da6)))) (q (q (q (w 0x11cc34c84750a82 0x4ec03d8d530952 0x17c42fc85fb0c12 0x2d403f854b1a0e) (w 0x18940218f351692 0x70c50f40d98fa2 0x329431d823908fe 0x3f84545879f1226)) (q (w 0x3a3459885fb14fa 0x189435486ab0fa2 0x54c31b878482a7 0x1c1c0148b05213e) (w 0x2d2405a87d101b2 0x1f7c31280431e6a 0x25c2ae8d7a8053 0x7c40fe85f10c22))) (q (q (w 0x6c05a854b1a0e 0xa41818f851d1a 0x1e4c31280431ace 0xa418186251f0a) (w 0x2d66918aa8812f 0x2a6204bc7df012d 0x54e50780d98b96 0x398432a8111008d)) (q (w 0x446251855d0f36 0x4440b5c83b14f9 0x6bc21b83cb0bd2 0x1fc2a581f103fa) (w 0x6c31280430102 0x16043bd80290606 0x16040b54029812e 0x189404b80290d52)))))) (q (q (q (q (q (w 0x1cbc23f8a7a8053 0x355c54687b10087 0xa204bca8d14fa 0x25a014c7db0fbe) (w 0x1aac354868d1296 0x10dc2a385430696 0x4ec49485f90806 0x1de403f808100f6)) (q (w 0x199c33586690efe 0x25e3e886250052 0x1dfc04b846f11f5 0xa4333866b0cd2) (w 0xa63ed87df0c4a 0x314c40240978c56 0xe7c48f41118562 0xa3c0dc871b0776))) (q (q (w 0x1db41ae839900ca 0x18a430c864d0f36 0x192c2fb81330772 0x11ac088877d05be) (w 0x2f5401f8463093e 0x7d475f82ab0562 0x406c6c58cf91692 0x1c1c312862f012e)) (q (w 0xac434d41118052 0x376c54f41d9855a 0xeec5578ae115b6 0x244c4868ca516da) (w 0xaac153869a8473 0x19432685248483 0xf342fb828f0266 0x2a2c3cf90090bf6)))) (q (q (q (w 0x3f8401486190472 0x90408881d50e0e 0xfc231849f08d6 0x2d2480d81d917aa) (w 0xa43178d8b19f2 0x3612088c625012e 0x756317876b0022 0x1b7c5ea84f9007d)) (q (w 0x754088873f04c6 0xa43178cf91b16 0xf2a088c625012e 0x8e43d041d59006) (w 0x10c1dd42399516 0x1864021ca7d151a 0x44435486ab1692 0x3952088c0290c4a))) (q (q (w 0x2cf445d434b8c5e 0x98c36f85ed09f2 0xd2c1cfcdfb0e7e 0x189404b80290222) (w 0xe7c32183208223 0x362c00988b104be 0x1d3c68b43218606 0x1f409c8183135a)) (q (w 0x10a190c3030642 0x1aac30c8013073e 0x2d2408883210d52 0xe7e3128029012e) (w 0x4e40c189ad0085 0xc8435586a9073e 0x18643128b490222 0xd2a021c0970052))))) (q (q (q (q (w 0x10c04b8029201a 0x1aa42578cee8223 0x97c1e58d8b056e 0x1d3c69343218026) (w 0x60c1e589ad035e 0x17ac088832100fa 0x10c3c185870b02 0x1f4404b80290c4a)) (q (w 0x15242a686988087 0x1f7c3ed8042812f 0x44663f87ae8087 0x752161c2c30025) (w 0x75603e8077060a 0x135c2688eed0071 0x136470e886c8643 0x1fbc2b08d4709fa))) (q (q (w 0x1a5401f8ed30276 0x1e043cd87d10642 0x18ac333866b0cd2 0x10c3bc864d0c96) (w 0x1e2190c6250052 0xd2e3dc82b117aa 0x1a7c03c82ad17a9 0x1a7a1a5c34b1da6)) (q (w 0x12bc1a58bbf1b0e 0xa4314862b0642 0x10c333866b0cd2 0x19a447d43218c4a) (w 0x3f8411c434b8cd6 0x199c30c83cd0fa2 0x158401486250086 0x1e041a5813b0022)))) (q (q (q (w 0x189419086a90086 0x1f6c3ef80290c56 0x1e6c08680468473 0x1de42528c0b0b72) (w 0x60c0ea43218efe 0x19ac33382390272 0x189401480430cd2 0x3ada021c7c50053)) (q (w 0xe4449941d5884e 0x29cc6848a5c8473 0xe7e39f86de8697 0x33e21dacf171275) (w 0x334a1dccd0708d6 0xf060fb838310ee 0x17e21f1c73f1c25 0x2f6a1f5c0971a0e))) (q (q (w 0x338a232cc331cb6 0x81673f82051b2e 0x1a7a162c7450589 0x18473c446f83ea) (w 0x12265d284fd184e 0x12ce56b86e915c5 0x2992292c18918e9 0x2b622b2ca8b1eba)) (q (w 0x237c09e8adf1c5e 0x114410f828e827b 0x12242db421f859e 0x4de09b8c26851f) (w 0x12b41628f3b0409 0x91a102c63d0102 0xefa162c2d1039e 0x1ab411f422b8456))))))))) (q (q (q (q (q (q (q (q (w 0xefe24f847285a3 0x3e5a2e3c779181d 0x2d1480445e995fa 0x9ec22845eb8d8e) (w 0x168e64b85a28bdb 0x309a31bc3930f49 0x27ea2a1c54308d6 0x332231ec9fd1466)) (q (w 0x2b42321c77d0ef2 0x6ec517467d9792 0x270c6ec89be8377 0x7e417f835a8d0b) (w 0x150c2fc41f98856 0x1a560bf87c08d1b 0x3afa237c6ad08dd 0x1b4e5cd81f50ef2))) (q (q (w 0xe1c16581f505a1 0xd747ab8d0e85a3 0x199c35583e28e37 0x1dae6ed8a7a8e5f) (w 0x20424481f900f1 0x7e423585b483f3 0x150c2da41f99cfe 0x11fc54d44898bf2)) (q (w 0x19ac0f8854a8a87 0x1dae3b58a848edb 0x9a23c9c5c11335 0x19ac49d426984fa) (w 0xd8c51e47a58ef2 0x6bc10047b994aa 0x373c6048ab48f7f 0x4a40ce83b08fa7)))) (q (q (q (w 0x9fe008827e8763 0x12b410284e910cd 0x12ba102c07f0b02 0x21a408a44e988d6) (w 0x200e3e690928fdf 0x2fc42fd83cd0b45 0x2a0a2d1c62d191e 0x7563e6862d03aa)) (q (w 0x168c3c882f715d1 0x235c59a8b83120a 0x123c54581d518e6 0x1f343e1880320b2) (w 0x2a143e487cd150e 0x270414741d58f9a 0xa3e2c080810c5a 0x1ce426d85fb2051))) (q (q (w 0x4162276cb8309da 0x13b446b8c73091e 0x2a143728a830cc2 0x754545828f150e) (w 0x200c3e187cd0f92 0xa3e4b9833a83ab 0xa3c3c88e4f11fd 0xf3415a8c9f06ba)) (q (w 0x18b414282b10d86 0x1f243e1880303aa 0xa1415a89f703f2 0x1f431681d50856) (w 0x12220eac8030b02 0x2a220fcc5810c5a 0x2bd20eac7cd03aa 0x1bd4081428f962e))))) (q (q (q (q (w 0x28741b88a008207 0x4400988c28913 0x12846b744ed802a 0x18b409c827f20b2) (w 0x7e42c087cd03aa 0x5e45dc45a38572 0x1f34316820504fe 0x2ec2102c1f90b02)) (q (w 0x8ac13f862d036a 0x16043e4862d040a 0x172453d41b583f2 0x7542d181b483f3) (w 0x2c5a0dacaf90572 0x39dc008803f13b2 0x120c18a8af5002a 0x2c1c6b740998132))) (q (q (w 0xae43e6862d0b02 0x3bac64685f283ab 0x160431680eb02f2 0x39c0e58038840b) (w 0x2ba47758245047e 0x2c4c50e8ba706ba 0x34042018bbf0552 0xba41028e770e86)) (q (w 0x35c5458a651506 0x16045dc8ba509f2 0x1f0c04c80371a96 0x1f34527862d0f9a) (w 0x1f240da81d5150e 0x1d0c14240378f9a 0x2ee407a827e8133 0xae431680990b02)))) (q (q (q (w 0x24a01bc1b5006e 0x3cd463485f91836 0x13dc3a0862d169e 0x18b42c083bc8127) (w 0xdc27b80930572 0xde3e28af9036a 0x2aaa049c7151751 0xdc7ef40998a86)) (q (w 0x75638a8e2e836b 0x81653a8943148d 0x3d2a115c7df1519 0x15c4564427f81ce) (w 0x202c2be88be850b 0x98418583db10e6 0x2e0c32d8c211856 0x2edc72181bd189e))) (q (q (w 0x72c0f782428573 0xc5601d80ff0617 0x1921dec7c71579 0x146c241cef51eca) (w 0x33a426b84d5031e 0x11422a1c393008a 0x1f41658245177e 0xd4410345a38102)) (q (w 0x168e2d1824508a2 0x91210ec21d0d39 0x192316c1f50596 0x146c361cef50746) (w 0x127c06884d709aa 0x5fc0c4807719d2 0xe4c0228e9701c6 0x2f0407f40e38d5a)))))) (q (q (q (q (q (w 0x33c2a08c0b1786 0x39dc251854309ae 0x114356862d01c6 0xb3c2d140e38726) (w 0x30442428ef500ca 0xc542508e608a37 0x6c0e58c050026 0x3fc1658c50862b)) (q (w 0x135424d849d1cee 0x41c18a8c110a36 0xe4c02280cf01a2 0x65467440ff81c6) (w 0x3fe1c980ff0a37 0x2d2c0e7856300c9 0x1fc0758b8501d2 0x33a402280e301a2))) (q (q (w 0x150e07f83930312 0x3ac2a1801b1cc5 0x38c02280ff00fe 0xfdc3c58f8c81ff) (w 0x19522a1c1cb05f2 0x168e2b184d30c22 0x1b962b8856f1561 0x1b0c0c0801b0b45)) (q (w 0x158c269473982fe 0x1b0c39c8c11090a 0x60432a473982fe 0x200e2e083bc8f8f) (w 0x20163e687cb1d86 0x1ce426287c70c26 0x33a406886c300c6 0xe4c022817f0312)))) (q (q (q (w 0x3fc35a86b301c6 0x1e01b8006898b 0xe4c02284c51f85 0x146e1c9851a898b) (w 0x121479c849b0e11 0x73c118806508a2 0x1e2c2a1837b1822 0x38c402437b87ee)) (q (w 0x41c1bd86b50d66 0x1314072851b01a2 0x396022839301fe 0x68c73b86310b45) (w 0x1b0c2428c110396 0xe4c0228ce901a2 0x39407f8ff501d6 0x399c195437b832a))) (q (q (w 0x134c2ac853f1dea 0x72c0d18e770942 0x1b0a199c3330076 0x41e1c980d1020e) (w 0x41c674818f0905 0x127426985630726 0xe4c022837b0666 0x41e07280eb01ce)) (q (w 0x2efc04285630ed1 0x11a466b84d30a7e 0x3ac02287790f02 0xdee0728583093a) (w 0x11cc289853d09fd 0x63c674449b9ff6 0x81a0c7c39301a2 0x1940e7808515ee))))) (q (q (q (q (w 0x126c26984851dea 0x6c24e858306f6 0x3fc35a8007008a 0x63c07280ed01c6) (w 0x126e32285b4840f 0x39dc3e687491c35 0x3fec7fa88d90346 0x81c01d83330396)) (q (w 0x1acc1c980450e0e 0x38c07280eb01ce 0xea103c10701fe 0x24e42c1843d1a3e) (w 0x12843228e690936 0x10e2199c41f1cee 0xec0e581a3120e 0x39c1c9877b0b06))) (q (q (w 0x1c2220fc0eb01da 0x994032803b090a 0xf8417b83c904ba 0x10f673b84390942) (w 0x13bc24e837b08e5 0x72c032803b090a 0xb2c159823d010a 0x114199841f087a)) (q (w 0x63c09f80ed0726 0x38c07f86b5000e 0x81c07280eb01ce 0x21667b87d9020e) (w 0x38e3c0878308e5 0x3dbc44081f103ad 0x11404282d30726 0xa242bd821e81cb)))) (q (q (q (w 0x624072828b04fa 0xb4c7b788811a9e 0x39602283930c5a 0xf0207fcd0709f9) (w 0x41e3be87790d56 0xd5431a8631177d 0x1dec3be8d2f06ae 0x75e22a8494831f)) (q (w 0x81e0e186ef1301 0x23a10fc1f716b9 0xc0c591408f8de2 0x29cc5e58a6e84fb) (w 0xb4e0c085b48513 0x1e8c28381411db5 0x39b41e243338f3e 0x17f453e437b9652))) (q (q (w 0x1b9466f43c19516 0x10f63588a64883f 0x107e20f86e51541 0xf241e1817b0285) (w 0x36140f8845c88ab 0x11763bf85870b12 0xed649d80a90769 0x351224aced51ced)) (q (w 0x2bec6a4449b9302 0x14cc27344c58f3e 0x1404d8a0704da 0x35cc0758f30800b) (w 0x3b1c34e44fd9ac6 0x23c47a782d289ff 0x1142169c2f505f2 0x6042dc45139e26))))))) (q (q (q (q (q (q (w 0x1dec28dc09719f2 0x33e2299cdb30ef2 0x35822a1c5b30302 0x156634c877f16b6) (w 0x3ac07382c30075 0x39c18a803e8587 0xc56022838d01d6 0x1a7458382b51bd5)) (q (w 0x302c00d84671342 0x2e8a15ac4a51cc2 0x54008803f0072 0x2e5458644678026) (w 0x4c00a801108ce 0x330c27644678b52 0x134a276c7110e42 0xd5c47c462d8ad2))) (q (q (w 0x2ea43c1835d06ce 0x4c6a7801109da 0x18465a8e77002a 0x395c24588d90fae) (w 0x1acc3168619111a 0x2c3468286af0d4a 0x240c2e085c91e52 0xfc01c8e7708ce)) (q (w 0x16a400980150022 0xa3e14785a8807f 0xd7408c81951ca9 0x22dc44688211752) (w 0x1abc30c89030b9a 0x16a401f801d051e 0x4c00880391cee 0x1f7c72a4011802a)))) (q (q (q (w 0x1acc26b40138022 0x9bc12940158ad2 0x29f200ec3b319a2 0xe653d8a010b96) (w 0x1ec03c80770025 0x1de23f8a02807f 0x4a03cc081086d 0x2d9c527407b885a)) (q (w 0x1ebc15187b2851f 0x191c32280128547 0x119e419890c885b 0xf042b88dfd1c7d) (w 0xc52276ca8b14fa 0x15c46424315893a 0x18b60d482008b53 0x348200ac0450029))) (q (q (w 0x2db458889b90b4e 0x1ac61bc8d288d5f 0x1b0e53582e914a9 0x6c03185211d89) (w 0x183c515446988d2 0xb5a307cacd14ba 0x44457246e584f6 0x199c29a411195c6)) (q (w 0x7860f088468a6b 0x4a378cdeb0b79 0x2b12384c7370e6a 0x2b2239acaab0bfa) (w 0x14d239ccaaf0bfa 0x2aba3a4c1f70d4e 0x1f5e55e87c78b82 0x2c62402c79f15cd))))) (q (q (q (q (w 0x2ac2410c79f0c36 0x2af45358ab700e6 0x266c4ed89551576 0x2db46068c289077) (w 0x219e47f88fd176e 0x2b72446cf391e5d 0x60c65d48b78e2a 0x298c1b48c3e9177)) (q (w 0x22f66068ae5142a 0x161e2c48587007d 0x230e3c182f91fa9 0x284455585cb1535) (w 0x22ec5df48db99ca 0x4a45dcf4f0d42 0x14960fa82270a4a 0x43e228810f0479))) (q (q (w 0x45247cc59715c9 0x23ee36f88ef02fe 0x199c17b80e31d82 0x10540094903807e) (w 0x24a676082af1213 0x1dec23984a911f6 0x199c01f8903065a 0x23ee1c384510886)) (q (w 0x240e17d817b1755 0x199c494839f0025 0x1a6411186a0873f 0x88c2a486548447) (w 0x1dec481839f0e7a 0x114447d82fb065a 0xe1c19484430cce 0xe7c117811a873f)))) (q (q (q (w 0x3b2c3948085179a 0x120c28e85190652 0x6541c387d912c2 0x1cf439f8012845f) (w 0x23ee20a83c2873f 0x15ea10ec2310439 0x8842bd4231846e 0x87422882310d3a)) (q (w 0x8760c48667070e 0x11cc01f81f1036d 0x413a118c32b0ef6 0x8c43be878301c6) (w 0x33c3338387043a 0x1b3439f86cf0026 0x8761178085179a 0x8b4292857b0025))) (q (q (w 0x87434c86a103ea 0xcaa10ec667070e 0x13d423980e30ef6 0x88c35081f1007a) (w 0x199c1c3821d0e7a 0x8bc0678085179a 0x38e7bb8118807b 0x35ac2288c81044a)) (q (w 0xe1c36f891b1252 0x11ac255801b0cce 0x7d40098189111a 0x320210ec03d0952) (w 0x4c133818901c6 0x24a408782cb0476 0x87434d86df1236 0x12ac00d822f0cce)))))) (q (q (q (q (q (w 0xf4254888d08d6 0x79439a40e3870e 0x1ebc48e8b830f3e 0x367c675902b11f2) (w 0x2dcc38787290a3a 0x4c11f8189059e 0x1cec39f868f0d2e 0xe1c37080e30e22)) (q (w 0x11b425587d9010a 0x38e01e84a908d6 0x38c193831f1655 0x38e01e822f08da) (w 0x8762578549112d 0x4640c1823b021d 0x3ba407581890b6e 0x1ca428e821d095a))) (q (q (w 0x1b3c3bd869b0e1e 0x72c0db832b0502 0x38c01f81f105f2 0xe1c11780cf007a) (w 0xf63ec80850cce 0x236a071cca715c1 0xfe2087c851094a 0x230a10ec77b0f06)) (q (w 0x408c069422585a6 0x17c1458ecb043a 0x1a840fa8dea81a7 0x16d40c086671e66) (w 0x8b6428810f0b72 0x8be00b87d90e0e 0x74a04bc09719f1 0x3ccc6da42318516)))) (q (q (q (w 0x1e2c26987070a7e 0x60480c848b0ef2 0x8de05482fb0032 0x8dc11dc52110a9) (w 0x236c11780470462 0x214408785b90b6a 0x3fdc387422f802e 0x34c1da83290f16)) (q (w 0x3cc17d8017073a 0x1e9c19840d38152 0x34c11687070f16 0x16e405482fb002e) (w 0x34e1178851021e 0x1c2c290851d09a1 0xa2c118822d0d5a 0x5c46d810f01a6))) (q (q (w 0x156c1f6870681a7 0x8ec712422d8cce 0x11c1ce82310652 0x34c11680970d5a) (w 0x236c2da8181045e 0x2bc05480f3002e 0x34e428810f0b72 0x11c11482211ecd)) (q (w 0x1c2404b8e610d3e 0x15c45aa422d8d4a 0x2aac5728ac514be 0x1ef44338fe9045f) (w 0x8de2b18cf108ea 0x8ee50a80fd1425 0x58c57187350221 0x8dc0058fe10476))))) (q (q (q (q (w 0x361c15883cb087a 0x1c442a68f0f0026 0xd7411483cd1e22 0x186472483311f66) (w 0x8b405780f305f6 0x199c3bc86570152 0x6047308047012e 0x214446d85b50b72)) (q (w 0x29d2088c019021e 0x3bac11b4229845e 0x2e0c8048fba845f 0x22f448f891d194a) (w 0x11d41178c071fc2 0x8a41e6856319e2 0x3f840b1823a845f 0x8bc77a800b087a))) (q (q (w 0x361c15883cb0452 0xf342a68f0f0026 0x8cc110832d1e22 0x199c02381110372) (w 0x25c73086570ef2 0x2bc07982fb0c32 0x60400c80a9045a 0x214446d85b50b72)) (q (w 0x4024573400b821e 0x2c2c1fb8111981a 0x1adc333839d0876 0x4a110c3cd0f0a) (w 0x330436b86a1179e 0x60430c81111e66 0x37ec27580128223 0x2a2a114cf330daa)))) (q (q (q (w 0xf8471282292012 0x8843bc878b0222 0x16e41e681810c32 0x122c0ab41118b6a) (w 0x5c19881d300c6 0x16d400c80a905f6 0x20120abc5b9008e 0x30344338aaf0b26)) (q (w 0x23f45b688ff1706 0x65c00942219fc2 0x88479986d6832f 0x1e2c0cb85950ac2) (w 0x2db408881570ef2 0x1e4447f88fd1706 0x2bc17d80170c32 0x64054822d01a6))) (q (q (w 0x3cc67d85b50302 0x1ab4428810f0b72 0xe72057c8db0016 0x4463c586b70fb2) (w 0x2b5c6908dfb14e9 0x31f4489871518ca 0x2b8c37785fd1c7e 0x4c0888ae515ba)) (q (w 0x297c51683650c62 0x2bc5088aab158a 0xbec00b861901ae 0x2a411680d301e6) (w 0x16d42dc81810032 0x2c356810f10a2 0x2ea450a400b91b6 0x17343d78aae8153)))))))) (q (q (q (q (q (q (w 0x1e4447e8b6d0152 0xd741ba8a890153 0x1c4439f8d8720da 0x89404b8d9d0d4a) (w 0x2c0098f1901ee 0x60431486310c66 0x43c2dc85b50c32 0x3102005c8db10a2)) (q (w 0x2b5c0dc86e30cb6 0x1c4439f8cf315ba 0x33e416d8ae50d4a 0x18c431a86330026) (w 0xfc3c1877f0c32 0x3942057c5850b06 0x19fc030844b0372 0x11d424586111512))) (q (q (w 0x244c2a88ca509a6 0x1bbc2fe8e3f0fee 0x16045628aab0b06 0x1ea40ba815480c3) (w 0x122c30885210b46 0x1840e48ae281a7 0x11c56e80af0e22 0x394a030c6a50d5a)) (q (w 0x1f644358ae31706 0xd9453a839d1a42 0x3dc52f8f7b043a 0x1a8448b81af0352) (w 0x1ab456e8a2d00c2 0xfc3c1877f0d4a 0x2aac50885850b06 0x2ebc06b8581158a)))) (q (q (q (w 0x11a030cae5015e 0x2be730869d03e2 0x160c01f877f00c2 0x1a5407b40618b0a) (w 0x182088c1fd0d22 0x2c6c507406195f2 0x3f84269855102c6 0x33ec2d187c30916)) (q (w 0x3c3c7a687cd02ea 0x4446e386a10e22 0x1a940308633175e 0xfc05786ad008e) (w 0x2c3bf85830b0a 0x44646d810f10a2 0x2db4370875701c5 0x241447e881b192a))) (q (q (w 0x33ec1ce87911c92 0x2c6c377833a82ab 0x1e4447e8b6d01c6 0x134c2a881550fb2) (w 0x168c4d6848b09f6 0x5fc0bc874f19f6 0x1fc03e80f502ea 0x11c01f88db10a2)) (q (w 0x1b8c58d40e38e22 0x34c3f14155950a 0xd7483640d389a6 0x15040aa80131b0e) (w 0x1c4402380d30aa2 0x11142d140d39e66 0x15741a984d30916 0x3dc06985ab06ea))))) (q (q (q (q (w 0x1e0c3bd86a101c6 0x44435680470b02 0xfc05786a503da 0x1843bf85830b0a) (w 0x2cc428810f11b6 0x1c5450640d38016 0x173469240e3942a 0x15447f08b1b01c6)) (q (w 0x122c27d84d30dbe 0x5d41ce85a30fb2 0x3dc67d821d00fe 0x7f40d781a90d22) (w 0x11c2c080b301a6 0x1a940f681110d5a 0x160c2c2803f015e 0x236c00580610efe))) (q (q (w 0x2a2059c851021e 0xadc388835b19f6 0x18d400982db1cb6 0x2cc2dd8c030c32) (w 0x1dfc05786ad0222 0x16142c1803f0f06 0x43c46d800b00c2 0x150c2da400b90a2)) (q (w 0x146c2da40618b72 0x2be33484ab0153 0x19ac0fd8cf30d35 0x34e31a818c8167) (w 0x3de790807d08c9 0xdea087c2650b21 0x544032411190d2 0x4a0aac3c5134a)))) (q (q (q (w 0x1fb20abc429084e 0x1c5c7034163896e 0x6361cc802c82eb 0xf241e1817b086d) (w 0x726186859882f7 0x3294456877716a6 0x2a741058a948443 0x2bb477f42259532)) (q (w 0x1fc0408434845b 0x16142c1803e845f 0x1b7c28c84fa8467 0x160c2c082378dae) (w 0x1cf436c423b8efe 0x1b5c2a386dc847f 0xc22140c77f04cf 0xf22165c7b117da))) (q (q (w 0x11e458f42d385ee 0x1fc03c42db8ece 0x196432f81e880f3 0x1c642958756861b) (w 0xe0c083879a863f 0x37f43cf43278d5a 0x1cc439980128677 0xc16182803e86cb)) (q (w 0xdee00d84711d89 0xfa1cec2490db5 0x177a1dac2f905f6 0x24ac11943f9903e) (w 0x10a627f8698884f 0x286a03bc0771409 0x10742088a31017e 0xbf43928352883b)))))) (q (q (q (q (q (w 0x10ec13d83c28877 0x101a13dc2fd08a2 0x10744fc82fd1a52 0x1f3451880bf1436) (w 0xd74685836f0fc2 0x289a203ca171a1e 0x16c0aa441d8416 0x4741e341558a46)) (q (w 0x21743d185e1079a 0x240449e443b9706 0x111617a8c6d01da 0x1294583854d00c1) (w 0xa1455744658d52 0xee077803a850b 0x802077c5cb14f5 0x11c634f86990366))) (q (q (w 0xee205cc0b9007d 0xb8c50b43b98cd2 0x10bc55744799436 0x28942b88a20885f) (w 0x287c2e589f88917 0x12be2708ee68953 0xbd417d8f4f0851 0x13ee0f88b5c85f7)) (q (w 0x245a27fc7bb146d 0x4a28dcfc9095a 0x8ea291c7410e86 0x2852292c2331dd2) (w 0x172c50f452b99ba 0xe63ef80388a7f 0x1312233c4670bc1 0x1f1454644c58dde)))) (q (q (q (w 0x17f423f84c48a87 0x29f453d8a811516 0x28743ed8a870b02 0x13163e887df146e) (w 0x1dec262818d0ea1 0x1d4c7f644c58072 0x1f4426287c5151a 0x13143ed8a86898b)) (q (w 0x12ac4d044c58fbe 0x19a4335803e8a93 0x164601b822a8b0b 0xbee3c082f905f5) (w 0xb22d1ce210c49 0x355a1c1c383020e 0xb2c53245ab8fbe 0x1fc09b42cb887a))) (q (q (w 0xb2a09bc5890032 0x8ac7f08a8b1aae 0x1f443ef8039064e 0x168c31280370052) (w 0x11945e040398fb6 0x17e432585f68597 0x4f42b284db023a 0x1dec7468c59123a)) (q (w 0xdc21e87d11fc2 0xdc014822b005a 0x1f7c01c83990c4a 0x4f40838c4a827b) (w 0x4f601c86250d56 0xc9e2c080eb1b99 0x1c4409ec7db0279 0x1a340bc87ee88cb))))) (q (w 0x388401687791a7a 0x11743ed818b0c5e 0x1aac01b807f064e 0xc9e01c83990c4a) (w 0x17c45d28f930ca5 0xb43bc8d0707d6 0x1db479a83990c56 0x3eb8d56))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,57495804322383866304505198210952896531),(3,136355080093915),(4,15089733908562725355524),(5,136354945474712),(6,7932955736791659724959),(7,7121298996997744017558),(8,136353267695774),(9,13825851550),(10,1085478024403820697),(14,427444169171670179918881985759796162478106),(15,1387139475112747028),(16,4326747475466501712712138131430251301357879300),(20,139654688628923),(21,7748194932568920649095976520384518),(22,1121530463137497257),(23,8120770577),(27,2089179),(28,1121524964773929112),(29,873798943896756375),(30,4868365159487937339417254643966105),(31,13020446866),(33,16711901371),(35,11275534473),(36,13423018121),(37,76776087785508279439130748),(44,15089778950057228369924),(45,15906611389),(46,837759151493054619),(48,70126220951342273326072006),(50,13691617436),(55,14942214005766452543494),(56,1062978719441445059),(57,7646782895129759473395760938139652),(58,1099002567986733237),(59,109961363890200),(60,1144028117692047542),(61,1148531167496429742),(65,117655865040913),(66,905329640121639065),(68,158331889238044),(71,14315182367881767813124),(72,94569275646117),(73,4686017992406726328376),(74,126039519534694910909194347),(75,8560329705974935371934),(76,136352864600133),(83,124824616366432827151122451),(84,8560329705974398599366),(85,10403119253),(87,1044962121573089475),(89,8560329679583434801315),(90,1080992561953103956),(91,1914091971288031279),(92,63475763668198435427893396),(95,1080956278068961333),(98,93091900048575592447320089),(101,10182981046451145187346),(105,990910129481719967),(106,98966516703378),(108,1080973869248585753),(111,16712073328),(112,10256777031044749778962),(113,9371999915327724838936),(114,596757225156414555084433989785),(119,109964048375833),(120,968380583385489559),(123,4868370110340477774517897425895560),(124,963857191877664914),(125,106115422822484),(126,4686036004055584063548),(127,70730720777161780380655810),(129,1711436585461522509),(131,1121531012893302953),(135,1058449279075770522),(136,76169411041232688092954773),(143,15121510078609214046209153087049875460),(147,7018411948854286449054533474811925),(151,6862999526923884249145),(155,1053964373293523091),(158,1121524964773929070),(161,9372022455321329320094),(165,89620667891861),(167,127243427452557489923858453),(169,1080973871933161557),(170,8744752092571600642226),(171,140201558532283),(173,1080992568865448047),(176,210015244001311),(177,1032561981677167196013498253316),(178,1040437629345521833),(181,14362935488),(182,623993719557086362710129983644),(184,125731753507048062728749078),(186,14093884491596093415511),(189,628931575333132726761755623594),(190,1541591888941272553707278082113540),(195,1369155862660481064),(198,1121530463137374361),(199,9039872971204916879510),(200,13355951675504417628234),(201,13208364209366475989071),(203,571996610686721521227194974366),(205,1603350194001715241),(207,12886147193),(208,16175120486),(209,58337459986447837324140680),(211,1342130966160039973),(214,98966248038452),(216,1517740015546105896),(218,122610244370553),(221,1135039058767880232),(223,855786745887121574),(227,10773132750418941878306),(228,841827035144225548489443401765),(232,98967523492005),(233,94569275629730),(234,1630372891680661578),(235,12027664488512367419461),(236,1044962122311000235),(238,11476992165),(239,1612358492499599401),(240,4464575975085996171305),(241,1612349146650828835),(242,14362935417),(243,10846928735012546469922),(244,10847144907794660253730),(245,2039815),(246,131951596871792),(252,109964048670805),(256,819750800968704162),(257,1035923583082487970),(258,614074481177551579073395228692),(259,127244054709397895025958953),(261,69827377897575),(265,115463336817676664395079716),(270,950360688592978072),(271,8523413693780588945577),(272,1042375135155454510495603130421),(273,8781690634857772032165),(274,9298240003517442941000),(276,584378731458015537498491699351),(277,17047691390),(278,70126220825224439517225110),(279,1144028117692047546),(280,130303403532450),(281,14430134434),(282,117659958976566),(283,71939757254718455763452074),(284,9187577554023518478489),(285,8781708643209840279722),(287,8671010170416655884454),(288,1044962122311016623),(295,37726237701609613682603340368872850858710633857028),(298,1144046262452486255),(299,1490718417781882920),(304,195719647174733),(307,1062978719843999914),(308,1053937981793280162),(310,12765570287955625025562),(312,1342132618984276011),(317,4868256207162478308274349630881952),(318,846779545894019226),(319,71939609631197679930515607),(320,1062978718837366954),(322,139652607492179),(324,108207716328594869120974906),(327,93094372479752616372772889),(329,968380583385440407),(330,14362288145),(331,855785096552456355),(332,126457259958374),(334,2039892),(335,905323042246467737),(336,136355146301539),(337,210015244501039),(346,8560329699926145015944),(348,1032479775643851669708254265348),(352,1369121227842879528),(353,596757225156455090229926371479),(354,72846340749793457857699976),(355,819721658272522281),(356,126034132639500296744484900),(357,75264192600716640524058825),(358,72846340749794557503545480),(360,69822882543156711709286564),(361,846779546430947482),(362,864788446912536744),(363,1080961229026328744),(364,117660630065225),(365,7971157823259966379557825250639876),(366,2974053),(377,1338782651207984607975840436764676),(381,8560329699924802691240),(386,106665178718370),(388,14020390286112150356027),(389,70124486763725866201800840),(390,1324112719359836199),(394,574469165407708167345565540503),(399,111234383782268798545707087),(400,75264192600717190279798952),(403,9187532511430107799711),(404,846777897163456660),(409,7707625162205517230153575222607876),(413,37782916783066031587999818),(416,1058450378654703779),(421,767595366769121160316886384678),(434,132507192090782),(445,71335294344907292147138732),(447,14832853164),(449,136904701305001),(453,5050909321196418182810300444950690),(455,1116998272919437369),(458,122060219670551),(462,1071986469458493483),(463,131407411994782),(465,58337681405931763935813792),(467,948299853193923863182257569851),(471,6369414459848786694579663816376346),(472,427441509965115563361383630296997228150802),(474,13020602547),(475,138554169589859),(476,1044962120767660190),(477,14094393464880412745822),(478,9372081028507381710934),(479,69823804956933137469309123),(480,138551350763611),(487,968380035038912660),(488,869295343665315976),(497,8671014676765800259753),(498,112163139592379),(499,71335294344894647226482863),(500,8855491107653075984456),(501,616563963110808373408176521369),(504,1135017065582633045),(506,9002880402215421583513),(508,14130629349410131820618),(510,567605112653771945582686206189123273801732),(511,9150395774467387613225),(512,9298226471827102138524),(515,810740300024061992),(519,1860040527677186101),(526,8486258948471169884200),(527,14631485523),(531,8781708643209840148667),(532,70126220951332925597876386),(534,140202699579566),(535,1144016572147990591),(536,1144019871287689398),(537,131957302050973),(541,8458235278461229534261077261115474),(542,1144019870952112191),(543,1135006073419169829),(544,102266796671027),(545,7121289988698977624212),(546,69823546725029154662031513),(549,999920077515530429),(550,1080995314088116392),(551,8892375589155761365145),(554,628945780359091657592909742250),(556,1603350193397997645),(557,1711436583582212125),(560,126034132625999394608021571),(562,1121527714560041129),(563,14056842373115293614106),(564,8670893063630996660410),(567,8781690621113876734121),(568,71939646596761014915940520),(571,195717969240100),(572,837768498012119080),(577,61662338072320388378099860),(579,864791195288543289),(580,864783497633407033),(581,119858042396712),(582,13691846853),(586,72846303932862655343345815),(587,136355884990589),(588,12027736550504854519879),(589,4612172440176251281444),(596,900812294652076072),(599,17780270328602092265278209970992627716),(600,1035941177416278210),(601,1135043461243666541),(603,229253677752355),(605,208915598319661),(609,98967321477157),(610,1121514518876848308),(612,138552828035196),(613,1116992771199557683),(628,963883583579685063),(630,9298023763658006028362),(637,8523413693780588830883),(638,72846304045475188969119897),(639,864790094702649399),(646,109964048924757),(649,4868256207162478294758052183974048),(653,77077802691061419875950755),(657,140203773485214),(658,8781708643209840279710),(661,9372081028507381202968),(663,210015244394575),(665,1103509467558502598),(666,1085496718383702182),(668,9408839380075791401135),(671,900812290155413529),(673,16711680126),(674,8191322758109472342169),(676,1071984270166909123),(677,1044962122311262374),(683,1513254010252525640),(684,71939646596774211270262937),(685,71637488735172821102379162),(688,846779546229661850),(691,1711499812682047580),(693,1080978823360118984),(700,105565330563123),(701,860288694569083016),(702,14647124667723489001476),(703,1040456323392266441),(706,15504007314),(707,14698569890),(712,16711901310),(714,1040455772025512107),(715,139651399532665),(722,1974356),(724,37782916801080430097506354),(725,1121528264315101295),(739,9039976580387846873251),(744,1720444883556851791),(755,71335294322393693130547373),(756,5111746630466467038468123952644152),(757,4868357698597777092816961115078716),(758,58337681405931763935830176),(775,594280738806981887224770838584),(777,16980353196),(786,2040038),(790,819750800968704165),(795,7416460405278793474198),(796,563012083211010128),(797,13135135721761327120452),(798,819754098429468729),(800,1040444774828761246),(801,74055377348943474150629534),(817,1711436583985127484),(818,9372026955617991974970),(824,16913473660),(830,13209003790334295916614),(834,1333164457022914577),(836,139651399532613),(841,70428452388231532109947030),(855,124826276740063985788190775),(856,7932955736241769693337),(859,604173378862733952191225413783),(862,1711436583582261277),(865,963872587053187123),(866,11437233557518980341782),(869,105563317805141),(872,1080978823360110792),(873,75264413961631778458640537),(882,1080961229026320552),(883,13577312605488443662409),(885,1139540462862434485),(886,869299193969549478),(888,64987511328605671091617942),(891,14462675240287337824262),(895,131955422748872),(896,139104127639708),(899,138554573168874),(900,132507192058014),(909,475426405814336795575019577401),(913,1630372891680661546),(916,1135039063399309484),(917,63473212942080005790860637184259653638),(919,1121525515335098537),(924,1144034160576274525),(931,9408879931715770310831),(932,1085496718316200105),(933,1144046262788341919),(934,9372081028500267327591),(938,229256563843149),(943,1121530463204483225),(945,68726657818669),(946,8377598313280522735265044985069572),(947,14499438098204019703812),(948,73752002137368698985742489),(949,13135135732758054051925),(955,231453774987314),(969,117655865040903),(972,14362869912),(978,69823841733316148160954516),(986,14093884491595489140783),(988,7896026217644036898873),(991,819750801170038951),(995,139646433435735),(997,1144052859925217364),(1001,960756323050513455011801989124),(1003,139652339056761),(1010,14351864145614343290884),(1011,846779546229620799),(1012,4686036006805235810396),(1013,1769969080590188548),(1014,14647012050793696116740),(1016,14942159955973048942596),(1017,14794631044877875544068),(1018,1974289),(1019,4612194985665668808784),(1020,572015983461122086),(1021,19932323896),(1022,3514697),(1023,3547433),(1024,1085496718383702214),(1025,76776087785532470976258133),(1027,14315015698961427202052),(1028,71335294313361752313847966),(1029,14610163604140780027908),(1030,14794640053176776130566),(1031,14942204997467551956996),(1032,128149162370373057381564435),(1033,14351918195407746891782),(1034,579387977797812130688010534940),(1035,14610172612439680614406),(1036,1134990677303566421),(1038,15089787958356128956422),(1040,314474552895260648106686373943),(1041,100065961246871),(1044,28317832031714857941190544562782150670487830790150),(1045,228706942304318),(1046,3219739),(1049,3383643),(1051,3219749),(1052,109964048392277),(1053,933483565708962253147846688854),(1054,3252519),(1056,138665908974841367788668502024),(1057,3449129),(1058,71939646596776409353797790),(1059,544992184458739750),(1060,3186987),(1061,3219755),(1064,16644751512),(1068,1080994218401947820),(1069,3416379),(1070,3416411),(1071,1711436585461260333),(1072,855787295844245674),(1073,3449141),(1074,52178243255081260601996605983754985491),(1078,1135019818925662388),(1080,3383611),(1081,229254751731762),(1082,3219787),(1083,574474002033287802400930152614),(1084,3219773),(1085,188185324230183448801647394820),(1087,193137688850243785514731831302),(1088,70125113998057619821199513),(1089,7121298999197572677802),(1090,3219805),(1091,1486237360290619461),(1093,64987179291726390381420702),(1095,3252549),(1096,1139516820879220884),(1097,3252551),(1099,999920077515530393),(1100,3187019),(1101,927843789497942074),(1103,71335294173754012357468323),(1106,7220805239338911248834310493773852),(1107,4686036005156035461182),(1109,188421),(1110,3449173),(1111,3383639),(1112,8523323606392395554974),(1113,13577312605488510902349),(1114,8892402629444485013660),(1115,9150665994297548857451),(1117,4827785482279489260633876944142482),(1119,230284051237417362433687814148),(1122,235235811468354868127023104006),(1123,927846539149631651),(1125,128650444644436),(1126,1139515171880214682),(1127,9150512907099087233144),(1130,11437733457627709849622),(1132,1663173),(1133,16644636824),(1134,3383659),(1135,3416427),(1137,3481963),(1138,8523364145387386757278),(1139,869297544702107805),(1143,131404995747998),(1144,819753549076562071),(1145,227055728476210),(1146,71939794188723605458084010),(1147,869298094726373530),(1149,7121289991998116544671),(1152,869295345343127705),(1155,9002880405514828939417),(1156,927847638929727662),(1157,72846340961481333518287016),(1159,9187383865151929393302),(1160,963862687354888232),(1163,1071983718196240547),(1164,231452701007907),(1165,1071985919098699949),(1169,1878060973500547109),(1170,486442641329258546),(1171,869295345141883030),(1175,11585118260682169860122),(1176,14021128846211247677481),(1177,1121530463137636536),(1179,1071985919434211494),(1180,999917328266600627),(1181,73751264213560905136619668),(1183,1139513522209980564),(1187,115463853326510728799469599),(1191,762626076966171254961583095862),(1193,70126220838741285646262440),(1195,7121298999747529801881),(1197,76171182144862937689981130),(1200,138554573168797),(1201,623996742056138889707432247420),(1203,7121298999747462693017),(1205,1035932928931324066),(1207,7933005281335363149977),(1209,120410953146521),(1212,11363640238757300838436),(1214,37782916629923850497703956),(1216,15532644931812305838116),(1218,968378385838825619),(1224,24764162104),(1226,13423149193),(1228,73751411801025943231070356),(1230,9002956967258451517603),(1235,9372081028507381432372),(1236,1040455772024987687),(1238,1058450378587398298),(1240,1099007515789009059),(1242,108208232837426736717086790),(1244,1720444882952609847),(1246,1085496718316462281),(1248,127008492937411),(1250,1720571878760570927),(1252,195720317820963),(1254,11437233557519181594646),(1256,11437526295343385714710),(1262,8781713157805590405283),(1264,56221839833642485253595272),(1265,107606351922296704683540516),(1266,1720444883556614191),(1269,1139540462862295221),(1273,1711436585125765173),(1283,12765709898993914953754),(1352,117661166936149),(1386,1603343596663513133),(1396,864791196093849657),(1397,604172774547402601065673072697),(1399,968389381894627481),(1400,8560329705973257412771),(1401,1040435979809480854),(1404,17114792056),(1406,563016481458847800),(1407,14462598659850004201478),(1408,1582191371073917402547305542893572),(1409,131957099831405),(1411,1040453574143393993),(1412,1720444884026351671),(1413,869299194237984922),(1415,188181697009966716149051817988),(1416,3383607),(1417,4464575970687882510377),(1418,1724175665335251888982071854546948),(1420,1715941283325239351),(1421,4464621033075992297528),(1422,4612194985665668710460),(1423,14499483139698522718212),(1426,9372081028507381481530),(1427,1144046255204180077),(1429,1099007517198532786),(1430,6863008542919232012345),(1431,7121289991998116454554),(1433,210021687222382),(1434,3481959),(1435,100063678898230),(1436,3088741),(1439,7010587002960048496790),(1440,1630363545428901930),(1441,195720318378052),(1445,574473698252265855907775398024),(1446,1630365194897940522),(1447,1071985917487964323),(1448,195720318345252),(1449,1603335349118509092),(1450,4685914399168258334775),(1451,1144006672784990245),(1452,9298239977124264730678),(1454,8523413693780588830886),(1455,4685954936513512489010),(1456,3088681),(1457,14094370921041806483550),(1458,810731503931039785),(1460,11585118262331840045098),(1461,544996034964029478),(1462,3383679),(1464,819754096348790841),(1466,3416405),(1467,4464364296557258113044),(1468,7379517383580169338937),(1469,869299193969549462),(1470,1030031100196445177233518551090),(1471,1148524020402397338),(1472,118211594150038),(1473,3416445),(1475,8523395679382683541654),(1476,196271215050844),(1477,3481897),(1478,968380035307593881),(1479,1724940787072729136),(1480,869297544769233046),(1481,900819993112813625),(1483,1720444884227965007),(1484,8191322758108666937497),(1485,1121530461124108441),(1486,210015244378174),(1487,64986552030362042941857945),(1488,136902688022697),(1492,572023680512278584),(1494,3449209),(1495,1040453574143320214),(1497,119988322814695694584037380),(1498,4686017992406457630776),(1499,3416421),(1500,14698602646),(1501,3416373),(1502,37782326334113491792052244),(1503,113262516822174),(1504,8781695141208057897161),(1506,1612358493171146790),(1507,75263565298804501731590297),(1508,196819964190790),(1509,1612358493171146822),(1510,15906439365),(1512,1720444883556876367),(1513,983045),(1515,208915598811228),(1516,23892639749),(1518,38387564223372725196677199),(1519,11585118262331840045082),(1520,9002880405515030405284),(1521,93091900048575593386844185),(1522,208915598811196),(1523,131955757621360),(1524,572015983460925502),(1525,136904768397465),(1526,3137917),(1527,873798943896707223),(1529,27918278712),(1530,842274297670394025),(1531,14362288133),(1532,1004403882242261128),(1533,8523224525002509672598),(1534,1071983720075411495),(1535,1076430138050854968),(1536,999917328669417622),(1537,118211393167510),(1538,70124486727690471777525896),(1544,106663500767381),(1545,9298154426878924521628),(1546,70126220762173494508462216),(1547,1080990367292055663),(1548,38388006954229444257472567),(1550,572019282264277054),(1551,93090424327064095132295193),(1552,208915598762076),(1553,1657393389933281360),(1554,13135135722857952739382),(1557,208915598762044),(1558,9002839869819446394901),(1559,195720251088973),(1560,14094177265709348806750),(1562,9372081028507381448758),(1563,1099007515789058211),(1564,210563725279268),(1565,115459278781731209726378008),(1566,195720318378020),(1567,544994935116857380),(1569,1044962120432017571),(1570,968387181864665239),(1571,968389381894381715),(1572,1720444884228071518),(1573,1121530463204597913),(1574,15786225513309700026372409321471393796),(1575,195720250826797),(1578,8523265061247782371497),(1579,12544457057050213105732),(1580,14094177265709348806766),(1581,968380035038912648),(1582,132507057873052),(1583,3449191),(1585,1720444884227645487),(1586,3449143),(1587,1080990367292055677),(1589,9039976582587138564269),(1590,968374537346662553),(1591,71939757254703061325463722),(1592,855787295844262058),(1593,1612350796187099206),(1595,563016480049299512),(1596,563016481123303480),(1597,209465488818270),(1598,4686036005156035477596),(1600,855787295844245658),(1601,8855473066866287550488),(1602,4612172461069388365874),(1603,38387564232380472663433271),(1604,1711436584052023349),(1605,4686036006805235810352),(1607,1711436585461702748),(1608,1724939137335443526),(1609,1603343596931948585),(1610,3481969),(1612,960756323050346804231322861572),(1613,210022760964158),(1614,8781695141208057520291),(1616,117653851766867),(1617,1720444883825385566),(1618,3449189),(1621,1603343596327903268),(1622,109963646017594),(1624,11363464597822077575204),(1625,11437553315291949621286),(1627,15705358435),(1628,62266800982128803282567318),(1630,8781713157804248031390),(1634,963869282008637492),(1635,9371950397727291424942),(1636,581900130373797246123438792862),(1637,1720444882482815007),(1639,1144052859925217472),(1640,11585127268431583174682),(1641,8523251547150365376681),(1642,13355938164705535516714),(1643,999917328870744259),(1644,9335124487216131555484),(1645,4612194985665668546608),(1648,131949784834132),(1651,981854544131186772),(1652,7416419872882147139732),(1655,1071983718196175011),(1656,8560329699926614810820),(1657,8818561578617231671459),(1658,13577366650333441122352),(1659,905329639316201622),(1662,1099002568590942386),(1663,6789163017631221293095),(1665,28110846098317549125206020),(1667,1044962122311262411),(1669,819754099503210553),(1670,1693453527530406009),(1671,864790095776915513),(1673,207264854720562),(1674,1724932538856071223),(1676,1878054926186668085),(1677,206716306628649),(1678,21103076649220553042591711637287256068),(1680,11437553315291949621270),(1684,7932955736791659724953),(1687,999917328870596761),(1688,569483248557709473859642834972),(1689,1720444882952609823),(1690,1693459025088544889),(1692,1080969476504428716),(1693,14351949740946371952644),(1694,628946084140271246017618886854),(1695,13134590733973505613865),(1696,1657421977235603536),(1697,14093884491596361588791),(1700,1603340845535633449),(1701,14362869881),(1704,11363577187812761837597),(1706,128657222557782),(1707,1080992566315311215),(1708,115461271246282647860666462),(1709,1603340846676647972),(1710,1751954682080706564),(1711,1333096278779002897),(1713,1040449725517078678),(1715,1040453574143393999),(1716,8523364151435908800665),(1718,14499523693536048365572),(1719,13423345785),(1720,9039976579837017530534),(1721,8892402627248079429833),(1722,544994935116832809),(1723,4169446102448839639090),(1724,999919528229396633),(1726,90069069184355891866329122),(1728,1720444882751512638),(1729,911215751445781187544700256296),(1731,9372026984762365821119),(1732,196271215050812),(1733,8560329705973794463902),(1735,1270064574820999191),(1736,109964048670807),(1737,208915598368813),(1739,1040445327000658083),(1741,1333096279584350215),(1742,8781690634857772146863),(1744,115463853326510728799469615),(1745,12765570287405265166362),(1746,104575551798932480008347677),(1751,128655746277485),(1752,1720444884228071486),(1753,134705074331846),(1755,131954818097264),(1756,14462634706242028232770),(1757,1711436585461309493),(1758,1720444883556819023),(1760,1720444882751307807),(1761,71938207566063035659657382),(1764,1711436583984922653),(1767,1711436585461309485),(1770,136352864600151),(1771,71939609532131683140452521),(1772,1333096279584350225),(1773,1603343596932210761),(1774,1720444884227596335),(1775,1720444884227678255),(1776,202317723713553),(1777,14093884491596361850967),(1778,117658147291287),(1781,1004420926081917090),(1782,1747441190875791432),(1785,117661368910023),(1786,2039932),(1787,1896077572711030825),(1789,1062978720179380399),(1791,1148544913472151727),(1792,3121467),(1793,1040455772025438319),(1795,1720444884026613847),(1797,7748648061243099940566988172492855),(1798,544997684500004920),(1800,23891640325),(1802,8892371093252916822070),(1804,72241988511440084516347958),(1809,73753219672018809186042020),(1810,112162871140533),(1811,1062978718233223331),(1812,107212853936277),(1813,69520023853916902279889046),(1815,1630365194897940554),(1816,1139515171880214698),(1818,14905212431228647825442),(1820,64684320570944889677881480),(1821,15235383493),(1822,106663500800151),(1823,1711436585126027349),(1824,563012082405703748),(1825,195721459228708),(1828,73751264213560904868102295),(1829,1058467972988494019),(1830,1657386792527847503),(1833,1711436585461571669),(1836,999917328870596767),(1837,131405465313438),(1840,1044945627757691016),(1843,1103503968926556361),(1847,9039976582034362949807),(1849,999917328870400153),(1850,195720318345284),(1852,102265051635863),(1853,1080966173539803194),(1856,837768498012176421),(1857,1103508917198708937),(1861,16711581748),(1862,16712114228),(1866,810731501515251764),(1867,70126220762172394527023240),(1869,873787398823288983),(1870,11437553315291882373142),(1874,900818889641467956),(1875,963869284424654900),(1878,999917328870793417),(1879,134704604430431),(1882,1103508917198708943),(1887,9187550532427431878822),(1889,9372081032906099441784),(1893,1067454278904684692),(1894,7932955736241568293017),(1895,4685796232327844858647966997840024),(1896,103915929772194),(1898,1085494517682479270),(1900,2089298664070889265111775794298884),(1901,269893900405549592242462785540),(1903,1071986469458690245),(1906,7121285486749557342374),(1908,1058459173606678686),(1909,864791194214801465),(1911,8781708641010212880551),(1914,112163139592373),(1917,7933005280234777591958),(1919,8523224525002509721750),(1922,869287647083937940),(1923,72846562344937562890952873),(1924,56826302738952798155849876),(1925,465521072037501322492722258073),(1927,1148549312122437783),(1930,71939646596776409353871518),(1932,127008827957394),(1934,5111761498442061877362437710626988),(1935,855784546662473897),(1936,594281343638898662748470952072),(1937,8560226109437932535960),(1938,571995401465880107155968999574),(1939,1040432131384615062),(1941,77077544364569200577241246),(1942,8523364145386782736542),(1943,1040435979809628329),(1945,1076489519061254295),(1947,8523364145388058042551),(1948,927847638929694901),(1952,4706091024656767464244714648445094),(1954,8781690634858913095846),(1959,1040449724778561682),(1962,8523301092793580413097),(1964,940910601334190783687191593080),(1966,4612172441275964235802),(1968,860287595661549730),(1977,9371765743541136859193),(1978,9298194960917522522197),(1979,117659959255191),(1980,9371810785588482990238),(1987,13135162773048992120900),(1996,74962256307203669542961260),(2010,73751596286482178951757988),(2011,131955757547603),(2012,1612349146919657510),(2013,13135216819544397938756),(2015,628946084214071732561583390922),(2023,76775940211555689762717816),(2030,9297996782744386895935),(2031,1144036915596476537),(2032,138554573144173),(2034,9002857884217955876921),(2037,8855274923878597517424),(2043,1135019818925662394),(2048,122608030015637),(2049,128656283213930),(2050,138552827412601),(2052,1711499815500619836),(2058,1135039062929309823),(2059,777501304935034428973220593690),(2063,14094393462681389490270),(2066,14094393464882962882654),(2070,128657222738026),(2074,927842140230459543),(2075,1144028117624897718),(2078,63475763726756775992746132),(2081,9002835366218879410324),(2082,864793395117137981),(2089,113262516879511),(2091,17047625854),(2094,9003029039697641357499),(2096,8707921672961711890605),(2101,7121258451955640090760),(2102,8523251547150365376687),(2104,986394981894971547),(2106,6247576424156337638436999453360148),(2109,1062978719843958959),(2110,117660227412026),(2112,8855301945476361740347),(2119,126458199482470),(2120,4259929638372363518329334689455885696635027460),(2123,128655746375789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475526 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a0c6c7790319 0x189401c832707d6 0x3afa014c0370052 0x119401481f5031a) (w 0x4da014c0390c4a 0x7c424f803f0c5e 0x1de4422869b0d32 0x1b4c35583991266)) (q (w 0xe4014813d0e22 0x13fc52740298c4a 0x4de6c4867e8073 0xc8462182330595) (w 0x16cc579413d894a 0xd44792418d9e9e 0x3cdc20d869d012e 0xbfc18088ba864f))) (q (q (w 0x34bc0c18bc711de 0x6321f5caef095a 0x1e045e3418d930a 0x12b40c6818307d6) (w 0x6361c28d2f15de 0x6343c18bfb0465 0x311a0c6c38501da 0x3c621f5c5850d16)) (q (w 0xfec4cc40e781ce 0x63e076818e88bb 0x38aa232c3410465 0x6ce3c083570366) (w 0x1dc43cf858d0ced 0x4c39e884489ff 0xc0e18183048acb 0x2e3a098c131007d)))) (q (q (q (w 0x2a9215ecddf057a 0x186c53f43059eea 0x2a042b88a7c8b0b 0x157425084d08b13) (w 0x191c32285248b1b 0x2a022d1c5bb0b72 0x17f451046118782 0x5c07c4647944a)) (q (w 0x5e00b813e81f3 0x35209fc019027d 0xc0401f40198032 0x2b6056803e81ab) (w 0xfa058c0b1007d 0x33c01f413b8276 0x336066803e819f 0xfa079c0f3007d))) (q (q (w 0xbfc06a403f826a 0x1ac209acf5501ab 0x160c057430185ea 0x194e17f8b9e815f) (w 0x2ba22c1c58319ad 0xed435b468b8e36 0x1a5611986f08d1b 0x17aa18fc659063d)) (q (w 0x60479945eb8d82 0x1ac67008b688d3f 0x5bc80b46b793e6 0x19ac60846cf82d2) (w 0x6f416d46d38cd2 0xb6e3f586790cee 0xb263b887750591 0xc6617380c30631))))) (q (q (q (q (w 0x18642d98e030f5d 0x1b663ef8a648b67 0x29d2378c7552121 0x3ac5d7470b8b82) (w 0x3a0442047198c6a 0x1040868e230882 0x14f450d8b2d09a6 0x6bc46c828109d6)) (q (w 0x149435681db0c5a 0x29342ac86a11dde 0x35c0768f3319de 0x3a0c5d787830466) (w 0x199c38c84a5160e 0xd1420683fc8083 0x114c5b68b110f66 0xa4c38e88ff11fa))) (q (q (w 0x16e45d4879101ae 0x14945268b2d03b6 0x1cfc6778d9d0d42 0x4c53c86ad0522) (w 0x18643188633012e 0x272c4c586670082 0x27fc38c84a5128a 0x29ca1feca690b9a)) (q (w 0x2cb433484fd0126 0x1294677846f0526 0x21451a409381da 0x2ea41b18b2d14ca) (w 0x3b452680930e22 0xff427e8a728127 0x16bc0498a710cce 0x1c6431880130c32)))) (q (q (q (w 0x29e453485cd13fe 0x2cb45d440938c66 0x1ab438882b706b6 0x8cc04b8cef03f6) (w 0x24c6b1877f0f06 0x18c4319801314f2 0x27fc38c84a50c32 0x30fa049ca690b9a)) (q (w 0x29cc59686e30cb6 0x33cc39b8b5d0372 0x7ee2528cef03f6 0x17ec3ec8c8f14ed) (w 0x23fc5328b83112e 0x1c246b9435b8f22 0x13ec596835b14e6 0x29c40fd889b0aba))) (q (q (w 0x1043c1823301da 0x24c583857f175e 0x29a42e689ff0e32 0x129415a84d48083) (w 0x11e5d080470d52 0x24e5348e7b1c7d 0x31b469781f31bd5 0x7046ad41fb8466)) (q (w 0xb2425b42b58de6 0x63c52642c9837a 0xff60dc8c2c86b7 0x12942c086290b69) (w 0x13563108b9688a7 0x1c2a07cc17f01f1 0x29a42acca6b0db2 0x28d404289fe8b5f)))))) (q (q (q (q (q (w 0x29d41b18369165a 0x14ca379c3350db2 0x16be2d78533894a 0x2992379c6f314c9) (w 0x1f84332470b8f9a 0x16bc537878b14ee 0x16bc36c84968b5f 0x1f6453b44978e16)) (q (w 0x1ae224bca65092e 0x125c36c82090d02 0x1eba2d7ca650fc2 0x1c5c535848f1d5e) (w 0x1c53681750512 0x1acc53986d90d02 0x2db44828b35092e 0x1c2c53c417591fa))) (q (q (w 0x5d62d78a1b02ea 0x1734535835b13fd 0xd743798a690b82 0x1b6453a81750f22) (w 0x29d4020855882eb 0x29a40ba8a6f0db2 0xd8c17089468083 0x29d40208cac82eb)) (q (w 0x58404440418db2 0x58643b83528113 0x64e5e887270325 0x201c04781c50cfd) (w 0x38f40bc813e8513 0xd6c0bc801686b7 0x12cc3ed8fe086b7 0x12ce79c8300892f)))) (q (q (q (w 0x4a2acc2f51971 0xb0a20cc4190836 0x8ca161c4ab095a 0x25a2d7c77f15e2) (w 0x16e42da80eb01ce 0x16bc2dc40e78b5e 0x11bc263876e8ccb 0x4c38482a9059a)) (q (w 0x1a946698eff02fe 0x1c2e0fb8ed5026a 0x4a2afc55f09ad 0x1a8238dc6310c6a) (w 0x245c07983510cd2 0x1c9e3f08b028e4b 0x396219fc33f10e5 0x2fbc08b47318c6a))) (q (q (w 0x113c26c8463019e 0xc2e022830b0ad2 0x62c0e58c050021 0xc5408b8119019e) (w 0x4624e84a1008a 0x3ca18ac727212d 0x1ac4644444f8cd2 0x1b643ef90808d63)) (q (w 0x1e0c20c8d288e67 0x316c4ca8d631806 0x34d41ae8b6501da 0x3a2c52387911a1a) (w 0x2eb450b87ab134e 0x114c75247359226 0x269c51d8e3f147e 0x291c52286ef0f56))))) (q (q (q (q (w 0x1cd418487df0e6a 0x294a39aca450dde 0xadc82947379bb6 0xf4c1e186d88e87) (w 0x17f45294751879a 0x2fe42db476d94ae 0x253c5be8a8c8f4f 0x1eee4898b8310c6)) (q (w 0x1eec184c6ef0611 0x1b64220843d0096 0x4172220c35d01be 0x1ef605787bb8cce) (w 0x31323f7c6ef1515 0xeec3ab86e70816 0x2edc5b688eb16fa 0x1d8c1ddc3db1192))) (q (q (w 0x355c542849b1c86 0x263c50e87bd0386 0xb8480a89cf1292 0x293c53d8a370fde) (w 0x1d7c220835d151a 0x1f443cd8c4b01be 0x2a2c3e284c50fbe 0x2a02220c7df0fa2)) (q (w 0x1b7c37084db09da 0x65c79985951bf6 0x16e430c86290c6a 0x417461b84ab0b6a) (w 0xeec24d4197831a 0x70c17087631926 0x287451b8d57150a 0xeee4e78949131e)))) (q (q (q (w 0x37c0cb8fe114f6 0x110435d83eb1516 0x150c527835d098a 0x65e22086bb031a) (w 0x46c1e3814d06b5 0x18a432785951ef2 0x12ac4e0838b0d42 0x417479983cd186e)) (q (w 0x70c1af83bb0936 0x29ec50e8a370dde 0x65c3d380eb149e 0x265406f8a8b0a86) (w 0x1aec0c684c507d6 0x1cd20a6c7c50882 0x1b640258a8d017e 0x333a025c7c5029a))) (q (q (w 0x11043ef804b0d56 0x315a025c7d10f8a 0x35c5dc81170c22 0x8343b88e9d029b) (w 0x22b46328d5b0cee 0x65e53e847f194a 0x392c67e89b10161 0x18646ab85811772)) (q (w 0x26e458485fb0c22 0x2a2c489891f0f3e 0x34843b8814c8163 0x22b463281970cee) (w 0x1bbc23f80b1194a 0x28745278a8b14fa 0xe443ef80df14f6 0x26540c687d10db2))))))) (q (q (q (q (q (q (w 0x2c60258beb0d56 0x2a34058877f07d5 0x12c5f587df0f8a 0x53632981fa8163) (w 0x3902058c0b10c49 0xff42cc418d8bfa 0x29ec2c4847f1ab6 0x1e7c4898ca5115a)) (q (w 0x1844377804305ee 0x1f7c06f8a7d0086 0x12c3e880b10722 0x12e3e887df1516) (w 0x2c656f872315b1 0x65e0ec82d50edd 0x29ea0fdc7890471 0x18745d442398922))) (q (q (w 0xc43242d58e3a 0x1ab460a435b8196 0xe4623f8b428717 0x9521ddc74d15a1) (w 0x2a9a12ac7df0f8a 0x3c45c043c78bfa 0x12b432043eb83e2 0x1dfc11986990d36)) (q (w 0x20403e864887fb 0x108c21080128883 0x3ac5c0449b8786 0x13b61538450898b) (w 0xed20cbc1970dad 0x2a822a1c2f512a6 0xf1c560458999ce 0x16162c28a80878f)))) (q (q (q (w 0x1faa2cacbed1c7d 0x190672085990136 0x1904281847b09cd 0x1c740b38aff10ea) (w 0x22b43d787b30546 0x1e7c4868b6d1226 0x1e7a151c5e10dde 0x140e10586ef1eea)) (q (w 0x190637c8b8908b1 0x19263ef90150455 0x1e622c2c5850f5d 0x19240fd80470fbe) (w 0x1fac26e8afe808f 0x47e32e8125023e 0x7ee836903506a9 0xf7e407887d07bd))) (q (q (w 0x32ac1398d5d0041 0x860e1836d07be 0x197c139c2ef11e5 0xf7e09c8b2e85df) (w 0x298c26ec3671461 0x1aee1498bb88c9f 0xdc2c887c715c9 0x2d2c00d8e608dcf)) (q (w 0x1140e7838d0022 0x1d347b98afc8e9b 0x172450a8a9f12e6 0x182c5738aaf0b9a) (w 0x2b9400385fb06fe 0x1b9c55e8ae10b22 0x25ac6944007806e 0x16622c8c2f518da))))) (q (q (q (q (w 0x2c7c283850f024e 0x1b9e1198d688a0f 0x1d36031805f0c2d 0x58a3afc60118ed) (w 0x21cc4ba892d0cba 0x9c4497416385c6 0x58c417884d0252 0x1a4033804d10b6)) (q (w 0xb8c4398b8313e6 0x30c339831a82c7 0x27cc5dd887302c6 0xb8c1e985fd1706) (w 0x25cc1b189c682c7 0x15bc2c789db062e 0xb8c2e689bb02c6 0x17f44ef8bbb07a6))) (q (q (w 0x1d8e3ef89ce82c7 0x1f6c3ef830901bd 0x27b2184cb83060e 0x32240b1876f8ec6) (w 0x27d20b1c9d71706 0x2e0c6dd47a78416 0x1f1e36083148f7b 0x24ba3f7c06d0251)) (q (w 0x15f62ec857d033a 0x20164d789691601 0x1f1e5c187c713e5 0x206e56186631551) (w 0x1e8a40fc1a716d1 0x1e7401b87cd0c22 0x248a417cb8307a6 0x27cc42d82e30afa)))) (q (q (q (w 0x15f65c183d30f46 0x2da45ef87ef04e1 0x30c439812902ce 0x27cc42d82e30b1e) (w 0x2e0c22d83d30f46 0x213c1ad83af0bfa 0x1fcc4078831104a 0x216c17184bb096e)) (q (w 0x27cc288802302c6 0x2e0c1e987a3028e 0x1b045dd83d30636 0xb8c5c189f3062a) (w 0x26bc6ae8c9884e3 0x21cc138836f017a 0x8c658830902c6 0x1e8c0a389f30a22))) (q (q (w 0xb8c1e9831b1706 0x12ec3f940bd9776 0x27cc2888163104a 0x9c65c183d30f46) (w 0x27413881050195 0x8c65880bd0b1e 0xc6c5c187a3028e 0x2765dd82e307a6)) (q (w 0x58c300857d1015 0xf4c3d18511004a 0x2745c189f304ee 0x43e383ae817b) (w 0x163c45f80bd0bb2 0x213c42d8bbb062e 0x19cc4398277101e 0xf4c3d189f30a22)))))) (q (q (q (q (q (w 0x58c04e80251706 0x2f8c45f400185c6 0x58c5dd82e306de 0x144404e8277004a) (w 0x2e0c4f983d30f46 0x26ac50780bd0b9a 0x1ef418487e115ba 0x4163de8aa88197)) (q (w 0x21cc83a89731f6d 0x116c00086730626 0x26ac05e8ac3020a 0x1ef45dd82e3060e) (w 0x27cc1e980cb013a 0x207a000c7e11706 0x294094806d02ce 0x216c1718c2b075e))) (q (q (w 0x203c42787f31062 0x1e8c2888163004a 0x2e0c4f9827707a6 0x1f8456e406d813a) (w 0x600083090f7a 0x2f7c0ce85d900d9 0x1e8c04e885b16d2 0xec2052cb8307a6)) (q (w 0x263c05e806d0006 0x20c443980a50812 0x216c17187f30ce6 0x27413b802502c6) (w 0x27cc1e987a30a22 0x29f2036cb830002 0x116c03640018002 0x2b82000cb830002)))) (q (q (q (w 0x20bc3de800120ae 0x1b63f08ae08003 0xdfa04ecafd15c1 0x19b427c807120c2) (w 0x298c00384dc80e3 0x2a7c50a8d7908a6 0x17042e485cd157a 0x2b8457e8aaf036a)) (q (w 0x1e2fd822b15ca 0x1b52052cddd0581 0x7fc067801309ea 0x2f6333869103fa) (w 0x199c3508f3306ad 0x4162e089d68197 0x358c38c8cc90465 0x2c2e4810b13a6))) (q (q (w 0x276c3c7866713ae 0x4144ed823f020a 0x82434286670656 0x22c043821903b6) (w 0x3ba2094cd5f0372 0x8740db89d30e32 0x8fc5958233005e 0xc8c333810513b6)) (q (w 0x76c10486850252 0x6e404580870432 0x1a7c2dc41299abe 0x51e25586a10b6a) (w 0x1e0c1da810513b6 0x82434286670252 0x22c043821903b6 0xa5433381468253))))) (q (q (q (q (w 0x2a0a3c783076a 0x51c19789cf0712 0x76c0dc81290f1e 0x21c34282191abe) (w 0x26ea094c2090116 0x17142e789db18da 0x3cca0a3c6a513a6 0x2e2c094416781ea)) (q (w 0x27c2094c791120a 0x4a43b7419d8fa2 0x277c4b980828253 0x20e3cf89d70bfa) (w 0x31744ca80bd07a1 0x1d844f486a5028e 0x2340418915192a 0x20e17a89010116))) (q (q (w 0x20c37787e113d1 0x26ec4e389c307ea 0xdc41b3836d139e 0x4a4104876313da) (w 0x1a3c66c408393e2 0x24040ee80bd0196 0xfd417a832b0e02 0x271c4e183f71122)) (q (w 0xd9c1b689cf1376 0xd74333820906e2 0x27b205ec0830252 0x20e04180bd0fa2) (w 0x8543ad848f1351 0x1ff43ff88eb0982 0x352446888d3176e 0x27c44eb86ef08fe)))) (q (q (q (w 0x1e1c0e189e913a6 0x23474686a30d52 0x376205ec08b010e 0x27b4065c36d0ff6) (w 0x199c04180bd0253 0x27b42e489d2828f 0x20c4eb8667017a 0x35a41b389c6836b)) (q (w 0x17045d689db0f22 0x1bbc3b088ed0016 0x275c0da86a513d2 0x2344f881471386) (w 0x2f44f6877b0116 0x270a0a3c6670106 0x27b40a3878b0196 0x20e3338083017a))) (q (q (w 0x357a05ec7d9139d 0xdb4065c79116c2 0x22c0438214828f 0x1f744f641b58386) (w 0x6d45c589051a36 0x273c041853503b6 0x10640df41b59386 0xd7c0ed89c70a96)) (q (w 0x8544e789cb06ba 0x23ac42181631bb2 0x199c045808711da 0x27c44e181c30106) (w 0x27a43778761017a 0x27c4045808d036a 0x3ccc2dd4163817a 0x12945e08719012e)))))))) (q (q (q (q (q (q (q (w 0x275c00585c113b6 0x274a04bc9ed0cce 0x27b404b81b5805e 0x20c0b189cf0fbe) (w 0x17f418a8c788107 0x20c4eb845313be 0xbc4e9810513b6 0x272c48389ce812f)) (q (w 0x277c2b8887305d2 0x31b44eb89c708a6 0xbc4e9810513b6 0x2e2c10c800b03b6) (w 0x196c3c888ff120a 0x21c04b89f10f16 0x19c04188150116 0x1ac0288069009a))) (q (q (w 0x274a043c78f009e 0x41401789db12de 0x271c4e789bb005f 0x21c04bc36706e2) (w 0x234371875c810f 0x20543a982550116 0x144034804d00ce 0x1dba0b1c04f00d6)) (q (w 0x37dc4764087810e 0x27a412a875d036f 0x1ba4045808d0fb6 0x1340338083102a) (w 0x13c035805100d2 0x58a0dfc0871386 0x1340338815036e 0x13c035805100d2)))) (q (q (q (w 0x27a404180871386 0x4a40df89f10f9e 0x32a041c0871386 0x27b404181b9012e) (w 0x17344eb40878ec6 0x21c0a389c2812f 0x1d8c4f680830372 0x21e3ee89ce8107)) (q (w 0x20c69887c50f4d 0x13c035804d00a2 0x21c4f4806700d2 0x1f344e74087833a) (w 0xfdc7da40cb93ea 0x3782094c2f50f16 0x27b44f487171322 0x1440418d31010e))) (q (q (w 0x1a4027806b009a 0x1363fa80cb00ce 0x270a027c2fd1dc9 0xd9c4e3836d005e) (w 0x1341b889bb139e 0x316a017c08713da 0x25c4dd804d808a 0x4144ed802f137e)) (q (w 0x270c04289ba80a3 0x1444e3836306d2 0x273c0da802f137e 0x1461bb814c805f) (w 0x39242da81cb0465 0x1bbc05e89f080cf 0x3254045808d0ec2 0xbe0178791120a))))) (q (q (q (q (w 0x1dbc01787f513d1 0x3a6c0c5890e805f 0x199c2b2869b03e2 0x3da034c6ab0e5e) (w 0x128c034872d0d2e 0xe643558045093e 0x1ae3bd84c480d3 0x20e2c2804318b1)) (q (w 0x1324043c61117ad 0x1b641848a8a8117 0x24745c1808b0086 0x2a1c009806b0106) (w 0x8ac388872d0e7a 0x3cb2045c7871d1a 0x21c545406b80d6 0x1b646dd84c8811b))) (q (q (w 0x1e1c746808d0086 0x7c4035816a812f 0x1aac034808b0d36 0x41c3e286670e5e) (w 0x1aac1f5853480d3 0x1ae39780130ef6 0x3c40f887951e41 0x4c024806b1702)) (q (w 0x1aac25584ad0596 0x1a43bd86670e5e 0x392a034c0690f32 0x135c73086510c9a) (w 0x2e0c04b808d008a 0x8ac3cc8083123a 0x1f143c38801150e 0x1a434c8711020e)))) (q (q (q (w 0x1cf403086670d56 0x199c35580690d32 0x7c476840618ef6 0x1a62248245048e) (w 0x5ea030c7df00c1 0x1ae03e807f0936 0x29a453b866314d9 0x21dc369832c8117)) (q (w 0x7dc79783771e4e 0xe943d9408d85ea 0x2dd428340978bc2 0xbc416857110ba) (w 0x115c61084e6817b 0x5140a085990bc6 0x2bfc43a80bd00aa 0x17f42b8885d16ea))) (q (q (w 0x2e0c71f866304f2 0x187430f879111fe 0x1ba42734055805e 0x2eca05ec45710ea) (w 0x82c4db40cb85d6 0x3de24e80d481e3 0x4164c787e11355 0x1f643e680f11365)) (q (w 0x194a078c105131e 0x129407341058702 0x16bc58341078d5a 0x3caa0a3c4a50d5a) (w 0x2ebc6ff823301ea 0x263a0a6c633160e 0xe244ab41638f9a 0x100c4c783e10016)))))) (q (q (q (q (q (w 0x27341a3898b1306 0x3c44d180331d3a 0x2c440b189b703d6 0x2e2c10c82bb11fa) (w 0xce0188035120a 0x2a0b5c411131d 0x3c44d1816b0602 0x5ae019898703d6)) (q (w 0x18643bd8d2f0015 0x198c1e680970656 0x3c44d185710bfa 0x26dc0f582f5132e) (w 0x1114005409782c6 0x4a44d98097133e 0x5ac4c5898f06ea 0x2e0c0f580f11346))) (q (q (w 0x23f45b688ff10ba 0x24145c582170372 0xcc4c38031006a 0xc46cd89828063) (w 0x26bc3c889051716 0x7f434a403183d6 0x12cc6368081095a 0x25ec4c1898f01da)) (q (w 0xd9c1b8836d130e 0x26bc07889a30062 0x7ac4d7879303d6 0x1c2478a4031932e) (w 0x41c3c940339202 0x3c44d185c91326 0x25fc4cb81eb135e 0x18d438440318062)))) (q (q (q (w 0x8b4621844e806b 0x1294356837d043e 0xc42e6897a812f 0xc60f589af132e) (w 0x1e92078c6311acd 0x2c6450d41298da6 0x58e1e683e10cc6 0xeb4388839d1451)) (q (w 0x30645b688711b62 0x286c48682e9080a 0xf8402d86630a2e 0x5ae2fd83cd1dea) (w 0xcac19681a90159 0x3a0c58386a10b06 0x1c5c32b8a27094a 0xba458488f30e22))) (q (q (w 0x1da20bdcb6d1432 0x3a0c5d787290452 0x1c545138a290e32 0x1f8451587d90e2e) (w 0x31bc514419d810a 0xaac1528cf5036b 0x100c22882bb05ae 0x28ac0ca819d0f62)) (q (w 0x1f6451783890fc2 0x26740e941b7810a 0x6fe3bc877f0656 0xb5c15582a50369) (w 0x100c5c18451191e 0x6740db87b111d6 0x2db40bd8b2d037e 0x122c0ca864b0bf6))))) (q (q (q (q (w 0x28ac512816b0e9a 0xe242e08a230fc2 0x286451087d9145e 0x6ec3cf416b810a) (w 0x17ec0b5890d02f7 0x2143ec8a2f0fc2 0x676229841c82d7 0x28ac3ec8a2f02d6)) (q (w 0x28842e08a230fc2 0x1f34518416b810a 0x5ae042816b036b 0x28a437084db0db5) (w 0x2174647879f0bbe 0xabc3d9891d1706 0x26e20dbc403056e 0x1b6c50d84db07f2))) (q (q (w 0x1d459641eb91ea 0x289c4dc8d710cce 0x31f4486871716da 0x14940f586e11c7e) (w 0x7ae00981b71432 0xa940f58c8b1451 0x114415d82a70556 0x18c400981b70712)) (q (w 0x122c32386190c6a 0x288c3e68a31144a 0x6543f08a2b0b82 0x21451087d9145e) (w 0x1f64517861902c6 0x286451087cd1462 0x5ea0b1c085144a 0x5ee517891d1706)))) (q (q (q (w 0x2c1c5d78f330a49 0x289c38a8a290e32 0x28bc0dd820b0fee 0x19542a8855d1456) (w 0x1f64517864702c6 0x5ac3e68a310fc2 0x28842e08a23032a 0x1f34518819d010a)) (q (w 0x1f6451787e11456 0x21451085c11446 0x289c229891082c7 0x288401b8a310416) (w 0x1f643f08a2f1456 0x5ec4dc416b810a 0x186c49c8a2282f7 0x17f40bd419d8c32))) (q (q (w 0xbdc50d819d145e 0x2145128a21036a 0x28640b587e10fb2 0x29820b1c163010a) (w 0x5ae0b183670fb2 0xefc35086cd0e0d 0x5ee3ce8c35093e 0x150c3a184cd0231)) (q (w 0x5ec2318c350d42 0xa1c22890371ec2 0xbe417b87830f02 0x6543e6879d076a) (w 0xefa0bdc389010a 0x1e0438784850a32 0x30d40cec3b50f06 0x5ee3ce87cd02f6))))))) (q (q (q (q (q (q (w 0x6740dac7cd1869 0x5ee3ce817b07e6 0xefa0cec79d0369 0x6d62f5848509b6) (w 0xf3477a865b0e2a 0xa9c36b845114b6 0x1a8410082ad1ec2 0xbe43c187810712)) (q (w 0x21437783b5093e 0x6d477a41b794ba 0x296c228865b079a 0x1bbc70c82b70556) (w 0x296a0dac71114ba 0xefc65284ef1c86 0x336c24289130422 0x1bbc1e68ef50f42))) (q (q (w 0x24e42d98d628377 0x1d64474823516da 0x298c52e87830f02 0x17ec267865483d7) (w 0x10e445381190306 0x114420190370e86 0x6d40dd81eb0576 0x298c0db87110d22)) (q (w 0x6742a186ef0f9a 0x1e041c48a5d02f6 0x58c1b383b50f06 0x65404282f702d6) (w 0x3124151416b8fc2 0x1e7c4868b6d1066 0x17f42b886ef0676 0x295c0bdc02f0062)))) (q (q (q (w 0x186452982350c52 0x29843e68a631282 0xd9c3f08a5d0fb2 0x25040bd419d82c6) (w 0x114c61a41b594ba 0x1f843ec87cd036f 0x295a0ddc16306ce 0x298c11a81bb036a)) (q (w 0x1f843ec8a610f9a 0x6d60b1836714a6 0xcbc3ab80911c05 0x134c45481090aae) (w 0x19546ef851f103a 0xfcc2808563165a 0x21425a8ef507c2 0x1bbc5318389032a))) (q (q (w 0x12942bf8a5d14c2 0xd9c61a8baf1d06 0x1f340b587d902c6 0xbc018819d0fc2) (w 0x1a847998a5a8377 0x6e40e680911c86 0x32545b681bb0656 0x244c48a890d194a)) (q (w 0x2ebc38c879f0466 0x15fc58384a51d06 0x187c52a8c350dde 0x2142fe861d0c36) (w 0x29843e68a630712 0x1f8452e816b0fb2 0x58c1b38a53033a 0x182432a416b836a))))) (q (q (q (q (w 0x1f640db419d8ac6 0x5ac52b81b5846a 0x58c1b387e10f9a 0x1f8401b81b482c7) (w 0x5ae3ec8a610eda 0x1f840dacafd14b9 0x5ac3ec8a6102c6 0x2184152845082d7)) (q (w 0x6ee83e81b78826 0xf341f08e7b0f41 0x2e0c5b689b90376 0x3f7c3c888ff11fa) (w 0x65430c816b02c6 0x18ac31780130fc2 0x1f6480241bb8712 0x350422841bb8376))) (q (q (w 0x363a0f5c4030f5a 0x7fe1d683b30282 0x1940d2826b1afa 0x344418884f11e6) (w 0x454406806f0d5e 0x69606b8b9d0056 0x32cc2028b09128e 0x174c83e82e91a42)) (q (w 0x2c445b688ff10b6 0x6dc148879111fa 0xbc01883891dea 0x58c0ca819d0fae) (w 0x2b9a0dbc1bb02d6 0x6945844007800e 0x34846d084051966 0x174c1c482e90fae)))) (q (q (q (w 0xc45888b6d10b6 0x23f447f907d005e 0xbdc1ef41a58f22 0x80677a815f034a) (w 0x1c42f3813b0bf1 0x1b8439384f71012 0xdfc2fd80130f3e 0x1e4447f8b83200a)) (q (w 0x804009855d0caa 0x58c0b5819d0fb2 0x1c60ca81bb036e 0x1c66586c3128d) (w 0x157432a8071034a 0x2c440db82010026 0x58c3c888fd16da 0x6743ec87e102d6))) (q (q (w 0x2bf2003c1950376 0x2abc57080718bfa 0x2a8a0d2cac915ce 0x6942e0842f1b02) (w 0x6de47e8b6d1076 0x31bc22882630dc9 0xf1c38884030cce 0x378c3d787b315fa)) (q (w 0x2aa42c48aa30f96 0x1e4447e8b6d155a 0x394c55d41bb8b82 0x6ec5508ab1156e) (w 0x2e0c0db82f7034a 0x3bd41c4879111fe 0x6540b180850fc2 0x1541364201800e)))))) (q (q (q (q (q (w 0x2adc76d8c630282 0x31dc2e089551562 0x178210ac02f0062 0x16245518edb0282) (w 0x31dc3cf821512a2 0x2aea10ac02f083e 0x2e0c3eb82150376 0x23f45b688ff10ba)) (q (w 0x1f5a0ddc3a10f22 0xbdc0dd4215842a 0x17ec3c881b707c2 0x58c0428389060e) (w 0x1404003819502d6 0x6ee3f087d90402 0x23fc42e8b830429 0x8563c888fd16da))) (q (q (w 0x85420187b30e71 0xe841f0900508a2 0x1e4447e81b716da 0x110416b8389060e) (w 0x1f840dd88970c32 0x80403185010ac6 0x2140ca80070fb2 0x1b92003c16b02c6)) (q (w 0x33c78441b7854a 0x1e3e680068377 0x144a100cd8708a1 0x4ea10ac081206e) (w 0x104c2b0886104be 0xf8424e84a10026 0x9bc6be421785ee 0x213c4398cd10766)))) (q (q (q (w 0x20a403780a1013e 0x34846d089470a76 0xba458489b9080a 0x27e017803110b6) (w 0x28653781e11435 0x251c29d80031051 0x2c244dc8405013e 0x2c444da80a105d2)) (q (w 0x241447e8b3516da 0xbc018879111fe 0x286268848f0007 0x242c2dc866b0525) (w 0x4520f0c4fd094a 0x85a08ac0cf0526 0x12741da800307be 0x214080848f094a))) (q (q (w 0x1c2cd816b02c6 0x3c2c0324217806e 0x258c7f08c788433 0x8a62028bb4843f) (w 0x2b7c53b8ad115ce 0x147c35c80a0845b 0x1e3c2cd80850202 0x5ac00385630f9a)) (q (w 0xe9458940a182c6 0xa1439c85e105d2 0x28c45648a7915a6 0x23f442e8b6d1ab2) (w 0x356439c426d91fe 0x23f41368b6d18ee 0x28432a86190f22 0x2142b187cd045a))))) (q (q (q (q (w 0x1f640ca816b02c6 0x1ce411483048143 0x8b463b881b0116 0x8a63c888ff1706) (w 0x664020809f0349 0x24e43a682190ed2 0x8a41368619112e 0x23fc47e8b6d1622)) (q (w 0x2141c481010f22 0x8b40508ef50b36 0x5ac00387d90f9a 0xe54690409f82c6) (w 0x1f340d28b250006 0x1e4447e8b110c9a 0x58c0428101013e 0x1c3ec859b02d6))) (q (q (w 0x4c13187e68007 0x18d431890250f66 0x17b41e1409f8c32 0x1ecc5b184030432) (w 0xbdc1f08389204a 0x7ac3d6860e8143 0x2b340ef805483d7 0xc44b28a2b1586)) (q (w 0x7ac3d883bb0a06 0x27c44b85510142 0x2e0c64a8b3516da 0x1e4447f890511fa) (w 0x58c04281a50f96 0x1f3417b83a1032a 0xe243f0800307c2 0x10ea02ac7d9000e)))) (q (q (q (w 0x2b9c1428739036e 0x104c04f84511592 0x23fc47e801316da 0x19543c886190c62) (w 0x21402a856301a6 0x1f3417b819502c6 0xe243f0800307c2 0x87a02ac7d9000e)) (q (w 0x3b7c2c6409f8f1e 0x10543d880130e22 0xf9c16b84510806 0x1e4447e8b6d013e) (w 0x6fc35c81a50e52 0x1f3402a85fb0e9a 0x1e3c00183e105ee 0x1f640ca8163010a))) (q (q (w 0xe1c480070fc2 0x67477a82170b69 0x65400186290b02 0x3ccc1004003800e) (w 0xf243508215089a 0x73400b81dd0122 0x15fc119832b07ea 0x24e42da8e83175e)) (q (w 0xe243f08195010a 0x156252871908a6 0x1a846778f6109d9 0x1de4048cba90e22) (w 0x2ffc677409f894a 0x242050c6190466 0x65404f832d0da6 0x16e41c4808502c6))))))))) (q (q (q (q (q (q (q (q (w 0x2460018007094a 0x1c4458888d50d41 0xb7c3c88ba911fa 0x16e406b80910f02) (w 0x18c400981a50142 0x5ac0b180550c32 0x1f6425287190fc2 0x156003800308a6)) (q (w 0x2db45888e0b0115 0x1e4447f88fd1706 0x22c3c081288117 0x4c0d280a10b72) (w 0x22e22984a50c62 0x23f453b8b111a41 0x17ec0d2879118ee 0x22c5d7844b01ae))) (q (q (w 0xf3477a83e10ac6 0x5ac0b1808500aa 0x1c641c487e10fb2 0xe003800308a6) (w 0x109c03a40078f9a 0x22e2658a7480ab 0x2461ab80f906a5 0x23ea04fc03105e5)) (q (w 0x82c51540a187c2 0xbc40340f9944e 0x58e0178b1e8253 0x1620b5c02f1015) (w 0xbc4074059805e 0xc4017806e833b 0xc4017880c80df 0xc4017881c834b)))) (q (q (q (w 0xbc0188812837f 0xc4017881683bf 0xc40178afe83d7 0x85601887e48403) (w 0x1d9a10bc0310fd9 0xc400442198062 0x87e01887f08013 0x8a601780311a39)) (q (w 0x34ea116c0310fd5 0xc46b6426d8062 0x9c601886f684df 0x93e018802f049d) (w 0x1ca13bc02f1db1 0x3572039c02f0062 0xc439542858062 0xc44624287805e))) (q (q (w 0xbc43d4295805e 0xa9601887648547 0x1f4a153c02f161d 0xbc0be42ab805e) (w 0xbc01882b882fb 0xaee01783328573 0xb2e018802f1629 0x1bc2047c02f011d)) (q (w 0x21fa16bc02f0062 0xb6a175c031005e 0x12ba16dc02f0062 0xaa179c02f0062) (w 0xa22015c031005e 0xbc08f4289805e 0xc4010411f8062 0xbc4024021805e))))) (q (q (q (q (w 0xc601880ca805f 0xaea065c2150251 0x247c2f085df1372 0x7aa15dc8b91226) (w 0xffc52f42f9842e 0x2b5a182cd0b145a 0xc543cf4317916e 0x290c1b18a5a8647)) (q (w 0x524681432f95ae 0xd1e71285608667 0x1d6218bc255062d 0x14c40c8435b9bba) (w 0x247462f88df0d06 0x1c5c5ee87af123e 0x19bc36e41918cc2 0xdfe0c088f086bf))) (q (q (w 0x1ea1cac1df1bd9 0x21d4100407b8856 0x199c39e86de873b 0x1b841af8fe0874b) (w 0xe761ce84e686bf 0x44a048c2ff0121 0x220a089c18b1d36 0x129c7df43ad85ee)) (q (w 0x1f7c54043af88d6 0xefe38e82008763 0xc2a15ec71f0579 0xe04674430b8d66) (w 0x90c1418244878f 0x5cc0bc81188487 0x5e60e18b7682e7 0x19fa122c4a30abd)))) (q (q (q (w 0xd5a141c7911672 0x5e21e4c38117de 0x3834570417986da 0x7dc7a043d195b6) (w 0x32a1bec37d026a 0x802065c0c30192 0x6a410143df9096 0x80e15687be8353)) (q (w 0x78c18f82191b71 0x78e46b88eb1792 0x19ea10cc4530c49 0xfc1e243e7850a) (w 0xfae3188e66807f 0x237447985db03a9 0xfde05f86d887e7 0xc21fcc2a51145))) (q (q (w 0x31ec191403189c6 0x31c50143ff84aa 0x1c942de441d9472 0x146c2568233083f) (w 0x10b63a3842c884f 0x8e01380230b31 0x10e63e287db008d 0x10ee3ce87c50c91)) (q (w 0xe6c39e87191cb5 0x4f43cd8bc10d3a 0x1aa425287df0cce 0x11063ce84390876) (w 0xe6c730810d1805 0xc843cd80af1a7a 0x1aa425287df027a 0x1f7c633410d8f8a)))))) (q (q (q (q (q (w 0x1f141158441021a 0x14ca086c79d0872 0x436086843b0d52 0x4c71d886d0ac1) (w 0x18d4181878519e2 0x16bc411864d0c62 0x19940a38383015e 0x10e425281070a66)) (q (w 0x1f7c80a86b50fbe 0x1e743e2822b021a 0x186c0bd410d8fb6 0x22b40118a7f027b) (w 0x17f42b88bd71226 0x10c1d880df0643 0x1f14115810d0fb6 0xf144b08400821b))) (q (q (w 0x199c26d811d0daa 0x177c2f084030e22 0x186c6c08e0707fe 0x24345b6883314fe) (w 0x17f42b8879d17ae 0x1f1411580430762 0x18412a8082823b 0x432041c22b0706)) (q (w 0x2fc115410d8fbe 0xe44be42558db2 0x1e7480a83830dde 0xb8c06387c50456) (w 0x189201cca01150e 0x247401c8b9b0106 0x411436c830904aa 0x1f14023810d0fbe)))) (q (q (q (w 0x11c3ef8a370f3a 0x28da01cc79d0f8a 0x20e3ce87c5008e 0xe0c30c828f1875) (w 0x1f141158147020e 0x2db44898863202a 0x41141158663121a 0xec43ce87c5008e)) (q (w 0x43404180390432 0x1b641158083017e 0xe63ef87c5021a 0xa631280610051) (w 0x331201cc7db0071 0x1f6c01c8a390096 0x11e01c8a391d2a 0x1892041c0390a19))) (q (q (w 0x1f1412a8399005a 0xec2016c0470106 0x12c01680430642 0x1f141158a870106) (w 0xb63ef87db0072 0x8ac6dd87db1fd5 0x1b640168e8d0f8a 0x307c29f40478086)) (q (w 0x1b641e982e30072 0x218c0168e8d0086 0x32a086c0471226 0x86637d86f90cbe) (w 0x35245a984770636 0x280c4fc80770386 0x3294431810d126a 0xb8c1e980471226))))) (q (q (q (q (w 0x3a3401c80430db2 0x11dc10c4047805a 0x1dc6a4859916a6 0x4360e180231406) (w 0xc6406283d90595 0xdac2cc801f063a 0x12a40e1810d018e 0x329445688630046)) (q (w 0x1bbc3ed8152803f 0x17f400f89131c7e 0xe402383b10ae2 0x280200fc02d1d1a) (w 0x11e3778a0f0fba 0x3160168e8d018e 0x196450680611415 0x38fc489814f0cb6))) (q (q (w 0x1074063847f018a 0xec42b88e8d0072 0x316016801f0052 0x22b448980471c7d) (w 0x15c401c80770b32 0x7c01483b10bfa 0x3ba023c0c5005a 0x1bbc01c80d90fba)) (q (w 0x196c17083f280ef 0x16ac54b8a5118fa 0x2a6411280610706 0x38fc48685cb0fb6) (w 0x1f14115804700ee 0x17f474680390f3a 0xb400f80290762 0x11e6ed8a84803f)))) (q (q (q (w 0xe403087df0ed5 0x1bbc71f8913194a 0xa41d887db01be 0x2943b04061805a) (w 0xb6c06588530aaa 0x30c48c865d038a 0x16641108d5b0192 0x8c030822508fe)) (q (w 0x32944568c9516da 0x38fc4898915121a 0x37c2b885fd0dde 0x82401487db0762) (w 0xe43ce87c50456 0x472011c02d1d1a 0x63c39980298fbe 0x1df43e2822b070a))) (q (q (w 0x7c06f8023005a 0xa412a40618c4a 0xb4746877d0f8a 0xa631280df0046) (w 0x244c53d8ca5008d 0xabc043823700ef 0x10c421b8f450086 0x15ec03c81431ef2)) (q (w 0x18406f89950f8a 0x8c31280290fbe 0xe40168779003e 0x1dc80440438f3a) (w 0x11c06f40778e7e 0x244c652803914f6 0x39bc1fb40478f42 0x1f7c03b8043008e))))))) (q (q (q (q (q (q (w 0x3a3401180df0c4a 0x1f141158039005a 0x1b8436b8314810f 0x1f7c06f8077010e) (w 0x1d4401c87790c4a 0xb43be8e8d0086 0x411418a8046810f 0x7443ef88b10c86)) (q (w 0x4c04382ad0046 0xa4262862501e2 0x316016877b003e 0x1b6421e85fd0d61) (w 0x45c5dc81110762 0xab415880c504fe 0x1f7c02180870492 0x3a343be87c50f3a))) (q (q (w 0x18401c8023132a 0x131431280f10026 0xb43bd801f0052 0x171c35d82368047) (w 0x1d443778077008e 0x1e5c0578d8b03b2 0x3c40098023072e 0x37c3128029098a)) (q (w 0x1df43bd87790072 0x7e00f802d1d1a 0x8e0c580e90231 0x20e200fc7db003d) (w 0x3602014ca7f0072 0x12c041402d8b2a 0x1e2401c87db0052 0x1e9200fc7df003e)))) (q (q (q (w 0xa63358669019e 0x227201ccd0709d1 0x4141194043842e 0x12e0378856808f) (w 0x28fa030c2e10d89 0x1de47f87bd00e6 0x2bc11980f30b71 0x20e25286a51886)) (q (w 0xf8420887e104f5 0x2a8a043c19506f2 0x3161d88ac50b9a 0x396a065c66700e9) (w 0x1b7436b874b0a8e 0x37e1a8887681b3 0xec456285c11545 0x25bc00340e99562))) (q (q (w 0x3c64e481e881df 0x8cc493871b1a5d 0x3a4086c10501da 0x295c1b68a251502) (w 0x2b141b78a0906c6 0xc3c3d040e98762 0x28fa08bc6790223 0x64c16b40e981d2)) (q (w 0x3bc504411d8cb2 0x17242e68ab11526 0x53e1d88ac50b82 0x54e6ef81df0555) (w 0x2a020c5c99518b5 0x74655180e9029e 0x2b120a7c14f1545 0x1a520ecc3b10f22))))) (q (q (q (q (w 0x58a0f4c9170e4a 0x104c48442198df2 0x169c11688728443 0x2744100802b01b6) (w 0x1c7c52b82e1128e 0x1ec43d98b9d0822 0x1dc5b68b1114da 0x2b0c0ec88ff11fa)) (q (w 0x53c51f89590fc2 0x2b243ec8ac70806 0x3a41d88ac50f9a 0x7440ec40e9829e) (w 0x58c1388b1a83b3 0x1ebc3d888b306b6 0xec456281d112b2 0x259c0628a0883a3))) (q (q (w 0xbf40b283c3036e 0x4a40ef817514ae 0x1d4c0a78a3f12b2 0x3161e683b1158a) (w 0x8de0b289311449 0x1bc42b89311b05 0x142c11b8a5702ea 0x1c7438f8abf018a)) (q (w 0x1e843cf81d10e2e 0xec4562814f147e 0x29b43778b83176e 0x1dc64a8b6d1622) (w 0x76447f890511fa 0x1de074814f12b2 0x1da062c3db17c9 0x23fc5c180c510be)))) (q (q (q (w 0x28fc3e68ac903b2 0x1f645634077829e 0x1f84561407780ee 0x1534009407780ee) (w 0x221a062c2b70306 0x1d6418f80b704ae 0x324c3718e0d0d8e 0x241459a8c9511be)) (q (w 0x1e4447f8bb715aa 0x1de03b8a8081d3 0x126a023c0471a5d 0x8cc0fe8265047e) (w 0x32e17a86670196 0x53e11982650501 0xa4a0c1c40b13c9 0x69446041d18b06))) (q (q (w 0x3d47998f44834b 0x106462a800f01aa 0x3e33381f7047e 0x30020ecc2e7042d) (w 0xc0403d80ed0c8a 0x8cc5c380ce846f 0x277212ac1fd1276 0x8ac57242578cde)) (q (w 0x9ee36c8a748457 0xa7213fc79d1be9 0x7e13f8671003e 0x2a1213fc2fd1655) (w 0x150432a42819926 0xa0450e428f8a9a 0x9461ef82508503 0xa20d5c1ab04d1)))))) (q (q (q (q (q (w 0xdfc2dc40298f02 0x34422e42698b6a 0xdc03b429d80be 0x47e32f811e8557) (w 0xfa05cc0cd0171 0x7c544403f8606 0xc2600f8af8855b 0xc7600f8dd51571)) (q (w 0xc8600f8eeb1511 0x2fea01cc0390d31 0x7c35f435181ea 0xdfe00f8ace86b7) (w 0x291a1c1c01f1421 0x7c5554385803e 0xe6600f8ab8872f 0x2b8a1cdc01f1535))) (q (q (w 0x7c3c643b1803e 0xfde00f8adc87e7 0x2b5a1ffc01f14bd 0x7c5164401803e) (w 0x10c600f87e2883b 0x214221bc01f1f9d 0x7c7ac4439803e 0x10f600f8ec28877)) (q (w 0x3e62220c01f119d 0x7c04c4445803e 0x81600f82048133 0x2a224c01f11b5) (w 0x7c367400b803e 0x4600f80108897 0xba150c01f0541 0x7c045402f803e)))) (q (q (q (w 0xc1600f83048117 0xcba1c7c01f071d 0xa4c05c401f803e 0xcbe0768b3e8173) (w 0x1136076838106ad 0x1e0406a846b0dbd 0x2cfc22682af056e 0x34bc577871b03e6)) (q (w 0xabe07681050466 0xe2c1218d3919a5 0x1da121c1f7026a 0x3142de438b8bf2) (w 0x1e0406a84ab1e8a 0x3160fb8eff06b2 0x3bfc12182cd0929 0x1da121c1350d5a))) (q (q (w 0x8cc06242cd8bea 0x90a062c0ed020a 0xb62121c1f7008a 0x28dc1b78a01018a) (w 0xd661ae838f1a1e 0x8e02280230485 0xd74011835914f5 0xdbc5008d0f071e)) (q (w 0xcbc6a54023946e 0x87c71a42438856 0x16845af82e705ca 0x2bba10fc4930b3e) (w 0x1fe2082c1050466 0x90c54685a1043e 0x2a0c4a48209066a 0x29fc54282910046))))) (q (q (q (q (w 0x28dc1b78a01020a 0xbaa10fc38f1a1e 0x36f40b7859d1a32 0xd665468be91946) (w 0x235c59a89210486 0x41453f821f18e6 0x2804687838f066a 0x19841488a3706de)) (q (w 0x87e0118a83150a 0x28dc1c7833506b1 0x8c5418a850cc2 0x15dc16f8d768487) (w 0xdc03b842b06a6 0x7cc148835d0486 0x248446b8d0f071e 0x2a0c5428c73166a))) (q (q (w 0x3dc22640378046 0x87c247803714fe 0x7cc51b836f1402 0x352a01bcd0f071e) (w 0x28045438037055e 0xe3c6878a3706de 0x3de203841c806f 0x8aa0f9d0030801)) (q (w 0x32b413d421f9ee6 0xa46596827a8487 0xe6a16fcb71072d 0x40141d8435996f2) (w 0x4be097827a880f 0xe62215cd4b0559 0x7b41fb444d8f72 0x113e33584fa83db)))) (q (q (q (w 0x31211ac23507fd 0x20c70a40c58702 0xe0633383e28107 0x11a21f1c3870905) (w 0x199c11f44538a2a 0x115e1ba8558847f 0x3d12050c2f70141 0x1ab41be445d8cd2)) (q (w 0x916352824486fb 0xd42231c6451d59 0x940be42ff85fe 0x9e01382ca804b) (w 0xdea072c6ad01c9 0xde4185417d8efe 0x1ae47d806a8597 0x2f2185c3790b21))) (q (q (w 0x3541e440bd8a1e 0x37e1a780de81ab 0x2e21a7cbf717a5 0x1a9401940b98466) (w 0x78608381e08067 0xb6a002c5fd0009 0x111c03442db9c22 0xd4633683ae80d3)) (q (w 0x10a2008c38d0021 0xdee334801b0956 0x1da1d7c58100ed 0x13c403b43c98b0e) (w 0x111e27c80768853 0x1da234c4f700ed 0x182c03b446b8c12 0x121630680768907)))))))) (q (q (q (q (q (q (w 0x1da245c62900ed 0x18bc03b44938c56 0x126e31f8076892b 0x1da253c5ef00ed) (w 0x4cc03b41398272 0x4b609680768267 0x1da254c4f300ed 0x4ec03b41318262)) (q (w 0x12be83880768277 0x1da259c5f300ed 0x17dc03b44c18be2 0x4fe2e9813e80ef) (w 0x185a00bc5d3002d 0xd3406f44c58ba6 0x7866b481e081bf 0x47a1a6c4ab06a1))) (q (q (w 0x2940c3411f8246 0x61e2cd842a814b 0x29fc1a8c71b008d 0x343c1c78037030e) (w 0xde51b836f1402 0xb66500835105b1 0x2a32264c0371b21 0x100c03d8a8517d2)) (q (w 0x132453f832f055e 0x343c1c782d90102 0x2a0c51b836f1402 0xb6601b8a7b0046) (w 0x123c248810514fd 0xe3c01b8a7b05b2 0x28040118a831a1e 0x29fa01bca3706de)))) (q (q (q (w 0x123c08280150472 0x1c8464887b6820b 0x1a2c3308a8d0806 0xd4454286190c66) (w 0x29fc157804701da 0x280401b8105030e 0xe3c687836f1506 0xc02011ca370046)) (q (w 0x19a01bcc6d0566 0x1c6c00984a107d6 0x1c341fd808c808f 0x37c765877900ca) (w 0xddc79787490e16 0x19ac0fe816080cf 0x19c3828ff6811b 0x1a3419684210e16))) (q (q (w 0x1de433486d30026 0xd4c76a80df02fe 0x1a9417a808d06ae 0x4bc0008a1280cf) (w 0xd0206fc30706de 0x416119814f02ae 0x2ff2097c7cd146d 0x35c07583451e1e)) (q (w 0x2fbc77f8028830f 0x19ac33482f506f2 0x100437183f68473 0x1d1421684268567) (w 0x36bc543407b80f6 0xcbe335905c85b3 0xd16260900100ed 0x31b40768cc704a9))))) (q (q (q (q (w 0xbd41bc8301006e 0x78635281e084ab 0xcb4198837703b9 0xfb471888cd0156) (w 0x6ac035432d8f16 0x15840d5407d80fa 0x5c06741ab85a6 0x136c260413f827e)) (q (w 0x8cc0e885b68663 0x94614d825083a3 0x3fa14dc2490759 0x3fe1c584b30a2e) (w 0xace24b87d50565 0x11221a9c3610705 0x16fc1cd43619ce6 0xfee24189ea87d7))) (q (q (w 0x12541e287830965 0x121403243c58272 0x11b4258442788d6 0x8cc239442d8b76) (w 0x11b600d86690956 0x1246031805f0989 0xe62139c2730549 0x18d432a42a58b7e)) (q (w 0x12c61f58398892f 0x13168368c4506a9 0x3de183836d01ed 0x2d621b6c7e1071d) (w 0x1f341c744c98fb2 0x41c2648a588997 0xdb4182838f046a 0x8d43e68a62846b)))) (q (q (q (w 0x8d61ff863d071e 0x15ec0b9849b0309 0xffa0c2c0eb0312 0x8d611a8359166e) (w 0x130224dc4bd1845 0xa3c36d44c98852 0x133632a856b0a7a 0x11a4267c4930981)) (q (w 0x134e21383c909a3 0x9ea26bc4690da9 0x100c202845107ca 0x186c2fe87e889bb) (w 0x13b628e856a89d3 0x17ec1e28e3f05bd 0x2e0c000879f04f6 0x111c03b44ef870a))) (q (q (w 0x43c0ae83c9019a 0x1f641c740cd8266 0x158c1d1870e82bb 0x13c6356865500d2) (w 0x13c402d83a30e51 0x33dc71c857b0302 0x16e0838045032a 0x4bc5c9815d134e)) (q (w 0xe3c182835d06c6 0x2e0c08b44f1846a 0x10c4434117976e 0x39d433c81d5037a) (w 0x6440f18bb711be 0x15cc1cc810706fe 0x12d45e9856f0aea 0x6463ec87068087)))))) (q (q (q (q (q (w 0xd743ec805b0879 0x1f3418284f1071e 0x13c418e41e3871e 0x14041ce431d83c6) (w 0x136c5b6895b1996 0x1c4438f871d0cba 0x31f4642833b121a 0x1b041d883f70f3e)) (q (w 0x4da19dc61b0aee 0x4a425c83d9038a 0x1ed419e81df0b5a 0x22bc6c08ccb09aa) (w 0x4de30d857716da 0x1c7c15384bd0ec1 0x1e84187867f0936 0x232448688e90976))) (q (q (w 0xcec2ff8601026e 0xec417083f717a6 0x37406d802e826f 0x24641ef825281bb) (w 0x244c6318b9d02d2 0x3d7435b891d01fa 0x9ec00083d31b76 0xa3422884dd0442)) (q (w 0x1b841358063059e 0x130429e84ec80c7 0x390424585fb0caa 0xfdc16f80990ae2) (w 0x1dc42b681e309e2 0x249418e838f032a 0x1b841c787d90762 0x13c411a838505c2)))) (q (q (q (w 0x14943dd827a84d7 0x1864236873f1372 0x34c32a85190026 0x13b403187290e1e) (w 0xec40ca86c107ee 0x8ca069cbcd0fb2 0x12b411f85b503e2 0x38fc245428d8c62)) (q (w 0x1ca448e86551706 0xa34276806301a6 0x1f641d882df07e6 0xc141c7835d032a) (w 0xfdc1c286e1046a 0x132c10f81e309e2 0x19fa031c6c1063a 0x3294069cb830222))) (q (q (w 0x34a088c91f123a 0x18c1bf40d3976e 0x13c413587710cb2 0x6440f184f10132) (w 0xd4c1c24063871e 0x16da0c8c2350c7a 0x18a0f1c0e70586 0x18e1c781910fc2)) (q (w 0x19fc32f82750049 0x41c4d340258cee 0x17241ac85c1089a 0x4bc3ce836d05be) (w 0x64411a8363060a 0x4bc3ec8a48825f 0x4be11a8363071e 0x9ae5b68b330ca9))))) (q (q (w 0x1dda18ec71b0a89 0xac09285dd045a 0x38e20b4c1690402 0xd4e02281070af6) (w 0x130432a84ad0da1 0xebc24585fb0b6a 0x135a1acce3f0f3e 0xefa1b1c6670e7a)) (q (w 0xf9401f436d8e3e 0x111c21482210026 0x199c12b86d508d2 0x1254260439d9bf6) (w 0x41ec71380130792 0x77f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229256563482677),(1,76774206005941379622183033),(2,7018530801072249300242270936801299),(3,7416460412427028340857),(4,1842008533760098308),(5,15503630488),(6,7932955736791659724959),(7,8671010164367865340073),(8,70125630542933125896675481),(9,13825851550),(10,1085478024403820697),(11,734173611150237787),(12,107214464581781),(14,427444169171670179918881985759796162478106),(15,1053942380443287609),(16,2182495155017153545520613464993108325434887624970213670916),(17,105565196853305),(18,881445951772531728233001189404),(19,3136257265096450080786),(20,8523418180336443785369),(21,115457101651563058035015710),(22,38388006945221697059070014),(23,36270652577777240387076114),(24,119989835609852520901795844),(25,596756922740469688293190418585),(26,1085498917339783383),(27,968374537346736281),(28,71939646596776410226450632),(29,873798943896756375),(30,4868365159487937339417254643966105),(31,7158192487895150117023),(32,16443195450),(33,1232252889646875278138996886985685780801969105212006654005),(35,35727079606666592988227140770675753111),(36,13423018121),(37,167680758104094),(38,7933005281335363051673),(39,869297544769233062),(40,968374537346687129),(42,604186678928520290956194832565),(44,1842014031989407748),(45,343044507503682583766508162275499708850329),(46,837759151493054619),(48,11437233557519181668374),(49,130304343179321),(50,13691617436),(51,596756921818091947263264202918),(52,70126220802709189958115464),(53,9371792768990681841823),(54,139650929770608),(55,222656339492894),(56,4612231016110814306360),(57,113945944534685603877838852),(58,1099002567986733237),(59,990907380299677786),(60,1144028117692047542),(61,1148544913002455223),(62,76775423468534994893578399),(65,1085494518219350070),(66,905329640121639065),(67,7121285486199667228825),(68,1720533395853025308),(69,102266796179507),(70,8560329682882506670243),(71,1747458785141817348),(72,7896035226495579611288),(73,14020606462192798883898),(74,126039519534694910909194347),(75,8523364146487569604777),(76,13422755909),(78,76775644550206613824962616),(79,163425616602537183590800834564),(80,869297544567799967),(82,14094681636423095124008),(83,124824616366432827151122451),(84,8560329705974398599366),(85,10403119253),(86,116011497177237),(87,127558852731075),(88,109417084915129651878133802),(89,8560329679583434801315),(90,1080992561953103956),(91,1914091971288031279),(92,64986920942716722097635481),(94,14499703851817747701829),(95,1080956278068961333),(98,1040449723704877209),(101,604185772086532072955127980213),(102,581898316321025566623774482522),(103,873797844385079445),(105,15385147566805379129397),(106,7158160952250988773529),(108,628946084214071732561583095975),(110,297131906443057227474093228055),(111,126039814691591342772396085),(112,10256777031044749778962),(113,9371999915327724838936),(114,72846303955395498699202713),(115,8560329699925943459993),(116,2454451369740138723798464485326901),(119,7933005281335228702841),(120,107605245117662175701565479),(121,968380584794800279),(123,92367097372725),(124,8855473075662380572712),(125,106115422822484),(126,4686036004055584063548),(127,4746658321256524306631940568727642),(129,1711436585461522509),(130,77077728922099524889444539),(131,1040449724912836761),(134,968380035039043737),(135,1058449279075770522),(136,14130768969793129619509),(137,7158066371160383324296),(138,64986920969748765557915801),(139,15385147566807392395317),(142,69293758047160790948467845551450456068),(143,245139633608178875969919213572),(147,7018411948854286449054533474811925),(148,1747438439814627332),(150,87421711769690),(151,100067638714425),(152,873787398689087578),(153,102814874558554),(154,1040442027123564713),(155,188590712400187578853058624290826673154128556901965864),(156,102815008776282),(157,873801142919979098),(158,38388006967739695195922436),(159,54709723211336026663592027),(161,9372022455321329320094),(163,1040453574143320233),(165,89620667891861),(166,1148544913002537143),(167,8707921666915002081467),(169,63478344428853673645614443581560569860),(170,8744752092571600642226),(171,140201558532283),(173,1080992568865448047),(174,139100436201529),(176,70126220951325229083672742),(177,1769956437951479812),(178,1040437629345521833),(179,8818602140153620652183),(180,4694826836850772840212590222060745470091943940),(181,1783467236833591300),(182,623993719557086362710129983644),(184,125731753507048062728749078),(185,828749753013706888),(186,115463853326546462927396895),(188,544964695325745172),(189,38388006967741344731799556),(190,8707921664714904912044),(193,1720444883556556847),(194,64986884076248522906730586),(195,421992508810125571216394585954775466434610),(197,7933000777735735672985),(198,4612194979067458134084),(199,1103500118555287705),(200,100067638968377),(201,14094924830806597451855),(203,40047821170884991263719642327080763560),(205,1603350194001715241),(206,1823999633479925764),(207,12886147193),(208,16175120486),(209,58337459986447837324140680),(210,192969525542942),(211,1342130966160039973),(212,1035923583082487973),(213,70729097265500169579045018),(214,98966248038452),(216,1517740015546105896),(217,8486524692189158899862),(218,72542264354737060808425526),(219,131953275003048),(221,480377561545466499459016048793),(223,224855362748446),(227,10773132750418941878306),(228,841827035144225548489443401765),(232,999917328266444953),(233,94569275629730),(234,1630372891680661578),(235,12027664488512367419461),(236,14647012061241271402500),(238,11476992165),(239,213860246470686),(240,8892371093253520957593),(241,596757225156486620376194162841),(242,14362935417),(243,10846928735012546469922),(244,589329282098915525123791765671),(245,217708537167902),(246,16107372656),(249,15705112682),(252,109964048670805),(253,69823066997088299727077529),(255,777511577262194832877031866391),(256,215509513912350),(257,100067035119783),(258,56221692002962723429613588),(259,127244054709397895025958953),(261,69827377897575),(265,115463336817676664395079716),(266,1751936541212688388),(267,1787965338231652356),(268,14499703851815465615364),(270,950360688592978072),(271,1144014372990861369),(272,113262651236539),(273,8781690634857772032165),(274,9298240003517442941000),(276,314460346836157933512206548996),(277,17046683768),(278,216060678782980),(279,1144028117692047546),(280,130303403532450),(281,14430134434),(282,100067638190134),(283,9408807862024956977305),(284,1040456320774742169),(285,8781708643209840279722),(287,1058472920455176358),(288,1044962122311016623),(289,13423296570),(290,1085494517682479240),(295,562164749229097570219685738814962668101636),(296,23576378033471526839533598),(298,42207938346107654969316785067371331737),(299,1071986469458370723),(304,195719647174733),(307,1062978719843999914),(308,7933045816480721428632),(309,15238001511162058891374),(310,1751946989861617668),(311,1769961388371099652),(312,1765463286167887918),(313,1022656044101626319253721800708),(315,255041340828965974745089818628),(317,12483231802),(318,846779545894019226),(319,9003069580890380656823),(320,13135135728358396928053),(321,544994933103591460),(322,213861655527428),(323,945824577541351404649922805790),(324,960749069052707266935260413956),(326,1058472920455176361),(327,131406405165216),(328,837769597523804217),(329,968380583385440407),(330,3505286745255513014302),(331,855785096552456355),(332,126457259958374),(333,869299194237984811),(334,76473560930495114075414681),(335,905323042246467737),(336,15704457315),(337,22971841336692315527544836),(338,117655797932105),(339,22971398560786952654913540),(341,2089050),(342,1572984),(343,1058464122214359193),(345,15704457325),(346,13134590733973237112873),(348,15385147566256697024516),(349,69787045954241170062310506688334430212),(350,4685981960857706684457),(352,1369121227842879528),(353,72846340961481333786484887),(354,72846340749793457857699976),(355,819721658272522281),(356,1878047777616207907),(357,8892235967670567379097),(358,999920077112557658),(360,69822882543156711709286564),(361,846779546430947482),(362,4686017992405652463672),(363,567654465922341199449848743887566182514692),(364,131957100380269),(365,118790096345335697382801426),(366,2974053),(367,100067638411321),(373,2877975834164675854366),(375,227054654545955),(377,264946674236686412472698241028),(380,23576488659887275137712132),(381,8560329699924802691240),(383,8523364137141049516191),(384,968378385771700377),(385,13020651699),(386,100067639099449),(388,2089080),(389,69521167552051121539530905),(390,1324112719359836199),(394,15704498285),(395,1080992561953177711),(396,11363577186163292930067),(398,968389382431424665),(399,13578415989046484197455),(400,105565331324985),(401,208922913775708),(403,574474002033395903086309400759),(404,846777897163456660),(406,76471568695647052710166680),(407,73752998360643815096148131),(408,999920077648904267),(409,28110846098317550266187780),(413,2810220605137759131983796124028102341980250162),(415,15385025955321453404199),(416,1058450378654703779),(418,8117513259417108389978),(419,7527113854721564467354),(421,767595366769121160316886384678),(422,76775645045663052284354755),(423,1753093),(424,968374536876925081),(425,571989053719766320674810101913),(428,7707909930429890827136331808604245),(429,131957033337000),(431,9298239988122267181165),(432,999917328870736031),(433,1062978720179544154),(434,132507192090782),(438,1765480880501809182),(445,8560329699925742239912),(446,8523413686083470680233),(447,15436021862),(448,1058473471284469929),(449,10201530392),(450,12080578612),(453,999914579554418778),(455,105565331554361),(456,1603340848153141321),(458,2988723862498156331038),(459,983124),(460,14362280022),(461,13422755912),(462,71939794188746145781997658),(463,131407411994782),(465,58337681405931763935813792),(466,1058472919918264490),(467,948299853193923863182257569851),(470,869299194237984938),(471,14430134362),(472,16912449656),(474,13020602547),(475,138554169589859),(476,1044962120767660190),(477,9372081028507380973679),(478,9372081028507381710934),(479,584378731273521075714394644570),(480,138551350763611),(482,8117423179728046776410),(483,7416415369282519769236),(484,14161297498),(487,968380035038912660),(488,76775645036595923336593464),(497,7527140876318724554900),(498,112163139592379),(499,14353170208199186464772),(500,8855491107653075984456),(501,109959216554069),(504,1135017065582633045),(505,16913440948),(506,9002880402215421583513),(507,16107110512),(508,1022640328065971320277887631364),(509,1139540460647653466),(510,8781695141207319666846),(511,12214796342),(512,15704457322),(515,16913186940),(519,1860040527677186101),(524,113262651236535),(526,11275272232),(527,589329282357246513795758022839),(531,14832468058),(532,129206375243866),(533,1753280),(534,69521425950599836773974166),(535,1144016572147990591),(536,139654890127552),(537,131957302050973),(539,9372026955621683495032),(540,1753240),(541,114857251103395487124193400),(542,1144052859925217400),(543,1135006073419169829),(544,927846539149631608),(545,7121289988698977624212),(546,8855491096660711178348),(547,129206240960602),(548,1638552),(549,94907539839257720167825439),(551,1040449724912836771),(553,1058458625595957434),(554,628945780359091657592909742250),(555,927847638392807574),(556,1603350193397997645),(557,1711436583582212125),(558,1071983719337189542),(560,126034132625999394608021571),(561,1148536116574019785),(562,8670938104574602870971),(563,14056842373115293614106),(564,129206509461594),(565,14832738394),(566,1040449724980166851),(567,8781690621113876734121),(568,71939646596761014915940520),(571,195717969240100),(572,837768498012119080),(577,16980353114),(578,14832345178),(579,864791195288543289),(580,864783497633407033),(581,14967038042),(582,13691846853),(584,138553297576027),(585,14966972506),(586,14966579290),(587,990910129481449631),(588,12027736550504854519879),(595,116012101099610),(596,113813078171738),(599,873787398823305306),(600,117661166927957),(601,999920077649428570),(603,229253677752355),(605,208915598319661),(608,999920077649821786),(609,98967321477157),(610,69823399110542519138967730),(612,8670969634721139105882),(613,140199947829305),(614,4868362683607526848869365380890784),(615,990907380635615322),(616,1058466872805679194),(617,1058459723429593178),(618,1720444884227907663),(622,4138089459617186600104005544173623),(628,38388006967748491557396565),(631,69289863403633901230130949588098318393),(639,14021128846213328314451),(657,140203773485214),(661,9372081028507381202968),(663,210015244394575),(668,9408839380075791401135),(676,1071984270166909123),(677,1044962122311262374),(683,1513254010252525640),(685,71637488735172821102379162),(688,846779546229661850),(691,1711499812682047580),(700,105565330563123),(701,860288694569083016),(714,1724947384008138837),(715,139651399532665),(721,9408911463510231793814),(722,1974356),(724,37782916801080430097506354),(744,1720444883556851791),(756,5111746630466467038468123952644152),(777,16980353196),(790,819750800968704165),(795,7416460405278793474198),(796,563012083211010128),(797,13135135721761327120452),(800,563003835665784909),(807,9371765736944067092537),(818,8560329699925943459990),(830,13209003790334295916614),(836,139651399532613),(841,70428452388231532109947030),(859,4612172441275964235818),(862,1711436583582261277),(869,105563317805141),(873,127008827957397),(883,8523364146486898344089),(885,1139540462862434485),(886,869299193969549478),(889,905325783575633975),(895,131955422748872),(896,139104127639708),(899,138554573168874),(900,132507192058014),(908,1040449724912754841),(909,14967038126),(913,1630372891680661546),(916,1135039063399309484),(920,118211594346655),(922,5111761496325482318194077258440756),(923,13134901497742970396726),(929,131405465510039),(938,229256563843149),(943,4612231004014105788445),(955,231453774987314),(989,73753146006656748663357627),(997,1144052859925217364),(1003,139652339056761),(1012,4686036006805235810396),(1019,4612194985665668808784),(1025,76776087785532470976258133),(1032,128149162370373057381564435),(1036,1134990677303566421),(1040,314474552895260648106686373943),(1041,100065961246871),(1045,228706942304318),(1046,3219739),(1049,3383643),(1051,3219749),(1054,3252519),(1059,544992184458739750),(1060,3186987),(1061,3219755),(1068,1080994218401947820),(1069,3416379),(1070,3416411),(1071,1711436585461260333),(1073,3449141),(1080,3383611),(1081,229254751731762),(1082,3219787),(1084,3219773),(1088,70125113998057619821199513),(1090,3219805),(1093,64987179291726390381420702),(1095,3252549),(1097,3252551),(1099,999920077515530393),(1100,3187019),(1103,71335294173754012357468323),(1106,7220805239338911248834310493773852),(1107,4686036005156035461182),(1109,188421),(1110,3449173),(1112,8523323606392395554974),(1114,8892402629444485013660),(1123,927846539149631651),(1125,128650444644436),(1134,3383659),(1135,3416427),(1137,3481963),(1138,8523364145387386757278),(1139,869297544702107805),(1145,227055728476210),(1147,869298094726373530),(1163,1071983718196240547),(1164,231452701007907),(1165,1071985919098699949),(1176,14021128846211247677481),(1179,1071985919434211494),(1183,1139513522209980564),(1187,115463853326510728799469599),(1200,138554573168797),(1203,7121298999747462693017),(1207,7933005281335363149977),(1212,11363640238757300838436),(1216,15532644931812305838116),(1226,13423149193),(1235,9372081028507381432372),(1238,1058450378587398298),(1244,1720444882952609847),(1246,1085496718316462281),(1248,127008492937411),(1250,1720571878760570927),(1264,56221839833642485253595272),(1265,107606351922296704683540516),(1269,1139540462862295221),(1283,12765709898993914953754),(1352,117661166936149),(1386,1603343596663513133),(1397,604172774547402601065673072697),(1406,563016481458847800),(1411,1040453574143393993),(1412,1720444884026351671),(1413,869299194237984922),(1416,3383607),(1421,4464621033075992297528),(1422,4612194985665668710460),(1426,9372081028507381481530),(1427,1144046255204180077),(1429,1099007517198532786),(1434,3481959),(1440,1630363545428901930),(1446,1630365194897940522),(1447,1071985917487964323),(1448,195720318345252),(1450,4685914399168258334775),(1451,1144006672784990245),(1461,544996034964029478),(1462,3383679),(1466,3416405),(1469,869299193969549462),(1471,1148524020402397338),(1473,3416445),(1475,8523395679382683541654),(1477,3481897),(1478,968380035307593881),(1480,869297544769233046),(1484,8191322758108666937497),(1486,210015244378174),(1492,572023680512278584),(1494,3449209),(1495,1040453574143320214),(1499,3416421),(1501,3416373),(1502,37782326334113491792052244),(1503,113262516822174),(1506,1612358493171146790),(1509,1612358493171146822),(1510,15906439365),(1513,983045),(1516,23892639749),(1520,9002880405515030405284),(1523,131955757621360),(1529,27918278712),(1530,842274297670394025),(1537,118211393167510),(1544,106663500767381),(1545,9298154426878924521628),(1547,1080990367292055663),(1548,38388006954229444257472567),(1550,572019282264277054),(1552,208915598762076),(1553,1657393389933281360),(1554,13135135722857952739382),(1559,195720251088973),(1560,14094177265709348806750),(1562,9372081028507381448758),(1564,210563725279268),(1566,195720318378020),(1567,544994935116857380),(1572,1720444884228071518),(1575,195720250826797),(1578,8523265061247782371497),(1580,14094177265709348806766),(1582,132507057873052),(1583,3449191),(1585,1720444884227645487),(1586,3449143),(1587,1080990367292055677),(1589,9039976582587138564269),(1590,968374537346662553),(1592,855787295844262058),(1595,563016480049299512),(1596,563016481123303480),(1598,4686036005156035477596),(1600,855787295844245658),(1601,8855473066866287550488),(1602,4612172461069388365874),(1603,38387564232380472663433271),(1610,3481969),(1613,210022760964158),(1614,8781695141208057520291),(1616,117653851766867),(1618,3449189),(1625,11437553315291949621286),(1627,15705358435),(1630,8781713157804248031390),(1635,9371950397727291424942),(1637,1720444882482815007),(1639,1144052859925217472),(1640,11585127268431583174682),(1642,13355938164705535516714),(1645,4612194985665668546608),(1648,131949784834132),(1652,7416419872882147139732),(1656,8560329699926614810820),(1658,13577366650333441122352),(1659,905329639316201622),(1663,6789163017631221293095),(1665,28110846098317549125206020),(1667,1044962122311262411),(1673,207264854720562),(1674,1724932538856071223),(1677,206716306628649),(1680,11437553315291949621270),(1684,7932955736791659724953),(1687,999917328870596761),(1689,1720444882952609823),(1690,1693459025088544889),(1695,13134590733973505613865),(1697,14093884491596361588791),(1700,1603340845535633449),(1704,11363577187812761837597),(1706,128657222557782),(1707,1080992566315311215),(1709,1603340846676647972),(1713,1040449725517078678),(1719,13423345785),(1722,544994935116832809),(1728,1720444882751512638),(1731,9372026984762365821119),(1733,8560329705973794463902),(1737,208915598368813),(1739,1040445327000658083),(1742,8781690634857772146863),(1744,115463853326510728799469615),(1745,12765570287405265166362),(1746,104575551798932480008347677),(1752,1720444884228071486),(1753,134705074331846),(1755,131954818097264),(1757,1711436585461309493),(1760,1720444882751307807),(1761,71938207566063035659657382),(1764,1711436583984922653),(1767,1711436585461309485),(1771,71939609532131683140452521),(1773,1603343596932210761),(1775,1720444884227678255),(1777,14093884491596361850967),(1778,117658147291287),(1785,117661368910023),(1789,1062978720179380399),(1797,7748648061243099940566988172492855),(1798,544997684500004920),(1800,23891640325),(1810,112162871140533),(1812,107212853936277),(1815,1630365194897940554),(1816,1139515171880214698),(1820,64684320570944889677881480),(1822,106663500800151),(1823,1711436585126027349),(1824,563012082405703748),(1830,1657386792527847503),(1833,1711436585461571669),(1850,195720318345284),(1852,102265051635863),(1853,1080966173539803194),(1867,70126220762172394527023240),(1870,11437553315291882373142),(1874,900818889641467956),(1875,963869284424654900),(1882,1103508917198708943),(1894,7932955736241568293017),(1895,4685796232327844858647966997840024),(1911,8781708641010212880551),(1914,112163139592373),(1917,7933005280234777591958),(1922,869287647083937940),(1923,72846562344937562890952873),(1934,5111761498442061877362437710626988),(1935,855784546662473897),(1937,8560226109437932535960),(1939,1040432131384615062),(1943,1040435979809628329),(1947,8523364145388058042551),(1966,4612172441275964235802),(1979,117659959255191),(1987,13135162773048992120900),(2012,1612349146919657510),(2013,13135216819544397938756),(2030,9297996782744386895935),(2032,138554573144173),(2034,9002857884217955876921),(2043,1135019818925662394),(2052,1711499815500619836),(2058,1135039062929309823),(2063,14094393462681389490270),(2070,128657222738026),(2078,63475763726756775992746132),(2081,9002835366218879410324),(2101,7121258451955640090760),(2102,8523251547150365376687),(2110,117660227412026),(2119,126458199482470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475526 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a41f280cd00c9 0xefe0ca8427077e 0xf7e11980af1731 0xf9630c861b0732) (w 0xfda1efc71b07bd 0x113609783b10c72 0xb0402980990511 0x1bc0ef875910ae)) (q (w 0x102c2068ca5192a 0x1e7c4538913122a 0x11342a985550dde 0xe145e983050412) (w 0xec41cd83f7046a 0x2432029c21f025e 0x9ae1d8885f04d6 0x1ec4052840d0095))) (q (q (w 0x336c4868b6d18c6 0x9c43d8404b8f42 0x442052cc630f5e 0xf6c0b180a5097a) (w 0x154c2aa826b0096 0x17ec1cd8bd30aa2 0x85a025c3b10dde 0x5ac2eb833d1022)) (q (w 0x197c3d787b10666 0x356c23b847d0ee2 0x3294069811716da 0x23b447588e9192a) (w 0xc4418783d907b6 0x1bbc0258b1d0eae 0xb845e983050412 0xe6c1fb8235070a)))) (q (q (q (w 0x65410f812f0762 0x12e0298191071e 0xe434d81f107bd 0x199c36a86670702) (w 0x137412486b68073 0x10a411386d704f6 0x37cc09b86a1073a 0x1bbc36a835d0732)) (q (w 0xe6c1d8866707ee 0x8cc18e40538412 0x244a052c2571bf6 0x3d7448e80fd02d2) (w 0x101400083d31b76 0x166c14680a504f6 0xdfc377803900a6 0xc5c38b871f0e3a))) (q (q (w 0x87c0ca804b0e22 0x18c0c88305071e 0x8d41c282e117a6 0x132c09783b107ee) (w 0x10a025c15d0073 0xe72021c3f70ae2 0x26e4333827b0676 0x1c4438b8b6d06fe)) (q (w 0xe3c3cf8c7d121a 0x8d41c282e100c6 0xe640ae83b107ee 0xec41fb86ef025e) (w 0x9ea029c12f02ba 0x24742fe89b9019a 0xe8c03284ef05be 0x10f437786ad00d2))))) (q (q (q (q (w 0x14c2fd86550ac6 0x33dc71c817f0302 0x8d41c7835d032a 0x644182804b008a) (w 0x5741d883f70f56 0x41c21e4053825e 0x12c0c8830500a6 0x14e097815d0f56)) (q (w 0x3a7418d81410255 0x8b41868675014e 0xb842b78c850b32 0x319443188ad121a) (w 0xe5c416879f1226 0x2ec10081eb107a 0x2db467480d718c6 0x1884311819519ee))) (q (q (w 0x1e7c1cc890d0c36 0xd7421e86ef020e 0x8d41828209071e 0x12c1c28bd30322) (w 0x5741d883f70f56 0x326a052c053025e 0x13bc202869b123a 0x5f4056827b03e2)) (q (w 0x1a425983a3078a 0xd4c6748e391eee 0xe6430d819519ee 0x1bbc35681070cce) (w 0x8d41c7835d087a 0xc14025804500c6 0xec41fb87ab0322 0x14c30c812f02ba)))) (q (q (q (w 0xf12029c0a50bf6 0xd4c21d8e3900d2 0x321448985fb032a 0xd7402184e90eee) (w 0x8d41c282e1071e 0x7c1d883f7008a 0x14c15083170566 0x10f408383990d5a)) (q (w 0xc14025815d0f56 0x4bc1cb812f0322 0x7c3e6822a803f 0xe3c3f0812f071e) (w 0x10e3358c9c803f 0x12e223866d0da9 0x14e1cd85bf072d 0x4cc02588b50275))) (q (q (w 0x4c09c8c8080c7 0xf841b18dfb0442 0x1d3c15883ac80d3 0x17f42d440a59b0e) (w 0x2b621486dc814f 0x1782069c4690981 0x24207ec7750756 0xaa421a409183fa)) (q (w 0xa5c1ab823d02fe 0x44617a81cb03de 0x5a08bc4a9099d 0x1ae12c827d00d6) (w 0xbe2095cd970749 0xea45a084e309c2 0x6bc06c412f85e2 0x4de0e089e281b3)))))) (q (q (q (q (q (w 0xd920aec2511699 0xa4a031c0630272 0x16d42db84ab065e 0x5fe0d2862682fb) (w 0x156a0c8c2e503b1 0xf420a5c14b0156 0x1cdc52d41a58d12 0x5720d7ca5114ba)) (q (w 0x36c438a8e4d02de 0x5bc14a415d9892 0x7be180832c83b3 0x237c64a8b6d02b9) (w 0x241447e81c5037a 0x8c3c88c3f11fe 0x85e4658a3b0cb6 0x1ea4309861500d5))) (q (q (w 0x120c1d784c080d7 0x99401f421f8916 0x1e4132823a807f 0x1e2c03a80550466) (w 0x1e624a801280ab 0x12cc214813300c9 0x184c24583af043e 0x1e2c1f680ca844f)) (q (w 0x87c21486ea8197 0x99422a42358906 0x32c03a80550466 0x199c3c582f707da) (w 0x12b40f4823e80ab 0x1d621084410e7a 0xc0c1e182b71979 0x97409c80130276)))) (q (q (q (w 0x12cc069844707de 0xebc10f82270916 0x35bc15640cb8906 0x7a610b8aa681a7) (w 0x32545b68c4f02b9 0x23f45db88df096e 0x2c1a0aec8ff120a 0xfec325806b0466)) (q (w 0xfb417b878b13d6 0x7be17b81ee80d7 0x33c400b86ad03a5 0x21642b18521043e) (w 0x6ac145807d00ca 0x1ac21983ed05ee 0x358c458823280fb 0x52c08587191806))) (q (q (w 0x10cc03e893f0656 0xfb417b878b00d6 0x1e440dc8aea80d7 0x23846528bad16a2) (w 0x7bc1248a8319aa 0xbdc3c584031c62 0x6e47f2407d87da 0x32945d686790f22)) (q (w 0x1e2c03e8db1123e 0x32dc54283ed05ee 0x1ac0ad8a87055a 0x1ae16c80d30856) (w 0x3cc15881430795 0x199423783031c7a 0x1ab431a871b015e 0x1f62528147089e))))) (q (q (q (q (w 0x23fc5db8281146d 0xb6422282ad1a6a 0x12041ca410b80fa 0x50e58d8e0d0a5e) (w 0x3a43c8857102b9 0x56c5418023146e 0xab40f48a85196e 0x1ac08583a1150e)) (q (w 0x2a3416c80d30856 0x3c7c07a804680d7 0x50c1ae848906aa 0xbd420184090602) (w 0x12d462c8db11bbe 0x155c10881b081d3 0x1d64294824d0496 0x1e440ea8b4d0eae))) (q (q (w 0x237c64a8c2f187a 0x24744908ca5175a 0xb6453280e9123e 0x29f46ab8a85150e) (w 0x1c6c0a340e9896a 0xfe42ab410b88de 0x14b447e850908f6 0x1e445d48e0d037a)) (q (w 0x299432d8c3f1636 0x2a1c16c8023146e 0x252453e8d57150a 0x42a074c0e9096a) (w 0x3a4546410b894a 0x50e1d78b0681d3 0x1ac21580e90559 0x17540e4406b81a6)))) (q (q (q (w 0x64423d84610cf6 0x15c45ba8bb710e6 0x23c2408e7481d3 0x23e10081df02c6) (w 0x1ab40fb813502c1 0x73c309414b8cce 0x57613b887282b7 0x32e11387030195)) (q (w 0xd2c174894702b9 0x576539896514ba 0x3674119871b160d 0x58633384a5122e) (w 0x59e0b08167175d 0x1c6a0c8c4a5126d 0x5860b081670e7e 0x59e1d7848b0b69))) (q (q (w 0xdb40d8c3190459 0x28dc0ba81c31aea 0x299436b80550dc2 0x64450e8e0b0406) (w 0x305c08584a50cce 0x23fc5dd8a870e22 0x1e4447e8b1116da 0x2524069806b0856)) (q (w 0x6f65278a8d14fa 0x28dc0e181b101d1 0x1f402a8499143a 0x2eec2cd84b50d02) (w 0x224c0658a7d1292 0x196419f8bc480ab 0x8040f580551506 0x318c3d887af02de))))))) (q (q (q (q (q (q (w 0x299406582d50ae2 0x2a1c52781bd1612 0x2db44828b3511fe 0x1ac215879111fa) (w 0x1565468a7d01a6 0x18642dd80ed0d95 0x2a0c5e5848f203e 0x29f4546805502c2)) (q (w 0x241447e8b3516da 0x34c035842b0f22 0x56c1954055950e 0x1e2c17b83ed13d6) (w 0x299468a8c5880fb 0x8d403e86590ae2 0x41c3808a83182e 0x293c1908487053e))) (q (q (w 0x1f60118a7d06ba 0xc2c0d9870101b1 0xabc076829d18da 0x1f40b085cd1402) (w 0x29f454680230f16 0x1ac215805506ba 0xd4202ac2ad01a6 0x1ae17e8ecd0842)) (q (w 0x1f609c84950965 0x42a065c65b154d 0xa1a01ac147006a 0x31422440d39b42) (w 0x3a616581e481b3 0xd6a02ac7d500a9 0x64434d85b11e4e 0x199c11981fd122e)))) (q (q (q (w 0x129448b86e68217 0x56e13b833e8273 0x152015c9470055 0x61c2d140558f86) (w 0x61e39d8667094a 0x209c10080e100c1 0x3862b88ca080c3 0x31240ea86190661)) (q (w 0x1563ec80548363 0x6ce553842f1b61 0x7b42e481071531 0x7265f381bd9552) (w 0x19da0e9c6311d69 0x12ac13441d5845a 0x7a633387bb0f0a 0xd040f8823f0441))) (q (q (w 0x11ca0f4c1e90466 0x7be1d78447069a 0x29320f8c4470715 0xa6c5a642178de6) (w 0x87e6d887150806 0x89e502836f1475 0x42c11ac2ff073d 0x4ac118410b8466)) (q (w 0x8f633381dd04ce 0x8f40fdc41903f5 0xdc0d48c6c847b 0x94620c84c48353) (w 0x4e212cc3af1a5d 0x87a09cc6e7046a 0x8d661c867905ba 0x20620a1c48b0285))))) (q (q (q (q (w 0x196c053426780aa 0x20c506816705c2 0xc5422485cd094a 0x99e0d6843904ce) (w 0x1122134c44708d9 0x10e4133826b937a 0x288401a844884cf 0x2ab406583151aea)) (q (w 0x6b4133826b00aa 0x1f8415640358872 0xff201ac0350197 0x1c6435281e10e12) (w 0x172451e8a39035b 0x8a0f0c0350b82 0xebc2db42678fc2 0x394215426b8916))) (q (q (w 0x35d45118045048a 0x40b42038d550dd2 0x39602a85c103ca 0xb0c17080a704d5) (w 0x1a9c06280e714a2 0xc5432d8d75143e 0x3940d68a9d03e6 0x15401a81e10b92)) (q (w 0xe0402183de81cb 0xf9a073c72d0d4e 0x24c418c8129004e 0x2eec16484bb08b6) (w 0x346c47f8bb71706 0x1f8421542718386 0x25341388a1e84ef 0x9dc0d680e7153a)))) (q (q (q (w 0x3940f082670b92 0xd62d28055006a 0x32a072c05507e1 0x1f8451b4035806a) (w 0x9f62c9867683c3 0xa062e687e11401 0x2a2a143c055080d 0xb8453b8a61171a)) (q (w 0x182144c05505c6 0x122c12c8a6102ea 0x21cc2b8857504de 0x2db458881930512) (w 0x241447e82c9166a 0x99c080879111fe 0x15432c896d0b36 0x18602a8ae715a2))) (q (q (w 0x11e450e8b8d1431 0x21cc423848f002a 0x20fc136817503ce 0x64c0ce812905ae) (w 0x68432c8755138a 0x2f6425d845b04e2 0xb2459a8b6d1622 0x241447e8bb71706)) (q (w 0x99c01a879111fe 0x1ac5ab867a833b 0xb841738a63004e 0x29e4094826d10e6) (w 0xb2422c84bb08b6 0x23fc5db8b830002 0x2b4c32c89710f22 0x184133819d00d7)))))) (q (q (q (q (q (w 0xd40f0828104ee 0x6762e48a9480c3 0x5d45288b8d14f5 0x2f6432c819305ae) (w 0x2e0c22d84bb176e 0x11242e48243153e 0x459a8b6d1622 0x79447f890511fa)) (q (w 0x68413387908343 0x78403080e5033a 0x31740314035806a 0x1f2401a40618266) (w 0x3245de40358b4a 0x1902031c3db0c0a 0xd406541338c06 0x17f40a18ea6806b))) (q (q (w 0x292401a8a4515fa 0x1cd451a419d80aa 0x27ec51e8b8d009a 0x67400f85cd0b82) (w 0x3a9402a80351492 0x15401a89a71496 0xd8c16783be833b 0x195c440814b00b6)) (q (w 0x1ab41c98a6b0372 0x414186771f0e 0x17f42c98a23176e 0x1e4457e827111fe) (w 0x10e45f389550dde 0x17040ce8035080e 0x164c2f4405b80aa 0x1e4447f8bb70c76)))) (q (q (q (w 0x58404b8fe1088a 0x32401041a180aa 0x25e469f81790632 0x2fc5db8bbb1716) (w 0x23f44798a2f087e 0xb8408388ff120a 0x2b9c5308a130f22 0x15425a896d15be)) (q (w 0x6f41388a2a8043 0x842fe8afd12ca 0x16c0a185710342 0x860ce80350b9a) (w 0x37c50780e31055 0x315406a8403142a 0x7dc0a5866b0cd2 0xdbc0b2837d026a))) (q (q (w 0x1541ae801f01ee 0x67401a802100b7 0x1bbc0ca83588043 0x7940728db70892) (w 0x843c888ff1706 0x36454840bf806a 0xd405f803901ee 0x8602a8021033a)) (q (w 0x23c0ad8d5105d5 0x2b544e2816f0a6e 0x1ec433e87af0cb2 0x2b7c5738ad116d6) (w 0x241459a8bbb0776 0x2edc5ec88fd16da 0x23e02a879111fe 0xa9c05fc36d0eb1))))) (q (q (q (q (w 0x2b34377810302c6 0x9c40ba8da1023a 0x2db44828b35192a 0x116c25d88fd1622) (w 0xb843c888ff1706 0xef45c68c3500d6 0x17342e08b250a56 0x2edc5ec808f0002)) (q (w 0x1ae02a879111fe 0xdbc295804d1005 0x840ce801f01ee 0x6740358055006a) (w 0x14aa026c0350042 0xe407b836f021a 0x67401a81e500d6 0x1f3402a804d0042))) (q (q (w 0x99409588c68043 0xe613f83c90682 0x13602a80211515 0x29ec21583c10285) (w 0x8c2e48a8715fa 0xd4010804d00aa 0x1ae02a8cce809b 0x2a1a047c0551515)) (q (w 0x8c04785fd15fa 0x84026806b0556 0x187c2f24021806a 0x22640bc84e70136) (w 0x197414282d50402 0x58c09487710ee6 0x24c46ba82131a06 0x1f3451084c3155e)))) (q (q (q (w 0x1e8453483db01f6 0xae45c58b6d0976 0x2edc5c1885d0002 0x1e4447f890511fa) (w 0x29f4377895115fa 0x8e02a8aad1476 0x171454787cd00b5 0x89c07b80c51542)) (q (w 0x2aa453e8023003e 0x8e0108a3b006a 0x29f401187cd0f95 0x8602a80350042) (w 0xe420e819b0801 0x8e02a83b102ca 0x18dc1a080191821 0xe6c1a98ce9019a))) (q (q (w 0x10e42df81950726 0x7a200cc3970732 0x641d7848b02fa 0x21cc6a482a1083a) (w 0x8c1ff82e10b26 0x9ec15685fb079a 0x13fc3cf87a11c7e 0xfcc5db8b830002)) (q (w 0xfdc3778397070a 0x15401083b1006a 0x92446e87228003 0xe41e188c90802) (w 0xf3420882fd0046 0x1bbc6dd87a104f6 0x81a00cc0550762 0x594011841d079a)))))))) (q (q (q (q (q (q (q (w 0x8e02a8ca50762 0x8041b6852f1845 0x12ec08181628073 0xf640e28980809b) (w 0x251c631803880b7 0x6402683ff05c2 0x1bbc5e9845b1c7e 0x13602a822b0762)) (q (w 0x70c6a48319004d 0x10240918170804f 0xe406b80890896 0xe0c16d8f05106a) (w 0x377c05d80c70186 0x59413d820507a6 0x1bbc1c28027083a 0x15448e88eb0762))) (q (q (w 0x8140b2841c804f 0xe141ed80c9040e 0x22602a83b10dde 0x218c6528919004d) (w 0xec41c286ef00b6 0x9e02a85710112 0x12c2044c0970131 0xe0c0ca83cf078e)) (q (w 0x81421b80bb018e 0xec437780270046 0x243443889130456 0x21ac475891d009a) (w 0xe5c01a83f70002 0x1541f98021070a 0x15d406185988047 0x58c16d86030902)))) (q (q (q (w 0x251c63180630072 0x16c01183ff05c2 0x1344898ca5115a 0xe5c1c28bd307e6) (w 0xec401a83f70dde 0x23ac43580210456 0xab402a8001123a 0x195c20740018042)) (q (w 0x8e0b2837d04f6 0x601083090001 0xec43778e3f0031 0x3b41cc401980aa) (w 0xdac5c8861b0706 0x2f4c20e843702f6 0xd741fb83850762 0x9e02a822b003e))) (q (q (w 0x2646ad83130b31 0x17f401380230736 0x24341d886ef0ae2 0x6448988ad194a) (w 0xd41fb801f0456 0xfcc0108385072e 0x7f41e4402780aa 0x13c17e84011656)) (q (w 0xec420e84370336 0x15400f835d070a 0xa8400782a4809b 0xe5c01188f30736) (w 0x8e0b2827b05c6 0x15bc33b80890731 0x9c02680230ee2 0x64489890d194a))))) (q (q (q (q (w 0x1bbc1cb838507e6 0x7c1d8803507ee 0x6602a80210456 0x6400fc0210559) (w 0x6000801f0f9a 0x8400083090879 0x340a000c055006a 0x52433c826104ea)) (q (w 0x15a435281968033 0x229200fc72d0cce 0x19fc3b0821b097e 0x23fc5db8275057e) (w 0x1e444828b8b192a 0xb5403985ff0546 0x23fc5c187a10292 0x8657e86ef0f22))) (q (q (w 0x8e202894701a5 0xf7420281ff1a41 0x2214303805704a6 0xe4416884b10f2) (w 0x1dcc32d865f128e 0x660a486ef0032 0x1d5416b82291b81 0x2e0c6c986590326)) (q (w 0x9c1eb875e804f 0x2db44828b3511fe 0x19e2013c79111fa 0xd637d87a104ea) (w 0x29da026c6fb0431 0x154517405b80aa 0x22602a870680c7 0x2aea04bc0550e19)))) (q (q (q (w 0x15454e40c380aa 0x32602a8ae6818f 0x2b7a066c05515a1 0x15455640d380aa) (w 0x36602a8a1281ab 0x298206fc0550761 0x15456c40e380aa 0x48e02a843081ef)) (q (w 0x3c72095c0551825 0x1547fb413580aa 0x5be02a8fdc82b7 0x3eea0b8c0551fc1) (w 0x15421e417580aa 0x5b602a816c82f3 0x1ca20cbc0550f95 0x15461a419b80aa))) (q (q (w 0x68602a83b6833b 0xf020dec0550779 0x15411241c380aa 0x78602a9014838b) (w 0xeea0f3c0550a55 0x15405841e980aa 0x7fe02a835e8163 0x2c92102c05512c1)) (q (w 0x154248420780aa 0x104c1318dc280ab 0x31c20fac1f50e7e 0x23740d842138822) (w 0x1b1c2fd83308363 0x8665c188df0f3e 0x18d439880f50859 0x16543d7421b80fe)))))) (q (q (q (q (q (w 0x12940a38f22844b 0x108c00641478ad2 0x89e1eb8dc8801b 0x8a62fe84670f3d) (w 0x34ca12cc3af0991 0x134400942678c46 0x974213407d80fa 0x122c697425d80fa)) (q (w 0x10246e0426d875e 0x124c2ae889684df 0x321408f85de84e3 0x58c2ff8da301fa) (w 0x47e02b813681fb 0x3f607e86011b49 0x1fda09bc5c50185 0xc7213ac6f50aaa))) (q (q (w 0xc1c000427788c6 0x81e3f0820684ff 0x11ec09484ff04e5 0x1e8473a83d70666) (w 0x2e0c01a88fd18f2 0x1e4447f8bb70cb2 0xa062e481c484e7 0xebc398888b02cd)) (q (w 0x1f840f642838002 0x82c103802704da 0x1e4447f8bb717b2 0x31e42fe8272840f) (w 0x1e4447f8bb708b2 0x1bbc03642858cb2 0x2abc036ca79050a 0x23fc5db8bd9040e)))) (q (q (q (w 0xa0c14c42078f22 0x1e443f08acd00e6 0x81c5378ad312ba 0x3ca142ca65040f) (w 0xd94250849d197a 0xebc398816704d6 0x1d5413986e103f2 0x9c53e879111fe)) (q (w 0x9b4139831503da 0x1d545ec8285004e 0x82c3c888ff176e 0x2a341038a83040e) (w 0x100c37641f9840e 0x7a45b587b103b6 0x23f45b680c90fc2 0x23c00080cd0f22))) (q (q (w 0x251c14a41e983f2 0x173400189fe83f3 0x81e0008a690486 0xba4015424383d2) (w 0x672015ca53085e 0xac3f0815d080a 0x27140c98243004e 0x2cd45b68b1117b2)) (q (w 0x23fc48288fd176e 0x166c32c820b0f22 0x2e740fc402b83d2 0xc505415d9b42) (w 0x455282990b9a 0x1b2015c1e90056 0xac5698aaf12e2 0x2c440ae89b88057))))) (q (q (q (q (w 0x1b620282e916da 0x23fc47e88730ae2 0x38c32c82e90f22 0x33402d80c901aa) (w 0x293a0aec1e90b36 0x2edc5ec802700da 0x166c3c888ff11fa 0x7a40ae802b14ca)) (q (w 0x2a340ae802b1506 0x2f9a013c15d0056 0x1f5c013820b0fc2 0xae013908f004e) (w 0xae0158027050d 0x99c08e86bd14f9 0x2f6401a907d14fe 0x2edc5c18b3516da))) (q (q (w 0x1e4447f890511fa 0x2a0c01580270cb2 0xa1c01387d70056 0x4340c54027804e) (w 0x2972015c00112de 0xb32086c94100e6 0x17603f849300ba 0x1fe000819520d5)) (q (w 0xd613f80350545 0x104000809514e1 0x4763e48026812b 0x3520aec2370001) (w 0x9a0c5c0c70b92 0x70c2b341938f9a 0x7a63c888ff1706 0x47401382ab0326)))) (q (q (q (w 0x1e442b88d12823b 0x57407182e901aa 0x474066805b0556 0xa1c08e818b004e) (w 0x173406a4027823a 0x47401380cd81b2 0xbd411c8032804f 0x9c000800b0002)) (q (w 0x1e003800a8067 0xce00080270066 0x40fb837700cd 0x1c24783801280cf) (w 0x4740678112823b 0x5474b8245093e 0x15a4352838d008a 0x148404b41138002))) (q (q (w 0xe3402282c509b2 0x10aa04bc0010ad2 0x2c0138033035a 0x29a2019c001004e) (w 0x31e42fe8aaf00e6 0xd3c1b18be70dde 0x9c01981390f22 0x31e42fd8270823b)) (q (w 0xe2417a81fb062a 0x4e60008003004e 0x2abc0c9c0731551 0x23fc2fe809512a2) (w 0xc5409c879118f2 0xe2417a81fb023a 0x401980270006 0xec0c081f0812b))))))) (q (q (q (q (q (q (w 0x7f401dc0130792 0x1bb483684c51bca 0xbd41b1841908ae 0x87208ec00106ea) (w 0x4e600083c90396 0x2ac096842907c5 0xe1c09c84b30982 0x22ac69041818002)) (q (w 0x2a2039c10d00e6 0x1ab4252844f0466 0x1c60388aae8153 0x436557819314d1) (w 0x401380950015 0x666318018812b 0xca4234877b0689 0xbd411e81fb0656))) (q (q (w 0x115a0c9c00106ea 0x38a41a28c1108d2 0x24411883c90652 0x1e841e681930286) (w 0x31e447f85fb1706 0x1b841ba837d0f22 0x25410280270cce 0x9c00380010066)) (q (w 0x25401980890002 0x2edc708810c800f 0x1e4463c88ff0bfa 0xcc04a80070dc2) (w 0x50c01340078f9a 0x41bb814a8113 0x224003842a812b 0xcc00381e88113)))) (q (q (q (w 0xd8c0fd40078112 0x41ba82f5023a 0x8e17480228067 0x7f45df80cf2079) (w 0x226000830118da 0x12c0968cbd0261 0x96c2578012823b 0x12c08e806518d6)) (q (w 0x9c136800a823b 0x8c546412d8002 0xed43c28041149e 0x1b04340804b0263) (w 0x2db415580270cce 0x43c888fd1622 0x2f3413481308097 0x1a041d7812d0096))) (q (q (w 0x1d4c15586670d82 0x23f45888b6d0e5a 0x9c3f080070f22 0x12e00381e50002) (w 0xaac0f784530919 0xb3c44f80ce825b 0x477a806507c6 0x1cfc08e84cc80cb)) (q (w 0xc740ca84b304b2 0xed43c283630916 0x33e00083af0cce 0x9641cf811d0dad) (w 0x33c24581810966 0x199c1da878506c6 0x91a08ec001075e 0x30440248ecf0d26))))) (q (q (q (q (w 0x19416781cf113e 0x11ac242842707c6 0x17ec3d183cd0916 0x199c1c3812d023a) (w 0x1c3c888ff1706 0x401383af0096 0x6544f0807e823b 0x2c096c0010712)) (q (w 0x4c60008995004e 0x17ec0da806d0139 0x10424581310966 0x4741ad82fb0f0a) (w 0x1e4447e86670066 0x166c155804b000e 0x10600083af004e 0x12cc12c80ab07c5))) (q (q (w 0x8141d7803d0916 0x1e7c2fd87a1079a 0x115a04ec0010dc2 0x134425981311cf2) (w 0x1e7c2fd809d0916 0xebc02086e1040a 0x1e4447f8b83004e 0x106000804b000e)) (q (w 0x92011c02314b9 0x299c534810308fe 0x1e7c3d0814914e6 0x1040f2409d84fe) (w 0xaac0914041800e 0x27673d809c823b 0x10602580410239 0x29ca025c00703c9)))) (q (q (q (w 0x9c3408ae10046 0x23f458880728047 0x104360802300e2 0x1e4447e8b1116da) (w 0x3c04e87cd0047 0x23fc5c18bb70412 0x9c00387e10f22 0x3cc39e854880e3)) (q (w 0x42c1938b7b098a 0x43338375011a 0x104011809280e7 0x1cc3c888ff1706) (w 0x1c038835b05f6 0x1f3400080270fc2 0x1063778e108047 0x35ba011c0230095))) (q (q (w 0x8e011804b800e 0x1c62fe89510219 0x29c432d82610069 0x384419187a10292) (w 0x3cdc20f4035862a 0x29ec1c88a7c8127 0x27618a8bb7150a 0x8c00387e117e6)) (q (w 0x100c64d80928217 0x2392049c0011e5e 0xd5c5bd85bd0836 0x436000837505ea) (w 0x3d407983b90981 0x24c1ad808d021a 0x1b40d782f506ea 0x9c2cd848b075e)))))) (q (q (q (q (q (w 0x79400081a516da 0xd418a8c790bf6 0x23fc5c188fd176e 0x42c01180070f22) (w 0x42c63c879100e2 0x23fc04e8023062a 0x1f3401180070f22 0x1bfc16640078096)) (q (w 0x654245812d0caa 0xd60e1879e8047 0x1c0138143050d 0x51c30c8b548097) (w 0x26f404181ad0342 0x3542b885c10186 0x16c01386a50096 0x362036c0070192))) (q (q (w 0x1b40c540718b9e 0xea4439406d800e 0x3dc0d080b11b62 0xa1a041c8df01a6) (w 0x3542b8808302c2 0x23fc064805b004e 0x1b43c888fd16da 0x30a041c04b000e)) (q (w 0x3dc38881db0322 0x350c5848cb31b02 0x12c04180e302de 0x1e4447e8b6d1622) (w 0x34c064805b004e 0x3ca025c00700da 0x31422e80490222 0x41bb81f71e4e)))) (q (q (q (w 0x1c025818a8093 0x1cc007835a8097 0xa1a007c00105ea 0xc04038406d829a) (w 0x4dc00080c700f6 0x12a036c06d018e 0x2c00040718f92 0x21cc2c580d480f7)) (q (w 0x1ec0c381a102ea 0x1b407182e9176e 0x23fc02d80270096 0x1c43c888fd1622) (w 0x62c0038287000e 0x11c6014007800e 0x1122013c4490002 0x2852023c02b0506))) (q (q (w 0x1e2025ca3106e2 0x1440cf405b8926 0x3a4036c0010fc2 0x1b603684390002) (w 0x86c263812b092d 0x16dc2dd80d102b6 0x1c6c21a81770af6 0x3b40c790430656)) (q (w 0xbd40d480370602 0x1b4244842b0002 0x1b63f0800706ba 0x400a86b30021) (w 0xc842438d6f0023 0x1f84036842b000e 0x18c1b880d8802b 0x417a825080db))))) (q (q (q (q (w 0x124117874280e3 0x40338f2f1e4e 0x3b45c380888093 0x331c0fe823300cf) (w 0x34a401b8c6d045e 0xd74024848900f3 0x1f8417a8015000e 0x1263f0842b0002)) (q (w 0x32946328e9d1849 0x38a041c3231226 0x25a031c06306ce 0x1a9c14f811318ba) (w 0x10c11940898002 0x316430c871103c6 0x39c04e891d1862 0xc8404486a7011e))) (q (q (w 0x2a342158007090e 0x563f08049002a 0x10e0ce836903cd 0x5640a884430171) (w 0x9a41da80cf00ca 0x477a848d007a 0x21401581e48093 0x17340cb40658002)) (q (w 0x54032808983ce 0x24e0e28a9e811b 0x65c04280978b92 0x23400a80070086) (w 0x19400540438002 0x962032c0010086 0x4042804908d6 0x89c2ff81628093)))) (q (q (q (w 0x16da046cd930f3e 0xecc06b82490476 0x5a443880f10692 0x244c4868ca518ca) (w 0xdb4037883f011a 0x1864388804904de 0x1ec45ce82e90dde 0x25442178a530f66)) (q (w 0x377c2cd86810412 0x540e48065040e 0x7204ec043051a 0x2434425812510e2) (w 0x38fc1b6865f045a 0x1864024826f014e 0xba42028b091372 0x17244a68a510dde))) (q (q (w 0x377c04286c1013a 0x10c0e48065040e 0x294200ec001002a 0x6cc0f985c91a86) (w 0x1941038085003a 0x402180150392 0x1262458048803b 0x1d5c3b0871f054d)) (q (w 0xf5c2ff8025097a 0x2a3c377879f0f42 0x394c13f8dcf0082 0x68c0848442804b) (w 0x4c14983cd0396 0xd8425584ad2012 0xebc0b3826b0092 0x2e0c64a80250916))))))))) (q (q (q (q (q (q (q (w 0x247c48e8921194a 0xd7410381c9003a 0x10c0328209000e 0x165c0008015010a) (w 0x2140c58001010a 0x404281e50002 0x7600080430016 0x1b4641837101f1)) (q (w 0x10e2e08196804b 0xac07782810c9d 0x1c0cb8043037a 0x10e000801d002a) (w 0xc8c3cf86e10065 0x19602d86550bf6 0x9bc100804d0119 0x278a026c2271bbe))) (q (q (w 0x229444787610422 0x1bbc3cf85ff02d6 0x329464a80411442 0x2544026891f1242) (w 0x373c03282271ca6 0x149c0408195003a 0x12d483e801517ce 0x7ec01581e50aba)) (q (w 0x10c003835d05ea 0x11a448d404d8002 0x84461e40658e7a 0x1bbc55380b519ea) (w 0x7646d8406d9442 0x1b481685c10fd2 0x19542fd842700ca 0x2f9c293808100b6)))) (q (q (q (w 0x3602036c1e50aba 0x1bbc08f861b01fa 0x3846ef80411542 0x13ac77a81ba811b) (w 0x1cf448b854f09ea 0x27600082f503f6 0x36c438a812f014d 0x15404e902d1aaa)) (q (w 0x5ec17786190caa 0xdcc04685c10dde 0x77c100886f1112 0x377c03680e104de) (w 0x238c5b688330082 0x24544868ca5192a 0x1574251804d1226 0x7945f3907d096a))) (q (q (w 0xa40ca8101002a 0x149c0158335003a 0x1c1ae82f503f6 0x136000827f0086) (w 0x8140cd805d09a5 0xce019846900ca 0x1f5c015804d050d 0x2cc18e402b8056)) (q (w 0x59c21384ad039a 0x8e0008023075e 0x20c60c84bd14a1 0x7fc2fd83cd0fee) (w 0x1c441cf828f0656 0x11c431681db0406 0x12b42a58d0703a6 0x41ad82fb0102))))) (q (q (q (q (w 0x2cc1928450809b 0x40098d8b0482 0x1540268db680ab 0x46c08a80d701d6) (w 0x65417d80af00fe 0xa441ae80430052 0x265400380630c9e 0x74015800306b6)) (q (w 0xc0f28001002a 0x92014c0010056 0x1c014804b0016 0x76000801d002a) (w 0x2942012c2c71441 0x1aa014ca1f06ce 0x35ba015c01d002a 0xac00e8043820e))) (q (q (w 0x1aa015c01d0856 0x7401580150016 0x74215400b8002 0x8bc66380668057) (w 0x95469480370ef6 0x541ae81e10056 0x121c17a8a8d0912 0x4003801d0016)) (q (w 0x417a80788017 0x763e6800a802b 0xae00080510856 0x23ca025c7c90015) (w 0x85c54186590af2 0x10ac0838a7d0ae2 0x2a1c3778035121a 0x23c00582ab0096)))) (q (q (q (w 0x35bc003801d0056 0x5746b7402b803a 0x1c01584870856 0x740cf801d0016) (w 0xf8401e8068800f 0x97c6eb400b8002 0xc7411080a5022a 0x16d400581d30956)) (q (w 0x122c1d7809302fa 0x1f841c481e50b92 0x1c0ca80fb010a 0x884232400b8002) (w 0x24c0fa828d063a 0x1f841f081e50b92 0x400380fb010a 0x196c19b80a6803b))) (q (q (w 0x2a5c18a8afd114e 0x2e3454f8a5107d2 0x36dc0f285c9003a 0x1c07d800b0bfa) (w 0x1f3400087e1010a 0x1c07d808501ca 0x9fc00c400b8002 0x32545b68b110f42)) (q (w 0x23f45db8b8310b6 0x2bf437788ff120a 0x945548a530f22 0x45200cc951155e) (w 0x1b4c0be81d300aa 0x122c1d780931382 0x172408d81850232 0x6541c482f703ca)))))) (q (q (q (q (q (w 0x21c001835b132a 0x4003800b0fc2 0xae0208964803b 0x1c043801d0031) (w 0x6600087e10016 0x288455780250041 0x2bf200ec27f12a2 0x742fe85c90052)) (q (w 0x21c00180191b6e 0x43f0800b000e 0x3440c4813e8033 0x7740db832908a2) (w 0xaac5bf8417075a 0x76000838907c2 0x354043800301c9 0x1f84005801d0032))) (q (q (w 0x2b2001c001000e 0x43c3378e250dfa 0x2e000806104ca 0x4600180110855) (w 0x1dc03e8429068d 0xc04740198792 0x860018d6e803b 0x9b421540118022)) (q (w 0x9f453e40258006 0x62014c315196e 0x17ec01480610016 0x97200cc00105ee) (w 0x2c2b082d30792 0x1e8c19183cd00c2 0x23fc5db8b830032 0x121c00382f70f22)))) (q (q (q (w 0xc215400b8002 0x1b8400f83148033 0x6b400c401f98f2 0x4401280030016) (w 0x3b40068efa8017 0xde417b8c6d1a52 0x1c00c80258002 0x178c05e82008053)) (q (w 0x5140a0861f0b32 0x15c40c185d10576 0x29f45418a4f0546 0x9fc13c80070742) (w 0x31dc42e8b750df2 0x2db45ec8003090e 0x23f45d68c79176e 0x121c3c881c311fe))) (q (q (w 0x70c00f40358006 0x2a340018487006a 0x44001800b0052 0x4600181c28017) (w 0x1f2400e800b0041 0x7e1c480008017 0x2010c38d0001 0xddc000402986f2)) (q (w 0xf61c38000806b 0x2020c1cb0001 0xf84000404b839e 0x14617b8000809b) (w 0x71a02ac3290001 0xbd4000405d84fe 0x18e585800080c3 0x2033c3750001))))) (q (q (q (q (w 0x2f84000406d96f6 0x1e6473800080ef 0x203fc3f50001 0x3cbc000408198da) (w 0x23613f82a28107 0x2047c2d10001 0xc040004085810a 0x27617d80008127)) (q (w 0x2056c4570001 0x45400040a18142 0x27e13f809e815f 0x2058c3ad0001) (w 0xdc0004087810e 0x1a60348000806f 0x2059c1ab0001 0x87c00040a5814a))) (q (q (w 0x611a8000816b 0x2e6001848718f1 0x2c15580030245 0x12b404b8196817b) (w 0x10945df871b0b76 0x34a40768037001a 0x14401480250102 0x319a012c00b000e)) (q (w 0x2c9c01bc00b0006 0x5cc4d640818016 0x95c3a0852302ae 0x25e010804503a2) (w 0x30e00586ef1b6d 0x1c0408633012d 0x2c06181710dc2 0x41429c82768103)))) (q (q (q (w 0xf3401b8b270c66 0x30c040848718ee 0x1b840b88ce10bfa 0x2f4001800700a2) (w 0x1aa01bc00b004a 0x2d3a035c00b0006 0x33fc67a40818a46 0x20454287131f72)) (q (w 0x8a426d817f02be 0x11ec04f80a3140e 0x2dc73a831f190a 0x1c1d08a590cb2) (w 0x317c54380210f56 0x24344198915192a 0x1e7c4898ca50056 0x6642b8800b0006))) (q (q (w 0x22540eb40818082 0xbb419c80090d0e 0x39d418f8c8508f6 0x6640408a830cb2) (w 0x18cc2cd804503a2 0x317c63c8a8700d6 0x32940158915192a 0x244c53e85710b92)) (q (w 0x9401b80110f3e 0x35bc05e80030016 0x70c05c40098006 0xc01b80090023) (w 0x4a004c025017a 0x1c6c38c8b07029e 0x1b840b88dfb0186 0x2e004800b000e))))))) (q (q (q (q (q (q (w 0x4400480030085 0xc05e80250016 0x55c3e040038032 0x2639d8633051a) (w 0x1eca001c0030039 0x79a005c61f081a 0x98c05840118b9a 0x1f8400840198826)) (q (w 0x4600380fb0006 0x340098003004d 0x1c01a8bf500a2 0x36001819e800f) (w 0x1f3453e40118022 0xc8457e40138022 0x10e4001800703da 0xc3e480130bfa))) (q (q (w 0x1e00887cd0556 0x1340508415007d 0x363f0800c8023 0x222009c711169d) (w 0x1f24006c003001a 0x1f3424481e8803b 0x3415580070006 0xe941104007803a)) (q (w 0x9940878341094e 0x1a006c04d0792 0x882003c00300f6 0x1f40aa842700ca) (w 0x64028800d00d2 0x1c066400d8cce 0x379403640038006 0x6600180de800f)))) (q (q (q (w 0x4a200ec00317a5 0x6400e86bd1b26 0x9e2e18398804b 0x52015c0030195) (w 0xc014809300ea 0xac00183f6802b 0xac00181788053 0xd600182ad0f9a)) (q (w 0xa41cb80990319 0x6201bc0030032 0x54a01fc0290dde 0x74489891f1996) (w 0x1ea021c0290032 0xc1568035010a 0x14e0018052808b 0x14c1cc80490891))) (q (q (w 0xab401a802b0006 0x20a022c003008a 0x12601a80030882 0x16fc1cc80c500f5) (w 0xd41cb80950736 0xf5412940538006 0x5a44258cd10766 0xbbc0058b9d06da)) (q (w 0x20846318b091372 0x14c1ff808b080a 0x244c4868b6d10e2 0xe5c2b885fd1c7e) (w 0x8ac01f86c104f6 0xa400e8019008a 0xb41cc40538006 0x1242018397047e))))) (q (q (q (q (w 0xc01f808303ee 0x9a016c0350032 0x199c04283830152 0x9e15680350006) (w 0x12024c003072e 0x21d40ea805d00ae 0xe42cc865f106e 0xe6c04c8d5b006e)) (q (w 0x20cc631800b0092 0x32944568c9516da 0x38fc4898915121a 0xffc1cb85710bfa) (w 0x1b040228053005a 0x64115803f0412 0x2e0018029003a 0x4d2013c003004d))) (q (q (w 0x18cc02a816d00be 0x2ec3e6828d0042 0x166403d83990372 0xe6c04c85bf1ab6) (w 0x244c65288ad004e 0xe5c2b885fd0f3e 0x1cec155803f0cce 0xc01a802b0016)) (q (w 0x241cc40218032 0xe5c024839b0b7e 0xc01a800b0042 0x2e0a180348013) (w 0x41b40488de50075 0xcc20c81fb015a 0xd4333806100ce 0x12042ab40218056)))) (q (q (q (w 0x83c10687610cfe 0x197406e8e9d0686 0x31943bb8c9505de 0x228c48a890d194a) (w 0x13540ef81530086 0x107415e856f1996 0xa420280090dde 0x9e00c801d0006)) (q (w 0xd0c090820f017d 0x94c06d83b31d3a 0x364c424821502c6 0x197c08180250d7a) (w 0x2e0c42d8c950cba 0x24744908c650eee 0x22c2028027123e 0x15bc15e802107fe))) (q (q (w 0x1074360800b0732 0x9ec11586ef0012 0x7401484b5072e 0x48a005c0030032) (w 0x58401a40218056 0x64426d8eee804b 0x5a43888b07140e 0x2c2415e8b9d0c32)) (q (w 0xffc04584051372 0x2420e859b004a 0x20cc5b6891304f6 0x840058e3f121a) (w 0xd411583970dde 0xa4001801d0032 0x9409e8398804b 0xe5c11580210016)))))) (q (q (q (q (q (w 0xc014801d0032 0x7c01180ae8017 0x112401a802b032a 0x2744ca800f06f6) (w 0xac01a800906b6 0xe6c1528003055a 0x3e00183970016 0x9d40d387ad0765)) (q (w 0x26c0608129109e 0x16640ef806f005e 0x187430f82b51ab6 0xaf465288ad10e2) (w 0x1dcc32e865f02f6 0x38fc01b8913121a 0x26400785710bfa 0x9ec1cb800b0736))) (q (q (w 0x1bbc004841d0d82 0x7400c80290456 0xd4006800b8006 0x1c47b400d8042) (w 0x240b08411010e 0x5a003c035009a 0x43c008882300fe 0x2ebc6d982330036)) (q (w 0x186c1cc84a5160e 0x134003817b0c32 0x34005822b0012 0x640018035072e) (w 0xac0918029003a 0x1ec0398014800f 0x1441cb85bf0732 0x1c1ad839b0016)))) (q (q (q (w 0xc01580350012 0x136c0098274801f 0x21d40608127000a 0x318c01c802f105a) (w 0x2db441983e50b32 0x187c03d88ad192a 0x244c48a890d0c3a 0x38fc0bd865d0cbe)) (q (w 0x26401b85710bfa 0x3400783ff072e 0xe84003839b06b6 0x24360822b0016) (w 0xc00c80290dde 0xc24015801d006a 0xc20040058006 0xea43644007800a))) (q (q (w 0x244c48a877711c6 0x13541338db102a6 0xc5c1cc856f074e 0x74003803f0456) (w 0x1400180290032 0x11c15640098056 0x9ec15083970012 0xe9a004c0050006)) (q (w 0xc5c1cc8de30aee 0x1c01482a10456 0xac00280030032 0x22a42ab8b1c8017) (w 0x137c17981bf07ae 0x38bc30f824d0496 0x238c1278ddb0d92 0x244c48a890d194a))))) (q (q (q (q (w 0xe5c2b885fd1c7e 0xc5c03380710a4e 0x2400582a10456 0xfc00c802904f6) (w 0x1c00e80350056 0xc15680050006 0x259c71480548013 0x23dc0db81dd0276)) (q (w 0x1e402681650426 0x2402781fd0822 0x2e01a802b00ce 0x136c1cc846d01e5) (w 0x238c5b68e2f1bc6 0x390448a890d08ea 0x2c1cb85fd1c7e 0x19c0278b9103fa))) (q (q (w 0xa84004822b062e 0xa40038003006a 0xac002803f0032 0x321a004c003055a) (w 0x16445084e50a52 0x14148048d9307ae 0x229c60e8b8308be 0x350c202891d074e)) (q (w 0x241ff822b062e 0xc003802b0542 0x6400e803f0052 0x17ec0d8400b800a) (w 0x376c720891d1192 0x122c1cd80990432 0xa841cb83af0286 0x1c014822b062e)))) (q (q (q (w 0xac001803f0032 0x882006c005006a 0xe2c03180ff0952 0x15402d87790156) (w 0x1ab4026808f00ee 0x1401e80850272 0x294111400f806a 0x4ec3348117093e)) (q (w 0x12c02080b3084e 0x1440428139001e 0xac002803d009a 0x9ec1cb83eb006a) (w 0xc00683990016 0x4024302808c801b 0xac00c801d1842 0x2d2007c007000a))) (q (q (w 0x245448688e316da 0x4cc00081c1001e 0x8ac1cb800d083a 0xa4005827b0542) (w 0xc00c803f000e 0x600182ad000a 0xa847178031014d 0x7ac71f891511c6)) (q (w 0x17f4453840b0c3e 0xe5c112861d07fe 0x8ac0008009062e 0xfc00c8007003a) (w 0xac00280030052 0x182ad0f9a 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h106 h112 h114 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475526 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3341,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z945,(R Z4019 u32 32),Z945,Z945⟩,Z1533,Z2339⟩,⟨⟨(R u71 Z313 71),Z3611,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),(R Z4093 u32 32),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u50 Z1710 50),Z2594⟩,⟨⟨Z527,Z3860,Z527,Z527⟩,(R u121 Z1258 121),Z1905,Z2787⟩,⟨⟨(R u71 Z730 71),Z3946,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R u121 Z2102 121),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3407,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z980,(R Z4037 u106 106),Z980,Z980⟩,Z1571,Z2399⟩,⟨⟨(R u1 Z383 1),Z3670,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1129 7),(R Z4113 u106 106),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1777,(R Z2646 u123 123)⟩,⟨⟨Z592,Z3884,Z592,Z592⟩,Z1306,(R u70 Z1950 70),Z2817⟩,⟨⟨(R u1 Z804 1),Z3962,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1428,(R u44 Z2175 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z141,Z3508,Z141,Z141⟩,⟨Z1000,Z4057,Z1000,Z1000⟩,Z1621,Z2422⟩,⟨⟨Z428,Z3754,Z428,Z428⟩,⟨(R Z1184 u32 32),Z4135,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R Z1822 u52 52),Z2700⟩,⟨⟨(R u6 Z641 6),Z3909,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1344 u59 59),(R u71 Z1994 71),Z2846⟩,⟨⟨(R u50 Z858 50),Z3982,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1471,(R u44 Z2226 44),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3564,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4075,Z1043,Z1043⟩,Z1661,(R u57 Z2499 57)⟩,⟨⟨Z496,Z3805,Z496,Z496⟩,⟨(R u57 Z1220 57),Z4164,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1866,Z2753⟩,⟨⟨(R u7 Z694 7),Z3929,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1378,(R u112 Z2045 112),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z907,Z3998,Z907,Z907⟩,Z1508,(R Z2299 u61 61),(R u128 (R u112 Z3310 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z951,Z4023,Z951,Z951⟩,Z1550,(R u112 Z2357 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3632,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),(R Z4099 u32 32),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1743 u106 106) u114 114),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z555,Z3866,Z555,Z555⟩,Z1271,(R u6 Z1918 6),(R Z2801 u114 114)⟩,⟨⟨Z771,Z3950,Z771,Z771⟩,Z1413,(R u121 Z2109 121),(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3425,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z985,Z4043,Z985,Z985⟩,Z1576,(R u112 Z2409 112)⟩,⟨⟨(R u65 Z396 65),Z3696,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),(R Z4119 u106 106),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1784,Z2681⟩,⟨⟨(R Z602 u5 5),Z3897,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1316,(R u7 Z1962 7),Z2824⟩,⟨⟨(R u65 Z821 65),Z3970,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1439,Z2185,(R Z3209 u125 125)⟩⟩,⟨⟨⟨Z189,Z3517,Z189,Z189⟩,⟨Z1004,Z4061,Z1004,Z1004⟩,(R u128 Z1628 128),Z2434⟩,⟨⟨Z440,Z3775,Z440,Z440⟩,⟨Z1193,Z4139,Z1193,Z1193⟩,Z1835,(R Z2722 u61 61)⟩,⟨⟨(R u6 Z653 6),(R Z3913 u32 32),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1348 u59 59),(R u71 Z2002 71),Z2853⟩,⟨⟨Z872,Z3986,Z872,Z872⟩,(R Z1479 u125 125),(R u44 Z2237 44),(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3572,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),(R Z4079 u106 106),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1676 65),(R u121 Z2528 121)⟩,⟨⟨Z506,Z3826,Z506,Z506⟩,(R u57 Z1229 57),Z1880,(R u50 Z2758 50)⟩,⟨⟨(R u7 Z701 7),Z3933,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1385,(R u112 Z2054 112),(R u128 Z2902 128)⟩,⟨⟨Z921,Z4007,Z921,Z921⟩,Z1512,Z2309,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,Z4029,Z962,Z962⟩,Z1561,Z2365⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3644,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z4103,Z1110,Z1110⟩,Z1754,Z2627⟩,⟨⟨Z570,Z3875,Z570,Z570⟩,Z1281,(R u6 Z1925 6),Z2806⟩,⟨⟨(R u112 Z778 112),(R Z3954 u32 32),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1417,Z2126,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z990,Z4047,Z990,Z990⟩,Z1582,(R u112 Z2413 112)⟩,⟨⟨(R u65 Z408 65),Z3719,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1152 71),Z4123,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1795,Z2691⟩,⟨⟨Z613,Z3901,Z613,Z613⟩,Z1320,(R u7 Z1971 7),Z2835⟩,⟨⟨(R u65 Z832 65),Z3974,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1453 u61 61),Z2211,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3525,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1025 u5 5),Z4065,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1634,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z459,Z3782,Z459,Z459⟩,⟨Z1202,Z4156,Z1202,Z1202⟩,(R Z1846 u108 108),Z2742⟩,⟨⟨(R u70 Z668 70),(R Z3917 u106 106),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1365,Z2011,Z2857⟩,⟨⟨Z892,(R Z3990 u32 32),Z892,Z892⟩,Z1487,(R (R u44 Z2245 44) u48 48),(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3589,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z4085,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1684 65),(R Z2537 u114 114)⟩,⟨⟨Z513,Z3830,Z513,Z513⟩,(R u57 Z1235 57),Z1886,(R u50 Z2765 50)⟩,⟨⟨Z709,Z3937,Z709,Z709⟩,Z1395,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨Z928,Z4011,Z928,Z928⟩,Z1517,(R Z2323 u125 125),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z976 u52 52),Z4033,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1565,Z2382⟩,⟨⟨(R u1 Z370 1),Z3661,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z4109,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1771,(R Z2641 u123 123)⟩,⟨⟨(R Z578 u108 108),Z3880,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1293 u58 58),(R u70 Z1941 70),Z2812⟩,⟨⟨Z792,(R Z3958 u106 106),Z792,Z792⟩,Z1421,(R Z2142 u58 58),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3491,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,Z4051,Z995,Z995⟩,Z1586,(R u112 Z2418 112)⟩,⟨⟨Z417,Z3737,Z417,Z417⟩,⟨Z1158,Z4129,Z1158,Z1158⟩,(R u44 Z1801 44),(R Z2695 u114 114)⟩,⟨⟨Z622,Z3905,Z622,Z622⟩,Z1324,(R u7 Z1977 7),Z2840⟩,⟨⟨Z845,Z3978,Z845,Z845⟩,Z1460,(R (R Z2220 u108 108) u123 123),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3551,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1035,Z4071,Z1035,Z1035⟩,(R u1 Z1653 1),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z484,Z3787,Z484,Z484⟩,⟨Z1213,Z4160,Z1213,Z1213⟩,(R Z1851 u108 108),Z2749⟩,⟨⟨(R u70 Z677 70),Z3921,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1373 u123 123),Z2038,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z897 u114 114),(R Z3994 u106 106),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1499,Z2283,(R u128 (R u112 Z3306 112) 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3599,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z4089,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u50 Z1699 50),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z522,Z3839,Z522,Z522⟩,(R u121 Z1251 121),Z1895,(R u50 Z2770 50)⟩,⟨⟨(R u71 Z723 71),Z3942,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,(R u57 Z2078 57),(R u121 Z2932 121)⟩,⟨⟨Z935,Z4015,Z935,Z935⟩,Z1525,(R Z2328 u125 125),Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z947,Z4020,Z947,Z947⟩,Z1534,Z2346⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3613,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),(R Z4096 u32 32),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u44 Z531 44),Z3861,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u121 Z1260 121),(R u6 Z1912 6),Z2788⟩,⟨⟨(R u71 Z732 71),Z3947,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,(R u121 Z2104 121),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3413,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z981,Z4038,Z981,Z981⟩,Z1572,Z2401⟩,⟨⟨(R u1 Z385 1),Z3689,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1130 7),(R Z4114 u106 106),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,Z2678⟩,⟨⟨Z596,Z3885,Z596,Z596⟩,Z1307,(R u70 Z1951 70),Z2820⟩,⟨⟨(R u1 Z806 1),Z3967,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1429,(R u44 Z2177 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z163,Z3510,Z163,Z163⟩,⟨Z1001,Z4058,Z1001,Z1001⟩,(R u128 Z1622 128),Z2424⟩,⟨⟨Z431,Z3756,Z431,Z431⟩,⟨(R Z1189 u32 32),Z4136,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1828,Z2707⟩,⟨⟨(R u6 Z642 6),Z3910,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1345 u59 59),(R u71 Z1997 71),Z2847⟩,⟨⟨(R u50 Z860 50),Z3983,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1476 u125 125),(R u44 Z2227 44),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3566,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4076,Z1045,Z1045⟩,(R u65 Z1670 65),(R u57 Z2505 57)⟩,⟨⟨Z501,Z3806,Z501,Z501⟩,⟨(R u57 Z1223 57),Z4165,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1869,(R u50 Z2754 50)⟩,⟨⟨(R u7 Z695 7),Z3930,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1379,(R u112 Z2048 112),(R u128 Z2890 128)⟩,⟨⟨Z913,Z4003,Z913,Z913⟩,Z1509,(R Z2301 u61 61),(R u128 Z3312 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,Z4026,Z952,Z952⟩,Z1552,(R u112 Z2358 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3633,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),(R Z4100 u32 32),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1744 u106 106) u114 114),Z2623⟩,⟨⟨Z556,Z3868,Z556,Z556⟩,Z1274,(R u6 Z1920 6),(R Z2802 u114 114)⟩,⟨⟨(R u112 Z772 112),Z3951,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1414,(R u44 Z2119 44),(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3427,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,Z4044,Z986,Z986⟩,Z1578,(R u112 Z2410 112)⟩,⟨⟨(R u65 Z399 65),Z3708,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),(R Z4120 u106 106),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1786,Z2682⟩,⟨⟨(R Z604 u5 5),Z3898,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1317,(R u7 Z1965 7),Z2829⟩,⟨⟨(R u65 Z824 65),Z3971,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1440,Z2188,Z3211⟩⟩,⟨⟨⟨Z190,Z3519,Z190,Z190⟩,⟨Z1013,Z4062,Z1013,Z1013⟩,(R u128 Z1629 128),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z443,Z3776,Z443,Z443⟩,⟨Z1194,Z4153,Z1194,Z1194⟩,Z1837,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z661 70),(R Z3914 u32 32),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1353,(R u71 Z2003 71),Z2854⟩,⟨⟨Z873,Z3987,Z873,Z873⟩,(R Z1480 u125 125),(R u44 Z2238 44),(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3574,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z4080,Z1057,Z1057⟩,(R u65 Z1679 65),(R u121 Z2529 121)⟩,⟨⟨Z507,Z3827,Z507,Z507⟩,(R u57 Z1231 57),Z1881,(R u50 Z2759 50)⟩,⟨⟨(R u7 Z703 7),Z3934,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1389,Z2060,(R u128 Z2903 128)⟩,⟨⟨Z924,Z4008,Z924,Z924⟩,Z1513,Z2315,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z973 u52 52),Z4030,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1562,(R u112 Z2369 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3645,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),Z4104,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,Z2630⟩,⟨⟨(R Z575 u108 108),Z3876,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1283,(R u70 Z1935 70),Z2807⟩,⟨⟨(R u112 Z781 112),Z3955,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1418,(R u44 Z2128 44),(R u128 Z3089 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3462,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z991,Z4048,Z991,Z991⟩,Z1583,(R u112 Z2414 112)⟩,⟨⟨(R u65 Z409 65),Z3732,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1153 71),Z4126,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1798,Z2692⟩,⟨⟨Z616,Z3902,Z616,Z616⟩,Z1321,(R u7 Z1973 7),Z2836⟩,⟨⟨(R u65 Z834 65),Z3975,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1454 u61 61),Z2214,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3546,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),(R Z4066 u106 106),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1640,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R Z469 u106 106),Z3783,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1207,Z4157,Z1207,Z1207⟩,(R Z1847 u108 108),Z2745⟩,⟨⟨(R u70 Z670 70),(R Z3918 u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1370 u123 123),Z2017,Z2859⟩,⟨⟨(R Z894 u114 114),Z3991,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1488,Z2276,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3591,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4086,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1687,(R u50 Z2548 50)⟩,⟨⟨Z516,Z3833,Z516,Z516⟩,Z1237,Z1889,(R u50 Z2766 50)⟩,⟨⟨(R u71 Z714 71),Z3938,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1396 u32 32),(R u57 Z2072 57),(R u57 Z2927 57)⟩,⟨⟨Z929,Z4012,Z929,Z929⟩,Z1518,(R Z2325 u125 125),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z977 u52 52),Z4034,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1566,Z2394⟩,⟨⟨(R u1 Z373 1),Z3663,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z4110,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,(R Z2642 u123 123)⟩,⟨⟨(R Z579 u108 108),Z3881,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1294 u58 58),(R u70 Z1944 70),Z2813⟩,⟨⟨(R u1 Z795 1),Z3959,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1422,Z2170,(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3500,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z996,(R Z4052 u106 106),Z996,Z996⟩,Z1614,Z2419⟩,⟨⟨Z421,Z3739,Z421,Z421⟩,⟨Z1163,Z4130,Z1163,Z1163⟩,(R u44 Z1804 44),(R Z2696 u114 114)⟩,⟨⟨Z625,Z3906,Z625,Z625⟩,Z1327,(R u7 Z1978 7),Z2843⟩,⟨⟨Z847,Z3979,Z847,Z847⟩,Z1462,(R (R Z2221 u108 108) u123 123),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3555,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1037,Z4072,Z1037,Z1037⟩,(R u1 Z1655 1),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z490,Z3789,Z490,Z490⟩,⟨Z1214,Z4161,Z1214,Z1214⟩,Z1852,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3922,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1374 u123 123),(R u112 Z2039 112),(R Z2882 u52 52)⟩,⟨⟨Z898,Z3995,Z898,Z898⟩,Z1500,Z2287,(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3602,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),(R Z4090 u32 32),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u50 Z1701 50),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z524,Z3854,Z524,Z524⟩,(R u121 Z1252 121),(R Z1900 u69 69),(R u50 Z2771 50)⟩,⟨⟨(R u71 Z726 71),Z3943,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,(R u57 Z2080 57),(R u121 Z2933 121)⟩,⟨⟨Z937,Z4016,Z937,Z937⟩,Z1526,Z2329,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z948,(R Z4021 u106 106),Z948,Z948⟩,Z1547,Z2348⟩,⟨⟨Z315,Z3620,Z315,Z315⟩,⟨(R u70 Z1097 70),(R Z4097 u32 32),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1720,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u44 Z543 44),Z3862,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u121 Z1261 121),(R u6 Z1914 6),Z2793⟩,⟨⟨Z735,Z3948,Z735,Z735⟩,Z1411,(R u121 Z2106 121),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3417,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z983,Z4039,Z983,Z983⟩,Z1573,(R Z2404 u48 48)⟩,⟨⟨(R u1 Z386 1),Z3690,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1139 71),(R Z4117 u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1780,Z2679⟩,⟨⟨Z599,Z3886,Z599,Z599⟩,Z1312,Z1952,Z2821⟩,⟨⟨(R u1 Z808 1),Z3968,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1431,Z2181,(R u128 Z3195 128)⟩⟩,⟨⟨⟨Z187,Z3512,Z187,Z187⟩,⟨Z1002,Z4059,Z1002,Z1002⟩,(R u128 Z1623 128),Z2425⟩,⟨⟨Z433,Z3757,Z433,Z433⟩,⟨Z1190,Z4137,Z1190,Z1190⟩,Z1831,Z2713⟩,⟨⟨(R u6 Z650 6),Z3911,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1346 u59 59),(R u71 Z1999 71),Z2849⟩,⟨⟨(R u50 Z863 50),Z3984,(R u50 Z863 50),(R u50 Z863 50)⟩,(R Z1477 u125 125),(R u44 Z2231 44),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3568,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,(R Z4077 u32 32),Z1048,Z1048⟩,(R u65 Z1673 65),(R u57 Z2506 57)⟩,⟨⟨Z503,Z3823,Z503,Z503⟩,⟨(R u57 Z1225 57),Z4166,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1874 u5 5),Z2755⟩,⟨⟨(R u7 Z697 7),Z3931,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1383,Z2049,(R u128 Z2896 128)⟩,⟨⟨Z916,Z4004,Z916,Z916⟩,Z1510,(R Z2302 u61 61),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z953,Z4027,Z953,Z953⟩,Z1553,(R u112 Z2359 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3635,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),(R Z4101 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1745 u106 106) u114 114),Z2624⟩,⟨⟨Z561,Z3873,Z561,Z561⟩,Z1277,(R u6 Z1923 6),(R Z2804 u114 114)⟩,⟨⟨(R u112 Z775 112),Z3952,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1415,Z2122,(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3443,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z987,Z4045,Z987,Z987⟩,Z1579,(R u112 Z2411 112)⟩,⟨⟨(R u65 Z403 65),Z3710,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1148 71),(R Z4121 u106 106),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1789,Z2683⟩,⟨⟨Z610,Z3899,Z610,Z610⟩,Z1318,(R u7 Z1967 7),Z2833⟩,⟨⟨(R u65 Z828 65),Z3972,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1450 u61 61),(R Z2196 u59 59),Z3231⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3521,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1019,Z4063,Z1019,Z1019⟩,(R u128 Z1631 128),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z448,Z3778,Z448,Z448⟩,⟨Z1196,Z4154,Z1196,Z1196⟩,Z1841,Z2729⟩,⟨⟨(R u70 Z664 70),Z3915,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1354,(R u71 Z2004 71),Z2855⟩,⟨⟨Z876,Z3988,Z876,Z876⟩,Z1481,(R u44 Z2239 44),(R u128 (R u112 Z3300 112) 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3575,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),Z4081,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1681 65),(R u121 Z2531 121)⟩,⟨⟨Z510,Z3828,Z510,Z510⟩,(R u57 Z1232 57),Z1883,(R u50 Z2760 50)⟩,⟨⟨(R u7 Z704 7),Z3935,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1390,Z2064,Z2904⟩,⟨⟨Z925,Z4009,Z925,Z925⟩,Z1514,Z2317,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z974 u52 52),Z4031,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1563,(R u112 Z2371 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3651,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),Z4107,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,Z2632⟩,⟨⟨(R Z576 u108 108),Z3877,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1291 u58 58),(R u70 Z1938 70),Z2808⟩,⟨⟨(R u112 Z784 112),Z3956,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1419,(R u44 Z2130 44),(R u128 Z3091 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3470,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z992,Z4049,Z992,Z992⟩,Z1584,(R u112 Z2415 112)⟩,⟨⟨(R u65 Z411 65),Z3733,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1155 71),Z4127,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,Z2693⟩,⟨⟨Z618,Z3903,Z618,Z618⟩,Z1322,(R u7 Z1974 7),Z2838⟩,⟨⟨(R u65 Z837 65),Z3976,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1457,(R (R Z2217 u108 108) u123 123),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3547,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1032,Z4067,Z1032,Z1032⟩,(R u1 Z1644 1),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R Z472 u106 106),Z3784,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1210,Z4158,Z1210,Z1210⟩,(R Z1849 u108 108),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3919,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1371 u123 123),Z2023,Z2863⟩,⟨⟨(R Z895 u114 114),Z3992,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1490,Z2278,(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3596,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z4087,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,(R u50 Z2551 50)⟩,⟨⟨Z519,Z3835,Z519,Z519⟩,(R u121 Z1246 121),Z1890,Z2767⟩,⟨⟨(R u71 Z717 71),Z3939,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1402,(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨Z931,Z4013,Z931,Z931⟩,Z1519,(R Z2326 u125 125),Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3390,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z978,(R Z4035 u32 32),Z978,Z978⟩,Z1567,Z2396⟩,⟨⟨(R u1 Z377 1),Z3665,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z4111,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1774,(R Z2644 u123 123)⟩,⟨⟨Z580,Z3882,Z580,Z580⟩,(R Z1295 u58 58),(R u70 Z1947 70),Z2814⟩,⟨⟨(R u1 Z798 1),Z3960,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1426,(R u44 Z2171 44),Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3501,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z4053,Z998,Z998⟩,(R u128 Z1617 128),Z2420⟩,⟨⟨Z424,Z3743,Z424,Z424⟩,⟨Z1170,Z4131,Z1170,Z1170⟩,(R u44 Z1810 44),(R Z2697 u114 114)⟩,⟨⟨(R Z627 u69 69),Z3907,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1328,(R u71 Z1988 71),Z2844⟩,⟨⟨(R u50 Z854 50),Z3980,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1466,(R Z2222 u123 123),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3559,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z4073,Z1039,Z1039⟩,(R u1 Z1656 1),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z493,Z3801,Z493,Z493⟩,⟨Z1215,Z4162,Z1215,Z1215⟩,Z1854,(R Z2751 u125 125)⟩,⟨⟨Z682,Z3927,Z682,Z682⟩,Z1375,(R u112 Z2042 112),(R Z2883 u64 64)⟩,⟨⟨Z902,Z3996,Z902,Z902⟩,(R Z1502 u32 32),Z2289,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3603,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),(R (R Z4091 u32 32) u106 106),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u50 Z1705 50),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z525,Z3858,Z525,Z525⟩,(R u121 Z1255 121),(R Z1901 u69 69),Z2782⟩,⟨⟨(R u71 Z727 71),Z3944,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1406,(R u57 Z2081 57),(R u121 Z2934 121)⟩,⟨⟨Z939,Z4017,Z939,Z939⟩,Z1528,Z2335,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z950,Z4022,Z950,Z950⟩,Z1549,(R Z2351 u48 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3623,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),(R Z4098 u32 32),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1742 u114 114),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z554,Z3864,Z554,Z554⟩,Z1269,(R u6 Z1915 6),(R Z2800 u114 114)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3949,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1412,(R u121 Z2107 121),(R u121 Z2973 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3424,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z984,Z4042,Z984,Z984⟩,Z1575,(R Z2407 u48 48)⟩,⟨⟨Z391,Z3691,Z391,Z391⟩,⟨(R u71 Z1142 71),(R Z4118 u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1783,Z2680⟩,⟨⟨(R Z601 u5 5),Z3896,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1315,Z1958,Z2823⟩,⟨⟨(R u1 Z811 1),Z3969,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1433,Z2183,(R u128 Z3199 128)⟩⟩,⟨⟨⟨Z188,Z3515,Z188,Z188⟩,⟨Z1003,Z4060,Z1003,Z1003⟩,(R u128 Z1626 128),Z2427⟩,⟨⟨Z437,Z3763,Z437,Z437⟩,⟨Z1191,Z4138,Z1191,Z1191⟩,Z1832,(R Z2721 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3912,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1347 u59 59),(R u71 Z2000 71),Z2850⟩,⟨⟨Z866,Z3985,Z866,Z866⟩,(R Z1478 u125 125),(R u44 Z2233 44),(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3570,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z4078,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1675 65),(R u121 Z2525 121)⟩,⟨⟨Z504,Z3824,Z504,Z504⟩,⟨(R u57 Z1226 57),Z4167,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1875 u5 5),Z2756⟩,⟨⟨(R u7 Z700 7),Z3932,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1384,(R u112 Z2051 112),(R u128 Z2899 128)⟩,⟨⟨Z919,Z4005,Z919,Z919⟩,Z1511,Z2307,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,Z4028,Z956,Z956⟩,(R Z1555 u32 32),Z2363⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3642,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,(R Z4102 u106 106),Z1105,Z1105⟩,Z1746,Z2626⟩,⟨⟨Z564,Z3874,Z564,Z564⟩,Z1280,(R u6 Z1924 6),(R Z2805 u114 114)⟩,⟨⟨Z777,(R Z3953 u32 32),Z777,Z777⟩,Z1416,Z2124,Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3445,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z989,Z4046,Z989,Z989⟩,Z1581,(R u112 Z2412 112)⟩,⟨⟨(R u65 Z405 65),Z3716,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1150 71),(R Z4122 u106 106),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1794,Z2690⟩,⟨⟨Z612,Z3900,Z612,Z612⟩,Z1319,(R u7 Z1968 7),Z2834⟩,⟨⟨(R u65 Z830 65),Z3973,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1451 u61 61),Z2209,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3524,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1022,(R Z4064 u32 32),Z1022,Z1022⟩,(R u128 Z1633 128),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z450,Z3780,Z450,Z450⟩,⟨Z1200,Z4155,Z1200,Z1200⟩,Z1844,Z2730⟩,⟨⟨(R u70 Z667 70),Z3916,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1360,Z2005,Z2856⟩,⟨⟨Z882,(R Z3989 u32 32),Z882,Z882⟩,Z1486,(R u44 Z2243 44),(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3581,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z4084,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1682 65),(R u121 Z2532 121)⟩,⟨⟨Z512,Z3829,Z512,Z512⟩,(R u57 Z1234 57),Z1884,(R u50 Z2764 50)⟩,⟨⟨(R u7 Z706 7),Z3936,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1391,(R u57 Z2067 57),Z2908⟩,⟨⟨Z926,Z4010,Z926,Z926⟩,Z1516,Z2320,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z975 u52 52),Z4032,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1564,(R Z2380 u106 106)⟩,⟨⟨Z368,Z3658,Z368,Z368⟩,⟨(R u7 Z1120 7),Z4108,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1769,Z2639⟩,⟨⟨(R Z577 u108 108),Z3879,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1292 u58 58),(R u70 Z1940 70),Z2811⟩,⟨⟨Z786,(R Z3957 u106 106),Z786,Z786⟩,Z1420,(R u44 Z2132 44),Z3093⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3489,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z993,(R Z4050 u32 32),Z993,Z993⟩,Z1585,(R u112 Z2416 112)⟩,⟨⟨(R u65 Z412 65),Z3735,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1156 71),Z4128,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,(R Z2694 u114 114)⟩,⟨⟨Z619,Z3904,Z619,Z619⟩,Z1323,(R u7 Z1976 7),Z2839⟩,⟨⟨Z840,Z3977,Z840,Z840⟩,Z1459,(R (R Z2219 u108 108) u123 123),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3550,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1034,Z4068,Z1034,Z1034⟩,(R u1 Z1647 1),Z2488⟩,⟨⟨Z474,Z3786,Z474,Z474⟩,⟨Z1212,Z4159,Z1212,Z1212⟩,(R Z1850 u108 108),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3920,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1372 u123 123),(R Z2033 u48 48),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z896 u114 114),(R Z3993 u106 106),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1491,Z2280,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3598,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z4088,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u50 Z1696 50),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z521,Z3837,Z521,Z521⟩,(R u121 Z1249 121),Z1892,Z2768⟩,⟨⟨(R u71 Z720 71),Z3940,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1403,(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z933,Z4014,Z933,Z933⟩,Z1520,(R Z2327 u125 125),Z3331⟩⟩⟩,⟨⟨⟨⟨Z35,Z3401,Z35,Z35⟩,⟨Z979,Z4036,Z979,Z979⟩,Z1569,Z2398⟩,⟨⟨(R u1 Z379 1),Z3668,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z4112,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1775,(R Z2645 u123 123)⟩,⟨⟨Z590,Z3883,Z590,Z590⟩,Z1303,(R u70 Z1949 70),Z2815⟩,⟨⟨(R u1 Z800 1),Z3961,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1427,(R u44 Z2172 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3505,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,Z4054,Z999,Z999⟩,(R u128 Z1620 128),Z2421⟩,⟨⟨Z427,Z3746,Z427,Z427⟩,⟨Z1176,Z4134,Z1176,Z1176⟩,Z1812,(R Z2699 u114 114)⟩,⟨⟨(R Z628 u69 69),Z3908,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1333,(R u71 Z1993 71),Z2845⟩,⟨⟨Z856,Z3981,Z856,Z856⟩,Z1468,(R u44 Z2225 44),Z3257⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3563,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z4074,Z1041,Z1041⟩,(R u1 Z1658 1),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z495,Z3803,Z495,Z495⟩,⟨Z1216,Z4163,Z1216,Z1216⟩,Z1860,(R Z2752 u125 125)⟩,⟨⟨Z686,Z3928,Z686,Z686⟩,Z1377,Z2043,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z905,Z3997,Z905,Z905⟩,(R Z1505 u32 32),(R Z2297 u61 61),(R u128 (R u112 Z3309 112) 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3610,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),(R Z4092 u32 32),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u50 Z1707 50),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z526,Z3859,Z526,Z526⟩,(R u121 Z1257 121),(R Z1902 u69 69),Z2783⟩,⟨⟨(R u71 Z729 71),Z3945,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1407,(R u57 Z2083 57),(R u121 Z2942 121)⟩,⟨⟨Z942,Z4018,Z942,Z942⟩,Z1531,Z2337,Z3339⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
