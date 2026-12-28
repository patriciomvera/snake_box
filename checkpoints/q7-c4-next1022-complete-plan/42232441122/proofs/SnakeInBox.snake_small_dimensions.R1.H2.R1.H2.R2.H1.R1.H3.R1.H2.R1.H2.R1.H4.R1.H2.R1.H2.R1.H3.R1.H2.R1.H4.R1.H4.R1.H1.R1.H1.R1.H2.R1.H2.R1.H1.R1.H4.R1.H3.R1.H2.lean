import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2172469 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17046839422) (lf 286725) (lf 286725)) (lf 128105521160329) (lf 128106595131529) (lf 876603)) (node (node (lf 1695919) (lf 136351925076026) (lf 1695919) (lf 1695919)) (lf 8855301943827363070096) (lf 1761367) (lf 3227941)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 140202833862871) (lf 3391845)) (node (lf 2617548835) (lf 1581121) (lf 131407411765419) (lf 17046741118))) (node (node (node (lf 303109) (lf 98967321215016) (lf 303109) (lf 303109)) (lf 129204361715875) (lf 129207314768067) (lf 17114734817)) (node (node (lf 12013707411) (lf 126457259802696) (lf 12013707411) (lf 12013707411)) (lf 99517816152213) (lf 6510272537) (lf 3424565)) (node (lf 120409073901723) (lf 4228358203) (lf 6510223393) (lf 3408241)) (node (lf 3557138469) (lf 4765294659) (lf 62129856897103) (lf 14228185172))) (node (node (node (lf 110512261243017) (lf 105565196386356) (lf 110512261243017) (lf 110512261243017)) (lf 4228259887) (lf 6376005711) (lf 3219847)) (node (node (lf 99516339658901) (lf 128657222615126) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552530086) (lf 14967070923) (lf 3408193)) (node (lf 1319069) (lf 35738221977629) (lf 1892455) (lf 3416479)) (node (lf 100616656707747) (lf 5704884293) (lf 131407411994799) (lf 17046757502))) (node (node (node (lf 1679493) (lf 119858981978166) (lf 1679493) (lf 1679493)) (lf 1450033) (lf 1712209) (lf 3162383)) (node (node (lf 118207768879251) (lf 131956831289446) (lf 118207768879251) (lf 118207768879251)) (lf 35737953542185) (lf 1008926177527169180) (lf 3178833)) (node (lf 14966579355) (lf 140200686117051) (lf 132506789404873) (lf 14227767301)) (node (lf 10920724715757726105608) (lf 127007083520195) (lf 1657386792662171696) (lf 14228267092)))) (node (node (node (node (lf 1335429) (lf 102264782405656) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 1044945627757707400) (lf 8523735103)) (node (node (lf 401425) (lf 117660629778496) (lf 401425) (lf 401425)) (lf 12148170899) (lf 14899929286) (lf 3408169)) (node (lf 828750302635278472) (lf 136902151184565) (lf 122610245099679) (lf 3539301)) (node (lf 15235063971) (lf 35738221944865) (lf 130857655943338) (lf 11274616839))) (node (node (node (lf 1351813) (lf 109962437656616) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 1679437) (lf 2040033)) (node (node (lf 1220629) (lf 139651399532616) (lf 1220629) (lf 1220629)) (lf 99517749035156) (lf 8120967253) (lf 3359031)) (node (lf 981886983952629915) (lf 105015911276715) (lf 1843361) (lf 3252619)) (node (lf 99517413499043) (lf 13356277955) (lf 69826438291535) (lf 14630838362))) (node (node (node (lf 237585) (lf 119858847760436) (lf 237585) (lf 237585)) (lf 7449600047) (lf 7449862223) (lf 3482023)) (node (node (lf 6641530511650192507012) (lf 123159932829786) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855784546461073558) (lf 15101288661) (lf 3547567)) (node (lf 2214846487) (lf 69823350956091) (lf 1612349146650951718) (lf 3473791)) (node (lf 127005875314855) (lf 117111747322053) (lf 140203773452463) (lf 11275477032))) (node (node (node (lf 253969) (lf 131953610063926) (lf 253969) (lf 253969)) (lf 62126769446953) (lf 101553310987325458780586000) (lf 3293455)) (node (node (lf 118208171532435) (lf 136355146301546) (lf 118208171532435) (lf 118208171532435)) (lf 66524279119897) (lf 69825498701915) (lf 3473751)) (node (lf 8191210140627843104918) (lf 105015911309487) (lf 128108608430249) (lf 14630469637)) (node (lf 92919941079177) (lf 118211393151171) (lf 16175145137) (lf 14630920282)))) (node (node (node (node (lf 1597575) (lf 117657945423896) (lf 1597575) (lf 1597575)) (lf 10994520702001000833058) (lf 50032947060803) (lf 17114587327)) (node (node (lf 1450129) (lf 128655746220096) (lf 1450129) (lf 1450129)) (lf 12550824099) (lf 122060220711062) (lf 3162411)) (node (lf 50029859659795) (lf 106115288604825) (lf 140202699579551) (lf 3457383)) (node (lf 12013887651) (lf 11806208974138999439392) (lf 7584194637) (lf 12214255623))) (node (node (node (lf 319495) (lf 123156577386536) (lf 319495) (lf 319495)) (lf 4094042157) (lf 14027432139) (lf 1843393)) (node (node (lf 46732801155093) (lf 126458065109076) (lf 46732801155093) (lf 46732801155093)) (lf 1396149973103861782) (lf 8120868889) (lf 3506487)) (node (lf 2214830101) (lf 104466155454634) (lf 15772442819) (lf 3449251)) (node (lf 810742502000967812) (lf 15235342531) (lf 132507192090799) (lf 15436144742))) (node (node (node (lf 368669) (lf 131953475846196) (lf 368669) (lf 368669)) (lf 16040468655) (lf 16040730831) (lf 3211529)) (node (node (lf 1237015) (lf 136354072559706) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 1794205) (lf 3342661)) (node (lf 6375596055) (lf 69823350956079) (lf 131407277777063) (lf 1187973)) (node (lf 127005875364007) (lf 1630279) (lf 9372026984762365821102) (lf 12215001142))) (node (node (node (lf 1302673) (lf 109963645616186) (lf 1302673) (lf 1302673)) (lf 106114751783081) (lf 132506252353737) (lf 3162391)) (node (node (lf 7896026202252887867526) (lf 139654620758136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279021593) (lf 69825498701855) (lf 3318163)) (node (lf 53330676293657) (lf 140200551866527) (lf 1117024664621465800) (lf 15435874309)) (node (lf 128104447402121) (lf 8486430125394151096454) (lf 2039929) (lf 15436226662)))) (node (node (node (node (lf 873787397950718084) (lf 128653061865496) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 129207314784459) (lf 2089185)) (node (node (lf 1812111379) (lf 116561655005256) (lf 1812111379) (lf 1812111379)) (lf 1387141674337476644) (lf 8120885333) (lf 3178801)) (node (lf 102814874558611) (lf 7084382990303170461848) (lf 9371954918371161129118) (lf 3391851)) (node (lf 3557072931) (lf 12953526449) (lf 62129856929895) (lf 12886007872))) (node (node (node (lf 1368199) (lf 136350717116456) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 1712333) (lf 1144050660901912768)) (node (node (lf 99516071190675) (lf 139652204838996) (lf 99516071190675) (lf 99516071190675)) (lf 105015777091751) (lf 8120770585) (lf 3277117)) (node (lf 10805813403) (lf 855786745484361882) (lf 23891640388) (lf 3162491)) (node (lf 56628540137507) (lf 5167947843) (lf 140203907735759) (lf 16107233392))) (node (node (node (lf 1286289) (lf 105565330604086) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 14966972615) (lf 3244301)) (node (node (lf 47832447049751) (lf 131956428636256) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023607) (lf 1843405) (lf 3293511)) (node (lf 12819112095) (lf 69823216705591) (lf 1071984270166999206) (lf 12214902838)) (node (lf 8486322024707295297670) (lf 56630687948871) (lf 62129856946225) (lf 12886089792))) (node (node (node (lf 1433735) (lf 123157785346106) (lf 1433735) (lf 1433735)) (lf 132504104607913) (lf 5704818709) (lf 3162395)) (node (lf 88520954929301) (lf 136901614297269) (lf 123710025195735) (lf 3490145)) (node (lf 123708011454617) (lf 9371810785588751548590) (lf 1925227) (lf 16107217008)) (node (lf 128104447385737) (lf 128106595147973) (lf 1040491) (lf 16107315312))))) (node (node (node (node (node (lf 286739) (lf 92369177608216) (lf 286739) (lf 286739)) (lf 6789194545579406164104) (lf 1044949476249747652) (lf 745531)) (node (node (lf 927837191354318982) (lf 139650460008506) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282405043) (lf 52232641372183) (lf 3309861)) (node (lf 720660063086346376) (lf 136901614297241) (lf 123710025162911) (lf 3424613)) (node (lf 2885984291) (lf 35738356260913) (lf 129207851638955) (lf 1187975))) (node (node (node (lf 565253) (lf 100066832859176) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 981897982156300482) (lf 17114734785)) (node (node (lf 10403111059) (lf 128656283091016) (lf 10403111059) (lf 10403111059)) (lf 101167217918116) (lf 8120885321) (lf 3473717)) (node (lf 120409073868947) (lf 4228341803) (lf 1585320401457250336) (lf 3441009)) (node (lf 88253503491431971867082756) (lf 5033730115) (lf 62129856897071) (lf 14362001415))) (node (node (node (lf 6198790635083801870468) (lf 109963242962996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449485359) (lf 6375989323) (lf 3227907)) (node (node (lf 117108525703317) (lf 131955757547606) (lf 117108525703317) (lf 117108525703317)) (lf 855785096552530070) (lf 14967070875) (lf 3440961)) (node (lf 1286293) (lf 11658630518499585654812) (lf 196819964190790) (lf 3359103)) (node (lf 127004935774371) (lf 97926090784102505085681668) (lf 140203773485263) (lf 10200743953))) (node (node (node (lf 1417373) (lf 123157516910646) (lf 1417373) (lf 1417373)) (lf 62126769446959) (lf 62128917192783) (lf 3211535)) (node (node (lf 100615985504407) (lf 136354877866086) (lf 100615985504407) (lf 100615985504407)) (lf 35737953542169) (lf 1826911) (lf 3244369)) (node (lf 12819095703) (lf 106115691372719) (lf 132506789404841) (lf 14228168788)) (node (lf 10920724719606218145800) (lf 118211393167559) (lf 1657386792661942320) (lf 14362001425)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 1044949476249747592) (lf 1720444884026638398)) (node (node (lf 663569) (lf 119859653066816) (lf 663569) (lf 663569)) (lf 12550856883) (lf 122060220711062) (lf 3424553)) (node (lf 828750302635262088) (lf 101716973658265) (lf 140202699612367) (lf 3359079)) (node (lf 11476983971) (lf 11806208975238779568176) (lf 129207784521898) (lf 11275395112))) (node (node (node (lf 1613957) (lf 116559507521576) (lf 1613957) (lf 1613957)) (lf 1417261) (lf 5167996997) (lf 2040001)) (node (node (lf 29138736029715) (lf 117661971955796) (lf 29138736029715) (lf 29138736029715)) (lf 101167217803412) (lf 6510256153) (lf 3408183)) (node (lf 981886983818403986) (lf 105015911276699) (lf 15772475619) (lf 3375481)) (node (lf 99517413531813) (lf 13624713411) (lf 69826438291503) (lf 15033171975))) (node (node (node (lf 368657) (lf 123157382692916) (lf 368657) (lf 368657)) (lf 11879702699) (lf 14027448523) (lf 3514795)) (node (node (lf 7822122132367603810436) (lf 126458467762266) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1515577) (lf 1843419) (lf 3359043)) (node (lf 4228128799) (lf 35738356211759) (lf 128108608643271) (lf 3539327)) (node (lf 100617059360931) (lf 918844288368394372) (lf 9372026984762366017742) (lf 12080021521))) (node (node (node (lf 385041) (lf 136351656640566) (lf 385041) (lf 385041)) (lf 91880723694654925561987088) (lf 114912858317001) (lf 3358995)) (node (node (lf 118209782145171) (lf 139653681234026) (lf 118209782145171) (lf 118209782145171)) (lf 35737953443865) (lf 53332690034719) (lf 3490135)) (node (lf 1318945) (lf 105015911309471) (lf 136905372803273) (lf 14630821978)) (node (lf 128104447402149) (lf 127007486173379) (lf 1085498367650955440) (lf 15033171985)))) (node (node (node (node (lf 1335443) (lf 119856968712216) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 50033081278531) (lf 140203706269886)) (node (node (lf 1712273) (lf 131954281152576) (lf 1712273) (lf 1712273)) (lf 12550824083) (lf 122060220711062) (lf 3195179)) (node (lf 10404224882845128286226) (lf 136902151184553) (lf 9371954918371161194702) (lf 3506535)) (node (lf 15235113123) (lf 12953575609) (lf 7584194605) (lf 12214919222))) (node (node (node (lf 581639) (lf 126455112319016) (lf 581639) (lf 581639)) (lf 7315365933) (lf 13758980293) (lf 16712081601)) (node (node (lf 46732801187861) (lf 128657088397396) (lf 46732801187861) (lf 46732801187861)) (lf 1396146674501730326) (lf 8120967241) (lf 3522871)) (node (lf 4093911069) (lf 104466155454618) (lf 15772442787) (lf 3473785)) (node (lf 1368103) (lf 15235375299) (lf 140203907735783) (lf 15704342535))) (node (node (node (lf 630813) (lf 136351522422836) (lf 630813) (lf 630813)) (lf 11745452199) (lf 13893198023) (lf 3227913)) (node (node (lf 47832447000599) (lf 139652607492186) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136309) (lf 15101239501) (lf 3162439)) (node (lf 6375858207) (lf 69823350956063) (lf 131407143526599) (lf 10201636888)) (node (lf 6715398561535624495238) (lf 56630687899719) (lf 9372026984762097385646) (lf 12482723857))) (node (node (node (lf 1433745) (lf 116560715481146) (lf 1433745) (lf 1433745)) (lf 132503030849705) (lf 8855446076609906966672) (lf 3227927)) (node (lf 7896026205551422750854) (lf 106115288719541) (lf 52232909938767) (lf 3408225)) (node (lf 106113677910173) (lf 140200551833775) (lf 1117024664621465768) (lf 15436128358)) (node (lf 128104984289445) (lf 8486466157489704943750) (lf 25233924152) (lf 15704342545)))) (node (node (node (node (lf 1089541) (lf 131951596797976) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 120410416439491) (lf 2089153)) (node (node (lf 1234000593027235859) (lf 117661166649416) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1387141674337476628) (lf 5839167513) (lf 3244337)) (node (lf 120409073885339) (lf 9150449853405433594024) (lf 9371954918370892693662) (lf 3342701)) (node (lf 29140078370853) (lf 12953460897) (lf 69826572574827) (lf 13422362631))) (node (node (node (lf 1630343) (lf 139649252048936) (lf 1630343) (lf 1630343)) (lf 96768634470564) (lf 1679557) (lf 3162371)) (node (node (lf 117108257235091) (lf 119861129461846) (lf 117108257235091) (lf 117108257235091)) (lf 105015777091735) (lf 1794139) (lf 3309885)) (node (lf 10537361557) (lf 35738222026805) (lf 23891640356) (lf 3187075)) (node (lf 56628540203047) (lf 5704818755) (lf 140203907735727) (lf 16643981319))) (node (node (node (lf 1417361) (lf 109963377180726) (lf 1417361) (lf 1417361)) (lf 16040452263) (lf 16040714439) (lf 3260685)) (node (node (lf 84023517438318590189256710) (lf 136354475212896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339772715033) (lf 1843357) (lf 3162443)) (node (lf 14966595743) (lf 106115691405495) (lf 1044962122311188646) (lf 12483338298)) (node (lf 1384489) (lf 98530627489893313900199942) (lf 62129856716849) (lf 13422362641))) (node (node (node (lf 1695879) (lf 126456320278586) (lf 1695879) (lf 1695879)) (lf 8855234388183685070992) (lf 186922681532436) (lf 3244315)) (node (lf 84122774184073) (lf 106115288719529) (lf 123710025195727) (lf 3514795)) (node (lf 8264866511433774596240) (lf 9371810785588751548574) (lf 13355938164705535279146) (lf 16643981317)) (node (lf 101716705222793) (lf 110514274869385) (lf 1040475) (lf 16643981329))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98966247473176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123428) (lf 936859236700815496) (lf 1702429935492874298)) (node (node (lf 139273) (lf 109964048269376) (lf 139273) (lf 139273)) (lf 12550840499) (lf 1540282755446259734) (lf 3309863)) (node (lf 828750302635278484) (lf 106115288703145) (lf 122610245099727) (lf 3457381)) (node (lf 11208532131) (lf 35738356260897) (lf 130857656139978) (lf 10200743943))) (node (node (node (lf 1122437) (lf 102265856147496) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 1053955576194228418) (lf 17114603713)) (node (node (lf 12013723795) (lf 131954818023496) (lf 12013723795) (lf 12013723795)) (lf 101167217918100) (lf 8120885273) (lf 3506485)) (node (lf 837756402579759250) (lf 4228341787) (lf 1843423) (lf 3457393)) (node (lf 95119098552483) (lf 5033746499) (lf 69826572574799) (lf 14362402902))) (node (node (node (lf 7379382255801213173892) (lf 116560312827956) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 6375989319) (lf 3416479)) (node (node (lf 117110136316053) (lf 136353804124246) (lf 117110136316053) (lf 117110136316053)) (lf 828762948696850582) (lf 14698504347) (lf 3473729)) (node (lf 1302559) (lf 1564735) (lf 196819964190758) (lf 3383707)) (node (lf 100617059377319) (lf 112713432342723) (lf 140203773485231) (lf 10201735192))) (node (node (node (lf 1679533) (lf 126456051843126) (lf 1679533) (lf 1679533)) (lf 35737416605737) (lf 62128917192781) (lf 3244303)) (node (node (lf 118208171548823) (lf 139653412798566) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023605) (lf 53332690034775) (lf 3391829)) (node (lf 14966579351) (lf 106115691372703) (lf 136904835915977) (lf 14362001413)) (node (lf 10920724719606218129416) (lf 127007486189767) (lf 1657386792527724592) (lf 14362484822)))) (node (node (node (node (lf 1204359) (lf 109961363914776) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 1044949476249731208) (lf 17114718431)) (node (node (lf 1187977) (lf 123158187999296) (lf 1187977) (lf 1187977)) (lf 12282388643) (lf 14899929238) (lf 3457321)) (node (lf 1269787) (lf 136901614280873) (lf 140202699612319) (lf 3408231)) (node (lf 12013854883) (lf 11806208975238779568160) (lf 1071985919098699946) (lf 12080021511))) (node (node (node (lf 73735) (lf 117659019165736) (lf 73735) (lf 73735)) (lf 3020251173) (lf 7315497029) (lf 1974497)) (node (node (lf 29139004465171) (lf 119860995244116) (lf 29139004465171) (lf 29139004465171)) (lf 1499191) (lf 8120868937) (lf 3424567)) (node (lf 1286173) (lf 105015911211163) (lf 15504007363) (lf 3408249)) (node (lf 774711505958748292) (lf 15235326147) (lf 132507192090855) (lf 15033491552))) (node (node (node (lf 630801) (lf 126455917625396) (lf 630801) (lf 630801)) (lf 11879702695) (lf 14027448519) (lf 3547567)) (node (node (lf 7822230220957683957892) (lf 128657491050586) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953558581) (lf 1794261) (lf 3178821)) (node (lf 2080595991) (lf 35738356211743) (lf 128108608643239) (lf 1089543)) (node (lf 127005338427555) (lf 954875284410613892) (lf 9372026984762366017710) (lf 12080783412))) (node (node (node (lf 647185) (lf 139650191573046) (lf 647185) (lf 647185)) (lf 97318524526761) (lf 123709085573321) (lf 3391763)) (node (node (lf 118209782210711) (lf 136355548954736) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023593) (lf 69825498701911) (lf 3359067)) (node (lf 53330676293663) (lf 140200551866551) (lf 132506789159081) (lf 15033171973)) (node (lf 128104984289447) (lf 127008023044291) (lf 1859763) (lf 15033573472)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 12175256455500821782594) (lf 2089209)) (node (node (lf 1204243) (lf 136352327729216) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 6510272597) (lf 3244331)) (node (lf 10404368998033204142098) (lf 136902151184537) (lf 8265145767599913156766) (lf 3539303)) (node (lf 8338730055520019054755) (lf 12953575601) (lf 13429734148749316948012) (lf 12482723847))) (node (node (node (lf 1122439) (lf 128654135607336) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 1679563) (lf 16711950529)) (node (node (lf 83418980732527781374738436) (lf 131955623329876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11437260579666835849238) (lf 6510157849) (lf 3391803)) (node (lf 4093878293) (lf 104466155389082) (lf 1053968771877191842) (lf 3506553)) (node (lf 56628003282983) (lf 1017924579749298371) (lf 132507192058063) (lf 15704580202))) (node (node (node (lf 630829) (lf 139650057355316) (lf 630829) (lf 630829)) (lf 12819226795) (lf 14966972619) (lf 3178765)) (node (node (lf 30238650327059) (lf 126458870415456) (lf 30238650327059) (lf 30238650327059)) (lf 35737953558569) (lf 1843413) (lf 3211591)) (node (lf 10805829787) (lf 34638576148527) (lf 131407143297191) (lf 11275378728)) (node (lf 8486285992611741450374) (lf 56630151012419) (lf 1974385) (lf 12483436602))) (node (node (node (lf 1695889) (lf 117660227125306) (lf 1695889) (lf 1695889)) (lf 106114751766697) (lf 8855446076609772716176) (lf 3277079)) (node (lf 1253401) (lf 101717107974313) (lf 69825364451415) (lf 3440993)) (node (lf 106113677910169) (lf 140200551833759) (lf 1080992019110232232) (lf 15704342533)) (node (lf 101716168319113) (lf 1646665) (lf 16712016057) (lf 15704662122)))) (node (node (node (node (lf 73733) (lf 136349643374616) (lf 73733) (lf 73733)) (lf 129205167038635) (lf 129206509461699) (lf 17114800369)) (node (node (lf 10134659219) (lf 119860189937736) (lf 10134659219) (lf 10134659219)) (lf 1387139475112755220) (lf 6510272585) (lf 3375413)) (node (lf 102815008776339) (lf 9150449853405433495704) (lf 1843297) (lf 3285391)) (node (lf 3020234789) (lf 869299194036617376) (lf 62129856929839) (lf 13422878792))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 1695823) (lf 3187075)) (node (node (lf 99516339626131) (lf 123159664394326) (lf 99516339626131) (lf 99516339626131)) (lf 105015642841239) (lf 6376087579) (lf 3350935)) (node (lf 1286299) (lf 33539064504349) (lf 23891312676) (lf 3195259)) (node (lf 88859811084653856798556166) (lf 5167980613) (lf 140203773485287) (lf 16644104312))) (node (node (node (lf 1679505) (lf 116560447045686) (lf 1679505) (lf 1679505)) (lf 16040583343) (lf 16040845519) (lf 3293453)) (node (node (lf 87421443301523) (lf 139653010145376) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136297) (lf 1745101) (lf 3195211)) (node (lf 10671579287) (lf 106115691405487) (lf 1071984270166769830) (lf 12885991488)) (node (lf 26940786663461) (lf 113812943986883) (lf 62129722499121) (lf 13422960712))) (node (node (node (lf 1433759) (lf 128655343566906) (lf 1433759) (lf 1433759)) (lf 8855301943827497320592) (lf 14295802005) (lf 3277083)) (node (lf 101715094462601) (lf 106115288719513) (lf 123710025195679) (lf 3539297)) (node (lf 8265006124671624773776) (lf 9371810785588751483038) (lf 131407411962059) (lf 16644087928)) (node (lf 128105521225897) (lf 128106595147913) (lf 1040443) (lf 16644186232))))) (node (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 2089087)) (node (node (lf 270353) (lf 116561118134336) (lf 270353) (lf 270353)) (lf 12148170915) (lf 122609976533143) (lf 3375401)) (node (lf 828746454143238280) (lf 106115288703129) (lf 140202699612375) (lf 3506533)) (node (lf 11476967587) (lf 35738356162593) (lf 130857656139946) (lf 10201653272))) (node (node (node (lf 1220741) (lf 105564391079976) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 1053962173398221003) (lf 2040049)) (node (node (lf 801725406134829203) (lf 136352864600136) (lf 801725406134829203) (lf 801725406134829203)) (lf 828761849185206420) (lf 6510256201) (lf 3522869)) (node (lf 981871590655615122) (lf 11584834534455803985946) (lf 15101321425) (lf 3482023)) (node (lf 99517145063587) (lf 1450199766641705027) (lf 69826438324327) (lf 14630469639))) (node (node (node (lf 7379454313395251101828) (lf 117659824472116) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 7449731143) (lf 3449251)) (node (node (lf 117110136348821) (lf 139652339056726) (lf 117110136348821) (lf 117110136348821)) (lf 855785096552431766) (lf 122060489179290) (lf 3522881)) (node (lf 2214846491) (lf 35738356244535) (lf 196819494158374) (lf 3441023)) (node (lf 127005338443943) (lf 117111478853827) (lf 140203773452495) (lf 11274616849))) (node (node (node (lf 918828892453732484) (lf 128655075131446) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446957) (lf 62128917192777) (lf 3260687)) (node (node (lf 118209782161559) (lf 131957099724906) (lf 118209782161559) (lf 118209782161559)) (lf 66524279119913) (lf 53332690034767) (lf 3490133)) (node (lf 14966841503) (lf 140200686117047) (lf 136904835915945) (lf 14362386518)) (node (lf 101716168335525) (lf 127008023060679) (lf 16175194345) (lf 14630469649)))) (node (node (node (node (lf 1335431) (lf 116558433779736) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 1663051) (lf 17114718399)) (node (node (lf 1319057) (lf 126456722931776) (lf 1319057) (lf 1319057)) (lf 12282388627) (lf 14430027926) (lf 3522857)) (node (lf 50029725442067) (lf 136901614280857) (lf 140202699579599) (lf 3424615)) (node (lf 15235080355) (lf 11806208975238511067168) (lf 7584194667) (lf 12080701492))) (node (node (node (lf 188423) (lf 119858042454056) (lf 188423) (lf 188423)) (lf 3288703013) (lf 12249124497688531386436) (lf 1974465)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 1396149973103861798) (lf 5704851481) (lf 3473719)) (node (lf 1946378261) (lf 102816351084699) (lf 15504007331) (lf 3424633)) (node (lf 810740302977712260) (lf 13624729795) (lf 132507192090831) (lf 15435874311))) (node (node (node (lf 368645) (lf 128654940913716) (lf 368645) (lf 368645)) (lf 12819243183) (lf 14966989007) (lf 3383707)) (node (node (lf 7822230220957885309060) (lf 131956025983066) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 31339772813353) (lf 1794253) (lf 3227973)) (node (lf 4228112407) (lf 69823350956087) (lf 131407277777095) (lf 1089553)) (node (lf 127005875298467) (lf 954875284611965060) (lf 8855513644349823500462) (lf 12214255633))) (node (node (node (lf 9961593105864873607174) (lf 105565599039546) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783085) (lf 132505178595529) (lf 3227925)) (node (node (lf 6715326495144419672198) (lf 139654083887216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023577) (lf 69825498701903) (lf 3391835)) (node (lf 53330676293661) (lf 140200551866543) (lf 136904835670185) (lf 15033475168)) (node (lf 101716168335497) (lf 127008023109831) (lf 1851570) (lf 15435874321)))) (node (node (node (node (lf 1597603) (lf 126454038577176) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 129206509478091) (lf 2089201)) (node (node (lf 1543675923) (lf 139650862661696) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 5839167561) (lf 3309867)) (node (lf 102815008792731) (lf 136901614182553) (lf 9371954918371161194654) (lf 3359083)) (node (lf 1351717) (lf 12953575585) (lf 1957999) (lf 12885426183))) (node (node (node (lf 1237127) (lf 131952670539816) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 14027432133) (lf 16175079617)) (node (node (lf 86321931657363) (lf 136353669906516) (lf 86321931657363) (lf 86321931657363)) (lf 101717107957927) (lf 8120967193) (lf 3178813)) (node (lf 10478020867438799962132) (lf 102816283967642) (lf 7315431461) (lf 3539321)) (node (lf 56628540153895) (lf 1613893) (lf 132507192058031) (lf 16107044871))) (node (node (node (lf 9887797121271134814212) (lf 102266795671606) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452267) (lf 16040714443) (lf 3195149)) (node (node (lf 47832446984211) (lf 128657893703776) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558553) (lf 15101239453) (lf 3227975)) (node (lf 10805829783) (lf 34638576148511) (lf 1071984270166999238) (lf 12080685108)) (node (lf 8486322021408760414342) (lf 56630687883331) (lf 62129856946257) (lf 12885426193))) (node (node (node (lf 1302663) (lf 119859250413626) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 1744981) (lf 3490073)) (node (lf 84626873552489231146975240) (lf 101717107974297) (lf 69825364418591) (lf 3473761)) (node (lf 106113677893785) (lf 7084410014100092207262) (lf 1117024664621220008) (lf 15704563818)) (node (lf 128105521160357) (lf 4899528773) (lf 16712007864) (lf 16107044881)))) (node (node (node (node (lf 172037) (lf 139648178307096) (lf 172037) (lf 172037)) (lf 102816082649251) (lf 129207314800843) (lf 17114800353)) (node (node (lf 10403094675) (lf 123158724870216) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608667668) (lf 8120967255) (lf 3391797)) (node (lf 120407194820755) (lf 1531963) (lf 53332689952801) (lf 3375473)) (node (lf 3557105701) (lf 1597507) (lf 69826572574823) (lf 14227767303))) (node (node (node (lf 79791760533807327459983364) (lf 102266661453876) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 5436465223) (lf 3195139)) (node (node (lf 117110136283283) (lf 126458199326806) (lf 117110136283283) (lf 117110136283283)) (lf 105015642742935) (lf 1558297154224209946) (lf 3375425)) (node (lf 10805813397) (lf 35738221977645) (lf 195720318058532) (lf 3219847)) (node (lf 96218610196643) (lf 5704851525) (lf 131407411994831) (lf 17046683655))) (node (node (node (lf 1286277) (lf 117659958689846) (lf 1286277) (lf 1286277)) (lf 8781505959783715651750) (lf 8781650092566125297862) (lf 3326221)) (node (node (lf 100615582834835) (lf 128658296356966) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 1745053) (lf 3440973)) (node (lf 12819095707) (lf 106115691405471) (lf 1071983720075411622) (lf 13422862408)) (node (lf 10920724719606218145828) (lf 118210990497987) (lf 1657386792662171728) (lf 14227767313))) (node (node (node (lf 1695903) (lf 131953878499386) (lf 1695903) (lf 1695903)) (lf 8855301943827497287824) (lf 14295793812) (lf 3490077)) (node (lf 88520954912905) (lf 101717107875993) (lf 123710025162959) (lf 3375461)) (node (lf 8265006124671624741008) (lf 9371810785588483047582) (lf 131407411962027) (lf 17046683653)) (node (lf 128104984289417) (lf 128107132035269) (lf 876635) (lf 17046683665))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22dc462849511b5 0x12a424c88bc91e7 0x22ac24f88ae91eb 0x23ce47988f591ea) (w 0x23de16982d91081 0x23dc42c82e51079 0x127c251889e91f3 0x22f4259889a91f7)) (q (w 0xbb441148fb91f6 0x216247fc85911fb 0x31423f490185ca 0x241606282a49207) (w 0x2054425828311e6 0xb6417782e510c6 0x241e24085f30596 0x123a484c1c90ab5))) (q (q (w 0xbfc084490b81ce 0xeb41d58584921b 0x24463018878921f 0x144446480830446) (w 0x123c24683e30a0e 0x12c444f881501c2 0x1fb43d688f3095a 0x1ba489c8db115e)) (q (w 0x1cfc33149158cc6 0x6ec002806f0c7e 0x143c47949178372 0x246e1f384889233) (w 0xcca484c5ed1211 0x1c2c2a1491d850a 0x248630a88f2923f 0x1cac491c7450d51)))) (q (q (q (w 0x1952493c2af124b 0x24a602b863b0e76 0x14cc00c492b800a 0x10842c5492d8a62) (w 0x18ec002492f8a62 0x24c62cc85448c77 0x195e02b86410cad 0x170c04149338cc6)) (q (w 0x17ec46e89358b8a 0x64091811d1192 0x162c2c485310a66 0x24de3f687ad0ede) (w 0x1eb412e808308ae 0x237249cc15f0fda 0x232404185fb06de 0x1fb43d68421083a))) (q (q (w 0x17ec30a88dc9277 0x24e42c3493d9192 0x1eb4496893f8662 0x24bc49e49418ede) (w 0x1eb44a082910032 0x2a423f493d8ede 0x18fc002809b1283 0x6ec03786630c82)) (q (w 0x150c27984830372 0x1bb438584bf0a8a 0x22f4395864f0cd6 0xb4c27084930be6) (w 0x10d41cf83ab075e 0x218c00c884b11aa 0xa1420785970b7a 0x24dc2c3828b0522))))) (q (q (q (q (w 0xdc40b0815d0662 0x1eac3b68145022e 0x1eb4496810d0fd6 0x237449e88db0ede) (w 0x49a08bc8c90bf6 0x45e08b84f3827a 0x24bc00c8291127d 0x1eb43b7892d022e)) (q (w 0x19ae1db847e822f 0x190431f8005074e 0x364241806f0cc6 0xac425f81b90376) (w 0x1aa436586ed055e 0xb64483872b0c9e 0x22f4270861511b6 0x103c295849311aa))) (q (q (w 0x10f420b845308aa 0x20c44689370b0e 0xdb41b7836110c6 0x17ec1a2893911ba) (w 0x27c08e88c90662 0x48c05182930232 0x1eac3b68117012a 0x4343f687ad0fd6)) (q (w 0xa441498018821b 0x162c2108337022f 0x1eb43b785fb1192 0xdc419a43a7821a) (w 0x19061d388dd021a 0xa44149893b0031 0x24d42c68337066a 0x1dbc1d388dd0c82)))) (q (q (q (w 0xe9e08687ed0f5a 0xcda320c4cf00cd 0x4341d386638bda 0x140d08928821b) (w 0x1b2e327891e874f 0x17ba3b6c3c911e5 0x142c04149078a56 0x1344033450d8a1a)) (q (w 0x1dbc494c4cf123f 0x184419949378fda 0x18342c249398bda 0x23242fd88dd1272) (w 0x24de086821d126e 0x137c49cc48911e5 0xf441da843b00ce 0x1cac327870b0a86))) (q (q (w 0x223446d82cd0be6 0x212c00c861b0c2a 0xa2c142829310c6 0x16f41b888d50666) (w 0x1dbc2cb857f126a 0x17ec46e8225043a 0x43449b84c71192 0x244a49ac7ad0fda)) (q (w 0x29c0a1806709ba 0x193c35482b101a2 0x218c16c85f30e56 0x223446d834506da) (w 0x24b430d86150c26 0x8743b785850bda 0x131c46485fb11ba 0x1eb43f6810d126e)))))) (q (q (q (q (q (w 0x24640414913926a 0x24b4309811d0c2a 0xcb411187ad0b0a 0x1dbc09e806709ba) (w 0x2466086821d0fda 0xcbc48c857f0bdd 0x19022bfc10d1226 0x23742fd88c90236)) (q (w 0x1fb43b789130afe 0xaba2bfc10d043a 0x34c1584641836e 0x1c1632487049227) (w 0x248248cc497113d 0xa72490c4770902 0x106448f49358152 0x1fb43b785fb1192))) (q (q (w 0x247e2bf810d043a 0x1dbc21a84df00cd 0x15fc086821d0fda 0xdc42888612926f) (w 0x24f605285ee9277 0x107422a84930032 0x1dbc49d808308a6 0x88c11287ed0f5a)) (q (w 0x22f22c0c5810b06 0x4342bf85811242 0x24dc457891f11ba 0x34424988f2821b) (w 0x1cac32786a90562 0x185446d82d90be6 0x2234041886308a6 0xd141b0837106da)))) (q (q (q (w 0x131419b8333042a 0x17e446e87ad0982 0x1dbc2688067099a 0x17fc46484cf0fda) (w 0x131a2bfc10d11ae 0x1c8c2ef4581865a 0x11842c785990c8e 0x17cc22f88d50e5e)) (q (w 0x17bc16c83b10a5a 0x185430b88db11b2 0x1c9c388491f8c1e 0x151449bc6af1243) (w 0x1d04396493f855e 0x23724a2c7011287 0x178248fc5f9123e 0x8ec32382610e46))) (q (q (w 0x17cc2cc81890e5e 0x236c46c85ef05b2 0x17e446e86150c2e 0x1fb43b784d100ce) (w 0x163c2ff88c9099e 0x17e446e861711b2 0x235429785ee928f 0x1dbc48f8019128e)) (q (w 0x160419b81230f5a 0x223404188630a1a 0xd841b8836d06de 0x1fb42fc88dd0f5a) (w 0x43446b85ff1192 0x116c49c457f8afe 0x20c2c0c6150c26 0xccc10a81210986))))) (q (q (q (q (w 0x23743d6857f0662 0x134403384cd0bf2 0x232426787ed0ede 0x15fe08688d70bfe) (w 0x106c263832b0b01 0x13342fc88dd0a16 0x43446b85ff1192 0x1eb43b782910032)) (q (w 0x14f22c0c57f0526 0xf441da891f876e 0x8ec46a81970a86 0x48404182510b92) (w 0x1344033832f098a 0x642f684cf0fda 0xa4c3d6876f0522 0x1cac327870b0b02))) (q (q (w 0x17cc39686450e02 0x212c30d888d059a 0x236c1458863050a 0x15fc2fc88dd0c2a) (w 0x43446b85ff1192 0x163c2bd49398b2e 0xcd4263820f081e 0x165c307860d1272)) (q (w 0x193c38b861711b2 0x223416685f30e56 0x218c142884b0c36 0x237430a88db0516) (w 0x17fc464857f0bf2 0x20a107c10d11ae 0xcd2207c37106de 0x1434261857f842a)))) (q (q (q (w 0x143410786128a1b 0x13440338581081e 0x1fb43d6876f099e 0x17e446e85ff1192) (w 0x1a1a086c10d11ae 0x83e0ef870b0e8a 0x9a40db819f0a8a 0x14bc00c440f859a)) (q (w 0x97404143b38766 0x1606112858c8a1b 0x14f2286c45b0a19 0x1d143854717877e) (w 0xa742a3869d1273 0x123a34ec2cf036e 0xbe4162494787ce 0x250c34f49498506))) (q (q (w 0x1b5e39486d69287 0x14f24a5c3e70ab5 0xa3400c494d8e02 0x1c9c399494f851e) (w 0x2536322894c92a3 0x141c24949538e5a 0x1cbc398872292ab 0x1caa4acc5e312af)) (q (w 0x1d143a1495b9272 0x1a8a4aec72b0e87 0xc342fb495f8e0a 0x1b963a086e492c3) (w 0x1b9a4b1c3d1091d 0xbd4162464b8c96 0x1a7c14e46e78506 0x259e39689658e82))))))) (q (q (q (q (q (q (w 0x1562353c64d0d4d 0x254434649698b2e 0x25ae280848c92a3 0x25b6282841f098d) (w 0x15124b7c6490d19 0xb0a4b8c7331242 0xa2c19949738516 0x25de287808292eb)) (q (w 0x25824bcc16706fd 0x1cc4361497b8ade 0x1cac2f9497d8e5e 0x19e24c0c64f12ff) (w 0x1d1435f46798e76 0xf9c24846bf8d52 0x19de37d86769307 0x1c02343c9230d0d))) (q (q (w 0x1d0434f49858e82 0x259e4b385f2930f 0x1b0235bc6b70685 0xf442a14989930e) (w 0x263612c80829317 0x15624c7c3e70aad 0xd6c4b949918392 0x264e2cf854492e7)) (q (w 0x1a2a4cac59f0a85 0x1934347468b8e62 0x265e12b83308d1f 0x25fc327870b0a8d) (w 0x2666091833892ff 0x161a4cdc3a907e1 0xa14151499d8bda 0x2686138839c933f)))) (q (q (q (w 0x155a4d1c3d30a85 0xb2c2fb49a58a56 0x191439685f2934f 0x26ae0d982ae9353) (w 0x241a4d6c1b30abd 0x26a434f49af850a 0x26c61f184909353 0x70416249b389fe)) (q (w 0x26de0df8208936b 0x1a3432487330be5 0xc440bc81088c93 0x26e621d83cc8d1b) (w 0x82a26dc4db00cd 0x29407749bb8392 0xeac21983cc937b 0x1b6e39d86da937f))) (q (q (w 0x18ea4e0c0b10535 0x17e4400463b8c7a 0x1c5e0cf87168c7b 0x155a32ac65500ad) (w 0x17e43fa49c38ad2 0xb9419d8298938b 0x272619d838c938f 0x272e0b6834d071d)) (q (w 0x1b2e2ef86cb0e3d 0x18fa499c93300dd 0x163c29c463f8e7e 0x273e1e08538939b) (w 0xac24e8c1b70a8d 0x119c2ef49d3868e 0x193632686c693ab 0x14ea363c425098d))))) (q (q (q (q (w 0x275e39686450e02 0x156a31ec63d0fe9 0x73c2af49d9839e 0x27762cb854293b7) (w 0x1ff24efc2690bc1 0x12543f649e18932 0x27960cf829c93c7 0x78a4f3c3d10809)) (q (w 0x67c29e49e984d2 0x185428d49eb876e 0x278403a80710a4a 0x101a4f0c7e10fca) (w 0x14d24f6c3b1075a 0x15124f7c013002a 0x39c08449f18372 0x4224fac7c513e7))) (q (q (w 0x14f24fbc0e705fa 0x27ee14e89f988f2 0x1d1c4fec7310e1d 0x1ab639886ac93ff) (w 0x278427c85fb0fd1 0x6dc2a24a019002 0x2816058829c9407 0x281e1f385650815)) (q (w 0xf32504c093011a 0x1743a88405121e 0x1f22505c093011a 0xc5c3ec87cd081e) (w 0x121c0848315061e 0x167c25587c51416 0x1cc50487f10ba6 0x1f84047808d00ea)))) (q (q (q (w 0x20042fc87f50baa 0x1f2625387dc881f 0x1f8425487fd081e 0x17bc1458226881f) (w 0x16c00b85310b1a 0xc040ea4a0b80e6 0x17bc16182c90a66 0x17f41a287d50516)) (q (w 0x1c3c32387470c16 0x10141e884870a86 0x17e43fa8a0b079a 0x28243f885d30b3e) (w 0x1cc3c1805d0ea2 0x138c049808d00ea 0x1ff2323c8010baa 0x1f743238a0b8952))) (q (q (w 0x103c3e887e1094e 0x17402c84e10982 0x103e4f08a010fda 0x103c3fc86271415) (w 0x103e3f08a010fda 0x103c280850709c1 0x103e02e805913c2 0xc72323c19f0a75)) (q (w 0x1f4218dc31b018a 0xb2c16c82ef13ea 0xaa24f0c08f011a 0x2a433549f5817e) (w 0x27761e889dc8cd7 0x1602500c0d112c5 0x1fd43ea85818a66 0x1f642cb85990676)))))) (q (q (q (q (q (w 0x1fe42b983110a86 0xd141574a0b8fe2 0x64505829a941b 0x2a406280bb0f9a) (w 0xf7c1f381030846 0x1743a883d1090e 0x23c04680750f06 0x1cac327870b0a0e)) (q (w 0x17cc39686450d3e 0x162a505c7fd0596 0x1fd429985ef0322 0xf1c00c8423139a) (w 0x123c20280e1076e 0x1d43c187511416 0x19143808093011a 0x17cc25987dd0e5a))) (q (q (w 0x141c30a87fd0596 0x185c3fc840f00ba 0x1f12322c5010fda 0x1ff43228a0b896e) (w 0x191628087ed0c2a 0x11f424381031415 0x23c046840d0816 0x103c30a87fd0126)) (q (w 0x1f7432285010fda 0x1fb430a87fd0966 0x11f420246458a02 0x4240858487141f) (w 0x103c049808f011a 0x12cc3ee86451416 0x14043f686150ffa 0x282e0cf82988c8b)))) (q (q (q (w 0x1c426684d50a31 0x422508c40f00ea 0x2842509c0e70606 0x31408546458c8a) (w 0x1c7e3a2871e9423 0x1c426684d50a29 0x103e322840f00ea 0x131a322c2e50be5)) (q (w 0xcbe210892f065e 0x1f8250ac0d10561 0x14ea50bc4cd0952 0xcbc08b4a198b1e) (w 0x5409186c69437 0x287e50a848c943b 0x193c354849f0fca 0xd1420785f30e56))) (q (q (w 0x1be2327c7d105b2 0x186c3ec46f98df6 0x17ec40049e193c2 0x1996332806e9443) (w 0x1c92511c117044d 0x18545104a258e4e 0x185c5104a278fd2 0x24843744a298fd2)) (q (w 0x3ac49685ee9457 0x186c3ec864f057a 0x165c2cc86130fea 0x1ccc39387110a86) (w 0x27843a887830be6 0x200424483d1091a 0x1ff451487f90bf6 0x1fa426a87ed144e))))) (q (q (q (q (w 0x12cc3ee464f881e 0x1ff432787f11236 0x103c26a87ed144e 0x193c24f87e48c9f) (w 0x13543f68a270ffa 0x138430c8a208c9f 0x16402e87e90c9e 0x132c50b87ec80bb)) (q (w 0x28c199464f80ba 0x1f7607789bd0fb3 0x4923f8c3110739 0x1c402c828b051e) (w 0x1d443c1894e80b3 0x131c2c183388ff3 0x1f543fa892d0246 0x1d443c185fd0bf2))) (q (q (w 0x64451147d58bda 0x17bc2c285870842 0x1ace36486b28feb 0x131a364c9810d51) (w 0x28243e4494f8b06 0x1fd44e247c98fc2 0x1d43ea87c90ba6 0x1cc02d87510f06)) (q (w 0xebc263405b9002 0xdfc313805a80eb 0x133403980710c56 0x193c3fe84cb0fda) (w 0x16e207805d0fca 0x16602c80750ff1 0x1642f7892d0c79 0x123402d80eb0912)))) (q (q (q (w 0x1e0c3f2840f00ba 0x193c3fe86150ea2 0x16e398870280b3 0xb22038c28b0bdd) (w 0x9a42f240738516 0x16426589e280eb 0x16602e84cd0fc2 0x184a02ec5930a75)) (q (w 0xcfc14c440f868a 0x1204479419b8336 0x193e1d584248c7b 0x124a330c73b0cc1) (w 0x1804460470382c6 0x9c015847e8ea3 0x1ce1b680728f07 0x12323e4c0391319))) (q (q (w 0x180c46647d582c6 0x1fd61a382ae8fcb 0x38c16147f985aa 0x7d420647fd86ca) (w 0x136426d41f583ee 0x137c26e806689b3 0x200629789d889b7 0xde61bd807d06f1)) (q (w 0xdee0b181670919 0xb024c0c1cf0591 0x1cec369498d8392 0x221a34cc3db0d32) (w 0x10741da46d38c36 0x22bc27f8488938b 0x20c00c84b707d2 0x39c07680eb101e)))))))) (q (q (q (q (q (q (q (w 0x27663d087e10ec6 0x11b420581ed0739 0x5e400c808307ba 0x203c06f80410ffa) (w 0x23cc25184a51132 0x1d8c2f889d91156 0x7144b987a10fc2 0xbec14582c10382)) (q (w 0x14142fd88ac83db 0x1c2e38f870a93b3 0x18ac45b471f8bbe 0x18c447941ed83da) (w 0x278e31888ae93c3 0x1a32504c62f1169 0x12944078a178082 0x288645b88ab11e6))) (q (q (w 0x5ee0aa813902f5 0x288e13081b30405 0x288a513c5070c25 0x14ec2f08545032e) (w 0x1c9c38087250e22 0x288e39687330e82 0x14140418223125d 0x17bc08b83df0912)) (q (w 0x17ec45988ad125a 0x1e843f087630bf2 0x28a61ef8488925b 0x22ac07080e51259) (w 0x24a2516c61b1172 0x22cc4568a2f843a 0x1f843b185f90bf6 0x1e84077815d066a)))) (q (q (q (w 0x1f6614987d89463 0x28c645c81ed1462 0x28c23eec1570fb9 0x42a516c61b145a) (w 0x8241cd8197126a 0x1aa415981b30416 0x1cac3a087450d3e 0x1a7e16985f30e5a)) (q (w 0x9aa49ac56f0bed 0x118439485e30d36 0xe841e184050d9e 0x80c0cb853d076e) (w 0x26540d981bb07a2 0x1c0439287111326 0x1d0439385910b26 0x76c39687331446))) (q (q (w 0x24a234dc59f07ea 0xcc4093899f046e 0x2114142891d0172 0x22e434d85f305a6) (w 0x1d843f088b50c36 0x7b442e83810fbe 0x24d445b839b02ea 0x1040838109027e)) (q (w 0x1c0448f46cf8ec6 0x1cb41e887410812 0xcc248fc5f312fe 0xb4c4228a23850a) (w 0x7640cb8253123e 0x82c10681b3030a 0x24d445b86cf0ada 0x21742a087a10736))))) (q (q (q (q (w 0x28b4020810903da 0xccc0bd839c8737 0x247e11283308d9f 0x17ec04185091159) (w 0x27663d087e113b2 0x258c4ca4a318926 0x15b445a861b1172 0x17cc39987270e22)) (q (w 0x7b442e880f05be 0x25dc3094a33916e 0x87419a493b9276 0xa440bd81b112ef) (w 0x18c4367839d050a 0x65c29d858f1166 0x8163f08763040a 0xf4410282711461))) (q (q (w 0x1c044c989950366 0x1c9c388872d0e82 0x203c16f85f30e66 0x22e450481ed10ba) (w 0x18ac45b8a330c36 0x8161cd8a2d1156 0x1224072844f0105 0x82c20581c7091e)) (q (w 0xe6e2b483e70082 0xe72516c5690bed 0x22c41cd81ed0fba 0x1f843d088ab040a) (w 0x124c0e389d88fbb 0x18c436785ed0ab6 0x22e41cd87dd0fc2 0xf9c3d087e10c36)))) (q (q (q (w 0x22ac10288b10ad2 0x20c22784888d9f 0x1f8402080e50816 0x6cc15947dd8f42) (w 0x57419985ed0ab6 0x1d1435487d901de 0x203c16f85f30e56 0x34451688b70fba)) (q (w 0xf9c0f6885d0f42 0x22ac10288b10ad2 0x24ea3eec6cf04e2 0x2694459493b8c1a) (w 0x24ec4ec88b8945b 0x9c43ee893b8926 0x22c41f387e10d9e 0x8163d088ab040a))) (q (q (w 0x1b3e2cb859b1459 0x1aa415980d11275 0x1f842f9872b0e8a 0x18c431e47dd8f42) (w 0x22da49dc56f040a 0x34442e85f70d3e 0x211407880411276 0x1f64079815d123a)) (q (w 0x1e84102848103da 0x12043158a2081e3 0x203a078c0f1040a 0x10408442058082) (w 0x6340c583308d3f 0x40602081009277 0x332510c1870361 0x23ca516c09f0276)))))) (q (q (q (q (q (w 0xe043694a318ade 0x24a4111823a8da7 0x1f843b1858f1166 0x9ac23186989467) (w 0x17842ef81a10742 0xcc2135c53b0a72 0x286c19946998446 0x124c3ec80ef02ba)) (q (w 0x163c4598a3313b2 0xf442fd88ad04d6 0x264c4ca859f0376 0x18c445786d31172) (w 0x1f7c3cf87631156 0xfd41c081db0f42 0x1d0438083990622 0x1c9c38887250e5a))) (q (q (w 0xc1442285f30e66 0xc4c45b81ed10ba 0x22c407881f70596 0x12942b688b50ad2) (w 0xc4c45b8311101e 0x8fc15741f781e2 0xf9c4d242418482 0x167c2cd88b11166)) (q (w 0x24bc08b43998b2e 0x163c4598a2f0662 0x22b43d087e10ec6 0x9ac4ca41178bf6) (w 0x15742f6899684d7 0x22c41f381c70ab6 0x1f7c3cf823d04d6 0x22ac1cc83f503b6)))) (q (q (q (w 0x264c0dd826a847b 0xecc0ae84c684d7 0x6cc3ec855b01de 0x22c41f387dd0926) (w 0x45c11e89d904d6 0x18c445785fb115a 0x1d8c30d88b90732 0x76c3d087df0f3e)) (q (w 0x1c0418883f50702 0x1c44392872d0e82 0x21142f987330e4e 0x22dc0f6885d060a) (w 0x7dc07882cb0626 0x267419841179156 0x129408b8a0883db 0xc4c45b8311101e))) (q (q (w 0x18fc00240f181e2 0x7de27c8488822f 0x197211ec4b3115d 0x8f2135c0570de2) (w 0x3c41ccc8990c62 0xaba078c62b116e 0x2262124c249048e 0x198403743b38966)) (q (w 0x197610e83308c7f 0xcca330c5f91165 0x1d0438c46d382c2 0x1a8639886a08e03) (w 0x24b2388c0410215 0xb7c4f0880f0172 0xa940fc869b0be6 0x1f7c3b08285133e))))) (q (q (q (q (w 0xd8445c835f0702 0xe4c1ca835b10ba 0x22c431588b701e2 0x34424888aa8e33) (w 0x182c15884e309da 0x1d141fe87470d52 0x1cbc395869b0e62 0x1c6442282d30be6)) (q (w 0xd141c087df0ec2 0xe4c1ca835b10ba 0x22e42cf862b116e 0x22bc45880f106c2) (w 0xf8c244469b8c62 0x138c27688ab0d53 0x81410547198c16 0x264c2f981b305be))) (q (q (w 0x1c62102c70f0e5e 0x1a6c10287310e8e 0x20c1a28631115e 0x1e843f0835d06be) (w 0x22dc1ca835b10ba 0x22d42cf83930c56 0x22c407883611172 0x18bc31588b70732)) (q (w 0x14ac2df898e840b 0x17e427688b31156 0xe6c40743998c16 0x1cbc2f982df11e6) (w 0x1b3c1cc87470e62 0x1e843f083e50ad2 0x157a1ccc51d116e 0xe641d9439b8a56)))) (q (q (q (w 0xd741af8083068a 0xd8445c87a10fc2 0x8141ca835b10ba 0x22dc45a80f10726) (w 0x3c631789e30c56 0x1012102c3ef0abd 0xb8c1c6436188d6 0xa2c4c6439582e2)) (q (w 0xece11a827c8733 0x193a34dc02b137d 0x9c516464f8866 0x5ee047817a8d9f) (w 0x6b20d7c029035d 0xa40d841ad8052 0xf3e01583ce8363 0xf321e5c02b0795))) (q (q (w 0xe40ea43cd8056 0x76601c81d883ab 0x5f20ebc03903ad 0x24413e417d811e) (w 0x33e01380ce84fb 0x74a079c03701e5 0xdc07741d38072 0x143601d850c81df)) (q (w 0x10a022c0350089 0x23c0bf4043806a 0x5fe0488280811f 0x9ea13fc09104fd) (w 0x9c066427b8122 0x32e01380ca819b 0x11ca064c0270191 0x24c23a42818126))))))) (q (q (q (q (q (q (w 0x11e01a80468127 0xfca1f8c03b07e1 0xdc4de43f38076 0x11d601589b888e7) (w 0xeca387c03b1335 0x8dc51040918122 0x7600e803e8767 0xf0a01fc08b08d1)) (q (w 0xcc1ed43c38046 0x6f601881bc87b7 0x2d20d1c0210345 0xbc06d40b5803e) (w 0x11a617e87fc81b7 0x260238cc3170d3d 0x16644d14725851a 0x1cbe01889168e4f))) (q (q (w 0x15a002c6430009 0x196402b46438cb6 0x15e32f80568cb3 0x1ba32dc66700dd) (w 0x19b404d406f8cd2 0x4de33f81368137 0x1812217c6df085d 0x1cf4302465f8e72)) (q (w 0x199e37d86ea8c0b 0x1bb209bc6fb026d 0x1d0435a46698e8a 0x19fe3a086ee8cdb) (w 0x19c204dc7410135 0x1cec34846718e76 0x197e39d865e8d23 0x1b72349c73f0d25)))) (q (q (q (w 0x1cfc30246b58e7e 0x194e39486528c0b 0x19ca337c7290cdd 0x1ca434046738e52) (w 0x1639480048d03 0x196a321c71d0c85 0x1bc436c465b8e3a 0x1be378806e8db3)) (q (w 0x6202bc6bd00ad 0x1ec00c4037806e 0xd601a801880f7 0x6201cc0390031) (w 0x1dc00c403b8076 0x1e603c801880ef 0x6235ec7a90031 0x1ec400c46dd8f16))) (q (q (w 0x1bae3c380188dbf 0x62376c78f0031 0x1ed400c46ef8f3a 0x1bee3e080188de3) (w 0x6238ec7bd0031 0x1e4c00c47298f5a 0x1ce63cc80188e63 0x6239dc7a10031)) (q (w 0x1ee400c473d8f4a 0x3600680828033 0x20a007c00f0105 0xb400e40118022) (w 0x94022401d810a 0x10e0128042808b 0x242023c025008d 0xa41d940838496))))) (q (q (q (q (w 0xd601280348123 0x1af21d9c35b12e9 0x1d5436e46bd8ed6 0x1b7e3b986de8dbb) (w 0x1bb2375c7530dd5 0x1d7c37746ed8eae 0x1bc63bb86f08ddf 0x1c7237dc7810df5)) (q (w 0x1dbc394471d8efa 0x1cc63ac87308e53 0x1cea39cc75d0e71 0x1d9c39e473b8ec6) (w 0x663bc80188e7b 0x1cfe0b882eb0721 0xe2a3a0c4210769 0x282a3a2c34705aa))) (q (q (w 0x15942fb476b85c2 0xec01c855e8ee7 0xa401382aa8eef 0x211c24f88528f0f) (w 0x128440e478b9096 0x1cf23c7c8db118a 0x20423c9c729093e 0xb0a3ccc49f096e)) (q (w 0x50c23f479d81d6 0x644211858c8f43 0x129440a47a5802e 0x11a3ccc799117a) (w 0x6241514047811a 0x155a046c2870bde 0x59407947a98a5a 0x1e3e3cc878e8f5b)))) (q (q (q (w 0x229a3d8c3c70809 0x1ed646d881d096a 0x1ee644f84b71019 0x1ee425984b91029) (w 0x14c42f747b58f6a 0x145c03f85128f73 0x14cc14385ee8a27 0xa401382a68a2f)) (q (w 0x1f0603e851a8f7b 0x5942e9854f091d 0x144c22e851900fa 0x23944e8886c8a27) (w 0x1f428c47dd9076 0xd241ac88588fc3 0x245e0b885228ffb 0x24b601d8037091d))) (q (q (w 0x161a4bac4550b09 0x7342af4981844a 0x265e0b08126839b 0x24ca4cdc0c70549) (w 0x123a4cec46508c6 0x102a4d1c92d0762 0x424d2c44f08b2 0x16224dcc50f0a22)) (q (w 0x139446949bd842e 0x22ea4dfc8dd118e 0x22f24ecc4e909da 0x26fc4ec88c909ea) (w 0x17f42fd8876937f 0x1dae19d876a93b3 0x278641082d31045 0x278416e82e71079)))))) (q (q (q (q (q (w 0x21024f1c5f313c3 0x2082504c82705ce 0x282650482ed05ca 0x234a505c6730cc9) (w 0x28862fe8a1b8c06 0x44006800f0d79 0x19bc32c47e98fd2 0x28be1ac82b0945b)) (q (w 0x28ce13482e10715 0x125451ac49d1131 0x28dc48c88ae946f 0x28de134873e9233) (w 0xe2a51cc0e70585 0x39c2464a3b84d2 0x14f4335829c947b 0x21b2335c985130e))) (q (q (w 0x1cfc3a2881f0606 0x29060cf866a947f 0x290e3f787af1265 0x16562ca80570e35) (w 0x155a38dc95f0539 0x67c29f4a458b5a 0x26a64d48298948f 0x29262c884650bbd)) (q (w 0x292e008800d0071 0x161a526c0b30535 0xa6a527c5330436 0x2c41ca8a519312) (w 0x29562cf888e94a7 0xac41248a0b01b5 0x90c12381de9417 0x21404481e48487)))) (q (q (q (w 0x73c1f78a4a848f 0x124c2828a4a94af 0x251a52bca57039e 0xd1c4364a5981ce) (w 0xcec5294a5b912e 0x2976255881e94a7 0x263a52fc68903bd 0x17f442a4a618ac2)) (q (w 0x2996073810694c7 0x1c72516ca2d0169 0x3c36e4a67801e 0x22c42cf88b494d3) (w 0x29b624f88c694d7 0x34008800f0dd9 0x249c2f946ed8f9a 0x2072537c1b70f9b))) (q (q (w 0x29c625488f3147a 0x29ce09d809f0191 0xb4018819f03c1 0x29de0e8855e94eb) (w 0xa3453cc5330bdd 0x34436482b094f7 0x29fe19d839494fb 0x19bc05a4a818692)) (q (w 0xea41fc83ca816b 0x2a0e22682808cdf 0xf6a519c33b1465 0x15944c746d58daa) (w 0x42409f817c950b 0xb8c5294a87820e 0x2676045899c94a7 0x2882544c09701b5))))) (q (q (q (q (w 0x12a445c4a8b899a 0x23744788a8b151b 0x193437e4a8f8bfa 0x164c32986589523) (w 0x12742f2801d0b22 0x5bc4f988c70a42 0xf4436881f02d6 0x1d1439f8391147e)) (q (w 0x28944b786c103ca 0x67c3b586a3130e 0xb8419d87ff0efe 0x225c31388ef04d2) (w 0x2374547883b0c56 0x10cc1e545218bfa 0x5c41c746a38756 0x1484531473f85d6))) (q (q (w 0xb9c17088948a43 0xf042c88a468e8b 0x291e0bc89f6947f 0x178a531c19f048d) (w 0x292a547c08b0112 0x2862549c50309fe 0xb8c4e04a19833e 0x2a5627c8a3c9383)) (q (w 0x60e0c1822d0425 0x1c3a109c9430535 0x1562116c48f08b2 0x5e408549438b5a) (w 0x3c0088036952f 0x2a6e02084089533 0x2a7615882450565 0x111622281531229)))) (q (q (q (w 0x2a7e296852f0de1 0x184a550c15d01dd 0x267a551c50f0b8e 0x14ac5224aa5860e) (w 0xe9e0cc83a6948b 0x1fb4007800d0e51 0x2a9e08688788fdb 0xcc2488c10d1221)) (q (w 0xbdc3c74aa986da 0xd3431f4aab85f2 0x1c8254ec2b1153a 0x2abe4ef8aad930a) (w 0xfca4abc9570be5 0x11c42054ab18752 0x2ace2ff88ea88e3 0x14ea515ca2b0a8d))) (q (q (w 0x56c0be4ab58342 0x2ae624a8762956f 0x24aa3adc5fd0eb5 0x2ae2495c3c10776) (w 0x2ae63b3876f0f06 0x2a0e2048a830819 0x186015802500c2 0x5f255dc5fb0d79)) (q (w 0x2af6085810702ae 0x1d7a55cc6291571 0x945324abf8e2e 0x9a40ef4ac1804e) (w 0x18a4255876e9587 0x2afa562c7830ec6 0x282a38dc19f0e36 0xe3c2f181490b4a))))))))) (q (q (q (q (q (q (q (q (w 0x248c32687210562 0x1c5c37f8709130a 0x9a41a7871b015e 0xc5c18186dd0eb2) (w 0x1d3c3a685f70596 0x1e04315875d0902 0xfd456287530c2a 0x1dbc313801908ce)) (q (w 0x1c004800b0c52 0x169655c87830ec6 0x41c38bc0e502f9 0x17c01380250216) (w 0x1842d2875e8e37 0x2b143a9871b0bea 0x2ae4313862b0c52 0x16963ad878080c3))) (q (q (w 0x1843ab82850c2a 0x59c0b0833480c3 0x1d6e4eb85f28e9b 0x16b4530475f833e) (w 0x282e1a782ae93af 0x1cea530c2230b0d 0x9c2548ab988fe 0x1c030871d0056)) (q (w 0x1863b7800b0012 0xb1a3c3c7870ead 0x2ae255fc1c506c6 0xae01580270962) (w 0x18640304ab98e3a 0x1862658060958f 0x1af2564c4a90edd 0x2400385fb00c2)))) (q (q (q (w 0x2b1c3c040618016 0x4cc1c5406180c2 0x94413d4133871e 0xb3c3de875684a3) (w 0xaa23dec0610596 0xa603080270052 0x1ef60db87bd127d 0xb7449fc9710be5)) (q (w 0x12a438e4971836e 0x2b2e25086ea958f 0xaca1ecc3d90a85 0xe8c20a4acd8d66) (w 0x105630d85a48747 0x16960138025152d 0x49c26684a90ec5 0xac41a2833302ba))) (q (q (w 0x18402f800701a2 0x1dbc20a875905a6 0x1cac49183110b4a 0xc440138025020e) (w 0x2a5e3ac82d30be6 0x2b3e39d84cd1575 0x1c004800b0962 0x240038a970dd6)) (q (w 0x2a5e30d87810016 0x14f22d2c3110b49 0xd0c35d826b085a 0xe043a7801b0466) (w 0x1d7c14e8299026a 0x17cc3968985130e 0x1b7418f819f05a6 0x2c0048007152e))))) (q (q (q (q (w 0x157a00dc4150eb2 0xa43ab441583a6 0x2b3a00dc01b0053 0x2c0048007092a) (w 0x6c315877c8e9f 0x2c5628ab88037 0x17da54bc0070012 0xd1c4e44ab98ace)) (q (w 0xd0452649c9859a 0x1c24c871c949b 0x13543b1800b0012 0xdbc19c4ac58c52) (w 0x9741bf4acf8446 0x1cac4918a1e95a3 0x18a438e85f3143f 0x24562873d059a))) (q (q (w 0x1e041a780070016 0x6c3ae87590c32 0x2b4c27c8aba95a7 0x2b1439e86190f02) (w 0x2aee003800b0012 0x2b22562c7830e75 0x2b263c187631576 0x2b2656486150ef9)) (q (w 0x2c0048007158d 0x1de2563cabb0ede 0x1b743de859f0c4e 0x1c6c29583170dbe) (w 0x17e43788ac70bde 0x1840058009000e 0xd3c55d8a970ea6 0x1d743ac8ac90f02)))) (q (q (q (w 0x240038ac50036 0x71c2ae401b8016 0xa64117838a80c3 0x1d3c3c046f1867e) (w 0x1d9c55d876f1592 0xe2a00dc0290036 0x1d4a014c245047e 0x1d9c3c984a50b4a)) (q (w 0x8fe0058009000e 0x184a0eac25903a9 0x39c4b9424586da 0x93c13e45a585fa) (w 0x107c2d7858484fb 0x1d3e560801a8e37 0x55c294862b02f9 0x9c012810b020e))) (q (q (w 0xf444bf405f80be 0x1d6607682c882af 0x77a3aec19f12c9 0x29820cec265033a) (w 0x2b12132c52b0b82 0x1de60058009000e 0x1d4c39e83030e9d 0x2400384ab092a)) (q (w 0x1dba3c0c01b0016 0x1ef63bc87810c52 0x1cb44c289f90eb9 0xbfc36e819f0be6) (w 0x6c24c873d1582 0x1c743bc84b10ea6 0x2c00480070f7a 0x1d4c532823e8ef3)))))) (q (q (q (q (q (w 0xb9c17487390eaa 0x2c004800705ca 0xb2c00d8027004a 0x1dbc31a8738804b) (w 0x1bac3c082e3004f 0x1c3c1874f0ec6 0x1df4165800b0012 0x1284013423f804a)) (q (w 0x2c004800705c6 0x8fc3b380250efa 0x9c02f8752804f 0x1de416580250efa) (w 0x1baa013c787004b 0xbe417b871d0056 0x1c0128757004e 0x1e00d800b0012))) (q (q (w 0xa72004c2fb058d 0x90c2a2400b8332 0xeec1d3401b836a 0xd4c30540258782) (w 0x24b43c9402789ee 0xc340d6402b800e 0x1b7a02fc2a50552 0x6d62cb859f0eee)) (q (w 0x8fe29585bd0abd 0x1cea121c2d31351 0x17ec35e84cd0952 0x18ac38e86310e52) (w 0x80a1d3c61b0df6 0x1c0da44f784ea 0x50c50784e0836b 0x1af6015871c8c6b)))) (q (q (q (w 0x146a3a7c62d0c4e 0x1c03b807b125a 0x10ce21984228ea7 0x1d5626a849d0e51) (w 0x1bbc31a81031595 0xdc01d80350eaa 0x1ec3a78281099a 0x1374315817d0e52)) (q (w 0x1c26f807709aa 0x1d56003892c8e9f 0x1af43aa874f0e79 0x1c03346bd89aa) (w 0x1d3e003892880cf 0x136a26cc00709b1 0x1c4d144db800e 0x1d8e00387768eaf))) (q (q (w 0xe201dc0070075 0x1c03d4039800e 0xde003803680f7 0x1e203bc00700ed) (w 0x1c52b4079800e 0x1dbe0038a4a8ecf 0x2a4a3bbc0071531 0x99c4994007800e)) (q (w 0x1de616682ae84cf 0x3c008800d0dd5 0x25144e646eb8f8a 0x8429f477d8be6) (w 0x59407747818046 0x1cc23c1c91b128e 0x1f44007800d0022 0x1e4e1f0855a8f0f))))) (q (q (q (q (w 0x241209cc139024d 0xc3c02147bd850a 0xa4c39847c5861a 0x8942c547318522) (w 0xb140ea82c28fa3 0xec41d785849253 0x2ac4206492d87e6 0x27407949458816)) (q (w 0x74a4b2c10b0212 0xeb41e5493b9276 0x177c556853892e7 0xf324d1c467077e) (w 0x146424649a9875a 0x27e60918336939b 0xfc2507c3b107e5 0xd3c4894a4b8762))) (q (q (w 0x110422485de9227 0x112617d898c8883 0x99a52bc94906fd 0xc0c2fb426784c6) (w 0x2a4e1d783f094cb 0x17ba54bc2930665 0x1acc5054a99850a 0xb540db85450e2a)) (q (w 0x2b062c986549577 0x6b2562c2ed0be5 0xa0c2f74ac7830a 0x2b2e00a80c89593) (w 0x1c42569c1810a75 0xb0256ac30b018a 0x3141544ad78382 0x262e4c5840495b3)))) (q (q (q (w 0x1c5256dc1870359 0x6cc4b44acd959a 0x6360c681d292d3 0xa9a56ec34f0ef1) (w 0xa8a56fc0c50616 0xbdc1624ae18506 0xa62571c28301ce 0xd641574ae5859a)) (q (w 0x1dbe007876e95cf 0x1d8a3e4c0590f91 0x1640068011001e 0x3400887388ec7) (w 0x1b7a574c059001e 0x164007800d0022 0x1024226840c95d7 0x2a7e2958a9e95db))) (q (q (w 0x2a4a550c0a31541 0xa2c5544a9388a6 0x2afe17d8abe9553 0x7323e8c5330fa1) (w 0xcc22241cd8a5e 0x25d622e8974888b 0x290a0cdc2e10335 0x17b43d247718ee2)) (q (w 0x1d7e173875e8f4b 0x92521c4ab14e1 0x2042e640218042 0x4ec03340258b96) (w 0xa3c3ce45cb80b2 0x1e7616b89128b9b 0x205a489c4771485 0xdc1644a438956))))))) (q (q (q (q (q (q (w 0x3c00687870072 0x29c602c85111372 0x12323b7c0590edd 0x96c3b74aef81da) (w 0x2bce020820a95e3 0x143257ac0410419 0x10dc1e64af782c6 0xfcc57cc4090816)) (q (w 0x4fc020810695f7 0xb02047c17d011e 0x3942464afd838a 0x112c218828095ff) (w 0x290e52188d49603 0x343bb4b039162 0x28c0924b0580b2 0x131c09e8124960f))) (q (q (w 0x2c2e0b183769613 0x2c3616682e11045 0x274a587c19f1049 0x10d42124b11859a) (w 0x2c562d38aba9627 0x267258bc1c30411 0x37403b4b1982da 0x1640fd80429637)) (q (w 0x2c76074807683f7 0x20f258fc5ff109d 0x23c0844b2185be 0x2bce2b68af29647) (w 0x2c1a592c5fb10a9 0x17243094b0782ba 0x2ca607582c8964f 0x108a4a5c5691295)))) (q (q (q (w 0x204a595c453075e 0x9541134b2d8956 0x125445d42278a66 0x16141138588965f) (w 0x2cc62558808844f 0x2092599c3d10921 0xd3c3054b3592e2 0x182c4ff8544966f)) (q (w 0x134c26b806693ff 0x96c0e94b3980b2 0x17b42ad87a91677 0x4d431f86b6967b) (w 0x111c0a782310706 0x6c0ef8299053a 0x15142a382af0566 0x24e4491868f0d4e))) (q (q (w 0x67c29e86ff0e12 0x1b4a35bc2cf036e 0x95c30946d382ce 0x21aa49cc36f0662) (w 0x2c1a59fc8630952 0x131c4aa8b41827a 0x15625a2c4571687 0x164162855b15ee)) (q (w 0x1640088a6895ef 0x1d3e02c874e94d3 0x224a5a3c5650805 0x136a5a4c8ef069e) (w 0x4453344db80b2 0xbfc51c4a6780b2 0x116c49c8b049697 0x140407686130912))))) (q (q (q (q (w 0x27ca5a6c28b12d6 0xec2ae49f385fe 0x1dbc0068011001e 0xf942ae4b4f80b2) (w 0x14ec119829896a3 0x57c27942338342 0x19a279c3370662 0x164286406780b2)) (q (w 0x11602c80448a1b 0x1362021c0590085 0x1644dc44d980b2 0x4602c80109373) (w 0x3a006c0590019 0x1643b3400f80b2 0x1dde02c87768ecf 0x1f12003c059000d))) (q (q (w 0x864198405980b2 0x1f16093806702be 0xc6e151831b0551 0x231a5a9c5ff1181) (w 0x57c0934b558bf6 0x180c43a4b57866e 0x2d6e110800e96b3 0x1cfa5aec1a70545)) (q (w 0x163c460473f84d2 0x18042ff887696bf 0xbbc16f885896c3 0x202c16c880696c7) (w 0xc042fb4b6396c6 0x10a5b3c56f16cb 0xa625b4c3030602 0x8ea5b5c38b1312)))) (q (q (q (w 0x26cc3e445e98bd2 0x2b8c0738a3908d2 0x72416249b38506 0x2dbe06082a496db) (w 0x2dc614482870df5 0x17925b9c9b90925 0x17245824b75944a 0xdcc1604b778b8e)) (q (w 0x15a42ae4b7983a2 0x14bc296803696f7 0xa0c17a8afc96fb 0x2dfe2e1861295fb) (w 0x2d3c3b1854b0925 0xa0c17a8b6c9703 0x34007873c9707 0x171c102473d8022))) (q (q (w 0x2e160e7852f001e 0xfbc5c3c00d0075 0xbd44c64b8987da 0x15542494b8b8506) (w 0x19625c6c51101da 0x16fc58246818d02 0x2c141624b8f8b82 0x1f2414182f306c6)) (q (w 0x3ac2494b9186ca 0x59c12e800e9727 0x4437d4b9588ba 0xfb42af4b97801a) (w 0x1d661ba87589733 0x2e6e25884ad1019 0x2ddc5be8b99006d 0x2e763ac82c91652)))))) (q (q (q (q (q (w 0xea5cfc0ed16ed 0x38c1634ba187da 0x2d425d2c3751747 0xfa45b94b518b8e) (w 0xbfc5d24b738022 0x15a41f08908974b 0x2e9e0e282c69213 0x32623f87a10191)) (q (w 0xbf607382fd058d 0x2e025d4c3410721 0xafc2af47778eee 0x1ddc03d852d16e6) (w 0xdd43078b851712 0x2e84249460f86e6 0x183c3098b9f0e4a 0x184c2aa8b288c1f))) (q (q (w 0x2e222aacb93051e 0x2e4c2aa837306ea 0x2ca22aac60f0026 0x183e147800d03a2) (w 0xb245ce84870399 0x2e842af41cd83a2 0x7440e685ed051a 0x736288850f0c1e)) (q (w 0x73453885ed0ec5 0x144428786110c1a 0xa2c36945558aaa 0x28642c78aae8c1f) (w 0xa3c14686bc8eef 0x2dce287876e94e3 0x251c288850f1609 0x14445b94b819236)))) (q (q (q (w 0x2dee1f38b7a96e7 0x2c1258ccb19071d 0x12341f78b8581ca 0x6ac1554b9d8912) (w 0x2eae06284db173f 0x2eb629585bd131d 0x184a5d7c5ed054d 0x69c58b4bb18b7a)) (q (w 0x2dbe5b78066962f 0xaa25b8cb710551 0x158c1054bb3850a 0x3c5cb4bb584f2) (w 0x2ede28184ff172f 0xd561aa83571229 0x126446e84f9118d 0xb840f043578952))) (q (q (w 0x28c0794bb9833e 0x1cbc1574bbb82ba 0x166c54f86de977b 0x20420dac1b50b3e) (w 0x2efe45e88ab0956 0x2f0624a849b1029 0x2f0440784a1115d 0x28644154bbf977e)) (q (w 0x2f0e33088b89783 0xa8c154830b0195 0x23a42fc88f0978b 0x237453688f0978f) (w 0x2f2613a823a94db 0x231c46e84951171 0x2f3614885ee9797 0x23945e7c5f911bd))))) (q (q (q (q (w 0x27fe0db89fe97a3 0x2d725e9c30d0545 0x17e44744bd5861a 0x2f66183890497af) (w 0xa8a5edc3f90911 0x294c40d4bdd85e6 0x21fc449885111b2 0x2f86529885297bf)) (q (w 0x41c084813f0199 0x231424e88da97c7 0x4925f2c8fb114e 0xd5c45c4be78276) (w 0x97412a858686af 0x20ec562889697d3 0x20b4562888897d7 0x2fbe2fc88e697db))) (q (q (w 0x20725f8cb630be5 0xdc40074bf38936 0x65c4a64bf586de 0x2fde24c88b2929b) (w 0xffe1ff8437079d 0x2fe645484a711b9 0x27c5f34bfb9172 0x220c30088ea97cf)) (q (w 0x17f42fc887c97fb 0x2ffe3088bfd97fa 0x2402600c2830549 0xb3444a490191ee) (w 0x24c2480c90110d6 0x129c45e4931836e 0x10562b384149807 0xea602c30b0549)))) (q (q (q (w 0x122458280eb07d2 0x343aa4c07891a 0x2152604c5050022 0x20fa605c86d05a6) (w 0xa0c1534b0f961e 0x303e2fc8890981b 0x304644085fd11e1 0x27d23b1c5d10ec5)) (q (w 0x26f411349f58512 0x84c2f9422784ba 0x304e16c85f28427 0x305609e815f0249) (w 0x5460a8bff098d 0x131a5ffc69b08ea 0x193e03f815f0c9e 0x1ea60acc15098d))) (q (q (w 0x2ffa60bc28d051e 0x2c1c2634bff899a 0x5460a4c198922 0x3056266869b08ea) (w 0x11d44d489750021 0x89c0b384cd0876 0x2ffe5ff8c150982 0x303260ac45d0021)) (q (w 0x12644084c0d85ee 0xa0c5ee48118962 0x306e0a182a897bb 0xaa415182f70195) (w 0x21cc2fe88b8983b 0xa1c1448754983f 0x4412e855e9843 0x308e0b385050f92)))))))) (q (q (q (q (q (q (q (w 0x309646e8a5d1171 0x1da613c5211105 0x30a62f785170512 0x32a537c2dd14dd) (w 0x30ae15182ab0512 0x13042c2845d0ba5 0x30be194823a985b 0x11d2618c5070911)) (q (w 0xa440d74c33899a 0xa4c1488754986b 0x59c3274c378bde 0x142c2dc845e8c9f) (w 0x16e61b783710022 0x237261cc45f0021 0x12a44184a8d951a 0x2f0c6078ac51877))) (q (q (w 0x2a3429e87050e66 0x21ac58a88948e0b 0x23c4474883911c6 0xda411d81970e0a) (w 0xdfa382c255049e 0x18bc2dc870500e2 0xea41d583b70c9e 0x15841ff8c33075a)) (q (w 0x132c21d83cf0ada 0x162a2dccbff0e9e 0x1d3c2dc8705843a 0x30cc1d683ab17fe) (w 0xcac2f745b9899a 0x142c0084c3d898e 0x308c2444c3f86de 0x30c44794c4191e6)))) (q (q (q (w 0x311626586389887 0xd74008850508bd 0x310c01288f3188a 0x2ffc32784cb1882) (w 0x30cc1d683a90756 0x30522dcc3ff0b72 0x243c19684c702ce 0xeb41d5858b17d2)) (q (w 0xcb426685b8865b 0x8ea2dccbff1866 0x30d2127c255049e 0x30fc61e4c15850a) (w 0x93c60a85ee986b 0x1d3c038862b06fe 0x10ec1e7856f186a 0x193c1d683ab0b72))) (q (q (w 0x13345ff8c33065a 0x23842d388e6865b 0x167c2cd88de8b4f 0x3409245a78b4e) (w 0x193e587853c8b73 0x239e43884b310f1 0x23de47b89011079 0x236c40e84ab116d)) (q (w 0x2ffe2fe8880961f 0x162a1acc35910b9 0x161a61ac5330436 0x1d525adc53316b6) (w 0x215a61ec48f013a 0xa8a61fc86f069e 0x69411d4c418356 0x161a622c2750322))))) (q (q (q (q (w 0x5f2623c5c5042e 0x312608181070622 0x80a4dec5c51379 0x17f443d4c4b834a) (w 0x313e2fe887e989b 0x201a628cc4d0b3e 0x162a629c2d305d2 0x23a262ac58504ae)) (q (w 0x17e44334c578c02 0x316e18e82a498b3 0x23ca62ec347110d 0x27401b4c5f8a0e) (w 0x23145f988b698c3 0x318e62b888097e7 0x68a62ecc5d10b9 0x28d445746818d02))) (q (q (w 0x12944074a359156 0x20465f988111156 0x203c4158a37110d 0x218c1a38326946f) (w 0xa8a5f9c879111a 0x224a632c28305ea 0xb9444b4a5594aa 0x9bc11d4c6790aa)) (q (w 0xd3c4374c69842e 0x21ec1a4888e98d7 0x296e52d888298db 0xfc2637c0a3006d) (w 0x29c42f74c7188b2 0x31ce0718b0494e3 0x32a3fcc1b70ff1 0x31d615482a3061e)))) (q (q (q (w 0x246444d8c031155 0x21cc24a88749233 0xbe41524c0390f2 0x280c41e4c778506) (w 0x167c2a44c799042 0x31ee0c481ac8a93 0x2aea63ec1d10581 0x2043e04c7f8b3e)) (q (w 0x161462a85d28f83 0x320e1428bd89903 0x21a2642c2250671 0x1dc3b14b499692) (w 0x97a643c07900f6 0x1adc4364c8983d6 0x1ffc3df883b10aa 0x32361488c869917))) (q (q (w 0x157a647c52f1799 0x17ba648c45908ba 0xd3c4484c938526 0x1db40334c9590ce) (w 0x32161488c848edb 0x231a48fc291123d 0xb744134c97893a 0x8ea47fc8ff05b2)) (q (w 0x227a644c2151912 0xcc244fc4a9095a 0x20aa2f4c5e9182a 0x157a60ac845033e) (w 0x268a64cc25304ae 0x22622cdc58f0b36 0x246211ec89f047a 0x13f4008489f8ade)))))) (q (q (q (q (q (w 0x11742e844fb89f6 0x141428480109937 0x327e26688f2993b 0x130462a84fb193a) (w 0x307227dcc33075a 0x15fc5fe4c1d8506 0x132c64f4ca1993a 0x1d3c6508c329947)) (q (w 0x328c283832d0986 0x1fe444244fb89f6 0x21c441488a110b6 0x328624e88a89053) (w 0x10ec2b584cd079d 0x41c5df4ca589f6 0xa2c06687ad0bea 0x30b45fe8333123a))) (q (q (w 0xeb41e784010aca 0x133461987c1002a 0x10ec19684d10996 0x185465284fb0986) (w 0x24dc3fc47ad89f6 0x225c43688831262 0x24c6472883b11d6 0x30b6266843b079d)) (q (w 0x32045fe857f0e9d 0x159424789a9160a 0x14242668c2d07f2 0x32943d685070a0a) (w 0x130c260843b065a 0x15ac1e743f989f6 0x1eb62b283ce89f7 0x30b601d80370921)))) (q (q (q (w 0x235a61cc2151871 0xcc2652c8a30966 0x329e5d98285046e 0x32a641581b710b9) (w 0x296a655c28518e9 0x32045fe4cad8ffa 0x17a2657c12500fe 0xcb42b685e71872)) (q (w 0x1d3c1e783ff0cde 0xf341fc84c70242 0x17a6266869b0876 0x117c008826d1911) (w 0x4842f48573004a 0x26a4337832d0e0a 0xfe4263874f07fe 0x133434d843b079a))) (q (q (w 0xcb460c88f2865b 0xfe426584d10cde 0x310c266869b0876 0x133421d84cb0cde) (w 0x17d40848bbe865b 0x484038817d1776 0x131c26884011352 0x2f6c265862b0d36)) (q (w 0x133421d83cf065a 0x544d48caf07f2 0x13ec34d84c709a2 0xfe4266843b079a) (w 0xcb61968615065a 0xffe0088121098d 0x13341e78bdb11e5 0xfe61fc843b0996))))) (q (q (q (q (w 0xcb41fc84cd0f59 0xc2415243f98876 0xcdc12a82288613 0x106c00844fb923a) (w 0x1eb61b4800c8bd3 0x1cc24d4c5b114c1 0x3453347318516 0x299e1838b6e94c3)) (q (w 0x32025b7c3df0769 0x10841da858508b6 0x27e614989f89873 0x310e1b58369001d) (w 0x32be195841b098d 0x32c641282dd10ad 0x32ce17382f11009 0x32d642282d310b9))) (q (q (w 0x32de42182d310b5 0x1e3a5fbcbf71181 0xda65cc8f31206 0x13e42454cbb81be) (w 0x32f62fe88728917 0x32fe17682ef1005 0x2262660c4a911ad 0x2e6e5cd880f0972)) (q (w 0x330e07583df0075 0xa7e0598341053d 0x2b6a1d1c4430745 0x18b46604443846e) (w 0x2b6e2fc84cd1166 0x331601980310a8d 0x1d02663c21d00cd 0x28f440a47418a62)))) (q (q (q (w 0x17f45534cc990c6 0x1faa665c4a9154f 0x18bc4434ccd8952 0x33462fe8824999f) (w 0x21e2666cccd0fbd 0x131419b4cd38a42 0x335e21f854299ab 0x179c10e8cd50b11)) (q (w 0x165266ac2850e9e 0x66c29e8341085a 0x1cb44c289870532 0x333c3af82ed158a) (w 0x21cc66a8845182a 0x17f466587df0ec2 0x66e31685790baa 0x20aa216c00d14d1))) (q (q (w 0x2b6c316819b1876 0x21c044838e8337 0x165625b87c28af3 0x66a534c01d03c9) (w 0x10845b7419b899a 0x27e438e4adb8a62 0xf662d483d896df 0x16a628482230019)) (q (w 0x874527892f16dd 0xa722f3c74f0bce 0x179a5b7c98708f2 0x2f5c0cd8bff0336) (w 0x26a41ff419b8336 0x179e29884210e36 0x1c6e61680e10919 0x26a60d2821b0475))))))) (q (q (q (q (q (q (w 0x1c724cfc1ab133d 0x30ee10e89f91352 0x2b5a667cabf1811 0x133411e4ad7851a) (w 0x66c2b6862d19ab 0x9dc2f38c3a99b3 0x87433187048bcf 0x1d3c26084c30cc7)) (q (w 0x2ffc2f3874e99b7 0x2ffa0cdc19b19b2 0x66e66c819b19b6 0x2f5a2f3c9ef1925) (w 0x80a0cdc19b19b2 0x1fb25ffc3050356 0x85419847ed8022 0x337612a833299b3))) (q (q (w 0x2a3266fc291066d 0x66c47884cd0996 0x338625b88dc8337 0x207a671c4ad1151) (w 0x28a46104ce5896e 0x4fe09f82a499cf 0xac20cac2250329 0x2441014ce985a6)) (q (w 0x2f641e38c2099d7 0x126445c4c219206 0x22d4258881a99db 0x33c6140840499df) (w 0x33ce265819b0c71 0x1d3c26881ab1855 0x8ea615c305099a 0xa8c14381d904a6)))) (q (q (q (w 0x6ac13a8bff17ba 0x30ac02083050e9e 0x66c2b8857319e6 0x162c22b85d29857) (w 0x174e041826d0b0e 0x33d643c84a910e5 0x262e2cf832d1315 0x223267bc4a91161)) (q (w 0x22d267cc8870952 0x18c446c84cd0952 0x1ea67dc19b19e6 0x131c60c8cfd8246) (w 0xf445808281089e 0x1ccc49089951316 0x333e0ba8cce9317 0xb4c0848b3f1992))) (q (q (w 0x12a4394884b01c2 0x2cfe188804101ea 0x27dc0738ccf1479 0x262c2f98b3f196a) (w 0x18c40208c2b15b6 0x66c2b9857119e6 0x26a41fc88f319f6 0x133c3a784d104ea)) (q (w 0x15cc6798631099a 0x17e446b49f78336 0x13342548660967f 0x33cc4fb8631167e) (w 0x23542668cf693ef 0x27de67989f70c62 0x9d461d85311871 0x30e62fe88810e9e))))) (q (q (q (q (w 0x27dc0cd857307f2 0x62c0ec4c3b99e6 0x30ec5eb4cc984a6 0x8744fc49f793ee) (w 0x212c25b88049877 0x203c4898814999f 0x17cc66782e918a6 0x3a420f8b0499ef)) (q (w 0x7e42488c1918d2 0x30ec67b898b07fa 0x27dc6158c2d19de 0x2b6c26584d1099a) (w 0x9d44d4857107f2 0x33cc0cd85730e9e 0x7e4202498b899e 0x29c006848718d2))) (q (q (w 0xa0464085ed0ea6 0x141426184c10a12 0x134406784cb1316 0x2b6c2668c2b13ee) (w 0x9d44d4857107f2 0x33cc0cd85730e9e 0x11442c240cf899e 0x1e623a9cb010502)) (q (w 0x33e4fb84cb019e 0x205c26684b11161 0x2062067c9f7019e 0x12c445747998bf2) (w 0x12c4330498b896e 0x12a440a47998f32 0x27dc26687989833 0x306440740cf819e)))) (q (q (q (w 0x30e467947999316 0x33c1fc819b0ae6 0x14ec01085388337 0x33c0cd8bd693ef) (w 0x860578020819f 0x132c0678a8d11e1 0x141c38d40cf899a 0x2f5e07080368337)) (q (w 0x23ca0fcc1f90215 0x253c4fc4c198336 0x185c067494f8246 0xdbc48f80789857) (w 0x31a628387d49873 0x16e62dc80110d8d 0x1612677c7f910d5 0x6dc4264cf3883e))) (q (q (w 0xabc42e4cf79042 0x24dc4e84ca99952 0x33be67788e299f7 0xe724f3c04113cd) (w 0xf7c3634cff84ea 0x1b1e2468c31160e 0xa92583c5cf0c25 0x2e142464d01860a)) (q (w 0x5640b18108970b 0x34161f18c309a07 0x1ea5a2c45b1689 0x341e22d8457076a) (w 0x2c1415e8a7900f5 0x2f6c56d848d01d6 0x342e0d58c649a13 0x34244794d0d8e9e)))))) (q (q (q (q (q (w 0x15c4309837306ea 0x342606784cd1856 0x294c4038b5b0335 0x218c42e883d10b2) (w 0x2c2c1a280810562 0x12345138c6901a2 0x23dc4798bdb15b6 0x1334615857119ea)) (q (w 0x66e3958923019e 0x2c2c3a781ab049d 0xdda585c48d144e 0x343e0d58613049e) (w 0xa2415182010809 0xa04496874100ee 0xfe45278d0f00fe 0x33c3a784cf0356))) (q (q (w 0x34240cd82019616 0x66e0678c2b0ae2 0x23cc51e8b0b11ed 0x66c26685f30f32) (w 0x66e067861b019e 0x21743a0c4ab100d 0x12a45f9492d90c6 0x317419083250646)) (q (w 0x33d4491892d0562 0x2fc4396872b0cda 0x2c1407680e511ee 0x17142e1848d01a2) (w 0x23cc0cd80cf099a 0x2b6c6164321899a 0xc8c0748b048647 0x145c4798323891a)))) (q (q (q (w 0x15c426683f90642 0x66c2e285c31856 0x1864067861b019e 0x66e6158573019e) (w 0x2c0422981ff0809 0x64c0c484c70476 0x17bc4f78535024a 0x13443a78571182e)) (q (w 0x66c2b9807f07f2 0x49426341ff9856 0x49603f80150836 0x7fc1bb8a2711e5) (w 0x1334067807f024a 0xdd4309412589a2 0x23cc6348a2683ff 0x33c09285b90643))) (q (q (w 0x134426784cd0336 0xc961b98612824b 0x49404086c711e5 0x30ac0cd8571019e) (w 0x186c26884cf099a 0x2d143634125819e 0x133447984d1099e 0x30ac2b8819b019e)) (q (w 0x1fe441b4125824a 0x66e470889310d2 0x49606786190249 0xbfc06f8be70201) (w 0x294c20f881d098e 0xc944298a6102fa 0x236c4408d0d03fe 0x15ca080c8950c32))))) (q (q (q (q (w 0x33c30c85710402 0x294c60c881c83ff 0xd1408081ff10a6 0x220429886130e3a) (w 0x236c61585710ae6 0x33c26688b70c32 0x293c2688125112a 0xc8453041018e9e)) (q (w 0x18640808cf3188e 0x1d3c09280cf099a 0x82080c0cf0c36 0x180444040218166) (w 0x22040808c5683ff 0xd1c5294101824a 0x236c45b886b0403 0x186426680ed103a))) (q (q (w 0x2204067848d01ca 0x22544298ca3024a 0x33c2e285c314c2 0x32e2190c1250202) (w 0x170c2e285170646 0xc84067861907f2 0x318c0808c2b0ae2 0x186c0674101824a)) (q (w 0x2d0426341018202 0xc861678852824b 0xdde2448a930249 0x3ba1acc35910e5) (w 0x14c4630441b802a 0xa0c63b85ef1252 0x12322b8c2f90a2e 0x1afc3fc437786ee)))) (q (q (q (w 0x1b1e62688e48b73 0x280a38ec49510f1 0xaa2385c9df0e16 0xde412f817f0472) (w 0x31842be85830612 0x17bc092832303ae 0x12345ed85710a2e 0x12241ef83e319ce)) (q (w 0xdda0bfc5750202 0x166447541d78ade 0x313c47743098b4e 0x20de25388708647) (w 0x23de582800d17c5 0x29543fe84ed13fd 0x225c4448859104e 0x24b62fe886c8ffb))) (q (q (w 0x1abc49089931795 0x27be49681b70ff2 0x1ff44f785fd1075 0x218c63f888c8ffb) (w 0x1ff44f7c8dd1062 0x215c63f886e8ffb 0x1ff63fe8883104a 0x18ac31483230ae2)) (q (w 0x5fe080862702fe 0x163c4ef8aad0a75 0x163c4ef49ff91d6 0x5fe0bf8bfc93bf) (w 0x402212c4cf0849 0x18a448c4a4f83ae 0x2ab62fe8c0294ab 0x293c080856f14a9)))))))))) (q (q (q (w 0x15d20bfc6c702fe 0xc8a363c1010c4e 0x293e08086c70ad6 0x307c290871d10e9) (w 0x2956290887a8e3b 0xa342f785330849 0x12241d784530076 0x2c2e24680eb024a)) (q (w 0x40458586290e39 0x40444f871d82fe 0x40438e856f06ee 0x1ff238ec1010c52) (w 0x15ac5278a550c56 0x1c740bf81010d8e 0xddc363c101113e 0x295463f83228ffb))) (q (w 0x1484412885710de 0x15ac3158c27113f 0x40438e817f0ffa 0x22d45a48bde82ff) (w 0x1b1c0eb817e8e3b 0x5fe08086290202 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696116740),(3,8302039254095380144290),(4,7121298996997744017558),(5,1387139475112747028),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,108209781791902498289950756),(14,145140366901257),(16,25692219556204164505796614),(18,1144046262788374758),(19,14093884489945752018975),(20,11806208974138999431207),(21,1008912980031717497),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,12396644407632502292552),(33,11275534473),(34,13423018121),(35,13423149193),(43,15089778950057228369924),(44,136901614280841),(45,3449189),(46,195720653414436),(47,9187293798107989688468),(48,8781695141206178521257),(51,13691617436),(55,14942214005766452543494),(56,15168135351),(57,1148520721598955670),(58,13577312604387119996969),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,131954281685163),(70,12349513891),(71,554657893206664477826278998166),(72,12080996517),(73,1080987069898653896),(77,1878015339741216787),(90,14647093112288856678418),(100,959374484850278546),(101,954848893111279762),(102,954862087519248530),(103,1144050660432199899),(109,10256777031044749778962),(119,819742003801809042),(120,954869236425367636),(121,963870386419851410),(128,9150634525731852083386),(134,15033917536),(139,14499438098204019703812),(146,999919527357005975),(153,11806208975238511067165),(155,15827576648814569930772),(156,981873240057274514),(159,828761849185181853),(171,896282853212880934),(189,123156108107928),(190,1008911880453079196),(191,76775386764217276029370554),(193,1342130966160039973),(198,819753550150434983),(202,71032730672951778725888163),(205,767595368392479713289621602363),(206,10920765256401179451430),(209,10773132750418941878306),(214,94569275629730),(215,98967322140834),(216,98967590576290),(218,7158066364011812626543),(222,10847144907794660253730),(230,631421359645211193615417008303),(233,819750800968704162),(234,1035932928931324066),(236,1035927981531652258),(246,1071985916682657962),(250,7674750865952830988453),(251,123709756727494),(252,70426718155570332015206548),(253,101716705083529),(255,136351925076075),(256,29319587364913703173922841),(258,8781690634858913194150),(263,13245014472893621649444),(265,544968544019193876),(275,1058456975925788847),(278,8486506694834220736662),(281,1603450795893104685),(286,123159531028601),(287,1148547113099509926),(288,1396146674501820463),(289,544968543952085028),(290,1148548761762881719),(291,1333096278779002897),(292,1396176911138742319),(295,105015105921188),(296,1080995314088116392),(306,129208119943343),(307,18776927656597554358921924727409786884),(309,14942204997467551956996),(317,1080961229026328744),(318,1080969476504428716),(319,1080969475564880040),(320,1080987069898670284),(335,93090424349583742737874973),(382,7932969250889076621465),(388,76775645036653097404719207),(397,614082641869812574307917037732),(400,9150395774467387613225),(401,139654084378736),(402,1148548761762848943),(406,128108541468869),(407,8670969634170376511667),(426,118477608298068373619736582),(427,9371950412572107194489),(428,7822257256847622438975),(432,7637875394953573073032),(443,8486502193434623279290),(444,1144019871287689398),(445,14429970591),(458,96717644530288698296016921),(460,8523251548799699968169),(461,1071985919434211494),(465,12175278980096028401733),(467,106665581232274),(473,106115422937242),(481,11953868503918762827842),(485,112163609419970),(486,116561924366530),(487,116561924391109),(492,1612358492499927119),(493,12027664488512367419458),(504,1035941177416278210),(505,1035945575865442498),(508,15638159557),(511,67103463590368790980288686),(519,140203706269759),(522,5050909321196418182810300444950690),(525,878301993499820183),(530,1053962723154026690),(534,927837192025522216),(535,15495751454661412470852),(537,981897982089142466),(544,1657386792527847503),(545,11476992165),(546,14462675234789779685392),(548,8523265061247782371497),(564,869295345343127705),(568,8892375602350102462600),(569,819753549076562071),(570,14228693186),(581,1013430327111630998),(620,1843372),(621,1745068),(633,981887535050735762),(635,58337459977440638203625608),(637,70729060344988774725599386),(646,131404995747998),(649,76775645059172752259014874),(651,15772065955),(656,1144037462735388731),(676,13208440776058034765862),(682,1148544913002389558),(696,9187537021075908370600),(700,1441187619047669777),(703,855786745283059866),(704,1071985917487964323),(714,83571004678161),(717,4685981960310501318729),(722,968380035307593881),(723,1080992568865448047),(724,581899224159214536245994938515),(732,11843273601821239074857),(741,112161730027669),(742,968378385838825619),(745,5152326321579259692767004595691689),(755,128658297020563),(756,986399931912011934),(770,1769983929903431738),(775,122608097353887),(794,554663031731783739946193559688),(797,14351864145614343290884),(798,136354475966551),(799,14351918195407746891782),(800,11437445230550160171049),(801,14794631044877875544068),(802,206716306726965),(803,195720317935657),(804,19932323896),(805,3514709),(806,3547457),(807,13134919548979213008954),(809,3252489),(810,14315015698961427202052),(811,14499483139698522718212),(812,14610163604140780027908),(813,14794640053176776130566),(814,1058450378587521197),(815,1751969531393949754),(816,128657088569428),(817,1058456975657246874),(818,14610172612439680614406),(819,3514711),(820,3383643),(821,1878118146360385572),(822,3416379),(823,128106796474565),(824,3186967),(825,3252503),(827,3514649),(828,3186971),(831,3416411),(832,1541591888941272553707278082113540),(835,2548009),(837,3449129),(838,8301904120816382165128),(839,3547433),(840,3186987),(841,3219755),(844,1058450378587521199),(845,14228742341),(846,31132422646974139901181972),(847,7416419872882147139734),(848,3449141),(849,13624737989),(851,3547445),(852,122060220784841),(854,3449143),(857,3547447),(858,3219787),(859,255036201971791824994812690438),(862,117111008805010),(863,2629943),(868,20871847992),(869,4169459615997910188102),(871,116560313409685),(873,122608097312927),(874,14462634706242028232770),(875,3252551),(876,3318087),(877,3187019),(878,873790697559441448),(879,1035934577795940454),(882,3416405),(883,824258248953872534),(885,927837191354384408),(886,927840490963058740),(887,900826588974825544),(888,96725429056287803458363437),(892,3514721),(893,1144020968852832382),(896,3416427),(897,999917328065355935),(898,1058470170803527853),(901,34156213174254879254175785),(903,1035941177416278213),(904,7416419872882147139732),(907,67707778863150578502148247),(908,9187383865151929393302),(909,999917327796682905),(910,42207857199137173118275053908074365040),(911,1616854396015837264),(914,1040435979809480854),(915,13208377722364716834889),(916,1008912980031717472),(919,2089281327771555914135819929124868),(920,106665178718262),(924,873803891698974784),(925,954869784503271508),(926,963883581633183830),(927,96718234970215894479085593),(928,819738701575397430),(929,3383679),(930,1116998264529788969),(934,122608097247391),(935,1794220),(936,128657222451259),(937,8855495625552864878796),(938,118210520432786),(939,1022435323785953426),(940,9408807852129016660127),(941,66527701696548),(942,1878031834496180244),(943,66527701671977),(945,628946084140266739667870007454),(947,571994494771393794046346641558),(949,1387144423317872681),(950,74961665921332865108639900),(951,113261375971486),(952,569483248557709473859642834972),(953,136904701452472),(955,4169459615445604016169),(956,11437274093764252966950),(958,544997684500004920),(960,23891640325),(961,8523364146486831153298),(963,927841590474686518),(965,1117015867252965428),(967,136354475983000),(969,8560329705973458952358),(972,123159530635385),(974,11437553330685716389913),(976,14295793821),(978,71939757218683061540380835),(980,1071984270166769859),(982,7600918848713782444179),(984,7859249834636969795720),(986,136354475868312),(988,15772180658),(990,959369537316626585),(992,1144037465621446831),(994,539803519245110159865640345746),(996,113262516822174),(998,544969643530838054),(1000,129206173786275),(1002,122060220653727),(1004,104466155233427),(1006,108208232837426736717086790),(1008,9371954918371161129135),(1010,128657491050555),(1012,981897980142665818),(1014,1008919577906888800),(1016,7121298993149453271193),(1018,11437274092115052650534),(1020,11437445232199628939305),(1024,1044962120432017571),(1032,136353804877976),(1044,767592344971126034494074978376),(1051,900822186565738554),(1103,42207857213996080367158461094388105343),(1139,1008916280177008698),(1145,136354475983060),(1146,123159665344633),(1147,524948843125923952685883793544),(1148,864791196093849657),(1149,123159665246329),(1150,6715371514092491055158),(1151,864791195288543289),(1152,9150449851756030926901),(1153,117111143178393),(1154,959367887847833753),(1155,15772475570),(1156,8523301092793580413097),(1157,118210789040281),(1158,6752269527285920612488),(1159,130857655902403),(1160,15033172059),(1161,9150593988934540992597),(1162,14462598659850004201478),(1163,12986944728737795022873),(1164,123159665344712),(1165,127008492937417),(1166,104466155479194),(1167,129205368479907),(1168,3481959),(1169,3383607),(1170,3088695),(1171,1697891148137685030),(1172,69520023853916902279889046),(1173,1724175665335251888982071854546948),(1174,139650191024182),(1175,129207314702506),(1176,5152311464786228860986334154571889),(1177,1582216129875072045039775274549252),(1178,136902688047273),(1179,2941239),(1180,1148539963320975535),(1181,7010605021207184343207),(1182,15167840403),(1183,544996034964029478),(1184,14295793685),(1185,8892389116999288766630),(1186,70126184003807081819349128),(1187,127008023060630),(1188,1121496924677259414),(1189,8523413693780588830886),(1190,27985748036),(1191,8670992153819391418515),(1192,3088681),(1193,25300598820),(1194,1148538315932745878),(1195,24764162104),(1196,1697919189308276784),(1197,3088743),(1198,3137913),(1199,2924853),(1200,136904768397481),(1201,14429634631),(1202,64684320570944889677881480),(1203,544966344794472468),(1204,1044962122310475815),(1205,140202833797270),(1206,1058466323385409690),(1207,3481897),(1208,544996034964021289),(1209,124808261599429),(1210,129207784693967),(1211,1058450378587480218),(1212,9371950397727291392174),(1213,136902688022697),(1214,3088705),(1215,544992184458739750),(1216,1071985919098577059),(1217,1040453574143320214),(1218,3416421),(1219,3416373),(1220,2629941),(1221,123159530381337),(1222,8523251547150365376681),(1223,8781695141208057897161),(1224,8781695141208057634985),(1225,1612358493171146790),(1226,1612358493171146822),(1227,1004422574141300882),(1228,8080529691030267969683),(1229,959367887847833757),(1230,2292152470062705267505270049783812),(1231,842274297536159913),(1232,7121298997547902509216),(1233,4169459615997507575881),(1234,1044957722989633672),(1235,16712007737),(1236,1058442681066528931),(1237,1396207697866981431),(1238,1071983720075411495),(1239,129208119943349),(1240,999917328669417622),(1241,557138004857685823549420773529),(1242,6789226075724801400982),(1243,70124486727690471777525896),(1244,1148540514955976878),(1245,70126220762173494508462216),(1246,1148547111153164461),(1247,1144037465285902431),(1248,11363577191111565156377),(1249,8781690634857973596329),(1250,8670987641972017627331),(1251,11363739320698083385380),(1252,11806208973589176557600),(1253,96717644530285399425548319),(1254,76775054668776904565440662),(1255,195720318197837),(1256,1612345296145539113),(1257,11437274092115052650518),(1258,13577312605488510935113),(1259,8892389116449197318345),(1260,14631256191),(1261,8781690634857772146851),(1262,196828622020711),(1263,13577312605488443564073),(1264,819754099503210553),(1265,1693453527530406009),(1266,1387139475112796180),(1267,7674750865951757115463),(1268,89464679908407982143356936),(1269,195726290624553),(1270,8560311681679344820360),(1271,628941246887241070685748781152),(1272,1612349146650828835),(1273,7932924203346387214472),(1274,117110136406163),(1275,881445952104505549421138804742),(1276,120409073991827),(1277,13135468935899433574436),(1278,3449191),(1279,628944266766509109265677230116),(1280,14428987415),(1281,1612349146650828841),(1282,11363577186163292930073),(1283,9187518998432739565704),(1284,864790095776915513),(1285,11437553318590484504614),(1286,1396220891603853350),(1287,1035952723227951303),(1288,7859141737248246145160),(1289,9187446923243293974664),(1290,1396198901773959223),(1291,8301940162808614428822),(1292,1603343596931948585),(1293,139652607492155),(1294,70730351788226115544768659),(1295,13909844948895939362871),(1296,17047437371),(1297,104466155479210),(1298,3481969),(1299,1148548761561784510),(1300,122060220735683),(1301,188573156950054),(1302,1703910586891928834940339568640004),(1303,11437553315291949621270),(1304,8597191662327154942121),(1305,96718234826099056934559785),(1306,1008923978503880788),(1307,6490896017779829669019916712968252),(1308,7932955736791659724953),(1309,96718234826099057001693225),(1310,122060220588185),(1311,13134590733973505613865),(1312,1878118146360385577),(1313,1035951069798907989),(1314,1085496718383702214),(1315,8302003213204337139848),(1316,1657386792662081613),(1317,1035952722691031239),(1318,11363577191111296720925),(1320,1445688469493293076),(1321,29319587364915352709799961),(1323,5152348591502575220045060232167574),(1324,1040449724912951449),(1325,9371810782839703584831),(1326,1143997876692328533),(1327,15347943297296510533668),(1328,1117005968963780728),(1329,1333096279584350225),(1330,136904768413849),(1331,7527140876319328665753),(1332,732940295017623062850151153688),(1333,8855473099851636269140),(1334,1144050659828088958),(1335,544992183921860649),(1336,124259109716151),(1337,98966449619093),(1338,1333096279584350215),(1339,8781690634857772146863),(1340,15772041379),(1341,15772082339),(1342,680110068347633719),(1343,96717644530288698228908057),(1344,96718751479049958145302553),(1345,72544109475046431921832072),(1346,9187550532427432255689),(1347,67706930276892741375017096),(1348,10256777031044749778965),(1349,17047396411),(1350,1144037464882528377),(1351,202317723713553),(1352,2892097),(1353,126457461932231),(1354,1013430327111508121),(1355,104466155258003),(1356,15168135349),(1357,8560194582591139291289),(1358,7890624882221308542132586534797318),(1359,127008827916394),(1360,100065961246871),(1361,1148544913002586302),(1362,869297544567750809),(1363,15033426016),(1364,140200283398314),(1365,1008923976691802293),(1366,1008923978503766143),(1367,13171484235866900537385),(1368,1035945575865442501),(1369,139653681234011),(1370,195720317935661),(1371,1008928924963709084),(1372,136904701313193),(1373,4685968447310448222249),(1374,67706930276891641863372936),(1375,869295345141883030),(1376,117269973957713831009583108),(1377,89464679908407982143356964),(1378,206716306726953),(1379,94569275646117),(1380,15168102581),(1381,878300893853974677),(1382,1616823056242884630),(1383,9408897926320587399322),(1384,9372022455321329320094),(1385,195720317820963),(1386,7859218298442515480729),(1387,855785096552456355),(1388,959366238378950809),(1389,8670956121172873871555),(1390,11437553318590417379366),(1391,7859128224800700661913),(1392,101167352160420),(1393,968374537346662553),(1394,11363487116369903132708),(1395,11437553315291949621286),(1396,927847088032825408),(1397,1035941175671111782),(1398,1044948926493917320),(1399,122060220588191),(1400,131405465313438),(1401,72845197051658138817970329),(1402,70125113957525223174865049),(1403,574474002033287802400930152614),(1404,8560244123836442230920),(1405,574473699359205628662618013832),(1406,855784546662473897),(1407,122060220391577),(1408,131956429430987),(1409,1035951073825849446),(1410,113261375897751),(1411,631421964218832994419017760942),(1412,8191340768108593004690),(1414,819747495520706613),(1415,1117015867118518392),(1416,11437274092114985525270),(1417,128656686538946),(1418,4685954936511566110761),(1419,70126220762172394527023240),(1420,29231292870764793461572785248373097691872525074436),(1421,873787398823288983),(1422,968380583385489559),(1423,128654940790836),(1424,6715425557287482589209),(1425,4543757461148995402351227949990024),(1426,139650057068596),(1427,1148544913472209071),(1428,7932955736241568268435),(1429,119860459299015),(1430,981868288160776277),(1431,981902373021237333),(1432,837753100084879418),(1433,122060220317767),(1434,56221249263085057997226039),(1435,14093884489946221781047),(1436,15101239468),(1437,1076460377775333538),(1438,574474001000288147571924598946),(1439,128657893875808),(1441,77077212341207866380173498),(1443,9187518994583979081924),(1444,9372026958920352137279),(1445,7932955736241568293017),(1446,9408852905718281887927),(1447,8781695141206715383966),(1448,9408884439712907468966),(1449,128657222492246),(1450,139652338770006),(1451,65893504667504445333143698),(1452,117660227166294),(1453,1071985917756203166),(1454,828761849185247395),(1455,1053959968133062742),(1456,14631256171),(1457,864791194214801465),(1458,136904768413865),(1459,136902688039081),(1460,136901614297225),(1461,19647332235249631598346276),(1462,8523224525002509721750),(1463,15384967401379002228772),(1464,9371819787288971477118),(1465,1148540514955804839),(1466,1914091971287842864),(1467,1148549312122437783),(1468,9408879910273146044591),(1469,8781690628810659405990),(1470,127008827957394),(1471,1148547112495603902),(1472,1148544913002537134),(1473,1040432131384615062),(1474,999917328602087577),(1475,7600954881358488158366),(1476,8523364145386782736542),(1477,1040435979809628329),(1478,77077839584549566758051999),(1479,1076489519061254295),(1480,927847638929694901),(1481,999917328065290387),(1482,131406606360739),(1483,1144027566728003710),(1484,8781690634858913095846),(1485,116561655562361),(1486,1040453574143099033),(1487,828761848849703060),(1488,1040449724778561682),(1489,7010591510957521100953),(1490,9408663729243554046105),(1491,7010591510958125162646),(1492,96716463898130635630575645),(1493,959367887847760025),(1494,9408897951063156121801),(1495,1022418282630906004),(1496,1148547113099706558),(1497,102816485245076),(1498,72846303896839356083912840),(1499,9371959421970586910846),(1500,10920765254751643549704),(1501,117659959255191),(1502,421967250374600801396880600072947041959940),(1503,123159665344664),(1504,107602220121856116385284149),(1505,139653681938516),(1506,64079746962663682528739474),(1507,139654621642872),(1508,869289847248199844),(1509,1144037465017450622),(1510,15168135331),(1511,128658296528998),(1512,139653682085990),(1513,1121495824964329636),(1514,1121495824964329635),(1515,968380583385440407),(1516,959372835650158745),(1518,106115154485412),(1519,4868332960049303093139618782683198),(1520,5030483276391110641668763513479193),(1521,64079857652126527008161928),(1522,136354475983048),(1524,129207784431791),(1525,13873095563299326509177),(1526,13872915419314231648342),(1527,131957099847792),(1530,1148531167496462499),(1531,1053959974776938602),(1532,1144037464077221973),(1533,1144037464883134590),(1534,17047568570),(1535,58337349310489194053025928),(1536,101167352160404),(1537,1008923978503766074),(1538,815249400431583380),(1539,8191322743263917785246),(1540,8228234263402032414878),(1541,9371765743541136859193),(1542,824258248618221716),(1543,128655746392128),(1544,139654621249656),(1545,206716306726967),(1546,954862088324022309),(1549,99517749035165),(1550,7822243745501468131474),(1552,7933059328929609195673),(1553,571996610686888176955409588415),(1554,1144037464882741374),(1555,9371954898027645567102),(1556,1058470170266607775),(1558,999917327796682898),(1559,7047498507705470263460),(1560,140202431144134),(1561,14698455234),(1562,129206173671587),(1563,124259243933883),(1564,9408897930169482076306),(1565,1058466321506082963),(1566,968382784556253333),(1567,7084387493899240202298),(1568,828761849185280169),(1569,927846539149631651),(1570,869293145984409763),(1572,554648220545602854194234163336),(1573,55617081735402543207702664),(1575,131953878622320),(1576,1080990366889402479),(1577,819738703185780789),(1578,129207784521903),(1580,128655075303478),(1581,614076294640320210780992766100),(1583,9408956493459728589012),(1584,106663500767381),(1585,136355146842232),(1586,100617462030500),(1587,9371810779537410564153),(1589,7084387463658375430199),(1590,8486367067297953923135),(1591,106663500800151),(1592,1035950523265114306),(1593,927842140230459543),(1594,75263454505747319071408274),(1595,136901480063124),(1596,108205576281092440699232308),(1597,124806113853605),(1598,8523251547150365376687),(1599,4685981958109330333737),(1600,76775645041156704616169674),(1601,959372836052836505),(1602,1058450378587398298),(1603,628946084140266739667064602770),(1604,589329885639438580910126375081),(1605,628928552723350185825186381882),(1606,5152326321277065131352594903883922),(1607,15503679651),(1608,1040455773703495846),(1609,15168135315),(1610,8633941017688607113279),(1611,1144031961552789577),(1612,1040455772025512107),(1613,9372026984762365960366),(1614,1004423127856865454),(1615,136354476024022),(1616,1144024264971395159),(1618,1053965471529771114),(1619,855786745685713044),(1620,767586904140746849981877960760),(1621,75263454532770566103072914),(1622,9371810782839703068731),(1623,67103463594868542048526515),(1624,6863008542919232012345),(1625,810731503931039785),(1626,7822239241349198676025),(1627,7379517383580169338937),(1629,873798943896707223),(1630,116560715833428),(1631,756688308402659385),(1632,1053965466228047957),(1633,7933005284633897877655),(1634,24025817095),(1635,1058458075168858268),(1636,126456052408487),(1637,123153826127957),(1638,123159530381329),(1639,1008905282779029556),(1640,102265856712744),(1641,9371954898027645567072),(1642,123160000790649),(1643,1612349146651041871),(1644,855786745484402861),(1645,129207583334587),(1646,842270998598607002),(1647,102815747039386),(1648,1144037459111125017),(1649,1144024264971591765),(1650,1143997876692525153),(1651,999917328266600627),(1652,11437526295343385714710),(1653,55617229322867031479206024),(1654,1144030862041358423),(1655,767597786244073872459924201513),(1656,594278926303858354391889772680),(1657,1071985919098839247),(1658,1008922877246775354),(1659,8486313014201988579367),(1660,1008922877649428544),(1661,1400676113659125801),(1662,8080606256072827879579),(1663,7121298997547768291488),(1664,869294245831581844),(1665,860288694569083016),(1666,1148538315932819657),(1667,8818561594561559543954),(1669,100617462063273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2172469,get4 s2172469 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2172469 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b820ebc0eb1251 0x2f7c45a46c785f2 0x293e2c7884e8ffb 0x222441687771181) (w 0x18540bf4a55908e 0x218a080c4cd0202 0x20c444688d7162a 0xc5c2fb417f91ba)) (q (w 0x27c09d80ca95c3 0x16e62dc873e9617 0x2ff258aca5d11b9 0x163c4d14b418c2a) (w 0x206e255881a9347 0x207c42a8a53112d 0x21145868ca8968b 0xd243fe4b0d910e))) (q (q (w 0x268c44247fd9126 0x12225edc88d1122 0x22825efc48d1986 0x228647088df1346) (w 0x2f2a470c30f0bed 0x1ff443f4be78c2a 0x2ab65568be68ffb 0x8ec61685831279)) (q (w 0x7ec0fa874f1352 0x10345b480fd0632 0x4941ef8b010d36 0x18ac24684890bee) (w 0x18a455683770c52 0x3f608086271682 0x164580869b0819 0xddc24685f7024a)))) (q (q (q (w 0x189c3148aad01fa 0x6ec2a240fd8202 0xd442d5860a83eb 0xd462d0891483f7) (w 0xa62d180290a89 0x2bd228fc51f071d 0xeac21945458622 0x4e60aa81388867)) (q (w 0x30022d5c501176d 0xa5c48042f385e6 0xe8e21583a29203 0x2602215c31f1959) (w 0x14bc4ed493d8a66 0x276e1438bd49303 0x2ffa184c5410611 0x14744894af584ea))) (q (q (w 0x1d9e0e887669227 0x2d0a5a0c36d1699 0x5c59e45078a0e 0x26ce17b89b2967b) (w 0x7325a1c52d1845 0xa1427d41cd8b92 0x17262f68c8c89f7 0x4aa0ebc28f03ad)) (q (w 0x35c5de412b8f8a 0x2ca206bc2b101b2 0x175418440d9851e 0x1f161858baa8613) (w 0x732594c3ed1685 0x142460441cd86e6 0x172614985c89687 0x4aa0ebc01303ad))))) (q (q (q (q (w 0x104624412b8026 0x2ad62c98ab4969b 0x2da600a80170529 0x20ac51b89890ed5) (w 0x1b2a4c4c8870676 0x3c37746cb8b1e 0x223251bc00d0022 0x16644d14bab892a)) (q (w 0x23cc3148aac9347 0x2e9e17f8ba6955b 0x762385c58f0e15 0x9361068209049a) (w 0x2efa5dbc56b0bed 0x16325dec56f15c2 0x30e42988bd58842 0xffa5f3c5c50446))) (q (q (w 0x15bc5704bf18842 0x2eae5d5888897e7 0x2f9c1498123159d 0x2f9e13185e0959f) (w 0x211c42284951095 0x119c38f872697ff 0x19743a7471f8b32 0x21741a2828b0e4f)) (q (w 0x35a600cb370c16 0x217206bc34f059a 0xf641eb80d716ca 0x1d1c35689fd132a) (w 0x15bc2fc88b31802 0x13b444387df0ec2 0x191a06bc8b50b3e 0xd045b543d7955e)))) (q (q (q (w 0x1b4431f805706a6 0xf641d083c30d9a 0x27f429e801b132a 0x9a4170805b0d16) (w 0x167c1eb85930b22 0x26740b78ba88037 0x1d1c2f1802703f6 0x164c00d86c30e46)) (q (w 0x3054170826907ae 0x28d41fa80d71056 0x22e445a84ed0b3e 0x1f7c3cf88af110e) (w 0x2ab445588b10ec2 0x125400dc6270c2a 0x2302013caad021a 0x2ef444d40d78bf2))) (q (q (w 0x1944502801c83f7 0x28fc0f2829f0cae 0x20b4170819f04d2 0x1a2c3508ab503f6) (w 0x230c3f1876500b6 0xd1428f860a853f 0x178c42f828b0e4e 0x20b417082691576)) (q (w 0x1c8c3a381fb14aa 0x6c556829f0d86 0x1854463859f117a 0x189c01388c3117e) (w 0x6c01388bd094e 0x6e5ff801b1756 0xe3a013c28b0581 0x26720fdc34b04c6)))))) (q (q (q (q (q (w 0x131419a429f867e 0x2ab454c801a86a7 0x1dc01b8a5687af 0x30ec32e803900f2) (w 0x14c429982850e9e 0x6e556801b07ae 0x110c65543d78c2a 0xa1427d833700c6)) (q (w 0x147e2d3860a87b3 0x191e46a89ef11b1 0x2f0c24a8b3f1795 0x35a1ebc61507ae) (w 0x18541eb88c70036 0xd4c382401b8c56 0x1414525848e86a7 0xf5e51e80e700e2))) (q (q (w 0x1d54328ccdb065d 0xb12366c2910526 0xb1244dc0370072 0xdac4b689ef8f92) (w 0x226c2e6812301d6 0x1c418087b90a66 0x1b342f7489b8516 0x88c284837e940b)) (q (w 0x48c4fc894f0666 0x17b429885330eaa 0x226e00d889b140a 0x12344b685a913f1) (w 0x14cc3aa80e10246 0x27e636685ef0f72 0x1ce436f81b51575 0xa4c14887310dba)))) (q (q (q (w 0x191c40d8a5d0ca2 0x6d64fc85ef00e2 0x194629985310ea9 0x25b419b85a9129d) (w 0x16a62f686510246 0x310c49441b5836a 0x39c1818a390a0a 0x6d2328c28b147a)) (q (w 0x26d20dac01b1136 0x1c442e46dd81ce 0x226c41585a91576 0x221c45a88b90b3e) (w 0x6d600d81b51162 0x12341d78aa1098d 0x17e464a45a98912 0x1d04431451f8a3e))) (q (q (w 0x9b41958c888dbf 0x394582874f098e 0x122424683af07d2 0x23aa398c2910eaa) (w 0x237447788a91346 0x7e4617473991ca 0x3340be857f04da 0xc5c268874f0986)) (q (w 0x1d543988509193a 0xc5c2fb85ef0522 0xdfc19840cd8036 0x12341f880e50102) (w 0x163c43441f98912 0xb3415843f190ce 0x1d0652788508e63 0x1cc244dcbdb1125))))) (q (q (q (q (w 0x268c42d496d868a 0x26d6432886310d2 0x1d3c261824f0665 0x7e42828509001e) (w 0x17b429a81890326 0x130c10a833683f3 0xec42448c9d0e9e 0x9406685ed03f2)) (q (w 0xc5c2fb856f07ae 0x1d3a012c1b50036 0x941428bd30356 0x3364da8866804b) (w 0x1abc4908543179d 0x33dc15a41f98b4e 0xf4406881f90e62 0x7e61a78489091a))) (q (q (w 0x31e42a18a010e61 0x1d1c35689fd1142 0xd3c0fc84e30a3e 0xb2c187889b019a) (w 0x15d439c85f70b4e 0x1ddc41140cd8c8e 0x20f4433885910d2 0x8540fc8c0e842b)) (q (w 0xc243bb41f98b4e 0x225c477883b11d6 0x7e415ac85511ca 0x20821ebc2cb061e) (w 0x85460782cd05aa 0x23415a85a703f2 0x12241ef875507ae 0x237c55d883483f3)))) (q (q (q (w 0x303c2d382150bf2 0xf6215ac30f042b 0xad410a808d0986 0xc2438542158ca2) (w 0x23bc436883b11d6 0x7e410a88e5112e 0x6c0128651019a 0x960da8bc3036a)) (q (w 0x17e446b84a71145 0x14240078b42819b 0x33439c41f98a0a 0xc042fb856f1786) (w 0xaec19840cd836a 0x123414585750bee 0xf8c6218330842b 0xec43aa8193042a))) (q (q (w 0x64e038828b0912 0x235c45184b51031 0xcc215ac5f9042b 0xda4145802704a6) (w 0x10241d68af8804f 0x1d5c0c782c887af 0x9c2fa83d687b3 0x7e40218071056a)) (q (w 0x65c36340278036 0xc243bb89ff10aa 0x225c477883b11d6 0xf64243802711ca) (w 0x3340c981f906d2 0x6d400d828b00e2 0x1fc5894027804a 0x16a455080ef098e))))))) (q (q (q (q (q (q (w 0x206c46c40cd891a 0x22d20c9ca43132a 0x27f40c988b1132a 0xf44612851f0e8e) (w 0x138c28480ef091e 0x6c0128027019a 0x133c0494025836a 0x1ce445c402788be)) (q (w 0x6d42f380248127 0x33658984c6804b 0x9745498a4b0b19 0x39c5d3848f04aa) (w 0x6d62fe88368327 0x205c4268a5310f5 0x6d455343d998da 0x64c61281b5997a))) (q (q (w 0x9407e850503f2 0x2f5403c41938036 0xa3c1be825504ba 0xb1416385ed051a) (w 0x21c425a880886fb 0x15d4532852110f2 0x64e01281930ae2 0x75c1ef81cb0071)) (q (w 0x39c181848f06fa 0x15c42908b3086fb 0x14240fc8b6706fa 0x6c0c9802501fa) (w 0x21144c4887288bf 0x7e41be87fd08be 0x2d9c07e85710a12 0x334c012801b0326)))) (q (q (q (w 0x64c5b380250ae2 0x64c5b38571184e 0x64e0128bfd004a 0x2fea1bec5750bed) (w 0x129c45441b5836a 0x6d601281b488bf 0x182a1ecc3d9111d 0x16a662885fd187e)) (q (w 0x203c4228a7f10e5 0x27022f3c359110e 0x223440a884b0676 0x2372328c879115e) (w 0x220c52d88b9168a 0xac45178c6a8d8f 0x123c06886df0e17 0x179c1ec899507a2))) (q (q (w 0x27f43268651134e 0x1d1c3a586a10d5a 0x2fcc38e86c70b52 0x6c0da856f12f6) (w 0x64c01280fd09c6 0x22c41ac8b0c836b 0xefc290864e86b3 0x1ab4414805b06b2)) (q (w 0x15d447085a90e8e 0x64c01280fd09c6 0xc3c1be4359836a 0x6d40128359184e) (w 0x209455d885686b3 0xff4084437d90de 0xe3c068816b091e 0x21ec16a8269145e))))) (q (q (q (q (w 0x223c636883310ca 0x167c2fe837c877f 0x1d1c35683bf06fb 0xefe2d4874b0c9a) (w 0xefc0cdc19b10fd 0x1ab444f830f0bee 0x3f427185a90e8e 0x6c0da8193004a)) (q (w 0x30f45b843bf86b2 0x77c56d83d1032e 0x25bc490832d0a8e 0x6dc28b85f70d5e) (w 0xc3c3fc82d504d2 0x23bc436883b1262 0x220c61388e5112e 0x9400d8359077e))) (q (q (w 0x205a00dc1b50326 0x223c63688330e7e 0x10dc140432d91aa 0xcb21acc40b0812) (w 0x1ab4326819b06fa 0x138c2d487470e96 0x64c00d802501fa 0x16e440f40fd836a)) (q (w 0x225c477886d1076 0x3f44418a5b11ca 0x64c0da801b0c8e 0x12d4407401b804a) (w 0x12ac4064025894e 0x29e2012c0251132 0x189c00d40fd8522 0x64e66e83368037)))) (q (q (q (w 0x223443187f91061 0x714105419b90f2 0xc0c4f78a38836b 0x18ac00d432d81ce) (w 0x1ecc3f989328037 0x185400d437d8eea 0x1f403f8bf0877f 0xefe31483be87b3)) (q (w 0xcc21fec2931331 0x116c2ad45b98496 0x1c449d45e78ab2 0x115c22985568c8f) (w 0x156c57885568c9f 0x155c2bf85d08ca3 0x15fe3a783af098a 0x1ca439d859b0ddd))) (q (q (w 0x14b454f86fb0032 0xc041cc459b8a5e 0x1d3c10e83528733 0x156c0e383fe86a7) (w 0xd4c2e483e10afe 0x24641df85670bde 0xec01a840687ff 0x133c6198281143a)) (q (w 0xffc296852f0a56 0xffe1df85671232 0x2cf220ac5d10829 0x172448c856507c2) (w 0xefc1a980710bde 0xec5a343ff87fe 0x30cc1408a1d0b36 0x14b4297852b099e)))))) (q (q (q (q (q (w 0x17421ffc3bf07fe 0x15fe2ad855704b6 0x341c1f585e9004d 0x17bc14882930b92) (w 0x20403f84cf079e 0x9e1ff83bf06a6 0x131c5dd8719177d 0x1344323817d0732)) (q (w 0x9c2b285e70c9e 0xefc1ff808100fe 0x1ec0918332804f 0x9c2f6852d0a5e) (w 0x1222013c3bf07fe 0xe662f782911742 0xf3e296852f1859 0x133c1a98a1d0731))) (q (q (w 0x14ac50e83ce8733 0x12221ccc4cf0732 0xefc013839907de 0x440078c2c804f) (w 0x9e31580268733 0xe601c803b0ab5 0x15fa013c627004d 0xcac263832f075e)) (q (w 0x2b4201cc0390bde 0x18ac197858700ee 0x9642af43298652 0x321c1d7841504ba) (w 0x1c419584c70652 0xe664980390bde 0xe2194c25d0ba1 0xe601383bf191e)))) (q (q (q (w 0xd401d84070b35 0x133c23a8281143a 0xe4295852f0a5a 0x133c50e432b877e) (w 0xe4295859b065f 0xe61df832b0aca 0x19443e4850d0ab1 0x225c51d883a8657)) (q (w 0x17bc657807a879f 0xffe01380391926 0x2462203c219066d 0x2f341ff44158aca) (w 0x157415c85f687ff 0xdfc5c984150573 0x20403f80270c56 0x48c263845308ae))) (q (q (w 0xefc297852d00f6 0x9e313803907fe 0x9a01cc21d0b0d 0x1c40c640278c52) (w 0x11742ab85670bde 0xefc0408c9108b2 0x130c19a43ff804e 0x146c5d08b291932)) (q (w 0x324c64387630c52 0x146a23ac3bf004e 0x9c23a86290d9a 0xf8448c44758bde) (w 0xefc64980770afe 0xffc23a850909fa 0x59c1a98415004e 0x9c23a84fd0a12))))) (q (q (q (q (w 0xefc64783bf07fe 0x116422e855687ff 0xffe31383fe88eb 0x1da261cca111b9) (w 0xff403c44fd952e 0xff22bfcc9b04ae 0x2d3c2ae807904a6 0xca42ae43fd8afe)) (q (w 0xdfa1fec3fd0f92 0x1ec09183330572 0x9c1fe808108ba 0x14ac297852d0bda) (w 0x64a15cc3bf07fe 0x116401d8b4f0246 0x17b401382b90aa6 0xefc1ff852f0a5a))) (q (q (w 0xff61bf83328573 0x123c07082b51849 0xffc2cd854b0a56 0xff43e083bf0aca) (w 0x166c09185ed004e 0xae42b283ff0c52 0x10541df42b5877e 0x3621fec2b90c52)) (q (w 0xad41fe85050f5a 0x15942a686290b36 0xefc1ff80270572 0x13f215ac6270c56) (w 0x14bc15a812102ce 0xefc01383ff0a5a 0x171c1f58556804f 0xae61b78b26856b)))) (q (q (q (w 0x5f21f5c615004d 0xc3c3b9413f827e 0xffe2108b0887fb 0xb6c0698acd13a1) (w 0x267a069c3d3036e 0x2ec23f42db861a 0x5c14a87b8861b 0x5040be4295802a)) (q (w 0x131c2988cfc87a7 0x142c2e1841f19e6 0x142e5588358882b 0xcda2a6c3d312c9) (w 0x154e1428bb3046e 0x4922bfc16f0719 0x5d43f84425884a 0xad629682b48b37))) (q (q (w 0x154a2e4c2910d79 0x79c11d45d1817e 0xcc20f3c275073a 0xa44007821f17ea) (w 0x107c2c08414843f 0x47c26344158b86 0x179e1b78cd8823f 0x20122f4c3110d3d)) (q (w 0x214a323cc531642 0x1cb2327c90111f2 0x298c3e3469f929a 0xa3416446a18f96) (w 0x184a0e5c3730396 0x7245a846c786e2 0x1b7e02081028d9b 0x235c4258a191061)))))))) (q (q (q (q (q (q (q (w 0x1862b480608ddf 0x1c6630a84cd18bd 0x18f238ec26914d1 0x179c3a7463d899a) (w 0xb6447e4729850a 0x150c1e884888e73 0x19142cc87331242 0x22cc4228887116a)) (q (w 0x2b3c31e88ab1162 0x1ca415c86170c36 0x432394c4cd0e32 0x21d2086c7290952) (w 0x1ca6086863d0ea2 0x30c424683df0849 0x43439484cd047a 0x22ca394c7190102))) (q (q (w 0xffc03c47519982 0x287c60943ff80fa 0x1334443885d05b2 0x1f40408b5a8ec7) (w 0x38440a47758b8a 0xffc25884a9091a 0x289c1a287630eea 0x186c2e28325193e)) (q (w 0x43638c810d0e52 0x20421281cb00f1 0x221c609885c8397 0x28a410f807887ff) (w 0xcbc03e89a3114e 0x238c56788e90102 0xae426688b711da 0x18f4462861711b6)))) (q (q (q (w 0x207210fc10d0e32 0x87c631432f8956 0x129c4534425821a 0x22dc11f83e70e53) (w 0x13342e28a2704b2 0x87c212837704b3 0x1c6446d863d118a 0x33ec6774377821a)) (q (w 0xcba3b1c8e310d6 0x10343b188390082 0x12340928b010d36 0x40426688b707a2) (w 0x2254440842504b2 0x236c31e88c5043e 0xddc38c8617021a 0x43446287190912))) (q (q (w 0xebc24441018c7a 0x2bc406c8b090396 0x40419283730b8a 0x18f4462807d0102) (w 0x186c086821f0e32 0x12643d140d98c2a 0x43636c86828203 0x4960dd834b055d)) (q (w 0x6ee2e786c714c1 0xd4a0e5c1331631 0x4846428077129e 0x105453083d906e2) (w 0x62e0c581d2843f 0xe620fac5a303e9 0x66c46a4259801a 0x15f408f8c2c8337))))) (q (q (q (q (w 0x1e6208fcc290a2e 0x327c12c84cd15fe 0x335212cc71901b2 0x96612c8c9f1a0a) (w 0x332192c2d912fd 0xfbc1f68a610242 0x268c1f188a6819b 0x22dc06688e30376)) (q (w 0x23b410f88e9099a 0x36438c86170912 0x33612c88db193e 0x7fa0ddcb8d0eb1) (w 0x7fe12c88e9019a 0x87e53087d5144d 0xf7c40e811f17c1 0x87c25388a715fe))) (q (q (w 0xd1c53084cd116e 0x21ac440861b112a 0x22541008852843f 0x2074513861b023e) (w 0x141c07281630842 0x22dc435821f12aa 0x47e5308881099a 0x236c2668913116d)) (q (w 0x327c06c8719023e 0x7fc066825911b6 0x141c1f1872881b3 0x327c0ff80d9083e) (w 0x33426688b711b6 0x31d2066c61504b2 0x256c60940d99836 0x1864066411f8a86)))) (q (q (q (w 0x209c178880a819b 0x80616b881c83ff 0x2cda10fc0cd0c71 0x87a12ccc1312ba) (w 0x3341ab42d78992 0x13e45fb85f9065f 0x3345e382d7043e 0xb5e254885c843f)) (q (w 0x17e43a8434b90c6 0x87a197c4cd065e 0x3345e3832f0c62 0x52c0a482b0843f) (w 0xcbe07d84908293 0x169c2fe8b3510f5 0x2394184897086a7 0x1e921a9c3531076))) (q (q (w 0x29401b8b050b8a 0x1224247850f0a22 0xdde250881e86af 0xb540db820f1405) (w 0xc3c0a0810a841f 0x540794399818e 0x70410443d987e6 0xfce01b80f3034e)) (q (w 0x764040807d07b1 0x10565cf806687b3 0x102c2048177086e 0x109618880410e22) (w 0x9c410587c90739 0x762264c08100fa 0x1324105839d057e 0x71c138820a8993)))))) (q (q (q (q (q (w 0x15f667f80668a0f 0x3042058409086e 0x5d403b871107c2 0x10458b80dd02c6) (w 0x3ca06ec5690622 0x11441eb8991131e 0x109420580c50172 0x141c06e8b0507ca)) (q (w 0x37618880410ad2 0xf1403382750991 0xf8c57c43d798c2 0x69c4db800f07e6) (w 0x9c40da4437802e 0xf741ef8b0501e6 0x10dc63083d70812 0x31405c80c101f2))) (q (q (w 0x6d606e83110082 0x3841ef84871859 0x82c0d381c507b2 0xc4402082710a8a) (w 0x1db21ebc42501ba 0x4c06f824d0356 0xf7422683f3081a 0x25ec1eb8b0507c6)) (q (w 0x1c44212817902ee 0x3741888041036a 0x6ac21c8066836b 0x10403f8945049a) (w 0x30407280dd01c6 0xc440da81750e22 0xf5c00b8afa87af 0x1fc072817515aa)))) (q (q (q (w 0x6d606e8041036a 0xf5e0d382871789 0x15f403284d911e5 0x58c0ba87110182) (w 0x58e0da856f0622 0x23ca1ecc0cd019d 0x58c4b283f382f2 0x6d42b783110082)) (q (w 0x3cc1448d0082c7 0x58c56a80c502ea 0x58e0628d0081e7 0x15bc18883f30e21) (w 0x3cc1418163036a 0x10961ee840487e7 0xf145c883dd06c1 0x6ac0f98067073a))) (q (q (w 0x3e41eb8c1d18c2 0xa0c0b183f30182 0xc440da80f301be 0x5dc38840f38082) (w 0x19a0b1c3110182 0x7642028af5078a 0x14620bbc081089e 0x39c02081770c62)) (q (w 0xdc1ef861b01ca 0x30840b180e107ae 0x6d42b783d901e6 0xdc1ef848901ba) (w 0x3084070816307ae 0x10e4202403781e6 0x28c42a240dd878a 0x37403381ab04ea))))) (q (q (q (q (w 0xf5c1d3868d0922 0x41c05c80c502c6 0x3ce0208311006e 0x96c129858d17f9) (w 0x24741d883af0406 0x44138861b0272 0xe9c2f4817507ba 0x2e4062816307ae)) (q (w 0x1041888037020e 0x6d415085ee836b 0x58c1eb83a70762 0xc4408380b9018a) (w 0x17a41cb80370082 0x6ac12641b5806e 0x33400d874f019e 0xf740088abf036a))) (q (q (w 0x5d434680f307c2 0x58c1eb83a70bd2 0xdc08380b9018a 0x146a00dc0410622) (w 0xf7c1ee8515019a 0xf6430d8518819f 0x30742b4856f02ee 0x19c0d582750a8a)) (q (w 0xe9c00d80cf01ba 0x3140b1868d07ae 0x10418881070172 0x6e01b85e902ea) (w 0xed201bc0b9074d 0x70c0d840cf8bda 0x9e41888bb50a8a 0x79a06ec0410036)))) (q (q (q (w 0x5d406e82371a06 0x9e45da85450ede 0x37602083110a0e 0x102c68183e1170d) (w 0x3ce02083110a0e 0x58e30a85fb11dd 0x1a020bbc9111191 0x1784569822f03ba)) (q (w 0xe841ed41b18a76 0x77614985c8836b 0x29fc1e78bf3103d 0x220a0f3c8970676) (w 0x164456041f39516 0x11740f78b7a845f 0x3a42668519134a 0x9363c189471236))) (q (q (w 0x542468c71091d 0x96e23f80c9013a 0x3bc00a84dd0795 0x594387848884e3) (w 0x1232138c27100fe 0x1c45fe422d845a 0x13741e58973121e 0x18a430a86270a26)) (q (w 0x13342b3822d04e2 0x137433742a18ade 0x19a150c2a10912 0x174c5fe43619882) (w 0x11cc03e81d90406 0xb6c31586150c4e 0x6ac6328045011a 0x96c2fa8c410bda))))))) (q (q (q (q (q (q (w 0xa8426d85670ade 0x2a4c2c28bfc808b 0x114246848f0a26 0x136c16d8c410bda) (w 0x189c150825b099a 0x17d42b786290c2a 0x286c44140458ace 0xa5461a875483b3)) (q (w 0x7664ec81d88543 0x101a1d0c4cd0c2a 0x17ec46643a78522 0xec43aa43b58bf2) (w 0x1b2a1e2cc350e0a 0x239447584670612 0xed447788dd1152 0xc3426683a1078a))) (q (q (w 0x18a41e88a930cde 0x150a186c0650c2a 0x16c4fe853907ee 0xc242c785df0e46) (w 0xa821d0c46711d6 0x265c28c84550cc6 0x2392150c4cd00c6 0x23bc46e88a90742)) (q (w 0x325439888908743 0xf163a0858f07e2 0x216c1e7c34f0e61 0x27521ebc843110a) (w 0x1cc443443c5878a 0xfc65a4889310a2 0x212c44683cf10c5 0xf5c1f883c5079f)))) (q (q (q (w 0x1d1c3a486ad144a 0xa841d085a70a3e 0x34407080e509c6 0x18ac186848f0912) (w 0xa8626d86150c52 0x284c1bd81f1058d 0x1e842668ab70a32 0x28f4485822d08b2)) (q (w 0x1143e282a101ce 0x189c2b785f50ace 0x116314862b0c2a 0x7c612d82710459) (w 0x296c58886bf03cd 0x237442a886d1106 0x215a0f3c8ef112e 0x20f440388591502))) (q (q (w 0x1ab432683cf0e16 0x79c2d487470e96 0x1464040837f0fb2 0x18ac271816501de) (w 0x9c606886150c52 0x29419989d903cd 0x34430a86290c56 0x30d41d38bfc83cf)) (q (w 0xa8655086150eaa 0x340f3819306f1 0x19c15080e9014a 0x2a841e3862b0c2a) (w 0x9c42448b2b0d52 0x189c26f81f10792 0x25842fb83010596 0x3a6266804515c2))))) (q (q (q (q (w 0x17f443f899510f5 0x16a43a389fd03cf 0x123c1e881f304e3 0xcca0f9c48d09c6) (w 0xf1c31581f303ba 0x133428c816106f6 0xf8c30a848d0c52 0x189c07481f1091e)) (q (w 0x2b844b085f70602 0x29444e440e9808a 0x21b444181710676 0x225c46e881f10aa) (w 0x138c29a866304e2 0x12342f783d11656 0x5404e80a1187a 0x136c0548a730026))) (q (q (w 0x11fc26680c909ba 0x18ac30a862701d2 0xb2c4b08ae10c52 0x3a602285f70602) (w 0xfb405283cb0191 0x3220eec489091a 0xfb41e5847f0142 0x11d428c8165091e)) (q (w 0x2ff2064c5ef03ba 0x12341f785190da6 0x25cc23f8c61187a 0x17b4295852d0a5e) (w 0x93426e84cd0192 0x2b844b0830101d2 0x185431480450bee 0x32625a881e808b)))) (q (q (q (w 0x3a6430834f1115 0x30fa0eec5fd10ad 0x21da0f8ca5b0856 0x17ec40941f38bfa) (w 0x1ffa138c81f049b 0x1382150c7e7019a 0x10ec1548c1b08fa 0xc3659d855a858f)) (q (w 0x284c51c8159027d 0x1c5a09fc30f0506 0x314083810b0c56 0x19421bcc30f0732) (w 0x80a1d0c48702ca 0x47a041c0910106 0x182c06884e31666 0xe421e2c34f0562))) (q (q (w 0x7ee4e581fb053e 0x16aa14fcb8f17a9 0x135401543cf8bf6 0x2984008800f001a) (w 0x30b41e787e88057 0x12643f6873d0916 0x2c14015873b0952 0x3c008800d0076)) (q (w 0x17ec5cb402b94c2 0x340078754879f 0x15ac23843d78022 0x125c57c8a3687e3) (w 0xf5c39e80350076 0x3c008800d0e76 0x26144c389fa87e7 0x6dc0ef868907ef)))))) (q (q (q (q (q (w 0xfcc2b28aeb033e 0x1e1c376842d04d2 0xc0c187831715d2 0x126c37582cb062a) (w 0x125c51b83f10032 0xf5c39e84950fda 0xd401d802b0e76 0x66007800d0022)) (q (w 0xefc30f83cf0fd1 0x1bac00c88f707fa 0x125c24d87ed146e 0x1cec1eb873d092a) (w 0x3c008800d006a 0x3c00686bd0056 0x163c451400d8022 0x464d28358801f))) (q (q (w 0x22b200ccb571445 0x24a01ac5fb165e 0x24d455c86fb0f72 0xa1400c403b93b6) (w 0x6401d84428033 0xfac15280c10172 0xa1418782a30f7a 0xee31386150c52)) (q (w 0x14c4072812709f5 0x24e14285ef0eae 0x1ec03b85191859 0x3043de83eb0126) (w 0xa1418782a50172 0x1e403b800c8127 0xdfc48e407780f6 0x1e614281270326)))) (q (q (q (w 0x18a404980350075 0xa8c0c382370c2a 0x1ef41f580b90032 0xa1418782a50182) (w 0xd6314803b154e 0xee031814300bd 0x334013c4cd004d 0xec065805e80f7)) (q (w 0xee06c8187046e 0x231c454858f0e3d 0x8540bf83b511de 0xa04244840517a2) (w 0x1fc36983b10a5a 0x1dc17c80790bde 0x86402182a3058e 0xb6c26e821d046e))) (q (q (w 0x13cc01d84db09be 0x18a401a8285004e 0xee31386150c56 0x182c2fd859f119d) (w 0x24e250824c80f3 0x2322065cb551175 0x17a049c0930bf6 0xa1448e809f194e)) (q (w 0x237206cc03b0026 0x1ec01a809306ee 0x185406586290c2a 0x28c4e6409380f6) (w 0x110c1bf83370102 0x27d4022837b18ee 0x18ac3148285017e 0x36401d807b0c2a))))) (q (q (q (q (w 0x19403184e08197 0x18a4142805f02ff 0x85603d803b0026 0x2c0a10cc06509c1) (w 0x2f410c84fb0a56 0xd406582151616 0x17bc03d80130c52 0x24e04982850076)) (q (w 0x258205ec17f09f5 0x25242b882a303d6 0x2f4142854105f2 0x85404e80131616) (w 0x18a401d807b0126 0x1b4c24640bd806a 0x64c5df80bd06fe 0xa1410a8b0b013a))) (q (q (w 0x18543158629006a 0xdfa01ac0d90076 0x47428580bd8102 0x19423f85d10796) (w 0x17c17c80590bea 0xd405f80cb054a 0x54049854101b2 0x1854313803b0026)) (q (w 0xd614286290c56 0xee445876b105d 0x1e4202cc3750019 0x17e01780310566) (w 0x24e288850f0019 0x39c4f9815b011d 0x32047c041147a 0x32e1b983750d9a)))) (q (q (q (w 0x2c14c81351459 0x74a001c1990006 0xbdc51c400b830a 0x231c06688ba81b3) (w 0x250a0bfc5fd0c06 0x16d400641eb8a56 0x24410342158b6e 0x17ac21885848123)) (q (w 0x22a210cc5ad0a56 0x266c1b0424d8966 0x33b446342db860a 0xc560b3870285f3) (w 0x14b429780370549 0xc543e440378bda 0x321bacba10abe 0x1704006437786be))) (q (q (w 0xf3e1af833086f7 0x229a1ebc60310e5 0x2e6c40e88b7095e 0xfce40883e707e3) (w 0x2eba203c4750ca1 0x157402181ef03d2 0x158410a840715f2 0x27414482a88857)) (q (w 0x10b61f98811091e 0xca412b833917f9 0x2dec22e8b77001a 0x14ac021842d03d2) (w 0x28c144840715f2 0x59400a809d0856 0x20441f88489091e 0x149c14040a387e6))))))))) (q (q (q (q (q (q (q (q (w 0x1941e68405089e 0xa2400982a9035a 0x59400a809d0856 0x27624780430912) (w 0x74e00681d31921 0x15a440883f30139 0x2c3a04ec3f10146 0x12c45e140a38f32)) (q (w 0x288c44041e984e2 0xca40f488f10bfa 0x326453b85610b82 0x345be80ef080e) (w 0x13e427f8501013a 0xfcc247848902ca 0x27605183f11022 0x3be24783a10911))) (q (q (w 0x14b41f6848909fe 0x9c61e3840283d3 0x220a1d0c22519bd 0x225c436883b0ff2) (w 0x24d444e43f191ca 0x10ae2e2809287e7 0xdbe1b8836f0019 0x2272216c4351655)) (q (w 0xc5c55c4431894e 0xcc40af837e886f 0x2c94424437f866e 0x2ad42c981b0889b) (w 0x18a45f98b148363 0x237425088c6889f 0x18a418b8467903e 0x17dc22788b9008a)))) (q (q (q (w 0x231c261844f8ade 0xfbc23a848888e3 0x8162df820488eb 0x122e2c384570b15) (w 0x195a24bc285066d 0x2f224dc1170772 0x335c2ef40bd80fe 0xf7c48544c38b42)) (q (w 0x13ce170875c8993 0x13ee2d785b10019 0x1da289c2ff1745 0x2c2c15242938526) (w 0x30417b82a48a2b 0xa1c14480768a37 0xa260088488850f 0x1c1401c84570865))) (q (q (w 0xc3618685568a3f 0xd9c1ad8cd11075 0xa2c2dc827a8abb 0x9ec11a833084f7) (w 0x282213dc28b073a 0x37c16145678c62 0x20941d9827b0272 0x37e2ae861b0a42)) (q (w 0x37c14586031049 0x17e441a40df905e 0x1c9c066883b0273 0x33429088250516) (w 0x2784165855d01be 0x208417488031412 0x37e504862f0ace 0x2b8c07384690ecd))))) (q (q (q (q (w 0x4ec00c427b8506 0xa145d98337013e 0x246c22e80ee8277 0x100a2aec56507ce) (w 0x1f9443e43cd879a 0x2acc469456796c2 0x3342b343b5876a 0x29e05380768acf)) (q (w 0x15be445834910ed 0x21822b3c56717f9 0x21d22bec8570c06 0x70c4a5459382fe) (w 0x170c2e2800c8b4f 0x16ae30a83b48b53 0x16ac066802717f9 0x16ae1f687a8804f))) (q (q (w 0x16be296852f00ed 0x21522aec55d131d 0x2af22d8c841069e 0x59c19545b5818a) (w 0x2e8424387248657 0xa341478374890f 0x28f40b3832d0a1a 0x121a1bac90b07de)) (q (w 0x17b419644878b9a 0xfbc243816706ea 0x59e1818a3d1216 0x11d461b83ed01dd) (w 0x3be47785f5189e 0x3be077852b004d 0x16bc2a580e1091d 0x9c14f8518865b)))) (q (q (q (w 0x5940e980811932 0x30dc5d08489091e 0x313c647832d1926 0x59c21b85f70c52) (w 0x2842077c0ef11de 0xa7e18783790a52 0x1574070c0e116f9 0x3ba1bac565128e)) (q (w 0x133446740ef8c2a 0x22d41bcc8ef0bf6 0x30c0be44758c2a 0xb0c08481071a06) (w 0x236424a8474890f 0x3be07788c30c52 0x233a1bcc61506f1 0x3bc1bc83bf02c6))) (q (q (w 0x58e1678a4081df 0x3032116c0e70459 0x4fc5f14379818a 0x39c181804703ae) (w 0x75e06282f2827f 0x17b4162818f1251 0x2fc11b801888eb 0x660a184db099a)) (q (w 0xd620a1c2910525 0x26e424442938b7e 0x14362d8883c86b3 0x49a294c0411219) (w 0x5409340138026 0x25604a8076802b 0x1da093c28f00ed 0x29403b409f813e)))))) (q (q (q (q (q (w 0x2860508076814b 0x1da091c12300ed 0x2ec03b40b98172 0x2de05b80768177) (w 0x1da075c0eb00ed 0x46403b411d823a 0x1de05f80768233 0x242405fc28d024d)) (q (w 0x36614180d8824f 0x13f2147c2830a35 0xa3436e44fd823a 0x152e15685548a37) (w 0x4fa1abc0cd06ad 0x17541a9413f82ce 0x6c602a81b086a7 0x31822aac165171d))) (q (q (w 0x1d22d7c52d0a5e 0x4cc0e5863f045e 0x126a03ac2691396 0x4ce29d85390332) (w 0x260a0e5c2ff011d 0x220a24dc50301ca 0x15c401345b193b2 0xa2429384888ae3)) (q (w 0x10c503856507ce 0x12dc404452792f6 0x28f40e280068b6f 0x17ec44145b995c6) (w 0x72409382c88b83 0x173626689d88b93 0x27621e2c59f0789 0x186444145cf8996)))) (q (q (q (w 0x14ac2b345d18b9e 0x17862e888788ba7 0x16c61df86150b61 0x17062e084cd10ed) (w 0x7da2d8c6150b62 0x15942ae41f787ce 0x145e28b80768abb 0x220a2f5c43b0795)) (q (w 0x300c2fac5cd0c2a 0x20dc439463d8c52 0x18a42fac8790bea 0x18f42d883750ca3) (w 0x7bc2e9894a8c7b 0x19441f382890086 0x18f431385b10c52 0x12842f041ef8bee))) (q (q (w 0x18f440481ef10ea 0x17442b285f483df 0xa4a0f7c5b103de 0x59c1f38a850086) (w 0x15a41ec42898aca 0x8bc0d0853e8527 0x6a4154453f8caa 0x31bc0ae80148b63)) (q (w 0x17440ae80128ba3 0xd8c1b2800c8ba3 0x394070840686c7 0x32070c48f0912) (w 0x157a203c4ff0a06 0x260407582bf0a5a 0xf7c1e38a9a857f 0x178605d81068ba7))))) (q (q (q (q (w 0x2bba2fac2f71209 0xf7c138463d8a06 0x24c3548b8484e3 0x6fc5eb8b228ca3) (w 0x9cc03e804115e6 0x198e29680ea837f 0xd42337c52b00e1 0x14ac61b43518b46)) (q (w 0x1a0e28d85b88d03 0x17f4424807b03dd 0xfe4226407b8bf6 0x96c2fb85750c3a) (w 0x201442180d3108e 0x20f44108319109a 0x31fc30a885481a7 0x96e2fb856b10a2))) (q (q (w 0x213418c884101a6 0x2082069c821107a 0xc6441e884104b6 0x12bc421425b909a) (w 0x34c422880504b6 0x187c25a884a81a7 0x96e40287731086 0x34c12d807b10a9)) (q (w 0x12e4421407b8632 0x201425b884b03ee 0x2124423807b10a6 0x21543ce884081a7) (w 0x96e41e8805019a 0x96c35987371589 0x2104410884901a6 0x34e592807b10a6)))) (q (q (q (w 0x34c12dc619199d 0x214a069c07b10a6 0x29ba12dc07b04b6 0x34c426825b0a1a) (w 0x20f4410807b10a6 0x2afc27f800c80f7 0x34e073863d147a 0x33fa12dc5691375)) (q (w 0x11542c6431986c6 0x89462189b1172a 0x39c51c892908ea 0x79c3ee42258516) (w 0x23920f3c7331242 0xe642da43098612 0xcec5b54399861e 0xf4c05d810287f3))) (q (q (w 0x14b42978076889b 0x12be03b82a488eb 0x32286c1630e19 0x15ae198836b06d2) (w 0x161c2c584570845 0x16d651081ee88af 0x22a431480c911b9 0x17de3148bf88193)) (q (w 0x123c0b2826503a5 0x30dc07e83ed0912 0x7c41fc41d38a56 0xb3c0cf81d303de) (w 0x9c14f885510da 0x225c31388ef04d2 0x297a1fcc83b0c56 0x6dc167819f02c6))))))) (q (q (q (q (q (q (w 0x9a41fc88e5059f 0x189c31588ef112e 0x22e414f88551076 0x21b402380c90bee) (w 0x2adc3198574853f 0x8b45098a3d0f42 0x22e414f816714ca 0x11c31480c90bee)) (q (w 0x18a446e88a9192e 0xc3c48283be8193 0x8b401a85b4845b 0x189c39f88ee845b) (w 0x7c435686c3053f 0x8b440f803507e2 0x18a446e883b0ae2 0x1d2116c62b112e))) (q (q (w 0xc3c5db80ef03ea 0xa7c40f40ef85aa 0x151c501844701de 0x25bc49086c3033a) (w 0xb5435786ad144a 0x21b41f881f1036e 0x225c1168283050a 0x1dfc3df88e50c56)) (q (w 0x18a446e883b0ffe 0xff423340ef8192 0x67607786290192 0x6741fe86270a4d) (w 0x50a077c0c901de 0x18a45e5419d87c2 0x1dac64281ee83e3 0x12444c3832b02c2)))) (q (q (q (w 0x2bc456180e50d12 0xc342df8c250366 0xf9c144898f0ab6 0x15940cf862903e2) (w 0x18ac44b82e10192 0x23bc07788551076 0x1e4a0f8c0270a56 0xc32116ca71056e)) (q (w 0x7bc07e814307c2 0x1dcc2f7822d0a42 0x18a4013852b03e2 0x7c6064856501de) (w 0x7c2116c1430bdd 0x18ac44b41f18c4e 0x11e4279428985c2 0x6dc0ef8689053f))) (q (q (w 0x21540cf886d1916 0x2f2a15bc83b04d2 0x225c15b8303044a 0x28846138a5d0c56) (w 0x189c47780270512 0x20ec07788550192 0x18a446e88b911ca 0x207a064c1f1077e)) (q (w 0x14cc637873f089a 0x1c419b834506d6 0x1ee426d821d0cba 0xf40f7886d0516) (w 0x2b0c0f2876b036e 0x237434786a70c9a 0x9a4170819f0c52 0x18ac44b802711de))))) (q (q (q (q (w 0x21540f888e50192 0x11fa01ec83b01de 0x1c419b8533013e 0x27e145821d0f72) (w 0x79607786290a41 0x21b204fc09f09b5 0x7940f7809f059e 0xf4384853d076e)) (q (w 0x67c477802704d2 0x239441d80ef10aa 0x18ac44b80c903e2 0xfec081403d8c4e) (w 0x3be35f87f48193 0x79600b853308ad 0xb0a0f8c0bb08fd 0xd0a144cc7d18e6))) (q (q (w 0x196435d86530e3a 0x67c173805d04d6 0x5a6369816880bb 0x11fa15bc143066d) (w 0x28e2186c3c71596 0x7561418ae303aa 0x117a187cc6f0925 0x237401e88b9089e)) (q (w 0xcac022803c8657 0xcac238803c8657 0x14ac4eb403d8c52 0xb6e14382da8657) (w 0x2e4006841d0b09 0x14ac2a881cf03a2 0x157c5c782c4839f 0x3143e141d18a56)))) (q (q (q (w 0x129424c83f98fbe 0x12242aa848e87f7 0x1f8c226c3ed0abe 0x14ac483828707f6) (w 0x78c0d981db0d42 0x1132227c089010a 0xf1c23f444d8a56 0x12643ed87df08bf)) (q (w 0xa1c22687e30946 0x78c0d9844f120e 0x76c04480850d42 0x11362f9873312de) (w 0x1f5c0e9876b0fa5 0x1f0c3f1862b02ce 0x76c3f584b5093a 0x1a8434489870c52))) (q (q (w 0x1fec2b287db0f96 0x1f0a0e9c1db089a 0x129c25a87df0732 0x74c31586290fd6) (w 0x1fec2b287db008e 0x1f8a0e9c1db089a 0x12543ef444f9842 0x18ac3eb44678fc6)) (q (w 0x74c170c2e108e3 0x11c616a847088f3 0x1f0c1cc816708cd 0x1fac31587d705d6) (w 0x11e43e584710f9e 0x74c0ed8565008e 0x7442a78586808f 0xa8c2348443039e)))))) (q (q (q (q (q (w 0x1f3c3e582f30506 0xb7417387d70f86 0x14ac0ed82ed05e2 0x11a0e7c1d30596) (w 0x11e0e787fb0c52 0xb9c0e7c64914c5 0x6cc0f541d18ff6 0x17cc399896f03c6)) (q (w 0xbb40238089010a 0x189c3fd862f0fae 0x2a3c4b481e283a7 0x1f3c56487ca8733) (w 0x14ac22682dd05ce 0x16143a7842c889b 0x1f4c2cb80390aae 0x261c391876b151e))) (q (q (w 0x1f2c35086890d16 0x74c3fb852b03b6 0x11343fd862b0fae 0x2a442bc442d808e) (w 0xf427483490a46 0x1f4c043808b0c2a 0x28941cc4467806a 0x21436186c50d16)) (q (w 0xe66023852b0112 0xe3c1a484670541 0x18a43e987eb0732 0x224043842d006a) (w 0x18ac3eb81d30fee 0x1fec4d3844d0ff6 0x91a023c047089a 0xb9c0e9c5f312a2)))) (q (q (q (w 0x1f6c22787c28543 0x12cc25b849f0fbe 0xe663f583498952 0xfe625684b907f1) (w 0x1fac0fb85ff0fcd 0x1f8c06287df0952 0x10b61fc87db07f6 0x1f0c07b80d1128d)) (q (w 0x17cc39a8677085a 0xfec3f183f90fb6 0x21404382a90152 0x124034804706fa) (w 0x12c036804d00d6 0x1f8c4d987da81ef 0xd243f583fb07f2 0x1f5c3e182a707f7))) (q (q (w 0xb7417682f10f9e 0x3de07b82a78596 0x11c07b80270ff5 0x10b6023802681ef) (w 0x3dc0e8c7cb03a2 0x11362fc87fe81ef 0x1f5c3e183fb05e5 0xb7417682f10f9e)) (q (w 0x1fec07b819703a6 0xa843e541d3885a 0x1fec07b819703a6 0xa0c3e740f7885a) (w 0x74e17382dd0f96 0x3dc02382850acd 0x17ec3ff404783a2 0x7460db87ce81ef))))) (q (q (q (q (w 0x1f4a150c5fb0fcd 0x10b601a83fb8bfa 0x10b43e582e10d41 0x2a3c391868b03b6) (w 0x1dc431387f70b3e 0x1b4024804d008e 0xb86034806b0096 0xb84216c6150ffd)) (q (w 0x113e25587de85c3 0xb843fd82ed039d 0xa8c17b859488cf 0xa0c17087fb08d3) (w 0xbb412381970fd6 0x11c63e582e10ff6 0x1fec4b787331589 0x11c40e8447985c2))) (q (q (w 0xbb4233847903c6 0x11c3b88089010a 0x12c0368049009a 0xb843fd806900d6) (w 0x74430d87d683a3 0x7463ff86190ffe 0x119e3fb86170ffd 0x73e17081cf0ff5)) (q (w 0xa0c123819708d1 0x1fec0f181b70f9e 0x1dc4044808505c2 0x1b4024804d008e) (w 0x1f2c034806b0096 0xb843fd8649039e 0x21431687ea810b 0x73e4ab8a8e810b)))) (q (q (q (w 0x1fec3fb81e38b3e 0x134023877105c2 0x1ac025806d0092 0x21604281d100d2) (w 0x2b8c0ea8185054d 0x74c165804703b6 0xb743e782e70f96 0x1fec04282f10f86)) (q (w 0x17d43ef404785c2 0x1f0c02387e30932 0xb7417887cb0f9e 0x1fec04281d305ce) (w 0x704625404785c2 0x19c630808584ea 0x312a0e8c3c9078e 0x134c03341d384ea))) (q (q (w 0x75663081c103a6 0x2ce418c846d0849 0x1f3c0e8c1d103aa 0x1f2c08582d30186) (w 0x6c0208179142e 0x128c3e187df0fb6 0x11c3e384a50932 0x2bf43e5410b8596)) (q (w 0x13fc174802b06c6 0x18f448584890f86 0x17c402387c707be 0xb6a015c10b0fc6) (w 0x12c43e587df09a6 0x75602387c705d2 0x7543e18041148d 0x1f8c02387c70056)))))))) (q (q (q (q (q (q (w 0x6c3e1402b8216 0x1f3c16982df0f96 0xae02387c70056 0xfe426b84d30829) (w 0x34c3e782d30f96 0x12e425687c30fbe 0x42c3f1802b0fb6 0xae16580470f8e)) (q (w 0x42e56f81ab1671 0x1f8c24c81d58fbe 0x1f3c3e582830d06 0xbbc16c82e50f86) (w 0x11c3e3802b0fae 0xfec3ff402b8596 0x91e015839883b7 0x1782153c49f0fc5))) (q (q (w 0x146c485804107be 0x1f8c3ed87df01ce 0x1f3c24f84b30952 0x1f2c17482d30f86) (w 0xb2c02387c7048e 0x1f6a123c02b0fd6 0x12cc3f1808f811e 0xb643e187cf093e)) (q (w 0x1fac12387d705de 0x11c3e382cb0056 0xd24259808e8057 0x1f1c17a86830fd6) (w 0x7543f5408f808e 0x23c3f1849f0932 0x23e14180470f8e 0x1fac0eac4d50fbd)))) (q (q (q (w 0x23c3e184b70962 0x28f422c8362811f 0x91e0738b4b091e 0x1f1c24f87e30b2a) (w 0xd9c0ed42db808e 0x1c60341db86b6 0xb0456b80ed038a 0xb0e02387c70586)) (q (w 0x285c38880c303a1 0x1f7c3ed81790082 0x129424c84a30f86 0x1fac0ed82c30fc6) (w 0x11c3e382fb05b6 0x5e467f8b3883a3 0x129424c87c30fbe 0x5e602387c705f6))) (q (q (w 0x28f417e8abf000d 0x1e84186400781ce 0x12e43ef87db078e 0x1f8a0edc7c30962) (w 0x11c3e38179000e 0x23c05f81db051a 0x128c06987e2800f 0x1c15e8a170fb6)) (q (w 0x2fc0ed80470f8e 0x13243ed4007811e 0x1fac24f84b30fc6 0x2fc04781db000e) (w 0x72c3f1400783a2 0x12cc24f87c30fb6 0x11c3e387eb096e 0x140407b4007800e))))) (q (q (q (q (w 0x1c54a87e7147a 0x34e26a8006811f 0x23c3e184b103a9 0xac2f94007800e) (w 0x126406987de811f 0x17ca003c0070fc6 0x15e2069c59f12b2 0x78a0bccc1312fa)) (q (w 0xc4457941d18056 0x1f3c015817883ab 0x76e3eb8179800e 0x186c3fb81d10ffd) (w 0x9e40ea41e38c5e 0x87426d8ccc83ab 0x165c2cc87f303da 0x1ccc3e98a250bc6))) (q (q (w 0x5e42f98345068e 0x1f3c01580890116 0xa363fb87d7000e 0xaf61a786190ffd) (w 0xa3400387cf02f2 0xb6e31682c38fae 0x1c3e7834f02f1 0x97c185809085c3)) (q (w 0x19440df82730b76 0x1f0c3f180410ba6 0x12a43ef84b7093e 0x1cdc326838f068a) (w 0x15b40158089010e 0x1ffc02387c70586 0x1f5c16d87eb05c2 0x1132047c08f03c6)))) (q (q (q (w 0x15a40f5837d0c42 0x11c3e3808f0fde 0x134035804900d2 0x2dd2048c04b00da) (w 0x17cc1be87330b1e 0x22c02585590a56 0x1ac034804d0092 0x15a4015808900da)) (q (w 0x11c3e3808f0fde 0x73e01581ce837f 0x2443fb81bf0b2e 0x1ffc27e83fa8123) (w 0x1fdc10a85b3062a 0x14bc2968597039e 0x1f8c4a58b7b07ce 0x1fbc04887eb093e))) (q (q (w 0x23e02387c7011e 0x24604784b30fb5 0x6fe04784a30fb5 0x224043834f071d) (w 0x78e00387cf0056 0x1ffa0f5c4f90541 0x18dc3eb834f0c42 0x1c15e87ce84bf)) (q (w 0x189406987fe84e7 0x97c3fb82730fae 0x1f3c01580890116 0x1dc404887eb000e) (w 0x12c0368049009a 0x1fda045c06900d6 0x18943ff81d10c6e 0x1343b880910fd6)))))) (q (q (q (q (q (w 0x1ac025806d0092 0x22e04581db00d2 0x25ac24681eb0ffd 0xe3c36186ad142a) (w 0x1f3c0158089010e 0xae45ce40d3800e 0xd1c3ff87d30a02 0x1c3e780d3069e)) (q (w 0x6fc04887eb0fc6 0x12e43e1408b8116 0x23c3ed87d70116 0x23e29781f08117) (w 0x2443f586310115 0x186c30c828c8117 0x22c0d989930ffe 0xa9c3f540918baa))) (q (q (w 0x22c309861916e6 0x1c3e7802b141a 0x11c3e381c70366 0x26ac04540d38116) (w 0x182401580070f9e 0x2443f780d30ffe 0x1ccc49081cf0b2e 0xac2f9872b1246)) (q (w 0x5cc58e81688123 0x2e240a1811906be 0x1fac24f87e30b56 0x71c01c80670c6e) (w 0x16b4295808b0386 0x158c13c8219148a 0x1ffa08cc0470f8e 0x4643e98ae70c46)))) (q (q (q (w 0x6cc00387cf0056 0x34c3ff41198116 0x16b408c87d703c6 0x1cdc326872b1246) (w 0x2443fb802b0be6 0x1f4c1a281ec81a7 0x248c3e787f502f2 0x1c66485f30e56)) (q (w 0x34c3b8893f0b2e 0x124015808b0366 0x134034806b00da 0x18bc3fb40078096) (w 0x1e00387d70122 0xdf42fc809108cd 0x1ac0368049000e 0x1e025804d00d2))) (q (q (w 0xae003842d0ff5 0x1144a380250fd5 0xac43f180d10c52 0xe3c36186ad0f3a) (w 0x1f0c3eb87cf069e 0xb2c18b83130602 0x1c3fd8089010e 0x9601580470f8e)) (q (w 0x940238ab90f8d 0x1fea012c0070ff6 0x1f1a015c0070c52 0x1c3fd8047126a) (w 0x12425387da8093 0x11401587eb0fbe 0x1c3fd80470f8e 0x113c31487ea8057))))) (q (q (q (q (w 0xac18b87c3008a 0x1c3fd80470f8e 0x1f9c30f80f68057 0x1c3fd8025077e) (w 0x9424a87ea804b 0x9601587df0fc6 0x3dc00386150ff5 0x1c26687e6800f)) (q (w 0x24c5ce4007804a 0x5d458d85e8804b 0x233c31388d08057 0x1fc2b5837e808f) (w 0x1ee408e404980fa 0x12e1b88333123e 0x2e0c57b85af0549 0xa0c0e48b8b05ea))) (q (q (w 0x1a63158796809b 0x1212035c6290f55 0x1eac276802f0066 0x1522036c0cd0f7e) (w 0x1eda043c0310066 0x1ba449080870c4e 0x18a406687bf00da 0x404266879e80db)) (q (w 0x1b603687bb0902 0x121427a86190f7d 0x1eac66287130cce 0x1e9c0178033093e) (w 0x187c3d5408780da 0x22627a84e5007a 0x1eec0448a2b0909 0xc40178033010e)))) (q (q (w 0x1e52036c06d0f4e 0x1efc01a80878bfa 0x1e6a044c78d0c2a 0xc043cf8935094e) (w 0x2b743c48791008a 0x1acc3cb87ab1772 0x1c5431586290d1e 0x22431387b71326)) (w 0xc401686150f7e 0x44c06d0f46 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51176981748309780735517639422895063044),(2,14647012050793696116740),(3,17),(4,7121298996997744017558),(5,819750800968704165),(6,13825851550),(7,1053952271551668296),(8,72544109475056877282312328),(9,981874339568910491),(10,981891931754954907),(12,959369537115168917),(13,905329640121639065),(14,145140366901257),(16,25692219556204164505796614),(18,1148544913002315929),(19,2040042),(20,886461786363329514319882158127),(21,60755680641623363023003801),(26,16711639221),(27,8523418185284447543449),(28,1071985919098577069),(29,93095331755526077289029685),(30,17047691390),(31,12396644407632502292552),(33,11275534473),(34,136903627808937),(35,119854821408858),(36,9371810783389191323807),(37,1148547110146556063),(38,1044962119425368233),(43,15089778950057228369924),(44,1148531167496429742),(45,3449189),(46,266417865569217863180886218741043876209406529759215620),(47,170436516577287),(48,8781690621113876734121),(51,13691617436),(52,16710631431),(53,16710893575),(54,6912925703),(55,14942214005766452543494),(56,15168135351),(57,1148520721598955670),(58,2256072898905785700608135625170750344762764851147006066692),(59,959373385405841557),(60,115461271192207011437330494),(61,7084369478403971285044),(65,594269254085536595229594140808),(66,58337460022478833701904520),(67,12483289095),(68,16710950919),(70,12349513891),(71,8523418196280369234073),(73,140202699579566),(74,13020446739),(77,1878015339741216787),(78,1117019715409453208),(79,1058463023575294135),(80,106664641708181),(81,136354475966616),(82,106664641708183),(83,7158138430403755819156),(90,14647093112288856678418),(91,873787398689071253),(92,873797844385079445),(93,959373384130699413),(94,1144028117692047542),(95,13020618931),(100,60755865127073550221623444),(101,77077581330124838779936937),(102,2089179),(103,909835989534924979),(107,128657222787158),(108,968378385771700377),(109,10256777031044749778962),(110,596757225156414555084433989785),(111,810740300024061992),(112,1044962121572991129),(116,8043645207329901330495),(117,968380584794800279),(119,11843102461736662786086),(120,954869236425367636),(121,38552297629426327288967101697735540889),(126,15772115107),(128,117655865040903),(133,8301994199407677218969),(134,2679077),(139,14499438098204019703812),(142,873801142920011931),(143,4464607518426269229111),(145,986394983572717723),(146,11437445232199427612719),(147,1040442027123564713),(149,8043699248328822980763),(153,65305546098163960627262069445190795268),(155,15827576648814569930772),(156,128654135779368),(157,981887535252062372),(159,5050874653434450910525082240876697),(161,13020651699),(164,1396146674501689375),(171,896282853212880934),(177,1878118146293276713),(179,1121523315238166681),(187,15034171488),(189,123156108107928),(190,1008911880453079196),(191,14362001467),(193,1342130966160039973),(197,819750801170038951),(198,819753550150434983),(201,102816284008602),(202,71032730672951778725888163),(205,767592345856569750032133455968),(206,1040442028197372083),(209,10773132750418941878306),(214,94569275629730),(215,98967322140834),(216,7464808181607998797261232524099588),(218,12027664488512367419461),(221,77077839584549566758142111),(222,10847144907794660253730),(229,67707778903700019390783641),(230,9408879931715770310831),(233,58337459977440638203617416),(234,8892235973167320187033),(235,959372835784401049),(236,17047437498),(238,102266796236854),(242,1058465772891095203),(243,933483565266195341788210069574),(244,1044962122244219075),(246,1071985916682657962),(247,16711630906),(248,959374485789884569),(249,119859250716762),(250,1612350795918270511),(251,1040455223679312073),(252,122610245099694),(253,29231292870764793461557929665854694666255722397700),(255,7084306412612870471737),(256,9150269673678358126647),(258,8671010170416655884454),(263,33249260361445702042460196),(265,544968544019193876),(266,132507192058014),(271,1117024664688517339),(274,4766935774263393062232304699900057),(275,1058456975925788847),(278,15168192699),(279,14315182367881767813124),(281,1603450795893104685),(286,123159531028601),(287,1148547113099509926),(288,1396146674501820463),(289,544968543952085028),(290,1148548761762881719),(291,7932969247040450404505),(292,1396176911138742319),(294,1144024264971591777),(295,105015105921188),(296,1080995314088116392),(300,4686017990756586233911),(301,69822882502625414641688712),(306,129208119943343),(307,18776927656597554358921924727409786884),(309,14942204997467551956996),(312,8560257641233065255107),(317,69823546725029154662031513),(318,1080969476504428716),(319,1080969475564880040),(320,1080987069898670284),(323,13020602547),(324,69823066997088299727077529),(327,100617461932185),(329,1117020815391006889),(330,1058453127299514548),(335,15384967401379606208553),(346,1148545463832142019),(347,106665178644634),(351,71939609631215274062962839),(355,8265123238054689390756),(359,7858776876402015076393),(363,954863184681639990),(377,106115154485396),(380,1144031967324389497),(388,9371999958209550753903),(391,8191322751511597170843),(397,614082641869812574307917037732),(400,9150395774467387613225),(401,139654084378736),(402,4464575975086600151078),(404,9372026984762365821119),(405,1085496718316462281),(406,1049465722005807257),(407,8191322751508845600905),(421,1008922876978339894),(424,118478899786350502980222982),(425,628944270603760671259657904183),(426,118477608298068373619736582),(427,77077691938533336736612531),(428,1148536115768615086),(432,7527100343922682306716),(433,113262651236535),(439,140201558532283),(442,1121523315238314137),(443,927847638929727662),(444,959367338091905177),(445,1076489519061647518),(458,96717644530288698296016921),(461,1071985919434211494),(464,129205166956698),(465,1486240109874995269),(467,102815948365978),(473,106115422937242),(474,17047568602),(481,11953868503918762827842),(482,63476924878059469701095522684021178423),(485,112163609419970),(486,70125519893996631152443586),(487,869297544366473375),(489,123158188531870),(491,116560715538516),(492,136355080093915),(493,12027664488512367419458),(501,136903896236219),(504,767599599632848366691696312446),(505,9187460434592535363656),(507,1878047777616207908),(510,1121523314298626201),(511,13872906412115916431444),(515,123710025162926),(519,140203706269759),(525,878301993499820183),(533,1148549312391405783),(535,15495751454661412470852),(536,981894676439842901),(537,119860593516741),(539,136904701190297),(544,1657386792527847503),(545,11476992165),(546,14462675234789779685392),(548,8523265061247782371497),(555,8670987648019734216874),(559,117111478837396),(569,819753549076562071),(570,1040456322788008085),(579,4543787171709938314539215428436104),(581,129207784562858),(587,102816485294234),(589,8523409190180961378457),(599,7859186774895196782754),(609,13578415989046484197455),(620,1843372),(621,1745068),(633,1878036782298505236),(635,58337459977440638203625608),(637,132507192090782),(638,873802793865199775),(643,70126220802706440843501704),(645,4868352778576129051264676372455560),(646,1616909367905787945),(649,7010586999661312336025),(650,7822248249102035017880),(651,1058463023441027221),(653,7932928714643200041113),(655,8670987648019264397485),(656,1144037462735388731),(660,7416415369282519769238),(671,7870456373679777930733653311225860),(674,70125113998057619821199513),(677,140203236450487),(678,554661822215578232517721006216),(681,842272647731691668),(686,1121523315976626377),(691,1917114),(695,8043645209528924586047),(702,119859251167286),(703,96717644530288698296041501),(704,1071985917487964323),(713,14362820694),(717,7121298993149453263001),(722,968380035307593881),(723,8523413693780588830883),(724,140203773485214),(728,815249400700100756),(731,837753101695590458),(732,68010010277532835138257049),(736,139652272439354),(740,8523301090044801261718),(741,112161730027669),(742,14295711871),(743,15101018239),(744,119857237680279),(745,70125630596977421876273305),(752,64382458059931005006037128),(755,1148520721263485101),(757,13423386818),(762,959367338092019865),(770,1769983929903431738),(775,122608097353887),(794,554663031731783739946193559688),(797,14351864145614343290884),(799,14351918195407746891782),(800,11437445230550160171049),(801,14794631044877875544068),(802,206716306726965),(803,819754098429468729),(805,3514709),(806,3547457),(807,1116998272919437369),(808,1148536115969769625),(809,3252489),(810,14315015698961427202052),(811,14499483139698522718212),(812,14610163604140780027908),(813,14794640053176776130566),(814,1058450378587521197),(815,1751969531393949754),(816,128657088569428),(817,8523418197379008184471),(818,14610172612439680614406),(819,3514711),(820,3383643),(821,1878118146360385572),(822,3416379),(823,129208119943351),(824,3186967),(825,3252503),(828,3186971),(831,3416411),(832,1058472920455069883),(833,68010010282037535082619033),(835,2548009),(837,3449129),(840,3186987),(841,3219755),(844,1058450378587521199),(846,31132422646974139901181972),(847,25301393476),(849,13624737989),(852,122060220784841),(854,3449143),(858,3219787),(859,255036201971791824994812690438),(868,20871847992),(871,116560313409685),(873,122608097312927),(874,14462634706242028232770),(875,3252551),(877,3187019),(879,7416352313939464470676),(882,3416405),(883,824258248953872534),(887,107603032030833776471711840),(888,96725429056287803458363437),(892,3514721),(896,3416427),(898,1058470170803527853),(904,7416419872882147139732),(909,999917327796682905),(919,2089281327771555914135819929124868),(920,11437274093764252966934),(924,819747499278868537),(929,3383679),(930,1116998264529788969),(934,122608097247391),(935,1794220),(936,1053965472335077482),(937,8855495625552864878796),(941,66527701696548),(943,66527701671977),(956,11437274093764252966950),(958,544997684500004920),(960,23891640325),(965,1117015867252965428),(967,136354475983000),(976,14295793821),(984,7859249834636969795720),(986,136354475868312),(988,15772180658),(990,959369537316626585),(994,117110136447129),(998,544969643530838054),(1000,129206173786275),(1008,9371954918371161129135),(1012,981897980142665818),(1018,11437274092115052650534),(1024,1044962120432017571),(1139,1008916280177008698),(1145,136354475983060),(1146,123159665344633),(1149,123159665246329),(1151,864791195288543289),(1152,1116998272918429749),(1153,117111143178393),(1155,15772475570),(1157,118210789040281),(1160,15033172059),(1162,14462598659850004201478),(1163,12986944728737795022873),(1165,127008492937417),(1166,104466155479194),(1167,129205368479907),(1168,3481959),(1169,3383607),(1170,3088695),(1171,1697891148137685030),(1173,1724175665335251888982071854546948),(1174,139650191024182),(1175,129207314702506),(1179,2941239),(1180,1148539963320975535),(1182,130857655820451),(1183,544996034964029478),(1184,14295793685),(1186,70126184003807081819349128),(1187,127008023060630),(1189,8523413693780588830886),(1193,25300598820),(1199,2924853),(1201,14429634631),(1203,544966344794472468),(1206,11437841548966569091094),(1207,3481897),(1208,544996034964021289),(1209,124808261599429),(1210,129207784693967),(1211,1058450378587480218),(1212,9371950397727291392174),(1215,544992184458739750),(1218,3416421),(1219,3416373),(1221,123159530381337),(1222,8523251547150365376681),(1225,1612358493171146790),(1230,2292152470062705267505270049783812),(1232,7121298997547902509216),(1234,1044957722989633672),(1236,1058442681066528931),(1238,1071983720075411495),(1239,129208119943349),(1240,999917328669417622),(1246,1148547111153164461),(1247,1144037465285902431),(1249,8781690634857973596329),(1250,8670987641972017627331),(1251,11363739320698083385380),(1252,11806208973589176557600),(1253,96717644530285399425548319),(1255,195720318197837),(1257,11437274092115052650518),(1260,14631256191),(1262,196828622020711),(1263,13577312605488443564073),(1264,819754099503210553),(1265,1693453527530406009),(1266,1387139475112796180),(1267,7674750865951757115463),(1268,89464679908407982143356936),(1269,195726290624553),(1270,8560311681679344820360),(1272,1612349146650828835),(1275,881445952104505549421138804742),(1278,3449191),(1281,1612349146650828841),(1284,864790095776915513),(1285,11437553318590484504614),(1287,1035952723227951303),(1292,1603343596931948585),(1297,104466155479210),(1298,3481969),(1300,122060220735683),(1305,96718234826099056934559785),(1310,122060220588185),(1311,13134590733973505613865),(1312,1878118146360385577),(1316,1657386792662081613),(1318,11363577191111296720925),(1324,1040449724912951449),(1330,136904768413849),(1331,7527140876319328665753),(1333,8855473099851636269140),(1334,1144050659828088958),(1335,544992183921860649),(1338,1333096279584350215),(1341,15772082339),(1342,680110068347633719),(1345,72544109475046431921832072),(1347,67706930276892741375017096),(1348,10256777031044749778965),(1350,1144037464882528377),(1357,8560194582591139291289),(1358,7890624882221308542132586534797318),(1360,100065961246871),(1361,1148544913002586302),(1362,869297544567750809),(1363,15033426016),(1364,140200283398314),(1365,1008923976691802293),(1369,139653681234011),(1370,195720653479981),(1371,1008928924963709084),(1374,67706930276891641863372936),(1377,89464679908407982143356964),(1378,206716306726953),(1379,94569275646117),(1384,9372022455321329320094),(1387,855785096552456355),(1388,959366238378950809),(1390,11437553318590417379366),(1394,11363487116369903132708),(1398,1044948926493917320),(1403,574474002033287802400930152614),(1408,131956429430987),(1411,631421964218832994419017760942),(1413,116558635663509),(1416,11437274092114985525270),(1421,873787398823288983),(1422,968380583385489559),(1423,128654940790836),(1427,1148544913472209071),(1429,119860459299015),(1430,981868288160776277),(1431,981902373021237333),(1440,1148541614467539127),(1446,554657892357997149697965473940),(1449,128657222492246),(1452,117660227166294),(1453,1071985917756203166),(1454,828761849185247395),(1455,1053959968133062742),(1457,864791194214801465),(1460,878304194133917875),(1462,8523224525002509721750),(1463,15384967401379002228772),(1467,1148549312122437783),(1468,9408879910273146044591),(1471,1148547112495603902),(1472,1148544913002537134),(1479,1076489519061254295),(1484,8781690634858913095846),(1490,9408663729243554046105),(1491,7010587002960048496790),(1494,9408897951063156121801),(1496,1148547113099706558),(1497,102816485245076),(1501,117659959255191),(1504,107602220121856116385284149),(1508,869289847248199844),(1515,968380583385440407),(1516,959372835650158745),(1518,106115154485412),(1519,999917328266616994),(1522,136354475983048),(1523,13577312605488510672943),(1524,129207784431791),(1525,13873095563299326509177),(1526,13872915419314231648342),(1527,131957099847792),(1529,136902687924377),(1538,815249400431583380),(1541,9371765743541136859193),(1544,139654621249656),(1545,206716306726967),(1546,954862088324022309),(1552,7933059328929609195673),(1561,14698455234),(1569,927846539149631651),(1570,869293145984409763),(1578,129207784521903),(1580,128655075303478),(1581,614076294640320210780992766100),(1587,9371810779537410564153),(1591,106663500800151),(1597,124806113853605),(1599,4685981958109330333737),(1600,76775645041156704616169674),(1601,959372836052836505),(1605,628928552723350185825186381882),(1608,1040455773703495846),(1612,1040455772025512107),(1615,136354476024022),(1618,1053965471529771114),(1619,855786745685713044),(1624,6863008542919232012345),(1625,810731503931039785),(1626,7822239241349198676025),(1627,7379517383580169338937),(1629,873798943896707223),(1630,116560715833428),(1631,756688308402659385),(1635,1058458075168858268),(1636,126456052408487),(1637,123153826127957),(1639,1008905282779029556),(1640,102265856712744),(1644,855786745484402861),(1648,1144037459111125017),(1649,1144024264971591765),(1650,1143997876692525153),(1651,999917328266600627),(1652,11437526295343385714710),(1653,55617229322867031479206024),(1656,594278926303858354391889772680),(1658,1008922877246775354),(1660,1008922877649428544),(1663,7121298997547768291488),(1665,860288694569083016),(1669,100617462063273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2172469 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc401982e512fd 0x25fa045c0890f76 0x2243dd80310066 0x91c1ef80be8123) (w 0x12cc3cd80d39216 0x1b43d186310f56 0x1e443c480890f76 0xba416982e70f0a)) (q (w 0x1eec04587970122 0x12a43cf408b8112 0x1e2434187c50f56 0xb2c17782ed0f0a) (w 0x1eec018803312fe 0x1e5c045878d0112 0x1e42048c06d0f46 0xcc3cb8091064a))) (q (q (w 0x24604487bb0062 0x12cc3cd40f78c62 0x1e7c3c28c210233 0x3dc3d584a9096e) (w 0x2243dd806d0f46 0x1b6048808b0f1a 0x1e52044c2ff0a35 0xbc159408b8c06)) (q (w 0x1eac25a87848123 0x14ac2ae879b0c52 0x3de03687af004e 0xb544f486870565) (w 0x59c21b87910f12 0x18ac3db879701ee 0xc4016802f0c4e 0x1e9a07bc06d0f5e)))) (q (q (q (w 0x127403541698bf6 0x1eaa035c0f70f46 0x29943c286290942 0x1e6c2b280f70f46) (w 0x5ce03687af00d6 0x18543df84ed0909 0xb3415986b10cce 0x12843c283fd0f1a)) (q (w 0x5cc3c886290f56 0x1ebc018802f0066 0x1e6c07b87a300da 0x1eea019c06900d6) (w 0x1a63cf80330932 0x1ae2b483e701c1 0x140448d84ad0f35 0xcc3dd806d0f5e))) (q (q (w 0x1a603487a30f3e 0x1b43d785690231 0x1eea070c0330f76 0x1eac3cf80330952) (w 0x248c048406980d2 0x5a2048c0310e56 0x85415f84930a0a 0x344f483ef0f6e)) (q (w 0xd6c1b4836b0f2e 0x1b43d78031005a 0x3dc06c809c81ef 0x1efc019806d0f5e) (w 0x1e44399896f00d2 0x1a43df80870122 0x24453a878c8123 0x1eec2f9873312de))))) (q (q (q (q (w 0x9ec0b440918066 0x1e443c2878d0f2e 0xb7417882e705da 0x1eec03687af0122) (w 0x40403487bf0066 0x1a63cf80330f76 0x12b43cd806b0201 0xcc3dd806d0f5e)) (q (w 0x1a603487890f3e 0x1e12048c8010cc5 0x1eec3cf80690962 0x2444a540698066) (w 0x15a40e4894707ce 0x1eca048c06d0f5e 0x7242ad852b0bf2 0x27603687af0ad2))) (q (q (w 0x2db417f84a50f09 0x1ebc09380330f76 0x3de04887a300da 0x1e8c01984a50f75) (w 0x32ec2978af68203 0x4043c282ff0512 0x2741f283e101ee 0x7242b481270122)) (q (w 0x1e8a048c06d0f5e 0xcc3dd80e70946 0x27425c8784813b 0xcc3dd80910f36) (w 0x3de25c879a813b 0x24601987bb0122 0xbfc5b6828b010d 0x1ebc04e80910f0a)))) (q (q (q (w 0x65c1bc408780da 0x25bc53a81e10f1a 0xc401685f30e66 0xb603480330f76) (w 0x1e2417684a50f0a 0x24601987bb010e 0x21c3c482ed0059 0x1e1204ec0330f76)) (q (w 0x1eec04e8119896e 0xb43c4409d8066 0x1ebc0fb816882e7 0x5cc3c280f700da) (w 0x2443d1809d0f56 0x1eec043878905da 0x2d0404540878066 0x21c3df80cd0f4e))) (q (q (w 0x28f40e680248117 0x1eac08c806d0f5e 0x1efc01987bb0116 0x22e0808025810e) (w 0x15a406581270581 0xb43c481c905fe 0xcc3dd84a30f36 0x21c3df806d0f5e)) (q (w 0x22c3c280250f46 0x32ec07082b4804b 0x2de40d387ab001a 0xde43738ba50216) (w 0x1e243c681c90506 0x9416582ed05ca 0xcc3dd808b0f0a 0x1efc03687af00d2)))))) (q (q (q (q (q (w 0x1b2402f4025810e 0x1eec012879105b2 0x1ac3cd40258066 0xaca016c7a30966) (w 0x31417987910d92 0xcc3dd8031005e 0x464012879700d2 0x1e6a017c0330f76)) (q (w 0x12cc3c287a314b2 0x1b43d784b7093e 0xb2018c0330f76 0x1eec03687af093e) (w 0x1e2408c802d8066 0x17c357896f14ea 0x1eec017878d0062 0x1343c6402f8066))) (q (q (w 0x1ebc16f82e90f22 0xc601987bb00da 0x384018802d0f09 0x1e340eb8790805b) (w 0xbc417382dd0f0a 0x1eec017802d0f12 0x943cb80690066 0xb431887aa805b)) (q (w 0x20c2012c0250f2e 0x2f6441584a90c62 0xa14668402d8036 0xa1c062845e805f) (w 0xbe00d802e8063 0xb4017861b1075 0x186c496402d8036 0xb7400d82851962)))) (q (q (q (w 0x2f6416b402f805a 0x18c4017803390c6 0xca016c02d05ba 0xa140ee402f8c62) (w 0xce066886d005e 0xbc01982850af9 0xce0188bd8805f 0xd74511824b0739)) (q (w 0x31401882a4809b 0x1a6301888280bf 0x1b6318803311e9 0x25d464883530645) (w 0x248c15985190366 0x123c39580d101ca 0xa1c67383df0be6 0x157a043c5ed050a))) (q (q (w 0x11740d685730312 0x100c20280fb1362 0x22e04083e30016 0x162c12883290739) (w 0xf9c56384430abe 0x24600d8307006e 0x24463d8c810769 0x10e421d84350116)) (q (w 0xa8c06084e100ca 0xc1c2f88087054a 0x308430d802f005a 0x17ca045c01b00da) (w 0x61c048ca2303ce 0xf9c1ef83970172 0xb428c849107a2 0x5d400d806d0c36))))) (q (q (q (q (w 0xc1c15280f90546 0xdc2af409d8116 0x2c4d2845d0ae6 0x27404083e31362) (w 0xa9415180ff01f2 0x1b400d83070be2 0xbc01680870116 0x18bc00d806d0c36)) (q (w 0x9bc113839c8017 0x7e4026874f0982 0xde3178307043e 0xd141ef8a7d0921) (w 0x8e40d4839d0172 0xc1c67382a30e9e 0xbc01685f1006e 0xdc673402f80da))) (q (q (w 0xc1c2f8802f054a 0x24bc10f402f80da 0xa941438ce70886 0x2e201bc62f0556) (w 0x4600883df011a 0xf441cb84430121 0x4467384910546 0x3fc07c894707b2)) (q (w 0x334317802f006e 0x6c18385f10016 0x123a005c06d005a 0x39408240118ba2) (w 0x18c4005402d82ea 0xde102837a805f 0x1362c38c990315 0x1b63e8843503c9)))) (q (q (q (w 0x1952043c0070e5d 0x1c32b408b800e 0x2460038658811b 0x9aa02bc00700ad) (w 0x1c321409d800e 0x94003806e8183 0x94003865a80df 0x1c012863e8197)) (q (w 0x94003866481c3 0x94003891481ef 0x3fe012863a81f7 0x45a002c0250009) (w 0x944ce4101804a 0x45e00384448217 0x46600380251539 0x5a600380250d6d))) (q (q (w 0x5ce003802506a9 0x5e6003802513ed 0x8600380250041 0x61e012800704cd) (w 0x6fe01280071255 0xa0e7c02503f5 0x1c1174003800e 0x6c600381b083a3)) (q (w 0x1d6003802500e9 0x4ce00380250265 0x96012800706a1 0x1720ebc0070a7d) (w 0x3fc0454007800e 0x76e2fd803c80bb 0x21aa0eec3410afd 0x78e4f088390642))))))) (q (q (q (q (q (q (w 0x79e478893f11c9 0x23a442782d310cd 0xbec1b189a083d7 0x14cc2c541f78102) (w 0x7ee0b2847283f3 0x40a02cc37300b1 0x93c66c421597ae 0x87e11d84da8433)) (q (w 0x25ca113c2830be9 0x143c354422f89ba 0x92e05f82c8848f 0x3da127c74d0a31) (w 0x33c0a142518dae 0x97e2fe803c819f 0x12ac133c6291191 0x204c5f9843084d7))) (q (q (w 0x9ae31488c904d6 0x204c18b849d07e5 0x11446488bb0942 0x11613588ad0c52) (w 0x4fa135c65301ed 0xfd425588130c56 0x4fe23b851d008a 0x7cc2fc82251199)) (q (w 0xf402281670606 0x2cbc09f889d165a 0x12541ba88ba827f 0x232c40984a7113a) (w 0x18ac4458c7f0956 0x11409f8861105e 0x4fe01e85f1008e 0x1c45ef8533004d)))) (q (q (q (w 0x59e28e84e3137e 0x1b413f81af043d 0x11426d821d04ca 0xd431380270c56) (w 0x3f465d406d93b2 0x15d404f8401090e 0x189c3158a650606 0x19720d7c28b0f72)) (q (w 0x1d0c26d8079068a 0x27c1db853d0dfe 0x204c25a889d02ce 0x31fc430828b035e) (w 0x21240cf806d1196 0x11c31380351116 0x22b401389d90c56 0x20bc2f8851d027e))) (q (q (w 0x1854133803d008a 0xd625488ac804f 0x327a022c2ff0e21 0x11ac20640478be2) (w 0x8e4105406d8792 0x32ec2f0409f8412 0x2bb41e3809f0382 0x10417f806d00ce)) (q (w 0xb940ab840880db 0x2ec444878b078e 0x6cc0e08175018a 0x144c0848107117e) (w 0x23cc68180e30b92 0x1e3c47d804105fe 0x10e4206413f8be2 0x71404f80670792))))) (q (q (q (q (w 0x10417f806d001a 0x30c0a0804480db 0x17c43c788fb11e6 0x23ec09f806c8187) (w 0x30c2f888f30f1e 0x2af40428cba80db 0x230209fc2ff020e 0x22240f282e50efa)) (q (w 0x69410181d3046a 0x31405d878b0382 0xf241e38067027e 0x10417f88f3076e) (w 0x30c02385f10f1e 0x23ec036856d1186 0x7941d38566827f 0x20e17f81c10106))) (q (q (w 0x11442f2858916bd 0xf743d884610896 0x506130826d001a 0xf745958c550019) (w 0x23042988753080a 0x136c0418cbb0bfe 0x5f429485d109ba 0x20e06288bb0082)) (q (w 0x22ec00a83b316b1 0x55c04281f082af 0x20c02082ff09b6 0x11c2f888f30f1e) (w 0x23ec036856d0186 0x17c4479847f027e 0x9441ed4047827e 0x24fc4bf85a10b46)))) (q (q (q (w 0x22243c5839f05ca 0x7040ba80c50176 0x144c08481070366 0x11c0a28d0301c6) (w 0x15b42b488c3117e 0x23cc17f804100da 0x23ec1fa85f10f1e 0x3144f2878a808f)) (q (w 0x17c43c788f30152 0x2b14396898705da 0x17cc520872c80db 0x23cc41682e70107) (w 0x1e2a042c5f1008e 0x1e3c47d80850066 0x17a042c5f111e6 0x26144f5405f9556))) (q (q (w 0x17c3c585f30e5a 0x17c447d88f30f1e 0x20b4042888905da 0x1b423f405f808e) (w 0x22242f888f300be 0x11e023882d010a 0x42202fc21d16a5 0xcd2036c15502ba)) (q (w 0x7f40a0806d1a06 0x1045b4805f0476 0x311419d8888810b 0x2140a180a110ea) (w 0x22ec46182970bde 0x67c41684db0526 0x261c512829d032e 0x17cc109872d0e66)))))) (q (q (q (q (q (w 0x2a442f82d30be2 0x111c135408588fe 0xacc501801d029e 0x1c3412081e10c82) (w 0xb3c34e86890d56 0x22fc0db819f02c6 0x2142b68561105a 0x217c16980f507ea)) (q (w 0x259a00ec47f0152 0x30e4168085833e 0x2b74071c617118d 0x151410388890366) (w 0x261c491829d032e 0xb4c2f9872d0e56 0xa04084c2770082 0x1034576843900ce))) (q (q (w 0x30c02087a1003a 0x217c169847f0152 0xec40478a0e803b 0x23e0208a9b15da) (w 0x2d4c3dc853303e1 0x17b404782931176 0x11fc05480c3003a 0x7642f82d30be2)) (q (w 0x222443a805f1791 0x73a047c341067a 0x13ac0a485230bba 0x17c4b683308187) (w 0x21d41a180c301b6 0x17b4299809502fe 0x164406086b90ce2 0x147c2c9405f8eca)))) (q (q (q (w 0x136c04781d700be 0x8cc29c81970b22 0x19ac49186f90c9a 0x1cd439b8985130e) (w 0x84c460872d0e56 0x230c45d877d0be6 0x1d942f8856d0526 0x17e1e383b705a6)) (q (w 0x46435c81730685 0x75c04680c10562 0x136c5a6808f01a2 0x133445d84df08fa) (w 0x8cc29c81970b22 0x26144c3866b1246 0x17cc109872d0e56 0x230c285807f087a))) (q (q (w 0x17c02083b70eca 0x22f4169854101ea 0x42426f8066811f 0x22f402f83c9011e) (w 0x11bc205408f81ea 0x17ec07140c387ca 0x38e1e38c331176 0xcec43a8c330a3d)) (q (w 0x10410483111112 0x2ec450588c68213 0x40c015815b1112 0xacc1a280d1169a) (w 0x6cc0e1802b855e 0x14f40cb847d0212 0x19c29589851246 0x84c460872d0e56))))) (q (q (q (q (w 0x230c3be85f309be 0x17c04788bf01c6 0x22f442f82d301ea 0x1041e383c9076e) (w 0x21d407789c880bf 0x5ac0aa80a70286 0x344448b1b0206 0x15a402080c301ba)) (q (w 0x23e0e381c30366 0x230439589230055 0x23c461877d0be6 0xedc16981b30386) (w 0xcca015c041078e 0x2724047c8750286 0x5ac0be815902aa 0x23a061c88900c6))) (q (q (w 0x2eec3988b11068a 0x193406186df01a2 0x17cc39587371246 0x22241e3885f05a6) (w 0xac04f8311011f 0x15a4020885f00c6 0x19cc07b402b89b6 0x924223814f1512)) (q (w 0x151c49f82af0566 0x1cac49187331242 0x17a031c2d30be6 0xc4427b40c38152) (w 0x65c0d984db011e 0xac45f853d00c6 0xedc02080f500be 0x30c2f9872d130a)))) (q (q (q (w 0x7600e885f05a6 0xb4c00e80831059 0x254c5f6401d90be 0xedc1548c05032e) (w 0xc400580c508fe 0x23ec023801d0f16 0x2e2f8878f11e6 0x29b200ec77d11b1)) (q (w 0x17c4005849f154e 0xac06681768057 0x212005c00b093e 0x86c0f2402b85ce) (w 0x11e26e84db099a 0x136c266812b074d 0x137c0f8805f89ba 0x23ac3be88ee80c7))) (q (q (w 0x21626a800a8107 0x23e30d86310a41 0x30e05d83df0c69 0x11fc08383c717ad) (w 0x137402387530186 0x2ec5eb810681bb 0x11c06e853101c7 0x18c404783110082)) (q (w 0x8bc0f8408f899a 0x123206ec5310a66 0x115c10b800d12ea 0x242c14a40ef97ae) (w 0x11fc01680ef0752 0xfa44e2402d8622 0x166c1b2829481df 0x2cac07c8490820f)))))))) (q (q (q (q (q (q (q (w 0x14645f48c5519fe 0x2ec0778107001a 0x11c13a802d08fa 0x186c31884db09ba) (w 0xb618880dd099a 0x23e047861b0b81 0x1d4c127832f0809 0xf7c29880ef08fe)) (q (w 0xe4c08240f9878e 0x2ec5eb8331072e 0x11c10e80f90286 0x23c26d84dd099a) (w 0x1222047c61b0c62 0x115c595841d049e 0x304207cc21d0e0a 0x3e4016852111ce))) (q (q (w 0x37426d84dd099a 0x186c318862b011e 0x23e30d81d8805b 0x18bc3da802d17c9) (w 0xa9206ec6310c56 0x197409d83930032 0xa1426684db043a 0x41626681d881f3)) (q (w 0x37606e80f90c36 0x17605780b300b9 0x1b52083c2530315 0x150c4f884c30202) (w 0x280a084c70d0e42 0xa7c29e41198a1a 0x4ee30a81da8257 0x44e04c812f0225)))) (q (q (q (w 0x2d2097c1cd0125 0x33a41ca8091012e 0x193439589230de2 0x1cb44c3829b0e6e) (w 0x52c1c8409185b2 0x176401280b58716 0xd340a4838c827f 0x1cdc326872b1246)) (q (w 0x52e65f81fe8283 0x22ea0a7c2910329 0x55e01388d10932 0x5662fe861711a5) (w 0x56e013864511a1 0x204a0acc159119d 0x114430415d80d6 0x25c05589d31026))) (q (q (w 0xee41de8005113a 0x1a4404e81d10a72 0xb943b486970d2a 0x25e01388d10152) (w 0x3040e883b90a71 0x19ec33e8679000a 0xc9c0a38099022a 0x1da40cc80970306)) (q (w 0x18040b581310676 0xe2c519882f04c6 0x26140ac86f1071a 0x193439589230cda) (w 0xb9419d829b0e6e 0x56c3968987138e 0x2342002c02711a2 0x11204bc0270966))))) (q (q (q (q (w 0xcec4c3829b0152 0x5ac01388d105ca 0x186446481711026 0x15bc469834710c2) (w 0x1cb418f8381000a 0x25c44e803b02b6 0x15bc46986191192 0x1cb44c3831f0702)) (q (w 0x204a01dc00502b6 0x234400584b70396 0x12cc44e88c9004e 0xec1c88269105e) (w 0x19340ac86191192 0x2344172833b0e6e 0xd1c430815b004e 0xe04002856f11a6))) (q (q (w 0x12dc4094005863e 0x22b401988128077 0x12cc25484b7113a 0x2272022c02711a2) (w 0xd741bb40978966 0x27631688ce8133 0x22ea055c4d51159 0x47c15883c50906)) (q (w 0x1d0c074859f04b2 0xb642f9872b1246 0x9c468888b10c2 0x3a60ab80aa8183) (w 0x234208ac5370539 0x22740558027095a 0x4c607485251236 0x204a0a3c1ab09b1)))) (q (q (q (w 0x30446541578962 0x18c404e82ad0262 0x28f40ab409d91a6 0x9c46880ab0a4a) (w 0x1864074809d10c2 0x2c48d889c813b 0x232401388d10966 0x8b40f940ab813a)) (q (w 0x5e4698533002e 0x19442e282210b0d 0x12dc005889d1026 0x232401388d10966) (w 0x5e00b8533013a 0x20ba02fc4df00bd 0x11446440c181a6 0xc3c24b4045813a))) (q (q (w 0x14c42c1845508a6 0xc140d640d38a66 0x3a614282a9054a 0x2f5a043c0870565) (w 0x30443041319452 0x17cc40982d305ce 0x212404e88c9096e 0x30601388d1008a)) (q (w 0x12220abc61b0769 0x197426d415989c6 0x594145841a82b7 0x56c0a18489091e) (w 0x1d0c0ac8079068a 0x11401680c10e56 0x23c30d88d30c5e 0xf44005815701ba)))))) (q (q (q (q (q (w 0x9c468809d0a86 0x233c30d88d30b3e 0x30400540798c5e 0x37403c89210e66) (w 0x9c468809d02ae 0x234404e88c9006a 0x6cc3e64079804e 0x14ac1a28099040a)) (q (w 0x47411187e8811f 0x247c0a183330662 0x3b45c78b988183 0xd8c2248009017e) (w 0x2629581c9040a 0x2ae03c80ab1195 0x234404e849f1191 0x25d428c40ed804e))) (q (q (w 0x123a0abc52b013a 0x1fc0b280c107da 0x218416981d9011e 0x21242fc88cd0012) (w 0x9c46888d3008a 0x1e446580ab0c36 0x23340ab80ed1176 0x2ac30d88d30bf2)) (q (w 0x15da004c0791196 0x6341f6855b128e 0x59436980c10766 0x7cc03f835f02c2) (w 0x22ec30d88d30baa 0x233429580ab01da 0x17cc39689851432 0x20bc01388d105ce)))) (q (q (q (w 0x232c02288490012 0x1c4026407f80f2 0x14641f7845d1922 0x2864466852b00fe) (w 0xb9c2f9872d130a 0x274004882f03e6 0x9c46880451092 0x3b445d861b11a6)) (q (w 0x2603c88cb0156 0x26004862f119d 0x186c00480810fc1 0x136a004c09d0156) (w 0xea022c1ed043a 0x9c46882830bea 0x3012026c09d1192 0x143c4d84079818a))) (q (q (w 0x1fe06c805901ce 0xd82047cbd7091d 0x222a055c283051e 0x9c46880090c8a) (w 0x91c21989bc8183 0x11fc44e88130ca2 0x9c46884b3096e 0x2c26d809d1192)) (q (w 0x3b604e802711a2 0x65c0d588ff0eb5 0x159c2c78bb3009a 0x185c46780ed119a) (w 0x136c01388d10012 0x108c069800a809b 0x5422b84fb0b12 0x154c10e863902be))))) (q (q (q (q (w 0x1340ec83b5194e 0x9c468809d0012 0x13626d84dd09be 0x232402680c50075) (w 0xd401388d1013a 0x9c468809d1192 0x15a45d6800a806b 0x25c01388d1013a)) (q (w 0x234404e88c9119a 0x4d40e8403b804e 0x67c3af802b0532 0x13401d882e809b) (w 0x261c30380050cbe 0x212417280c10e5a 0x2344004888b006a 0x218201dc769004e))) (q (q (w 0x5440a982450e62 0x222c002887709c6 0x30439589230012 0x30a04bc0351092) (w 0x11fc02084dd0502 0x22b44098017048e 0x227425484b70016 0x175429c83b70966)) (q (w 0x13441788cd130a 0x261c30380050cbe 0x212417280c10e5a 0x2324004888b006a) (w 0x1da401388d1013a 0x150c08b8522809b 0xa41c8813f0bba 0x7441a081dd02de)))) (q (q (q (w 0x181401d88cb009a 0x232400287690cbe 0x2444582e5013a 0x1cd437c87331242) (w 0x212406087370c9a 0x9c4688607006a 0x165c524808a8053 0x1da40a9809703ba)) (q (w 0x1ccc512809d1192 0x261455a87370c9a 0x212417280c10e5a 0x2344004888b006a) (w 0x16745f3403b804e 0x21842078778809b 0x165c2cc8245037a 0x1a1410883a30af6))) (q (q (w 0x3ec03786930d6a 0x248c380800510ee 0xb943be8ab50e56 0x261429d81991432) (w 0x1104271804d0e5a 0x1ccc51280290b1e 0x222c01a88490182 0x1be01388d10012)) (q (w 0x1b6c10883a30af5 0x25c01d85970d22 0x2ad4380800500de 0x14ec0cc82e50efa) (w 0x163c026872d130a 0x3043998a250052 0x9c46880351092 0x22b201dc0091116))))))) (q (q (q (q (q (q (w 0xd04526829b1282 0x2344004888b05ca 0x3043968987004e 0x232a026c0351092) (w 0x245c44e800b02ba 0x292423283bd0b32 0x1cd437c8733144a 0xb9404e88c90efa)) (q (w 0x9c46880091116 0x1cb44c28a19105e 0x1be01a88490182 0x204c1cf814300c5) (w 0x12cc25b88ad0786 0x212400288770952 0x234404e88c9006a 0xedc004888b004e))) (q (q (w 0x13403780570da2 0xa43be83b70076 0x222c1728769156a 0x261401388d10012) (w 0xd442480c10e5a 0xa430b88ce8053 0xee13b823a8053 0x1b7c053815507a5)) (q (w 0x174c0a180bb17ae 0x19ac0cf882f0ada 0x227440980170c72 0x12cc25b800b115a) (w 0x1cb401483b50952 0x1417280c110ee 0x2444580351092 0x9c468809d1192)))) (q (q (q (w 0x2610e803a800b 0x220200bc03d11e1 0x76c002402783de 0xfac09d8004806b) (w 0xf6299814e8077 0xd630a84cd0069 0x1c1449783af0021 0xcc419a85ed0286)) (q (w 0xeac3824011843a 0x136a026c5ed0286 0xd401d405792ee 0x33409d8028806b) (w 0xd601a81ef04be 0x122401dc1fb091d 0x339c1ef803a80c7 0x334014403b850e))) (q (q (w 0x3e00788a480df 0x133431c802d0769 0xd42ea881f09aa 0x320c26a86388117) (w 0x207c2ea808b006a 0xb1c34f8bea8117 0x240c03c84cd076e 0x18b43178017050a)) (q (w 0x23945a68c8a812f 0xf2c0538947023a 0xab4316831f17ae 0x137404588ef012e) (w 0x17c23f83b709be 0x147c1da409d903e 0x133423f809d075a 0xf1c126409d89b6))))) (q (q (q (q (w 0x18b446e809d0286 0x11fc04588ef002e 0x3062f98016813b 0x133426d80090769) (w 0xac14e883b032e 0x1cb44c3809d0152 0xb6404b88550182 0x18bc44b881f002e)) (q (w 0xb22004c08b11de 0xae145818f1886 0x29c266811d0a31 0x11641d8802b0176) (w 0x28f448580e700e2 0x18b4004886d0516 0x2640f808b11de 0x6ac5eb80eb0639))) (q (q (w 0xa9415483ad0312 0x5a015c03508fe 0x249c609407185f2 0x2dc053408b85b2) (w 0x21ac1008894812f 0x1a6204ec03516c6 0xf3205bc0930c22 0x30e11e83e31452)) (q (w 0xf8c1ef80590495 0x28c0e5823c81a7 0xd42b940ed806a 0x47601a88e2822f) (w 0x214a09ac0351039 0xd445b413b806a 0x53e01a88f2827f 0x229a0a8c0351189)))) (q (q (q (w 0xd44764153806a 0x56601a886a82af 0x18e20aec03511d1 0xd444a415f806a) (w 0x59601a877a82c7 0x20e20b3c03511b5 0xd418e4171806a 0x5d601a878e82e7)) (q (w 0x1d120bbc0350f69 0xd45f2417d806a 0x60e01a8a6c82ff 0xc6a0c4c0351821) (w 0xd4480418b806a 0x28e01a80a2831b 0x79a0c7c03518b5 0xd40f14195806a))) (q (q (w 0x6be01a864e834b 0x25a01ac03503d5 0x17f4013409797ae 0x7062fc815c837b) (w 0x70e07382ff0589 0x17b405f83af0b19 0x2e9c0e1825504ba 0x28f44858407038a)) (q (w 0x9f44c640bf81ce 0x724093825b013e 0x49e0e5800a813f 0x210a0e1c4c70009) (w 0x28240d781cb0966 0x210417788051096 0x49c0d741c58016 0xb94174880b1412)))))) (q (q (q (q (q (w 0x12cc4424127838a 0x714172888d024e 0x1042b4809e824f 0x3342ff8028813f) (w 0x33606f81708053 0x9a06fcc67002d 0x302c00b41c791ce 0x736652815c8393)) (q (w 0x54a0e7ccb5027d 0x333c09d41d3996e 0x76667a802683af 0x17a0edc52f0b4d) (w 0x2242dc405f8522 0xde29580368113 0x2aa077c53101dd 0x8c0df40ab85ee))) (q (q (w 0x1261e780488047 0x53a00fc01f00b9 0xffc09f405d81da 0xee018803a81db) (w 0x4ca079c56901e5 0x400141338f02 0xe02781b08003 0x12027c2d500e9)) (q (w 0x108400240758832 0x6fe28280048363 0x120f0c41f0009 0x142400241e38996) (w 0x79e267800483cb 0x120f5c4cd0009 0x46c00241218242 0x7b626280048237)))) (q (q (q (w 0x120f7c4d10009 0x12ec09440058246 0x4a625d84228247 0x520f9c4bb084d) (w 0x12ec00940158976 0x7ee25d84e08027 0xa0ffc4bb0a31 0x1aa4006400380a2)) (q (w 0xb540b84051880e 0x1ba100c73902b2 0x18640e24203963e 0x161a0e2c61b0276) (w 0x26f410b81290a62 0x16426d86130126 0x816037824709ba 0x81e123836f0089))) (q (q (w 0x826244842b0089 0x822105c4a91089 0x12a4422824706de 0x212c101813b108e) (w 0x20fc42183d10c32 0x82a104c06f0c06 0x8242a18597040e 0x2484426849f108e)) (q (w 0x4ec0e285f30e66 0x20fc30c884b0406 0x12cc421806f0c06 0x71630c884b0276) (w 0x211a101c4b30275 0x210c09d8bad093e 0x1bc58f81c50406 0xacc5bb89ac8413))))) (q (q (q (q (w 0x251c072c0d101ca 0x152c41e807b065a 0x1cac491856907ce 0x4ec28e81270be6) (w 0x80c42182090c36 0x41c2c3407b838a 0x147403d800a820f 0x1864425407b8276)) (q (w 0x6ec006407b80f6 0x4bc5518613164e 0xfbc15f84928377 0x16602c85c7025e) (w 0x17bc29880eb0919 0x4be049828314f6 0x94c2c484350251 0x17bc29880eb0592))) (q (q (w 0xa0c03785c516b6 0x1f61b9807d0102 0x5a014c02902b9 0x70400b40818bf2) (w 0x7160b081228383 0x6fe0f281bf0019 0xa9415482f50885 0x796511891d1616)) (q (w 0x202101c1e700cd 0x1232104c15d0052 0x7bc10141318262 0x16602c81ba8417) (w 0x25120ddc2d10269 0x6ba108c40b08b6 0x186c0d742138c62 0x86e25481ce842f)))) (q (q (q (w 0x12a442e85d301c5 0x218c02081590016 0x10413c820d030a 0xb2c109856d03aa) (w 0x6bc0d281590c8e 0xd62fc803481c7 0x6160ac82130015 0x564109821b10c5)) (q (w 0x7540168c5883ab 0x191c0c281af0392 0x38e071821702b2 0x218a0c2c5ff03d5) (w 0x56407181d30966 0x1612071c1af0c62 0x180c01341d383c2 0x191c0dd813a83ab))) (q (q (w 0x12a442541bb81c6 0x38c16981af0c62 0x17ec0f541e1839e 0xb4c03d8855041b) (w 0x19a071c1e101c6 0x1d62c2803900ea 0x24f403a85310e35 0x14ac2df81d280eb)) (q (w 0x88c2e2858683a7 0x6bc06e803483c3 0x84c25381ce8427 0x54c0d7863102ce) (w 0x73e10b81c901c6 0x1c1404c81ed0669 0x17ec0e44099843a 0x79c0f6c1af0c36))))))))) (q (q (q (q (q (q (q (q (w 0x85e2fd81e68427 0x166a10dccc919d5 0x74c3a9800d01e6 0x1042b485070a56) (w 0x14c4002833681e7 0x122c04c42218bda 0x62410d82258442 0xb2c01a89a901e6)) (q (w 0x73c318804101c6 0x19c13a86070376 0x6bc0d2821303de 0x6bc30d81c90bf6) (w 0x6c42988584806b 0x6bc317803481c7 0x38c49e8004806b 0x14cc29884ae800b))) (q (q (w 0x26f426d40f38bda 0x7446b41a58126 0x3e0078538803b 0x1cdc32681dd0121) (w 0x13ac07d409185ca 0x80447f8162835f 0x5a04ec09d0f8a 0x18640ba41bb841a)) (q (w 0x27468584da8393 0xbac1138134839f 0x58c04e81cf02e2 0x19c0d5814a839f) (w 0x89c15282a3018e 0x73c04e82830596 0x225c176883a813b 0x27626e809c8297)))) (q (q (q (w 0xaa0e7c4fb0b11 0x2e04583402b88ea 0x91c2f3836f0126 0xae015894683bb) (w 0xaa2100c6170375 0x54a109c7b90a2e 0x5ca10dc135096a 0x17bc10980f30356)) (q (w 0x12840a8821b0076 0x8240b3813509b6 0xea44de835881e7 0x5ce48186a30796) (w 0x54c0b9849d02a1 0x2dfc1a2804e82a3 0x4a4362872308aa 0x77c2c4896f0d16))) (q (q (w 0x6dc2cb85a30b42 0x8dc08e83c7041e 0x2b64483847f032e 0x5c413481510062) (w 0x136c26e87c50456 0x57c03780f3018a 0x58c0b2809d02ce 0x8040ab820902b2)) (q (w 0x185c040404f89aa 0x206014815f02ba 0x20604086190381 0x14d2079c5fb002d) (w 0x2a0c4f6847d0b62 0x91c02c8281022e 0x89c68580430506 0x1f603e812e80b3))))) (q (q (q (q (w 0x84c2218aa903a9 0x6ec03784db1a16 0x13e02780810506 0x4be15481ab031d) (w 0x183c15d80151239 0xa8c1d88489091e 0x7ac02f801900ee 0x5462b3828309be)) (q (w 0x63e0f585fb1565 0x3a0d5c4d502ed 0x17cc39689850966 0x6ac48183b7003a) (w 0x13c04e818f0c2e 0x4a40e7400f89aa 0x154c02480bd002a 0x56142865d043a))) (q (q (w 0x89c00a85fb00d1 0x13540af81ab018a 0x3c26e84df03d6 0x5cc0bf401d89b6) (w 0x1374007801d0356 0x13a007c4d509b6 0x339446e401d810a 0x1b4c24440498bf6)) (q (w 0xf7c138846f001a 0x8640c580770ada 0x19c142805f0032 0x57c2b380c709ba) (w 0x6600784d5003a 0x17ba034c1171505 0x7400c828302a2 0x7626a81748033)))) (q (q (q (w 0x29c1f1816103fd 0x6a4075848f091a 0xf1c14382a9025e 0x7ac26d801d08fe) (w 0x66007801909aa 0x241f889250181 0x2c5eb89470bf6 0x136c0d4847f078e)) (q (w 0x135403c8ad903d6 0x3d406282270062 0x3c027809d0032 0x1a200ec1c90033) (w 0x342c2f7804308ea 0x1a630c86170506 0x7401d81dd0acd 0x136c26e847d00d2))) (q (q (w 0x7600c8617001e 0x1a6097803b02e9 0x6430c800f09b6 0x1640ba401d803a) (w 0xa0c26d84dd0bde 0x186430b800f003a 0xac29a401d8032 0x11fc1e3800b0bde)) (q (w 0xc456c84db0352 0x6430c801d018a 0x13a00cc00f009e 0x760f584d50092) (w 0xa1402585a90071 0x5d401d85ee8057 0x135400780770a62 0x3c0348019008e)))))) (q (q (q (q (q (w 0x162201cc4d509b6 0xa04580803b8b86 0x283c229803a808f 0x8dc023840b0077) (w 0x1f42f781170426 0x241c021801d0c2e 0x137401c82831a16 0x6400784d509b6)) (q (w 0x12440aa80c8803b 0x2f5c05381c50246 0x11fc00a83c70016 0x137c26e815f0352) (w 0x13c26a81eb09b6 0x6406282a9044e 0x5600e800f0062 0x91c32881291379))) (q (q (w 0x137423f83c70016 0x54037861909b6 0x3c00c801d018a 0x25cc2c5400f809e) (w 0xbfc04f40158d46 0x7626a817e8033 0x16002812109f5 0xc626a820d0305)) (q (w 0x237401884b70011 0x414106801709aa 0x8fc4e181068013 0xc633785bd0a56) (w 0x241a01cc1fd0815 0xc60148031033a 0xa2c1b6815b0051 0xc2021c06f03da)))) (q (q (q (w 0xc6004801d010a 0x122c2a6803b0071 0xe6020836f06e2 0x16a410881fd00d9) (w 0x10401c804500ae 0x29040cb8171043e 0x137430b80470cd6 0x1ec26d821d1552)) (q (w 0x2ec36f4039801e 0xf4c0b880d10a62 0xdc432087310916 0xee0b1834506de) (w 0x280c2a189e702e1 0x1141988597009a 0xe4355870d0076 0x874554804702b2))) (q (q (w 0xa426d84dd00be 0x10c0ba8031023a 0x1ec26a801d010a 0x760048617001e) (w 0x541b780ef03e1 0x137c26e821d0022 0x732008c0fd09b6 0x1bc0bb80110bfe)) (q (w 0x4626a801d0012 0x50c1e383df019d 0x1bc26d81f303ba 0x5626e82470c2e) (w 0x16a424483df09f9 0x5410380fd0c1a 0x74008824706de 0x24dc09240118012))))) (q (q (q (q (w 0x442b3401583ea 0x16f40c88586803b 0x11fa014c9070a56 0x28405289470bd6) (w 0x14ac04285ef0052 0x3c0088009052a 0x152c0054029803a 0xa600484d50052)) (q (w 0x6441ab89dd0b19 0x137409485330bde 0x32018c24700de 0x6944de848d163a) (w 0x91c018812909b6 0x71c018c06f09ba 0x2484037860310f6 0x7414a85f30e66))) (q (q (w 0x13540938009010a 0x76008800f0052 0x8141ef85c506b1 0x12cc438800b0062) (w 0x2444399892110f6 0xa400e85670be6 0x240378011024e 0x1bc301800f09aa)) (q (w 0x1bc00881d50012 0x3640f240098012 0x462fd81e2801f 0x74401f81870bc9) (w 0x4467188b8803b 0xb643fa40298012 0xe600880168063 0x1b8400e40298052)))) (q (q (q (w 0x35c24c8660803b 0x70400482f90012 0x10e292891a8077 0x1b8a007c285001d) (w 0xfe0da803f0dae 0x3ac12b8ad10671 0x123c030814318de 0x15a4281840703d2)) (q (w 0x1161f3891b03b6 0x130c0d1810d0369 0x248400189df0a86 0x1ccc0c08985144a) (w 0x1d6c04181950e5a 0x23ac2c780170be6 0x11e47288ef0612 0xb6440f808910d9))) (q (q (w 0x10c023814b05de 0x120401483f5052e 0x4444b80170076 0x150c261803e8087) (w 0x248418488e50bbe 0x1ccc1e08045144a 0x1d7c2f980831076 0x163c021885501be)) (q (w 0x5c47588b911de 0x2401d84810022 0x159c01483f50a3a 0x6600c81708077) (w 0x38404681d1139d 0x6409a403f81f6 0x58c171818d02fa 0xfc02a801c8033))))))) (q (q (q (q (q (q (w 0x44038401d81c2 0x67c09540438012 0x12600888ee808f 0x3c1b5836900a1) (w 0x136258881e801f 0x6cc2af80370936 0x215441d819f1586 0xf9c29589af008a)) (q (w 0x17cc399896f0092 0x22e4014803b0086 0x125a01bc0110012 0x123410e81311542) (w 0x215449e84d90a4a 0x11600488b9149a 0x3542ec80230a71 0xac41c782310372))) (q (q (w 0xd340a481410116 0x165c2d08045003a 0x261c4c283f50a3a 0x1cac4918a250e5a) (w 0x22e43bf87370c9a 0xdc472886d03ea 0x17cc39989210092 0xa401d80430012)) (q (w 0xc2c02640238022 0x22e414281470546 0x34424740458012 0xa6c1c1804f8562) (w 0xf542f18591003e 0x1cb44c3843f0986 0x27c43958923144a 0x1ccc490854307a2)))) (q (q (q (w 0xd3402740518be6 0x21545268051003a 0xc1e8883b008a 0x8c0ca85431406) (w 0xfd428e886d03ea 0x1cb44c389850092 0x248c3998921144a 0x1dfc01485f30e56)) (q (w 0x239402180091172 0x132001c011006e 0x2c40034023817e 0x9a42798a3f016a) (w 0x293400e80231076 0x16842d1800f10aa 0x261c4c283f50a3a 0x1ccc4b78a250e5a))) (q (q (w 0xc7c2f987370c9a 0x1e47288b90efe 0x150c1e8890b0099 0xdc4728003000e) (w 0x248402480111172 0x10c00485f30e66 0x173c001c0290076 0x3e1f3839a800f)) (q (w 0x1c441860303c5 0x4444b40038006 0x21b2001c003000f 0x7600182d90022) (w 0x440a580bf103d 0x10c01d82ef003a 0xe01c80070006 0xa003c0410429))))) (q (q (q (q (w 0x2433040038c5a 0x76001815e8023 0x42011c003154d 0x8a008c0230952) (w 0x4454640238952 0x460e080030012 0x125c0f781e7198d 0x6c404a4029800a)) (q (w 0x19d406d81c30742 0x13b427880cb096e 0x6fa01bc4e309de 0x50c04b80750326) (w 0x182c2cb80e3127a 0x248c09282b1006e 0x22c4076872b0e86 0x2a3405188af10ba))) (q (q (w 0x2411e814f0656 0x440148127000a 0x2a346658003003a 0x2a341a780030012) (w 0xa600480030696 0xa401bc5fd03b1 0xc0048a8d19f2 0x8740f780668053)) (q (w 0x79c14583370073 0x2465e403b800a 0x7400880290076 0xc0048a8d0046) (w 0x8740d882b68047 0xa6002820b0386 0x2fa201cc0390669 0xe44bc82230442)))) (q (q (q (w 0x7400283a10052 0x5c0de81e70022 0xec0de40058046 0x740118017000a) (w 0x11c41840058022 0x464c288af1096 0xc00485fb1519 0xe00280f3000a)) (q (w 0xc0048619029d 0x7630c8002800b 0x2400e85ff0ea1 0x20aa011c00300de) (w 0xc2014c8b114de 0x7640d98c13124a 0x8f42de89af001e 0x241a58cf9029e))) (q (q (w 0x3e00180230c32 0x2c0460281170185 0x160420b802b0b96 0x4c400685330742) (w 0x12c2d480b71272 0x8f40518617050a 0x240118619029e 0x2d72006c00f0006)) (q (w 0x2a1c288813119ce 0xa2015c30b0082 0x344015819b0952 0x340ec834713a6) (w 0x3c609872b1246 0xb640a7823d0146 0xc30c8cf90696 0x1fc11e400d8012)))))) (q (q (q (q (q (w 0x34002801d0146 0x204002c0030012 0x3e27381ae801b 0x4c41d0813d0025) (w 0x1bc142804b016e 0x129c0a9814f0146 0xc006861902ce 0x7540028009027e)) (q (w 0x16002800300de 0x360d0833f15c9 0x4e1c383890121 0x14ac1f380e5091d) (w 0x148c00985e28053 0x2894046800f004a 0x42c39a86f90e66 0xf7c0778cf0801f))) (q (q (w 0x151c0d9803d012a 0x4cc02086d707b6 0x305407b83b70772 0x130c29c8025032e) (w 0x10a42c88a490eb6 0x1d841fa8481001e 0x1ccc4908a25115e 0x1cb445a8985156a)) (q (w 0x304c3958923024a 0x3444b1811e801f 0x272c29187310bb6 0x1bc275816d069a) (w 0x1cd437c872b1246 0x4e60987370c9a 0xf40988ab7000d 0xe7c54482b30366)))) (q (q (q (w 0x3ec07b81010ce6 0x148a003c0a90902 0x2b400384e708c6 0x90c14d8197182a) (w 0x4b40b783410002 0xf5c009800f00a6 0x22bc3b0898b00de 0x261455a87350df2)) (q (w 0x4943968987116a 0x53c11e80291162 0x248c093807b0146 0x33e430b8c130e56) (w 0x425489108003 0x1bc00480230696 0x6002801d0006 0x2b0c0ec81b300e5))) (q (q (w 0x305441588b5138e 0x261c4b780110952 0x39c2f9872d0e66 0x53c67c805d0c2e) (w 0x2409380010146 0x74001800500f6 0x2ad44af800c8003 0x360cf83f6800f)) (q (w 0x77c0d9823f0411 0x67c134800d0d12 0x6403583e702e2 0x55c253815302c6) (w 0x354088809a801f 0x14ec29c81790042 0xf440474011930a 0x27f40f085430a62))))) (q (q (q (q (w 0x272c09886c30126 0x442eb85dd127a 0x13ac0b685a90a46 0x261c526806f028a) (w 0x7c20984be8027 0x2b9414d81990226 0x34436781028033 0x1ab41118731066a)) (q (w 0x178c09887230126 0x1ec1c48385123e 0x19e400c402182d6 0x2bc0bc859103a2) (w 0x148c1b780210536 0x42c21e84e70b42 0x2ad433f8013007e 0x261c5268015130a))) (q (q (w 0x4e037807b0c06 0x3fc2a183a5097d 0x17640a680d50372 0x272c15882af03a2) (w 0x19fc275834d0022 0x11ea008c987149a 0x29241ea801f022a 0x1684261854313e2)) (q (w 0x28943268011007e 0x1bdc37e86ad13fa 0x9c02080130dea 0x34526860302e2) (w 0xd42ff801502ba 0x54c037816502b2 0x261c372813f094e 0x47403d8985156a)))) (q (q (q (w 0x72c0238170801b 0x58c03d8985001a 0x129c0a9814f0146 0x21a006c167027e) (w 0x11ec20880af1512 0x19cc32583c1085e 0x1c1c02d808d03a2 0x42c07d80e101ee)) (q (w 0x19a425f4011807e 0x4240bc83a50dfe 0x17740a680d50a86 0x272c29182b10bb6) (w 0x1aac275816d069a 0x4e38686f30d82 0x178c1c383d1009d 0x139c2d085230a86))) (q (q (w 0x594009810b0022 0x1c3437986ab00de 0x1e00380150e42 0x148c2ee85db0211) (w 0x11ec25e810f0776 0xe44352864b026e 0x5bc0598341149a 0x1ec0ac8035000e)) (q (w 0x1b0408e806f02ca 0x34c24740078de6 0x67c13481df0366 0x72c073817102fa) (w 0x3c0068689000e 0x28c0b1807b02ae 0x54c24a84ab029e 0x185c0b3813f094e)))))))) (q (q (q (q (q (w 0x14004801d0002 0xe31880018006 0x25c443980f11055 0x21744588a6b0bfa) (w 0x21140788bc0800b 0x32cc06640079166 0x17bc1f680628013 0x892006c52b0d02)) (q (w 0x19c10e82751352 0x3e00081ef03ce 0x4610680030145 0x247432e8b0b01d1) (w 0x1452009c001050a 0x87432e84970726 0xa140f781e700ce 0x16dc43c40158002))) (q (q (w 0x79c04c80668033 0x76000852b03a6 0x7bc00e84a90009 0x2a9c00085fb03d6) (w 0x12a407840058006 0x2a9c00085fb03d6 0x320c11e401f8006 0x12a40034021805e)) (q (w 0x1cb44c286ef041a 0x7c010800113c6 0x1400880030002 0x1c0028bee800f) (w 0x1401b85cd000b 0x37400040058006 0x41ad815a800f 0x33fc26d40118516)))) (q (q (q (w 0x41ad82fb003f 0x12dc50c88188043 0x2614010813903ae 0x2a9c0bd85f30e5a) (w 0x1400083b30022 0x7c00440118006 0xecc0bd80110596 0x14001800106b6)) (q (w 0x46c10140098b9a 0x33fc56b82288023 0xa2c0bd833103ee 0x417d835b0766) (w 0x24051401f8ace 0x197400840098006 0x41ad83b30516 0x142e680118bf6))) (q (q (w 0x1400881d88043 0x862fe80210006 0xc00085a50015 0x842b38009000a) (w 0xd6c07c80128013 0x2f740d380190002 0xd6c19840138002 0x110c00c80238002)) (q (w 0x2f7414180030026 0x17f400280010012 0x1410b80aa8027 0x162c0fd81b08033) (w 0x2e40d6853100ca 0x10d453340258886 0x110c01281a903f2 0xc14782270032))))) (q (q (q (q (w 0x45ee82f30506 0x4e0048013000a 0x140098003003d 0x110c01185668033) (w 0x45ee8019003f 0x4c00280090506 0x8f400d801e8033 0x4c5ee82830006)) (q (w 0x240028019044e 0x845f740058002 0x7bc00e4005800a 0x140018ce08013) (w 0x66002881f0027 0x4001802d0015 0x140018019151a 0x2a340c288ea8017))) (q (q (w 0x2e00280030016 0xcc3de80070acd 0x2c009881f060e 0xc54680050002) (w 0x186c0004005800a 0x6f2002c005000f 0x2e00b85fb001e 0x167c08c400f800a)) (q (w 0x4016800d023a 0x5640b8813b02ae 0x17ec004400d800a 0x2600280170312) (w 0x5a44c98b6f0e19 0x4fc004811d036e 0x5640c48521001a 0x67c00b8157006a)))) (q (q (q (w 0x1409d800f02e2 0x5c00881888013 0x2a004c009000a 0x2e00280010c36) (w 0x4005861b0381 0x18bc000400b800a 0x12005c00b001b 0x3e0e0800d801a)) (q (w 0x4007862f0011 0x834000861b029e 0x430d800d002e 0x3e00682088013) (w 0x34000861b01e5 0x6a401282a48023 0x82c0f78307154a 0x41428011002a))) (q (q (w 0x6f400780090016 0x34000861b002e 0x5c07c81bc8017 0x4007862f000a) (w 0xc004800b000e 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h64 h105 h110 h114 h122 h123 h126 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u118 := (R u128 (R u126 (R u110 Z3198 110) 126) 128)
  have u94 := (R u128 (R u126 (R u110 Z3200 110) 126) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2172469 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4014,(R u1 Z6 1),(R u1 Z6 1)⟩,Z997,Z1841,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u71 Z313 71),Z4087,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1215,Z2170,Z3491⟩,⟨Z574,Z1410,Z2414,Z3776⟩,⟨(R u1 Z795 1),Z1587,Z2742,Z3938⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4032,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1043,Z1895,(R u128 Z3298 128)⟩,⟨⟨(R u65 Z402 65),Z4107,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1303,(R u44 Z2230 44),Z3566⟩,⟨Z622,(R u61 Z1432 61),(R u44 Z2453 44),Z3827⟩,⟨(R u50 Z863 50),(R u1 Z1644 1),Z2812,Z3958⟩⟩,⟨⟨⟨Z187,Z4050,Z187,Z187⟩,(R u7 Z1118 7),(R u7 Z1967 7),Z3320⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,(R Z1370 u123 123),(R u110 Z2304 110),Z3615⟩,⟨(R u110 (R u70 Z674 70) 110),Z1493,Z2594,Z3875⟩,⟨Z926,(R u50 Z1710 50),Z2845,Z3978⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4068,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1163,Z2011,Z3382⟩,⟨⟨Z504,Z4154,Z504,Z504⟩,Z1386,(R u110 Z2377 110),Z3689⟩,⟨(R u71 Z727 71),Z1564,Z2679,Z3917⟩,⟨(R Z975 u52 52),Z1775,(R (R Z2881 u52 52) u64 64),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,(R Z1849 u108 108),(R u61 Z3226 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4092,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1252 121),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3509⟩,⟨(R Z578 u108 108),Z1414,Z2421,Z3783⟩,⟨(R u65 Z828 65),Z1601,(R (R Z2750 u118 118) u125 125),Z3945⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4036,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),Z1905,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z421,Z4112,Z421,Z421⟩,(R (R Z1320 u94 94) u122 122),(R u44 Z2235 44),Z3572⟩,⟨(R Z630 u69 69),Z1465,(R u128 (R u110 Z2477 110) 128),Z3854⟩,⟨Z876,(R u65 Z1670 65),Z2823,Z3962⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4054,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),(R u7 Z1978 7),Z3335⟩,⟨⟨Z468,Z4132,Z468,Z468⟩,(R Z1374 u123 123),(R u110 Z2356 110),Z3620⟩,⟨(R u7 Z691 7),Z1538,(R (R Z2619 u52 52) u59 59),Z3884⟩,⟨Z933,Z1730,Z2850,Z3982⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4073,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1181,Z2033,Z3388⟩,⟨⟨Z513,Z4159,Z513,Z513⟩,Z1391,Z2385,Z3721⟩,⟨Z735,Z1571,Z2683,Z3921⟩,⟨Z980,Z1783,(R u128 Z2903 128),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4022,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1025 u5 5),Z1857,(R u128 Z3247 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4097,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1260 121),(R (R Z2221 u108 108) u123 123),Z3517⟩,⟨Z593,Z1418,Z2427,Z3789⟩,⟨(R u65 Z835 65),(R Z1613 u64 64),(R u50 Z2765 50),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4040,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1071 6),(R u70 Z1935 70),(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z437,Z4117,Z437,Z437⟩,(R (R Z1345 u25 25) u59 59),(R u44 Z2239 44),Z3578⟩,⟨(R u6 Z644 6),(R (R Z1476 u94 94) u125 125),(R u121 Z2531 121),Z3861⟩,⟨(R Z896 u114 114),(R u65 Z1682 65),Z2836,Z3968⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4059,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1146 71),(R u71 Z1994 71),Z3352⟩,⟨⟨Z474,Z4137,Z474,Z474⟩,Z1378,(R u126 (R u110 Z2365 110) 126),Z3641⟩,⟨(R u7 Z704 7),Z1543,Z2627,Z3902⟩,⟨Z942,Z1746,Z2856,Z3986⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4078,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1194,Z2054,Z3422⟩,⟨⟨Z524,Z4166,Z524,Z524⟩,Z1395,Z2392,Z3756⟩,⟨Z758,Z1576,(R Z2694 u114 114),Z3927⟩,⟨Z987,Z1795,Z3052,Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4027,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1035,Z1886,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u1 Z373 1),Z4102,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1291 u25 25) u58 58),(R u44 Z2226 44),Z3545⟩,⟨Z612,Z1422,Z2432,Z3803⟩,⟨(R u50 Z854 50),(R u128 Z1631 128),Z2807,Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4045,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),(R u110 (R u70 Z1946 70) 110),(R u128 Z3315 128)⟩,⟨⟨Z450,Z4122,Z450,Z450⟩,Z1353,(R u44 Z2243 44),Z3602⟩,⟨(R u70 Z661 70),(R Z1480 u125 125),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3865⟩,⟨Z913,(R u50 Z1699 50),Z2840,Z3972⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4064,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),(R u71 Z2002 71),Z3375⟩,⟨⟨Z493,Z4143,Z493,Z493⟩,Z1382,(R u126 (R u110 Z2369 110) 126),Z3649⟩,⟨(R u71 Z720 71),Z1547,(R Z2642 u123 123),Z3910⟩,⟨Z950,Z1763,Z2863,Z3990⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4082,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1207,(R u44 Z2132 44),Z3441⟩,⟨Z554,Z1405,Z2409,Z3762⟩,⟨Z784,Z1582,Z2700,Z3932⟩,⟨Z993,Z1828,(R u61 (R u57 Z3116 57) 61),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4015,(R u1 Z15 1),(R u1 Z15 1)⟩,Z998,(R Z1846 u108 108),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4089,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1246 121),Z2188,Z3495⟩,⟨(R Z575 u108 108),Z1411,Z2415,Z3778⟩,⟨(R u1 Z798 1),Z1589,Z2745,Z3942⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4033,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,(R Z1900 u69 69),(R u128 Z3299 128)⟩,⟨⟨(R u65 Z405 65),Z4108,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1317 u94 94) u122 122),(R u44 Z2231 44),Z3568⟩,⟨Z625,(R u61 Z1443 61),(R (R Z2459 u46 46) u64 64),Z3828⟩,⟨Z866,(R u1 Z1647 1),Z2813,Z3959⟩⟩,⟨⟨⟨Z188,Z4051,Z188,Z188⟩,(R u7 Z1120 7),(R u7 Z1973 7),Z3321⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,(R Z1371 u123 123),(R u110 Z2306 110),Z3616⟩,⟨(R u110 (R u70 Z677 70) 110),(R Z1505 u62 62),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3880⟩,⟨Z928,Z1715,Z2846,Z3979⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4069,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1172,Z2019,Z3384⟩,⟨⟨Z506,Z4155,Z506,Z506⟩,Z1387,Z2382,Z3691⟩,⟨(R u71 Z729 71),Z1565,Z2680,Z3918⟩,⟨(R Z976 u52 52),Z1777,(R (R Z2884 u52 52) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4019,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,(R Z1850 u108 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4093,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1255 121),(R (R Z2218 u105 105) u108 108),Z3510⟩,⟨(R Z579 u108 108),Z1415,Z2422,Z3784⟩,⟨(R u65 Z830 65),(R Z1609 u64 64),(R (R Z2751 u118 118) u125 125),Z3946⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4037,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1057,(R u6 Z1912 6),(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨Z424,Z4113,Z424,Z424⟩,(R (R Z1321 u94 94) u122 122),(R u44 Z2236 44),Z3574⟩,⟨(R Z631 u69 69),Z1466,(R u121 Z2525 121),Z3858⟩,⟨Z882,(R u65 Z1673 65),Z2824,Z3963⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4055,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1139 71),(R u71 Z1988 71),Z3337⟩,⟨⟨Z469,Z4134,Z469,Z469⟩,Z1375,(R u126 (R u110 Z2358 110) 126),Z3621⟩,⟨(R u7 Z694 7),Z1539,Z2623,Z3886⟩,⟨Z935,(R Z1742 u114 114),Z2853,Z3983⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4074,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1184,Z2038,Z3401⟩,⟨⟨Z516,Z4161,Z516,Z516⟩,Z1392,Z2386,Z3722⟩,⟨Z739,Z1572,Z2690,Z3922⟩,⟨Z981,Z1784,(R Z2908 u118 118),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4023,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1027 u5 5),Z1863,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4098,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1261 121),(R (R Z2222 u105 105) u123 123),Z3519⟩,⟨(R Z601 u5 5),Z1419,Z2429,Z3791⟩,⟨(R u65 Z837 65),(R u128 Z1620 128),(R u50 Z2766 50),Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1077 6),(R u70 Z1938 70),(R u128 Z3308 128)⟩,⟨⟨Z440,Z4118,Z440,Z440⟩,(R (R Z1346 u25 25) u59 59),(R u44 Z2240 44),Z3579⟩,⟨(R u6 Z647 6),(R (R Z1477 u94 94) u125 125),(R u121 Z2532 121),Z3862⟩,⟨Z898,(R u65 Z1685 65),Z2837,Z3969⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4060,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1148 71),(R u71 Z1997 71),Z3353⟩,⟨⟨Z484,Z4139,Z484,Z484⟩,Z1379,(R u110 Z2366 110),Z3642⟩,⟨(R u7 Z706 7),Z1544,Z2632,Z3904⟩,⟨Z945,Z1754,Z2857,Z3987⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4079,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1196,Z2061,Z3425⟩,⟨Z526,Z1402,Z2393,Z3759⟩,⟨Z768,Z1578,(R Z2695 u114 114),Z3928⟩,⟨Z990,Z1798,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨Z35,Z4028,Z35,Z35⟩,Z1037,Z1889,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4103,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1292 u25 25) u58 58),(R u44 Z2227 44),Z3547⟩,⟨Z616,Z1423,Z2433,Z3817⟩,⟨Z856,(R u128 Z1633 128),Z2808,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4047,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1105 u94 94) u118 118),(R u110 (R u70 Z1949 70) 110),Z3317⟩,⟨⟨Z451,Z4123,Z451,Z451⟩,Z1354,Z2276,Z3603⟩,⟨(R u70 Z664 70),Z1482,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3866⟩,⟨Z916,(R u50 Z1701 50),Z2841,Z3973⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4065,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1155 71),(R u71 Z2003 71),Z3376⟩,⟨⟨Z496,Z4144,Z496,Z496⟩,Z1383,(R u126 (R u110 Z2371 110) 126),Z3661⟩,⟨(R u71 Z721 71),Z1561,(R Z2644 u123 123),Z3912⟩,⟨Z951,Z1768,Z2869,Z3991⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4084,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1212,(R (R (R Z2142 u41 41) u46 46) u58 58),Z3445⟩,⟨Z555,Z1406,Z2410,Z3763⟩,⟨Z787,Z1583,(R Z2723 u49 49),Z3933⟩,⟨Z994,Z1829,(R u61 (R u57 Z3117 57) 61),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4016,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z999,(R Z1847 u108 108),(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4090,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1249 121),(R (R Z2196 u41 41) u59 59),Z3505⟩,⟨(R Z576 u108 108),Z1412,Z2419,Z3780⟩,⟨(R u65 Z821 65),Z1590,(R (R Z2747 u118 118) u125 125),Z3943⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4034,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,(R Z1901 u69 69),(R u128 Z3300 128)⟩,⟨⟨(R u65 Z408 65),Z4109,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1318 u94 94) u122 122),(R u44 Z2233 44),Z3569⟩,⟨(R Z627 u69 69),(R u61 Z1444 61),(R u128 (R u110 Z2464 110) 128),Z3829⟩,⟨Z872,(R u1 Z1653 1),Z2814,Z3960⟩⟩,⟨⟨⟨Z189,Z4052,Z189,Z189⟩,(R u7 Z1127 7),(R u7 Z1976 7),Z3331⟩,⟨⟨Z463,Z4129,Z463,Z463⟩,(R Z1372 u123 123),(R u110 Z2311 110),Z3617⟩,⟨Z686,Z1534,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3881⟩,⟨Z929,Z1720,Z2847,Z3980⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4071,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1174,Z2025,Z3385⟩,⟨⟨Z507,Z4157,Z507,Z507⟩,Z1388,Z2383,Z3708⟩,⟨(R u71 Z730 71),Z1566,Z2681,Z3919⟩,⟨(R Z977 u52 52),Z1778,(R (R Z2885 u52 52) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1003,(R Z1851 u108 108),(R u128 Z3245 128)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4094,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1257 121),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3512⟩,⟨Z580,Z1416,Z2424,Z3786⟩,⟨(R u65 Z832 65),(R Z1610 u64 64),(R Z2752 u125 125),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4038,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1063 6),(R u6 Z1924 6),(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z427,Z4114,Z427,Z427⟩,Z1322,(R u44 Z2237 44),Z3575⟩,⟨Z633,Z1468,(R u121 Z2528 121),Z3859⟩,⟨(R Z894 u114 114),(R u65 Z1676 65),Z2833,Z3964⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4057,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),(R u71 Z1991 71),Z3339⟩,⟨⟨Z472,Z4135,Z472,Z472⟩,Z1376,(R u126 (R u110 Z2361 110) 126),Z3632⟩,⟨(R u7 Z697 7),Z1540,Z2624,Z3897⟩,⟨Z937,(R Z1744 u114 114),Z2854,Z3984⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4076,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1190,Z2042,Z3403⟩,⟨⟨Z519,Z4162,Z519,Z519⟩,Z1393,Z2388,Z3733⟩,⟨Z749,Z1573,Z2692,Z3923⟩,⟨Z984,Z1786,(R u121 Z2943 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4024,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,(R Z1874 u5 5),(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨Z368,Z4099,Z368,Z368⟩,Z1263,(R u44 Z2224 44),Z3521⟩,⟨(R Z602 u5 5),Z1420,Z2430,Z3792⟩,⟨Z840,(R u128 Z1622 128),(R Z2777 u62 62),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4043,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1086 70),(R u110 (R u70 Z1940 70) 110),(R u128 Z3309 128)⟩,⟨⟨Z443,Z4119,Z443,Z443⟩,(R Z1347 u59 59),(R u44 Z2241 44),Z3591⟩,⟨(R u6 Z650 6),(R (R Z1478 u94 94) u125 125),(R Z2537 u114 114),Z3863⟩,⟨Z905,(R Z1687 u105 105),Z2838,Z3970⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4062,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1150 71),(R u71 Z1999 71),Z3372⟩,⟨⟨Z486,Z4141,Z486,Z486⟩,Z1380,(R u126 (R u110 Z2367 110) 126),Z3644⟩,⟨(R u71 Z714 71),Z1545,Z2639,Z3906⟩,⟨Z947,Z1758,Z2859,Z3988⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4080,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1200,Z2063,Z3427⟩,⟨Z527,Z1403,Z2394,Z3760⟩,⟨Z771,Z1579,(R Z2696 u114 114),Z3929⟩,⟨Z991,Z1799,(R u128 Z3096 128),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4029,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1039,Z1890,(R u128 Z3295 128)⟩,⟨⟨(R u65 Z396 65),Z4104,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1293 u25 25) u58 58),(R u44 Z2228 44),Z3563⟩,⟨Z618,Z1426,Z2435,Z3823⟩,⟨(R u50 Z858 50),(R Z1634 u94 94),Z2810,Z3956⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,Z1110,Z1958,Z3318⟩,⟨⟨Z453,Z4124,Z453,Z453⟩,Z1360,(R u61 Z2292 61),Z3613⟩,⟨(R u110 (R u70 Z668 70) 110),Z1487,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3867⟩,⟨Z921,(R u50 Z1705 50),Z2843,Z3974⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4066,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1156 71),(R u71 Z2004 71),Z3378⟩,⟨⟨Z501,Z4146,Z501,Z501⟩,Z1384,(R u126 (R u110 Z2372 110) 126),Z3663⟩,⟨(R u71 Z723 71),Z1562,(R Z2645 u123 123),Z3914⟩,⟨Z952,Z1773,Z2875,Z3992⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4085,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1213,(R u110 Z2161 110),Z3446⟩,⟨Z561,Z1407,Z2412,Z3764⟩,⟨Z789,Z1584,Z2738,Z3934⟩,⟨Z995,Z1835,(R u61 (R u57 Z3118 57) 61),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4017,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1000,Z1848,Z3211⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4091,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1251 121),Z2214,Z3508⟩,⟨(R Z577 u108 108),Z1413,Z2420,Z3782⟩,⟨(R u65 Z824 65),Z1595,(R (R Z2748 u118 118) u125 125),Z3944⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4035,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),(R Z1902 u69 69),(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R Z417 u105 105),Z4110,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1319 u122 122),(R u44 Z2234 44),Z3570⟩,⟨(R Z628 u69 69),(R Z1449 u25 25),(R u128 Z2469 128),Z3830⟩,⟨Z873,(R (R Z1661 u41 41) u49 49),Z2817,Z3961⟩⟩,⟨⟨⟨Z190,Z4053,Z190,Z190⟩,(R u7 Z1129 7),(R u7 Z1977 7),Z3333⟩,⟨⟨Z466,Z4131,Z466,Z466⟩,(R Z1373 u123 123),(R (R Z2328 u105 105) u125 125),Z3619⟩,⟨(R u7 Z688 7),Z1535,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3883⟩,⟨Z931,Z1721,Z2849,Z3981⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4072,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1178,Z2028,Z3386⟩,⟨⟨Z510,Z4158,Z510,Z510⟩,Z1390,Z2384,Z3713⟩,⟨(R u71 Z732 71),Z1567,Z2682,Z3920⟩,⟨Z979,Z1780,(R u128 Z2890 128),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4021,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1004,Z1852,(R u128 Z3246 128)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4096,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1258 121),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3515⟩,⟨Z587,Z1417,Z2425,Z3787⟩,⟨(R u65 Z834 65),(R Z1612 u64 64),(R u50 Z2754 50),Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4039,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1069 6),(R Z1926 u46 46),(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨Z431,Z4115,Z431,Z431⟩,(R (R Z1344 u25 25) u59 59),(R u44 Z2238 44),Z3577⟩,⟨(R u6 Z638 6),Z1471,(R u121 Z2529 121),Z3860⟩,⟨(R Z895 u114 114),(R u65 Z1679 65),Z2835,Z3967⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4058,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1144 71),(R u71 Z1993 71),Z3341⟩,⟨⟨Z473,Z4136,Z473,Z473⟩,Z1377,(R u126 (R u110 Z2363 110) 126),Z3635⟩,⟨(R u7 Z703 7),Z1541,Z2626,Z3901⟩,⟨Z939,(R Z1745 u114 114),Z2855,Z3985⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4077,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1191,Z2043,Z3415⟩,⟨⟨Z521,Z4164,Z521,Z521⟩,Z1394,Z2390,Z3735⟩,⟨Z755,Z1575,Z2693,Z3924⟩,⟨Z985,Z1789,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4026,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1034,Z1881,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u1 Z370 1),Z4101,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1269,(R u44 Z2225 44),Z3524⟩,⟨Z609,Z1421,Z2431,Z3801⟩,⟨Z845,(R u128 Z1623 128),Z2806,Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4044,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1089 70),(R u70 Z1944 70),(R u128 Z3310 128)⟩,⟨⟨Z448,Z4120,Z448,Z448⟩,Z1350,(R u44 Z2242 44),Z3598⟩,⟨(R Z656 u46 46),(R (R Z1479 u94 94) u125 125),(R u50 Z2560 50),Z3864⟩,⟨Z907,Z1693,Z2839,Z3971⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4063,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),(R u71 Z2000 71),Z3373⟩,⟨⟨Z490,Z4142,Z490,Z490⟩,Z1381,(R u110 Z2368 110),Z3645⟩,⟨(R u71 Z717 71),Z1546,(R Z2641 u123 123),Z3908⟩,⟨Z948,Z1760,Z2862,Z3989⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4081,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1202,Z2117,Z3437⟩,⟨Z548,Z1404,Z2401,Z3761⟩,⟨Z777,Z1581,(R Z2699 u114 114),Z3930⟩,⟨Z992,(R u44 Z1801 44),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4031,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1041,Z1892,(R u128 Z3296 128)⟩,⟨⟨(R u65 Z399 65),Z4105,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1295 u58 58),(R u44 Z2229 44),Z3564⟩,⟨Z619,Z1428,Z2444,Z3826⟩,⟨(R u50 Z860 50),Z1640,Z2811,Z3957⟩⟩,⟨⟨⟨Z163,Z4049,Z163,Z163⟩,(R u7 Z1116 7),(R u7 Z1965 7),Z3319⟩,⟨⟨Z457,Z4126,Z457,Z457⟩,Z1365,(R (R Z2298 u41 41) u46 46),Z3614⟩,⟨(R u70 Z670 70),Z1492,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3868⟩,⟨Z925,(R u50 Z1707 50),Z2844,Z3977⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4067,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1158,Z2005,Z3380⟩,⟨⟨Z503,Z4153,Z503,Z503⟩,Z1385,(R u126 (R u110 Z2374 110) 126),Z3674⟩,⟨(R u71 Z726 71),Z1563,(R Z2646 u123 123),Z3916⟩,⟨(R Z973 u52 52),Z1774,(R (R Z2880 u52 52) u64 64),Z3993⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4086,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1214,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3456⟩,⟨Z564,Z1409,Z2413,Z3775⟩,⟨Z790,Z1585,Z2739,Z3937⟩,⟨Z996,Z1837,(R u61 (R u57 Z3122 57) 61),Z4013⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
