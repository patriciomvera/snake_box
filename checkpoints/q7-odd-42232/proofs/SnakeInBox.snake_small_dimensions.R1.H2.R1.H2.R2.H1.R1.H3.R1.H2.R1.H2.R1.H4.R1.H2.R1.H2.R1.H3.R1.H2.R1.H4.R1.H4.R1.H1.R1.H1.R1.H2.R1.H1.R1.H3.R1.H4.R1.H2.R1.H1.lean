import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2476017 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12215001142) (lf 155653) (lf 155653)) (lf 12685025453) (lf 5839167571) (lf 208915598639164)) (node (node (lf 1695903) (lf 116560715481146) (lf 1695903) (lf 1695903)) (lf 11437260579666835947542) (lf 53332555816989) (lf 3359011)) (node (node (lf 50029859659795) (lf 17047715964) (lf 50029859659795) (lf 50029859659795)) (lf 4228341791) (lf 6913024067) (lf 3178841)) (node (lf 88253503491431971867082756) (lf 128106595147973) (lf 132507057873069) (lf 11275378728))) (node (node (node (lf 172037) (lf 16107044881) (lf 172037) (lf 172037)) (lf 12819243183) (lf 6241820741) (lf 141304359002337)) (node (node (lf 1812127763) (lf 131954818023496) (lf 1812127763) (lf 1812127763)) (lf 3825639465) (lf 139103322218653) (lf 3457325)) (node (lf 12684894365) (lf 1441185969646010400) (lf 1612345298024710182) (lf 3359079)) (node (lf 96218610196643) (lf 12175328513094859710530) (lf 140203907735759) (lf 15435874309))) (node (node (node (lf 9740205138888510980100) (lf 126455112319016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1080961229026328720) (lf 14899929238) (lf 3260675)) (node (node (lf 14295670933) (lf 128657222615126) (lf 14295670933) (lf 14295670933)) (lf 1531963) (lf 123710025162959) (lf 3391803)) (node (lf 12819112095) (lf 5167980613) (lf 136905372803241) (lf 3539313)) (node (lf 10920724715757726105608) (lf 5436465227) (lf 9445818464107210014896) (lf 12080021511))) (node (node (node (lf 1417373) (lf 136351522422836) (lf 1417373) (lf 1417373)) (lf 11363464596172608782372) (lf 1794139) (lf 3162383)) (node (node (lf 118209782210711) (lf 138553498501216) (lf 118209782210711) (lf 118209782210711)) (lf 4094074925) (lf 6510223393) (lf 3342663)) (node (lf 3422855203) (lf 127007083520195) (lf 7584194667) (lf 3375485)) (node (lf 10994520702001000833058) (lf 62127843434569) (lf 140754200363192) (lf 15436144742)))) (node (node (node (node (lf 1204357) (lf 13422960712) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 6107619411) (lf 17249050845)) (node (node (lf 139273) (lf 126456320278586) (lf 139273) (lf 139273)) (lf 104465954168998) (lf 68725718605901) (lf 3211559)) (node (lf 10404368998033204142098) (lf 34638576148511) (lf 7315677221) (lf 3490139)) (node (lf 99517413531813) (lf 128106595131529) (lf 62129856929895) (lf 12214902838))) (node (node (node (lf 1220741) (lf 16912449553) (lf 1220741) (lf 1220741)) (lf 12819226791) (lf 121510330671253) (lf 141304224751857)) (node (node (lf 84672462880915) (lf 117661971955796) (lf 84672462880915) (lf 84672462880915)) (lf 11511308765289750364200) (lf 9298167940976811278492) (lf 3391797)) (node (lf 14832607389) (lf 1597507) (lf 130857454854342) (lf 3539303)) (node (lf 127005338443943) (lf 6241787981) (lf 140203773452495) (lf 16107044869))) (node (node (node (lf 368657) (lf 138549740404776) (lf 368657) (lf 368657)) (lf 3557187603) (lf 6510272597) (lf 3449251)) (node (node (lf 47832446984211) (lf 17047404630) (lf 47832446984211) (lf 47832446984211)) (lf 11584834534455804051482) (lf 140202833862815) (lf 3375425)) (node (lf 14966579351) (lf 117111478853827) (lf 1080992019110232232) (lf 3473779)) (node (lf 101716705222823) (lf 5302214727) (lf 9445818463007429755056) (lf 12482723847))) (node (node (node (lf 253969) (lf 109963377180726) (lf 253969) (lf 253969)) (lf 11363464596172608667668) (lf 52232909905995) (lf 3178773)) (node (node (lf 12416458903) (lf 136354877866086) (lf 12416458903) (lf 12416458903)) (lf 8389107741) (lf 141302345490593) (lf 3244363)) (node (lf 87650737709102135901454371) (lf 127008023044291) (lf 7315742797) (lf 3473789)) (node (lf 3288703019) (lf 62128917192777) (lf 2072763) (lf 16107233392)))) (node (node (node (node (lf 1335431) (lf 14362484822) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 6107586579) (lf 17249067199)) (node (node (lf 1187977) (lf 138550948364346) (lf 1187977) (lf 1187977)) (lf 104465886920854) (lf 68725987057693) (lf 3408169)) (node (lf 6241361947) (lf 140200551833775) (lf 195720318304292) (lf 3490145)) (node (lf 30239321546787) (lf 1044945627757707400) (lf 62129856897071) (lf 13422862408))) (node (node (node (lf 188423) (lf 98967321215016) (lf 188423) (lf 188423)) (lf 7583703087) (lf 14295793812) (lf 1157564759124410592)) (node (node (lf 46732801187861) (lf 128657088397396) (lf 46732801187861) (lf 46732801187861)) (lf 12416639145) (lf 53332690034767) (lf 3359031)) (node (lf 4228128799) (lf 97322144410151951708749891) (lf 130857387475110) (lf 3342701)) (node (lf 127005875364007) (lf 100344827939109294114947140) (lf 1657386792662171696) (lf 16912449541))) (node (node (node (lf 630829) (lf 109963242962996) (lf 630829) (lf 630829)) (lf 3959840803) (lf 8120967255) (lf 3383707)) (node (node (lf 10671546515) (lf 131956025983066) (lf 10671546515) (lf 10671546515)) (lf 1548349) (lf 140202699579599) (lf 3522881)) (node (lf 6509830173) (lf 954875284410613892) (lf 59930565173291) (lf 3375481)) (node (lf 8560081976655523119240) (lf 7449862223) (lf 203416228479026) (lf 14227767303))) (node (node (node (lf 9961593105864873607174) (lf 123157516910646) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103366241058964) (lf 12765570287955625000986) (lf 3162391)) (node (node (lf 101165808402580) (lf 136355146301546) (lf 101165808402580) (lf 101165808402580)) (lf 103916399665309) (lf 1153045214564941984) (lf 3211601)) (node (lf 1351717) (lf 1646665) (lf 7584194605) (lf 57349)) (node (lf 7315267629) (lf 123709085573321) (lf 1925339) (lf 16912539772)))) (node (node (node (node (lf 1597603) (lf 15435874321) (lf 1597603) (lf 1597603)) (lf 7449468967) (lf 5704933397) (lf 17114718399)) (node (node (lf 1543675923) (lf 119860189937736) (lf 1543675923) (lf 1543675923)) (lf 66524279136309) (lf 139103053766869) (lf 3162411)) (node (lf 6241361941) (lf 4228358193) (lf 61029808365607) (lf 3424613)) (node (lf 56628540137507) (lf 58829979623499) (lf 140203907735787) (lf 14362386518))) (node (node (node (lf 1237127) (lf 116559507521576) (lf 1237127) (lf 1237127)) (lf 91882494582086001678942224) (lf 5839052823) (lf 3187075)) (node (node (lf 14295408787) (lf 17047388244) (lf 14295408787) (lf 14295408787)) (lf 136901614280873) (lf 123710025195735) (lf 3506487)) (node (lf 4228112407) (lf 42336097181763) (lf 136904835915977) (lf 3441009)) (node (lf 31338833174565) (lf 14832738501) (lf 1657386792527724592) (lf 139271))) (node (node (node (lf 1679505) (lf 123157382692916) (lf 1679505) (lf 1679505)) (lf 33538661834789) (lf 8120868937) (lf 3244301)) (node (node (lf 14429708439) (lf 126458870415456) (lf 14429708439) (lf 14429708439)) (lf 33539064504349) (lf 9371950412022486253726) (lf 3342661)) (node (lf 1008894837821505680) (lf 56630687883331) (lf 13355938164705535475754) (lf 3473785)) (node (lf 1400875) (lf 14966972615) (lf 17181909224) (lf 14630469639))) (node (node (node (lf 1302663) (lf 136351656640566) (lf 1302663) (lf 1302663)) (lf 34638307680295) (lf 1810525) (lf 3277083)) (node (node (lf 32437673631771) (lf 138554572243056) (lf 32437673631771) (lf 32437673631771)) (lf 1135011022429847708) (lf 876643) (lf 3490133)) (node (lf 3557072931) (lf 44535120437257) (lf 8389500973) (lf 1187845)) (node (lf 90673421238059478307651620) (lf 132506252353737) (lf 2072701) (lf 11275477032))))) (node (node (node (node (node (lf 286727) (lf 12482723857) (lf 286727) (lf 286727)) (lf 15906250925) (lf 6107603027) (lf 1711436585126035516)) (node (node (lf 1695919) (lf 117660227125306) (lf 1695919) (lf 1695919)) (lf 11437233557518980268054) (lf 51133398294605) (lf 3178789)) (node (lf 50031738740763) (lf 4228309039) (lf 6913024035) (lf 3359067)) (node (lf 95119098552483) (lf 128107132035271) (lf 139104396091597) (lf 12080021509))) (node (node (node (lf 303109) (lf 16107315312) (lf 303109) (lf 303109)) (lf 16040468655) (lf 6241820693) (lf 141304358969585)) (node (node (lf 3422773267) (lf 136352864600136) (lf 3422773267) (lf 3422773267)) (lf 8120639541) (lf 139103053717709) (lf 3244337)) (node (lf 14832378013) (lf 1441185969645944864) (lf 13208364209366475784230) (lf 3408231)) (node (lf 100616656707747) (lf 981897982156300482) (lf 140203907735727) (lf 15436128358))) (node (node (node (lf 13490266249) (lf 128654135607336) (lf 13490266249) (lf 13490266249)) (lf 3691421747) (lf 14430027926) (lf 3293443)) (node (node (lf 117110136348821) (lf 131955757547606) (lf 117110136348821) (lf 117110136348821)) (lf 33539064487979) (lf 140202833862871) (lf 3440955)) (node (lf 14966595743) (lf 5704851525) (lf 132506789159081) (lf 3359091)) (node (lf 10920724719606218145800) (lf 5436465223) (lf 8892402629997261095088) (lf 12080701492))) (node (node (node (lf 1679517) (lf 138550545711156) (lf 1679517) (lf 1679517)) (lf 11363464596172608782356) (lf 52233044189259) (lf 3211535)) (node (node (lf 7896026205551422750854) (lf 17047486560) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094074909) (lf 12986944728738600452128) (lf 3408201)) (node (lf 2886000675) (lf 118211393167559) (lf 68727060930667) (lf 3391869)) (node (lf 10994736874783114616866) (lf 62128917192783) (lf 2089213) (lf 15704342535)))) (node (node (node (node (lf 1335429) (lf 14227767313) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 5839151171) (lf 141304224522429)) (node (node (lf 270353) (lf 128655343566906) (lf 270353) (lf 270353)) (lf 104465954168982) (lf 68725718605853) (lf 3227943)) (node (lf 102815008776339) (lf 105015911309487) (lf 6644342821) (lf 3277149)) (node (lf 774711505958748292) (lf 1044949476249747652) (lf 62129856929871) (lf 12482723845))) (node (node (node (lf 1351813) (lf 16912621692) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 14765695172) (lf 141304224751841)) (node (node (lf 1220629) (lf 119860995244116) (lf 1220629) (lf 1220629)) (lf 101717107974313) (lf 9298154428528259072156) (lf 3424565)) (node (lf 1302559) (lf 4765294659) (lf 130857454854310) (lf 3359083)) (node (lf 127005875314855) (lf 6241755205) (lf 140203773452463) (lf 16107217008))) (node (node (node (lf 630801) (lf 17047027752) (lf 630801) (lf 630801)) (lf 3959873587) (lf 5839167561) (lf 3482023)) (node (node (lf 47832447049751) (lf 123159932829786) (lf 47832447049751) (lf 47832447049751)) (lf 11584834534455803985946) (lf 122610245099727) (lf 3408193)) (node (lf 14966841503) (lf 117111747289283) (lf 1925227) (lf 3506547)) (node (lf 128104447402121) (lf 7449731147) (lf 811091) (lf 12483354682))) (node (node (node (lf 385041) (lf 116560447045686) (lf 385041) (lf 385041)) (lf 103366442524836) (lf 52232909905947) (lf 3195157)) (node (node (lf 12416458901) (lf 138553901154406) (lf 12416458901) (lf 12416458901)) (lf 68723570810925) (lf 141302345474209) (lf 3342667)) (node (lf 11208532131) (lf 127008023109831) (lf 7315742765) (lf 3506557)) (node (lf 3020251173) (lf 101553310987325458780586000) (lf 2089195) (lf 16643981319)))) (node (node (node (node (lf 1597575) (lf 14630469649) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 1744981) (lf 141304358887647)) (node (node (lf 1319057) (lf 17047175226) (lf 1319057) (lf 1319057)) (lf 1515577) (lf 68725718556701) (lf 3424553)) (node (lf 2214830101) (lf 140200551833759) (lf 195719646969892) (lf 3514795)) (node (lf 56627600613411) (lf 1044949476249747592) (lf 61030076833871) (lf 14227767301))) (node (node (node (lf 319495) (lf 100066832859176) (lf 319495) (lf 319495)) (lf 3288703017) (lf 120960574849172) (lf 1157564759124345056)) (node (node (lf 10182836931262867980292) (lf 131955623329876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 136901614297257) (lf 53332690034719) (lf 3408183)) (node (lf 2080595991) (lf 13356277955) (lf 136905372803303) (lf 3285391)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 13577312605488510795824) (lf 16912523388))) (node (node (node (lf 9887797121271134814212) (lf 116560312827956) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959840787) (lf 8120885321) (lf 3227913)) (node (node (lf 12282159251) (lf 136354072559706) (lf 12282159251) (lf 12282159251)) (lf 4094124085) (lf 140202699579551) (lf 3547567)) (node (lf 10625756950164884652048) (lf 1630279) (lf 61030076801099) (lf 3408249)) (node (lf 8560118005452542083208) (lf 14027448519) (lf 2039929) (lf 14228185172))) (node (node (node (lf 1302673) (lf 126456051843126) (lf 1302673) (lf 1302673)) (lf 846777897163456660) (lf 12765570287955624935450) (lf 3211543)) (node (node (lf 101165137297544) (lf 138554169589866) (lf 101165137297544) (lf 101165137297544)) (lf 139100905971885) (lf 1153045214564843680) (lf 3244369)) (node (lf 29139809902627) (lf 4899528773) (lf 68727060930637) (lf 1105925)) (node (lf 4094009381) (lf 132505178595529) (lf 1925307) (lf 2080775)))) (node (node (node (node (lf 873787397950718084) (lf 15436226662) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 51132995625029) (lf 17114587327)) (node (node (lf 1812111379) (lf 123158724870216) (lf 1812111379) (lf 1812111379)) (lf 3825655849) (lf 123709890928845) (lf 3195179)) (node (lf 6241624093) (lf 4228325425) (lf 56631493189671) (lf 3457381)) (node (lf 56628540203047) (lf 58829979639883) (lf 140203907735783) (lf 14630469637))) (node (node (node (lf 1368199) (lf 117659019165736) (lf 1368199) (lf 1368199)) (lf 132503030849705) (lf 12617996332616565440534) (lf 3195139)) (node (node (lf 117110136283283) (lf 119861129461846) (lf 117110136283283) (lf 117110136283283)) (lf 16711622837) (lf 123710025195727) (lf 3522871)) (node (lf 86441664369572614550798358) (lf 4899512387) (lf 136904835915945) (lf 3457393)) (node (lf 89462576903014139050622984) (lf 15906480325) (lf 141303419363561) (lf 1187975))) (node (node (node (lf 1286277) (lf 126455917625396) (lf 1286277) (lf 1286277)) (lf 33538661834773) (lf 8120967241) (lf 3260685)) (node (node (lf 14429905047) (lf 128657893703776) (lf 14429905047) (lf 14429905047)) (lf 68723570860085) (lf 1843297) (lf 3211591)) (node (lf 1335331) (lf 56630687948871) (lf 13355929156955920744490) (lf 3539321)) (node (lf 58827831877675) (lf 16040714439) (lf 140754200363192) (lf 15033171975))) (node (node (node (lf 1433735) (lf 138550679928886) (lf 1433735) (lf 1433735)) (lf 34638307581975) (lf 53332555817045) (lf 3490077)) (node (node (lf 50029859676187) (lf 17047617648) (lf 50029859676187) (lf 50029859676187)) (lf 1564735) (lf 811075) (lf 3359063)) (node (lf 3020234789) (lf 4899512329) (lf 110016824881924623630434348) (lf 1089553)) (node (lf 11879686315) (lf 8265082710607389065360) (lf 68726792364093) (lf 12080021521))))) (node (node (node (node (node (lf 286739) (lf 12483436602) (lf 286739) (lf 286739)) (lf 12684992677) (lf 5704933443) (lf 1711436585126035516)) (node (node (lf 927837191354318982) (lf 119859250413626) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015777091751) (lf 68725718605909) (lf 3227941)) (node (lf 50031738707987) (lf 4228309023) (lf 7181459523) (lf 3391835)) (node (lf 99517145063587) (lf 114912455614601) (lf 1135037413930401964) (lf 12080685108))) (node (node (node (lf 565253) (lf 16643981329) (lf 565253) (lf 565253)) (lf 11745452199) (lf 5704818709) (lf 141304358969569)) (node (node (lf 5570256915) (lf 138551887888456) (lf 5570256915) (lf 5570256915)) (lf 66524279119913) (lf 139103053717661) (lf 3277107)) (node (lf 12684861589) (lf 1441185969377509408) (lf 128108608413863) (lf 3424615)) (node (lf 127004935774371) (lf 5167996997) (lf 140203773485287) (lf 15704342533))) (node (node (node (lf 7379454313395251101828) (lf 131952670539816) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3959857203) (lf 122060220711062) (lf 3326211)) (node (node (lf 7822230220957683957892) (lf 136353804124246) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 32439015923739) (lf 123710025162911) (lf 3522875)) (node (lf 14966579355) (lf 5704884293) (lf 136904835670185) (lf 3391859)) (node (lf 10920724719606218129416) (lf 6376005711) (lf 9445818464107209818288) (lf 12214255623))) (node (node (node (lf 1679533) (lf 17047126068) (lf 1679533) (lf 1679533)) (lf 11363446580124630417428) (lf 51133398278219) (lf 3244303)) (node (node (lf 10805764245) (lf 128658296356966) (lf 10805764245) (lf 10805764245)) (lf 8389107765) (lf 141302345490653) (lf 3162443)) (node (lf 3422871587) (lf 127007486189767) (lf 62129722712109) (lf 3416479)) (node (lf 96218878664867) (lf 62127843418185) (lf 2072811) (lf 15704580202)))) (node (node (node (node (lf 1597573) (lf 14228267092) (lf 1597573) (lf 1597573)) (lf 3288719403) (lf 5839151123) (lf 1153060608667254972)) (node (node (lf 401425) (lf 131953878499386) (lf 401425) (lf 401425)) (lf 101167352037526) (lf 68725987057749) (lf 3309863)) (node (lf 1946378261) (lf 105015911309471) (lf 7315431461) (lf 3318163)) (node (lf 810742502000967812) (lf 936859236700815496) (lf 62129856929839) (lf 12483338298))) (node (node (node (lf 1613957) (lf 2080785) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 120960574849172) (lf 141304224686305)) (node (node (lf 46731190509587) (lf 123159530176596) (lf 46731190509587) (lf 46731190509587)) (lf 12416639157) (lf 1826911) (lf 3473717)) (node (lf 2214846491) (lf 5033730115) (lf 127558852591782) (lf 3391851)) (node (lf 127005338427555) (lf 7315497029) (lf 1974385) (lf 16643981317))) (node (node (node (lf 368645) (lf 100067638165556) (lf 368645) (lf 368645)) (lf 3691405347) (lf 8120885333) (lf 3514795)) (node (node (lf 10256777031044682629126) (lf 126458467762266) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11584825526706189451290) (lf 140202699612375) (lf 3440961)) (node (lf 1318945) (lf 117111747322053) (lf 61030211084363) (lf 3539315)) (node (lf 128104447385737) (lf 6375989319) (lf 811059) (lf 13422362631))) (node (node (node (lf 647185) (lf 117659958689846) (lf 647185) (lf 647185)) (lf 103366442524820) (lf 52232909840411) (lf 3227925)) (node (node (lf 12416360585) (lf 17047535718) (lf 12416360585) (lf 12416360585)) (lf 68723570810909) (lf 1153045214564942032) (lf 3457357)) (node (lf 11476967587) (lf 8486430125394151096454) (lf 8389533805) (lf 3539325)) (node (lf 7315234859) (lf 101553901283135817486237712) (lf 2089179) (lf 16644104312)))) (node (node (node (node (lf 1335443) (lf 15033171985) (lf 1335443) (lf 1335443)) (lf 4228243499) (lf 6241820755) (lf 141304358756543)) (node (node (lf 1450129) (lf 116561655005256) (lf 1450129) (lf 1450129)) (lf 3825655861) (lf 105180088500219139439820828) (lf 3457321)) (node (lf 4093911069) (lf 860289795624386718) (lf 195720318058532) (lf 3375461)) (node (lf 56628003282983) (lf 1044949476249731208) (lf 61030076833839) (lf 14228168788))) (node (node (node (lf 581639) (lf 102265856147496) (lf 581639) (lf 581639)) (lf 7583703085) (lf 120960574849172) (lf 1157563659344281824)) (node (node (lf 10182981046450943836164) (lf 136353669906516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16711622839) (lf 52232909938767) (lf 3424567)) (node (lf 4228112411) (lf 13624729795) (lf 132506789404873) (lf 3375473)) (node (lf 1384489) (lf 14832771277) (lf 13577312605488510795824) (lf 2080773))) (node (node (node (lf 1286289) (lf 117659824472116) (lf 1286289) (lf 1286289)) (lf 92484965266054652776169490) (lf 6510256201) (lf 3178765)) (node (node (lf 14429642899) (lf 138553095848026) (lf 14429642899) (lf 14429642899)) (lf 4094124077) (lf 8265145767599913156766) (lf 3457347)) (node (lf 15100813471) (lf 56629748359235) (lf 61030076604459) (lf 3424633)) (node (lf 8560118009301034123400) (lf 14966989007) (lf 25233924152) (lf 14362001415))) (node (node (node (lf 1433745) (lf 128655075131446) (lf 1433745) (lf 1433745)) (lf 1499191) (lf 12765561280206010400794) (lf 3227927)) (node (node (lf 101165808402568) (lf 17047568490) (lf 101165808402568) (lf 101165808402568)) (lf 139100905971869) (lf 1153045214430625952) (lf 3342673)) (node (lf 2751766563) (lf 40136939708425) (lf 68727060930605) (lf 1089543)) (node (lf 7315234853) (lf 132505178579145) (lf 1794235) (lf 2080903)))) (node (node (node (node (lf 1089541) (lf 15704342545) (lf 1089541) (lf 1089541)) (lf 11879702699) (lf 51132995624981) (lf 1153061708313116862)) (node (node (lf 3422724115) (lf 126457259802696) (lf 3422724115) (lf 3422724115)) (lf 8120639543) (lf 139103322218709) (lf 3244331)) (node (lf 85837127663781805736280084) (lf 3825606689) (lf 1612349146651181126) (lf 3506533)) (node (lf 88858040197222780681601030) (lf 58829979607107) (lf 132507192058063) (lf 15033171973))) (node (node (node (lf 1630343) (lf 119858042454056) (lf 1630343) (lf 1630343)) (lf 132503030833321) (lf 122609976533143) (lf 3219847)) (node (node (lf 12147990677) (lf 123159664394326) (lf 12147990677) (lf 12147990677)) (lf 16711622825) (lf 140202833862875) (lf 3178809)) (node (lf 10805829787) (lf 5167947843) (lf 128108608430249) (lf 3482023)) (node (lf 10920724719606218145828) (lf 15906611405) (lf 132507192074449) (lf 11274616839))) (node (node (node (lf 1417349) (lf 128654940913716) (lf 1417349) (lf 1417349)) (lf 29140480991253) (lf 1549304248285167688) (lf 3293453)) (node (node (lf 118208171532435) (lf 131956428636256) (lf 118208171532435) (lf 118208171532435)) (lf 68723570860077) (lf 6510338129) (lf 3227975)) (node (lf 2617548835) (lf 98530627489893313900199942) (lf 1071986469458493610) (lf 3187075)) (node (lf 58827831894059) (lf 16040845519) (lf 17181909176) (lf 15033491552))) (node (node (node (lf 1695879) (lf 17047142454) (lf 1695879) (lf 1695879)) (lf 93694038668630720082395158) (lf 53332555817037) (lf 3522847)) (node (node (lf 50029725442067) (lf 138555109113976) (lf 50029725442067) (lf 50029725442067)) (lf 4228341815) (lf 811043) (lf 3473751)) (node (lf 3557105701) (lf 12101424440460528091144) (lf 139104396091627) (lf 1187973)) (node (lf 11611234469) (lf 8855378520966094717072) (lf 208915598770268) (lf 12080783412))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422362641) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 5704933395) (lf 1711436585126035516)) (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 105015642742935) (lf 51133398294557) (lf 3309861)) (node (lf 10404224882845128286226) (lf 34638576148527) (lf 7181459491) (lf 3440987)) (node (lf 99517413499043) (lf 128106595147913) (lf 1957999) (lf 12214255621))) (node (node (node (lf 1122437) (lf 16644186232) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 12544200348022960848916) (lf 141304358904033)) (node (node (lf 10134659219) (lf 17047289928) (lf 10134659219) (lf 10134659219)) (lf 8120639529) (lf 8265136760400524181660) (lf 3375413)) (node (lf 14832345237) (lf 1441184869865881632) (lf 131407143297191) (lf 3457383)) (node (lf 100617059377319) (lf 5436448837) (lf 131407411994799) (lf 15704563818))) (node (node (node (lf 237585) (lf 136350717116456) (lf 237585) (lf 237585)) (lf 3557187619) (lf 122060220711062) (lf 3416479)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 11584834534455804051498) (lf 140202833862863) (lf 3350935)) (node (lf 12819095703) (lf 97926090784102505085681668) (lf 1117024664621465768) (lf 3424627)) (node (lf 97318121824421) (lf 7449747535) (lf 9445818464106941382832) (lf 12214919222))) (node (node (node (lf 918828892453732484) (lf 102266795671606) (lf 918828892453732484) (lf 918828892453732484)) (lf 11363464594523139899412) (lf 51133398278171) (lf 3293455)) (node (node (lf 12416376981) (lf 131956831289446) (lf 12416376981) (lf 12416376981)) (lf 8389107757) (lf 123710025113761) (lf 3195211)) (node (lf 6644129827) (lf 127008023060679) (lf 8389501035) (lf 3441021)) (node (lf 1417261) (lf 62128917192781) (lf 2072795) (lf 16107044871)))) (node (node (node (node (lf 1204359) (lf 14362001425) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 6107586627) (lf 17249067231)) (node (node (lf 663569) (lf 136351925076026) (lf 663569) (lf 663569)) (lf 855785096552431766) (lf 68725987057741) (lf 3375401)) (node (lf 4093878299) (lf 140200551866551) (lf 195720318304324) (lf 3408225)) (node (lf 1368103) (lf 8560226109437932765320) (lf 62129856897103) (lf 13422362629))) (node (node (node (lf 73735) (lf 2080913) (lf 73735) (lf 73735)) (lf 1450033) (lf 14765695124) (lf 141303956250849)) (node (node (lf 46732801122323) (lf 126458065109076) (lf 46732801122323) (lf 46732801122323)) (lf 136901614297269) (lf 53332690034775) (lf 3522869)) (node (lf 2214846487) (lf 5033746499) (lf 1071984270166769830) (lf 3457387)) (node (lf 127005875298467) (lf 7315628109) (lf 1657386792662171728) (lf 16644087928))) (node (node (node (lf 368669) (lf 102266661453876) (lf 368669) (lf 368669)) (lf 3691405331) (lf 6510272585) (lf 3547567)) (node (node (lf 10256777044238822162438) (lf 128657491050586) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 855787295844155546) (lf 122610245099679) (lf 3473729)) (node (lf 6509830175) (lf 918844288368394372) (lf 61030211084331) (lf 3252619)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 679987) (lf 13422878792))) (node (node (node (lf 385055) (lf 119858981978166) (lf 385055) (lf 385055)) (lf 101167217803412) (lf 12765570287955625001034) (lf 3277077)) (node (node (lf 87970997764232) (lf 131957099724906) (lf 87970997764232) (lf 87970997764232)) (lf 103916399665325) (lf 1013431976714698912) (lf 3178833)) (node (lf 93469629776035) (lf 8486466157489704943750) (lf 7584194637) (lf 3383707)) (node (lf 3288703013) (lf 114912858317001) (lf 2089147) (lf 16912449543)))) (node (node (node (node (lf 1597587) (lf 15033573472) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 5704933445) (lf 17114718431)) (node (node (lf 1712273) (lf 117661166649416) (lf 1712273) (lf 1712273)) (lf 31339772813353) (lf 123709890978005) (lf 3522857)) (node (lf 6241394717) (lf 1144019321196232862) (lf 1892455) (lf 3391845)) (node (lf 56628540153895) (lf 50033081294923) (lf 132507192090855) (lf 14362001413))) (node (node (node (lf 1122439) (lf 109962437656616) (lf 1122439) (lf 1122439)) (lf 7583703081) (lf 1761367) (lf 3162371)) (node (node (lf 12147925139) (lf 138552693194836) (lf 12147925139) (lf 12147925139)) (lf 12416622761) (lf 52232909938719) (lf 3473719)) (node (lf 6375596059) (lf 1613893) (lf 132506789404841) (lf 3408241)) (node (lf 26940786663461) (lf 15906513101) (lf 1657386792661942320) (lf 2080901))) (node (node (node (lf 1417361) (lf 119858847760436) (lf 1417361) (lf 1417361)) (lf 1482805) (lf 8120967253) (lf 3195149)) (node (node (lf 12282224791) (lf 17047437402) (lf 12282224791) (lf 12282224791)) (lf 8389107771) (lf 9371954918370892693662) (lf 3178821)) (node (lf 15100813469) (lf 56630687899719) (lf 13355938164705535475786) (lf 3449251)) (node (lf 8560118009301034107016) (lf 13893198023) (lf 141303956185273) (lf 14362402902))) (node (node (node (lf 1695889) (lf 131953610063926) (lf 1695889) (lf 1695889)) (lf 31339772698647) (lf 12765570287405265141786) (lf 3244315)) (node (node (lf 101165808386184) (lf 136355548954736) (lf 101165808386184) (lf 101165808386184)) (lf 851282596235411612) (lf 843875) (lf 3424597)) (node (lf 3020202019) (lf 5436416069) (lf 8389501005) (lf 139269)) (node (lf 7315365933) (lf 132506252353741) (lf 1144052859522465978) (lf 11274616849)))) (node (node (node (node (lf 73733) (lf 15704662122) (lf 73733) (lf 73733)) (lf 11879702695) (lf 46734814781461) (lf 141304359002361)) (node (node (lf 5570207763) (lf 128656283091016) (lf 5570207763) (lf 5570207763)) (lf 66524279136297) (lf 123709890928797) (lf 3309867)) (node (lf 10805813397) (lf 1441185969646010416) (lf 1612349146651181094) (lf 3539301)) (node (lf 88859811120685952352403462) (lf 12175256455500821782594) (lf 132507192058031) (lf 15033475168))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 797232803100295312) (lf 14899929286) (lf 3227907)) (node (node (lf 14295474325) (lf 126458199326806) (lf 14295474325) (lf 14295474325)) (lf 1116994424628740264) (lf 123710025195679) (lf 3359035)) (node (lf 10805829783) (lf 5704818755) (lf 136905372803273) (lf 3506545)) (node (lf 10920688686960707141640) (lf 1695823) (lf 9445818464107210014928) (lf 11275395112))) (node (node (node (lf 1679493) (lf 131953475846196) (lf 1679493) (lf 1679493)) (lf 33538661720085) (lf 1549304248956272712) (lf 3326221)) (node (node (lf 118209782145171) (lf 136354475212896) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860061) (lf 53332689952801) (lf 3293511)) (node (lf 2885984291) (lf 118210990497987) (lf 1941613) (lf 3219847)) (node (lf 58827831861283) (lf 1712209) (lf 16712007864) (lf 15435874311))) (node (node (node (lf 1433759) (lf 109963645616186) (lf 1433759) (lf 1433759)) (lf 11437260579666835947558) (lf 68725987057755) (lf 3211553)) (node (node (lf 50031738724379) (lf 17047683192) (lf 50031738724379) (lf 50031738724379)) (lf 4228341807) (lf 7181492323) (lf 3490135)) (node (lf 3557138469) (lf 114912455614661) (lf 132507057873101) (lf 11274616837)) (node (lf 11879686309) (lf 8855446076609906966672) (lf 208915598770236) (lf 12214255633))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22d4462844911bd 0x115c22688bc9207 0x22a422888ac920b 0x2132481c903120a) (w 0x226a483c29d0546 0x225a484c45108a6 0x242648488bd08b6 0x10c2485c2a71065)) (q (w 0x614137490d8182 0x244605d8430921f 0x3d2489c0db0885 0x1dbc3a849158562) (w 0x245e2e885d50e86 0x17f448cc6490ecd 0x247633180709237 0x1c431d875f0cc5))) (q (q (w 0xd0c44d491f800e 0x248e1b3843e9243 0x15b4492c2e50bfd 0x24a63b786b0924f) (w 0x24b613f892b8ea2 0x14c31b875d0ca9 0x1a498c007125f 0x162428f46378c6e)) (q (w 0x14c31e86569267 0x24ba331c6630caf 0x1a497c00702fe 0x24d631e80af0c76) (w 0x1c6a490c9211159 0x24e628789378c96 0x1adc393c73d0e4d 0x24f63b287529277)))) (q (q (q (w 0x162446c493f8e2e 0x250e11680849283 0x1d844a2c76f0e55 0x13e42b38556928f) (w 0x252e0b882709293 0x253627c85610ab1 0x7824a1c3db1285 0x13ec003494f841a)) (q (w 0x174231ec63d0c76 0x18942ee49518806 0xaec305826c92a7 0x13dc28849558182) (w 0x25661a1851292af 0x1a9c4adc76f0e41 0xa5c0cb82650a42 0xb6c130495d8486))) (q (q (w 0x14e4296495f848a 0x18bc2ec496186ce 0x2596157828c92c7 0x1b7249ec93d0d51) (w 0xd9c22146dd8e9e 0x8c010826492cf 0xc2c0424969848a 0x25ae3bc8773061a)) (q (w 0x1a2a35fc6510d7d 0x1cf43ac468b8e9e 0x25be27b851292db 0x25c63a986470e2e) (w 0x1ce24b9c47f0c01 0x1d424bac7550eae 0x24dc356497792b6 0x9944bdc51312f3))))) (q (q (q (q (w 0xae42ef497d89ee 0x260631585dc92ff 0x99237cc64d0df1 0x260e3a987650d52) (w 0x1a52357c64f0d5d 0x130c220496d92da 0x261e1fc84f2930b 0x1a9a4c4c6470e45)) (q (w 0x1a3c0e0498b9252 0x1d8a347c6b10ca2 0x263e3a9898d8eca 0x1dfa4c8c369088d) (w 0x1dbc3a149938382 0x1a524cac5d10d4e 0xb5c30049978c96 0x266e157828a9333))) (q (q (w 0x255a4cec6250f69 0x14cc3d4499f8ada 0x65c0e287a1046e 0x25fa4d0c023003e) (w 0x1d542ea49a38a8a 0x269e36689a58c92 0x1e842a281970efd 0x1d543ab86cc9353)) (q (w 0x26b63a885d49357 0x185422049af8ca2 0x26ce32487549363 0x25860c789611351) (w 0x1b26358876f0d91 0x11124d4c34d0855 0x14fc2ec49b586ce 0x26e63b28716936f)))) (q (q (q (w 0x1ea24ddc4b90881 0x1d9435449bd87d2 0x260e4c185d4937f 0x8c00f85451325) (w 0x27064df86ca9327 0x17624e1c2af0bb9 0x8a404249c58a66 0x27261b38528938f)) (q (w 0x14aa4e5c9b90d21 0x13dc29049cd8356 0x274627b851c939f 0x25ba4e9c9190d55) (w 0x18024eac0250046 0x276613489d793a6 0x1a5a349c7570d25 0x1c844e746978c9e))) (q (q (w 0x27524d6c9ad0ca2 0x15b42fe49db9396 0x277e199836c93bb 0x1e6a4f0c9d50f41) (w 0x12bc23849e39376 0xb6c16449e58812 0x27a617287b093cf 0x27ae16b856d0bfd)) (q (w 0x13fc4f6c3570a39 0x276e4ed87a093df 0x255421749f18382 0x255615d85dd0182) (w 0x10bc269812302b1 0x254c060844101e2 0x27c43bf49f38576 0x1e3c4d189610a72)))))) (q (q (q (q (q (w 0x1e744f9879308aa 0x8c00f87b512a6 0xaec2ef80c70ef2 0x27d629989e093e3) (w 0x264e29c89db1325 0x1e744edc4550f25 0x1e3c3da895313e6 0x25940c7899313e7)) (q (w 0x31c3bc89f10f0e 0x27c63cb82bb0bbe 0x7124fbc95b0e29 0x27e6011801f046e) (w 0x7024fdc2bb0bbd 0xaec2ee49a19342 0x65c4b2878693fb 0x264c3bf87a1031e))) (q (q (w 0x113c3c789a30a72 0x1ed44a9879d0bbe 0x27c64f882bb018e 0x25ca37dc76f0df5) (w 0x1ec43cd89ff85ca 0x1e6e3da861f099a 0x26743ce4a018882 0x19243b38a011407)) (q (w 0x1e1c12182650d56 0x31c0118021056a 0x2762500c9f10f06 0x1e6a4ecc0230042) (w 0x99435586490ece 0x1e6e01180210486 0x25a43c5896b0515 0xdf44fa89bc92d3)))) (q (q (q (w 0x191c32586e30e36 0x11744b486a90d5a 0x33c33886390e02 0x7c00087710f0e) (w 0x110c1ec8353004a 0x1e5c06387ad0882 0x27c43c185df0f36 0x31c3d684411402)) (q (w 0x254c3da437d8f2e 0x1e5c500837d0f3a 0xa343c3437d8f5a 0x11764c9818f12c2) (w 0xb944ec848513c5 0x11543ce862b0f62 0x177c1be845d0f1e 0x28044f88783018e))) (q (q (w 0xc7a1bec7ad0f2e 0x6ec13d861f13d2 0x7c31187a9046e 0x1a4436587b50046) (w 0x90c13286a90c8e 0xad415e87870efe 0x27c43c180230042 0x27544e589f88377)) (q (w 0x14e43bf87a90f42 0x1e3c2ef85450a7e 0xdf450181bb089e 0x7c4d041bb8f5a) (w 0x191c34885d90046 0x1dfc12182650d52 0x8415a82bd0f0e 0x17744f887830046))))) (q (q (q (q (w 0x27ca0ddc7ad0376 0x1de414d877f1346 0x56213dc293018e 0x3d4079811f0282) (w 0x74317853f008a 0xdf606387790ee6 0x136c06389b10c65 0x1b8e29c89e088bb)) (q (w 0x117622e895513b5 0x11743ce84e90881 0x1b8c3c7804501ea 0x6fc34886470e2e) (w 0x6d41be87a9046e 0x63c31c86bd0552 0x33c4cd89650ce2 0x43b8827b0f0e))) (q (q (w 0x1dcc011801f003a 0x1e0c2ef80c70ef2 0x1e5c3d681bb0526 0x27544fb85208003) (w 0x1e843c784f706ae 0xa6c3bf853b1346 0x15041be40cf84ee 0x1e3c227879c84ef)) (q (w 0x1e4a13dc9a3133a 0x11407980c10896 0x191c38b86e30f1e 0x1dfc11b81bf0d22) (w 0x63c13b87a904f6 0x33c3c3899b12ca 0x1dcc011801f003a 0xa4c2ef80c70ef2)))) (q (q (q (w 0x1e0c0dd87ad0002 0x33e14985de8003 0x249c3d8861f0f69 0x275438c86490ece) (w 0x14ec2a087a10f52 0x406782a10efe 0x1772000c1bb0f5a 0x6ec00081bf8526)) (q (w 0xaec2ed40018f5a 0x9de3a985d48377 0x159c3d2427b8c8e 0x11760c7853086fb) (w 0x14a213dc27b0d51 0xd8c22244e98b3a 0xa32354c4c10ce3 0x6840e9471b8346))) (q (q (w 0x172411185be8ee3 0x192c3ac85d48ee7 0xd94294464b8d2a 0x155c23485d08d2b) (w 0x1d84328872b0e86 0x178c47f44698c0a 0x25c2c285c88e57 0x171a3c3c05700b2)) (q (w 0xee41a8479b8b3e 0x19c250858492ab 0xdac27444a1877a 0x167c0d6852a89d3) (w 0x25960d581d492c3 0x1442372c75d0dc9 0xe64498496992f2 0x11bc07f8105073a))))))) (q (q (q (q (q (q (w 0x25ae0ed81df08e2 0x264e287891b0e31 0xb94300499b8686 0x26862b385fc933b) (w 0x26c63a986470ec6 0x143a31bc6390c6d 0x246c3aa46398686 0x195632a80528eab)) (q (w 0x98248dc1ab0521 0x26f6151824505a6 0xc924e5c2d30641 0xa024ecc14f060a) (w 0x198c03849db8486 0x18ee3af863a8cc7 0x143a4f1c0070d12 0x27c627c89e98ac2))) (q (q (w 0x143a4f9c5670bfd 0x27de27c8569068a 0xa024fcc1970a41 0xd042874a0185fa) (w 0x28161f485b89407 0x9aa503c3e90b5d 0x246438c4a09855e 0x282e12582809233)) (q (w 0x143c506c91913e5 0x192438c8510941f 0x284e38a85109423 0x1442327c64f0da1) (w 0x1c5c28846d189f2 0x14b238bc7530c8e 0x27b440d4a15835e 0x1e1c2e285330b0e)))) (q (q (q (w 0x207c27c8097012a 0x15e02c80570b0a 0x147250bc2b30519 0x15c4044a198b0e) (w 0x8dc2d840578a7e 0x287622688269437 0x287250fc44b1011 0x1eec05380e31386)) (q (w 0x3da510c81100e6 0x1cc3dd80e3055a 0x2042511c0930122 0xaec07b4a25889a) (w 0x2445108a25104e 0x17bc4024a218126 0xa0417e882f144b 0x20241a8838c944f))) (q (q (w 0x1bfc21d844b06a6 0xa4c51386b90c9a 0x90c00b80a701ee 0x1643be880101c6) (w 0x24c04880730f76 0x20344088401012e 0x31407b464d818e 0x1df432680d3056a)) (q (w 0x1ff4049809100aa 0x203425684e51442 0x19364068811143a 0x20343268449102d) (w 0xdbc1c6464d9022 0xd4422588090a72 0x1dc3dd80590efa 0x203440880970122))))) (q (q (q (q (w 0xd441ca8a1e8d73 0x25c04880590efa 0x31400b86b9101a 0x1543be82bb01de) (w 0x193440880930122 0x244326809301ea 0x19364068811143a 0x24c048829301e9)) (q (w 0x19443a185d08d73 0xb223a1c2430dff 0x66428f477d85a6 0x36c07a419989ee) (w 0x99421285128f77 0x9844bc8958943b 0x1d5c3924a1f82fa 0x1ad63ab86b48e4b))) (q (q (w 0x147c4c4c9890e89 0x147a510c1970ba2 0x13342534a27832e 0x154326882f0986) (w 0x5f44ab464d80b2 0x28ae19b84309453 0x12a215fc0c1057d 0x16426184cd0bc6)) (q (w 0x2ac51544cd80aa 0x28661a98a18945b 0x1472517c24304c1 0x982518c58909fe) (w 0xad407a4a3382fa 0x17cc40f4a3581b6 0x1336266882e946f 0x18044d2c9a50ecd)))) (q (q (q (w 0x28ee3aa85d49473 0x208a51ec0c101ed 0x1dbc39a4a3f8ada 0x1db435782609483) (w 0x1d82521c60102fa 0x13dc4fc4a4592b6 0x17542b68754948f 0x135c24b84d89493)) (q (w 0x1334326807700e6 0x126424e84d489b3 0x1334326807700e6 0x191c3b185fc89ab) (w 0x206c27f881e9497 0x1712526c59b0b32 0x1fe2527c81f0b32 0xa7c528c8090a86))) (q (q (w 0x17f2529c5d508a6 0x1c8452ac6510ec2 0x65c27b83570a42 0x157c40d87f91012) (w 0x171429985410a7e 0x20ac04b80950b8e 0x1c842b38a5494af 0x176252ac1970a3e)) (q (w 0x29543fc8a598a82 0x1664526881b103e 0x20ac52b85870b36 0x295604a8786949b) (w 0x207c52a89b114a5 0x1d5252ac82b0b32 0x171c2e28a530abe 0x254526882714aa)))))) (q (q (q (q (q (w 0x136426a882b012e 0x293623c84cd1022 0x175422982a714a1 0x17142af875514a3) (w 0x1d5604b80950b8e 0x207c3c389b114a1 0x20ac04a87550b32 0xb944e187fc8eab)) (q (w 0x15a3c3c4d51056 0x1d8432887210bd6 0x209c2ec87870c02 0x11e452688010eaa) (w 0x20ac26c84cd1022 0x1d8c4ce405789aa 0x114441346518c8e 0x15c2728623102e))) (q (q (w 0x15e26c84cd1022 0x15c411847913b9 0x288a3aac4d51056 0x1ae440080d30182) (w 0x193423c8a49053a 0x20ac26680571046 0xa8c2ea405789aa 0x1d4c02b87fd0f0f)) (q (w 0x15e3aa87630c8e 0x28ca323c2db0c01 0x18023aac6490d56 0x275c13049b18ece) (w 0x24415d8a3c93bb 0x5f43fc4a238126 0x98c05580f7057a 0x1d9c32486ab04c2)))) (q (q (q (w 0xb9412182950c02 0x24c0488a230ffa 0x209c26a882b08f2 0x98a526c64d00ae) (w 0x151405587f90542 0x202415a85df01ee 0x29460498091089e 0x1394529c2b50bb9)) (q (w 0x19243558a51102e 0x11e44cc82450ece 0x15c41384cd1022 0x20ac1728a4d1002) (w 0x13643fe8a2509aa 0x193402b88271446 0x133623c8a3880af 0x156226ac9a51339))) (q (q (w 0x2ac21844d9928e 0x19362b185fc8c93 0x1c2388c7130e21 0x158436846658cca) (w 0x1cee39e873a944b 0x26642b38a371009 0x1d4c3b287630bfa 0x201641584790baa)) (q (w 0x20ba51bc1a50a55 0x2014526c8270c4a 0x15402c84a909e6 0x201602b80970126) (w 0x3dc06082a30ff9 0x24c40282930122 0x16425484f3149a 0x15c04b809300aa))))) (q (q (q (q (w 0x293639d86ce900b 0x2014528c5e3105d 0x12ac30484f2900b 0x15402c8805094e) (w 0x16602b80970126 0x18e2253c0db0881 0x16ba304c4f70ada 0x36c40046398ada)) (q (w 0x29562f68058900b 0xa0235dc6d30d75 0x1ac252bc7670d6a 0x295441746b1935e) (w 0x267414a8a56935f 0x1d5c38c4a558486 0x292e525873694af 0x1d5c37b4a5b8b5e))) (q (q (w 0x25c04984f28def 0xcdc38c850e94bb 0x8dc2dc47198eae 0x2986122826094bf) (w 0x10ca531c2350b71 0x982219c029005a 0x24e43a44a6592f2 0x19863ae86609273)) (q (w 0xd5c2e889890a39 0x13dc27c88e49313 0x5f45328a2894cf 0xd0c49c895094cb) (w 0x91412188669273 0xa4016843092a3 0x8ec2d185c694d3 0x271e01d89c694d7)))) (q (q (q (w 0x1742536c6231389 0xbf413f47458e8a 0xfea537c29b0496 0xb5c44543b7876e) (w 0x235c2f7888494e3 0x29d62fa889294e7 0x158c2d74a778bda 0x176253cc3e90b12)) (q (w 0x52c18b4a7b8c46 0x5640a18440862f 0xe1c2214a7d823e 0xad406d8a7d01ea) (w 0x18c03282f694fb 0x1294251806685ef 0x29fe49e8260894b 0xa22540c1af0521))) (q (q (w 0x263439b4a838356 0x16c4543c5ff150b 0x2a2e27b851e9513 0x10fa546c4091155) (w 0x15142f04a8f8982 0x1c8652087209523 0x177a520c56d1511 0x63c0e74a938a8a)) (q (w 0xd7c21f4a95845e 0x2a662b188b0952f 0x17fa54dc5ef1171 0xe523b1c7650ec6) (w 0x11fc2fe4a9d8086 0x2a8602180f4953f 0x632551c3530725 0x18ec003416d82da)))))))) (q (q (q (q (q (q (q (w 0x18ee29d85e0831b 0x2252543ca870b5d 0x11fc4554aa5889e 0x225422d88ac954f) (w 0x2aae2b185fe9553 0x1972556c4531151 0x98a32ec0530e1a 0x86413f4aaf8232)) (q (w 0xbb4300421b8436 0x19840384ab18922 0x15fc2c080668cc3 0x2ace20488a88b03) (w 0x1cb255ac7630ea5 0x1d5c355472d8eca 0x2ade02180f68d57 0x1cba1c5c3670715))) (q (q (w 0x10c0ea472f8e7a 0x2ab655688949573 0x90255dc36b0a61 0x6042884abd83f6) (w 0x29ca55fc5cd049a 0xac0c54a7394ee 0xd3e016834e8317 0x6ca1a8c02d06a1)) (q (w 0x24c0ac41b38076 0x90604a824082b3 0x250a071c03901c5 0x7a44a74943807a) (w 0x8fe04a823e83d3 0xff2062c0290189 0x25c1ff43fd812e 0xfee04b83fa87ff)))) (q (q (q (w 0xdb2022c0370089 0xf41b7436d807a 0x253e016895486df 0xeda4aac03d13bd) (w 0x25455e43b7812e 0x5b60fe816c93bf 0xfb2059c0210165 0x7c02041fd811e)) (q (w 0x10604783ea803f 0xd721a3c025068d 0xcc0cf435d806a 0x676019819c833f) (w 0x2d20c0c0230301 0x22c0a940b58042 0x8e6046823882a7 0x2a82066c0310199))) (q (q (w 0xaf454843eb857a 0x2a862c489ee87db 0x1a55ec4f91271 0x1904003463f8c7e) (w 0x190e32180068c83 0x14a003c645000d 0x196402946458cb6 0x14e32f80528cb3)) (q (w 0x472038c66700e1 0x19f409d411d8cf6 0x5a634081688277 0x9520fcc6a103f1) (w 0x1b5419842558d4a 0xec637683b08663 0x174232dc7490ba1 0x1d2c2e8465f8e8e))))) (q (q (q (q (w 0x17463a685d08ccf 0xcc20fcc73d03f1 0x1cf41d843318e7a 0x19ee38987088763) (w 0x1b1208ec7130239 0x1b4c09d467d8da6 0x1a063b787028277 0x1b020b4c76f02d1)) (q (w 0x1d9438246a18eca 0x1b063b287448d4b 0x1a6232fc7570cbd 0x1d7c33546998eba) (w 0x1a6e3af869a8cd7 0x194a362c75f0dcd 0x1d3c33646538e9e 0x19d63a786748cdb))) (q (q (w 0x18fa342c74f0d09 0x1ccc320463f8e9e 0x191639986448c83 0x190a369c70d0dbd) (w 0x1c3403846438e1a 0x1e363800680e3 0x6a029c6c700a5 0x1f400d40398072)) (q (w 0xde01b801a80fb 0x6a01dc03b0035 0x1e400d403d807a 0x1ee03d801a80f3) (w 0x6a363c7cb0035 0x1f8400d46d58f7e 0x1b9e3e1801a8dbf 0x6a376c7cf0035)))) (q (q (q (w 0x1fd400d47038fca 0x1c263f6801a8e0b 0x6a386c7dd0035 0x1f1c00d47138fe2) (w 0x1cf63e9801a8e67 0x6a3a2c7d70035 0x3c042401b8fd2 0x460088084801f)) (q (w 0x7a009c0130109 0x11200fc089005e 0x8744ef4045804e 0x5b6015816c810b) (w 0x1b1a01bc027006d 0x1e0436a421d8f1a 0x1b563d186de8d8f 0x1bb236fc7850dcd))) (q (q (w 0x1e9c38146e78f22 0x1c0e3db87048ddb 0x1c32382c7af0e11 0x1ecc38947098f3e) (w 0x1c4e3c487328e1b 0x1d12399c7950e79 0x1eac00d473d8f32 0x1d161218abe8037)) (q (w 0xc7a3a3c17b12ad 0xa6c0cb827f0d92 0xc7a3a4c24b05fa 0x28ca3a5c2fd0536) (w 0x177a3a6c2450542 0x8140c5474f8a72 0x2ec3abc26f04da 0x1d7e0be895e8ebb)))))) (q (q (q (q (q (w 0x14c23b2c2b51099 0x17fa3b7c03d0076 0x1e463af878d93a6 0x21823d3c2db0ada) (w 0x1eae42c885508a2 0x1cf23aec0150eb9 0xa2a3d9c70908a2 0x49c21547bf81be)) (q (w 0x1d7c42641278862 0x11604880448f87 0x38a3e3c94111b5 0xa413747cb8292) (w 0x291c43e47cf8056 0x23ba3e9c84b11da 0x143a3ebc56d0ace 0xb5c4f947dd89f2))) (q (q (w 0x159c28747e191ea 0x1f7447a47e594ce 0x1fb62c485568fd3 0x1fa43f8c56711e9) (w 0x236c23f88ce8fd3 0xf401c84428feb 0x16c25484329283 0x14d4294405f80be)) (q (w 0x28ce0d6853093bf 0x291e471847f11ad 0x27ca55fc56710e9 0x16242ac498f931e) (w 0x2b0646088c3117e 0x2b0e1f383e30cc5 0x2b1617e82d7063d 0xf561ea83d90725)))) (q (q (q (w 0x2b1e26884d30025 0x2b2646f847f11a5 0x235a565c24b04fd 0x2b3647188c9095e) (w 0x20c23a6c2d30e99 0x2152567c2a70546 0x22fa568c857095e 0x13dc3604ad389ee)) (q (w 0x13dc4574ad58ea6 0x2b661e5891c95af 0x220a0fcc56b03f1 0x2b6e44388810892) (w 0x1a044a2896b0ab1 0x2b7e11b874895bb 0x21d2570c5390bb1 0x179447a4ae38bca))) (q (q (w 0x2b9e082893095cb 0xb5411981db03f1 0x2b8447641f982f6 0x1d3435386ff09ee) (w 0x113c4258245114e 0x8ce432840911c6 0x2ba605a86410cdd 0x8ce464823311ad)) (q (w 0x1d4c46d84f90d81 0x102415285d50bca 0x91441f88cb11be 0x11442f288f095d7) (w 0x1752575caeb09f2 0x23fc4258aed854a 0x91420486ff0ea2 0x23243d58aeb11ae))))) (q (q (q (q (w 0x2bbe22888c695d7 0x8cc57588e111fa 0x2bae11b8a048467 0x2bc611b82a1063d) (w 0x226a552c4491549 0x2a9655288ad0896 0x1b0c383896b058d 0x103c081891e95e7)) (q (w 0x5740cf4af58822 0xa2a0cfc1c50386 0x8dc18f4af781b6 0x141420786c095f3) (w 0x13e4515851295f7 0x26fc1328ae50156 0xa942ea87531372 0x2bf6122884b02fa))) (q (q (w 0x26fc2898a2d04c9 0x164c57a4aff9372 0x16542a6819308e6 0x1bfc1b9851d0a42) (w 0x11e413286a70d02 0xcdc218842b0156 0x2bfc39185110a26 0x15360be824509f2)) (q (w 0x153438f86af0e99 0xa4c41687f30f6a 0x1584575454d8bba 0x1534476853311f6) (w 0xa4c27c8aff0e6e 0x5f412285d90bba 0x2c062c48a1a8a9b 0x14e447d88ed0ac2)))) (q (q (q (w 0x1cdc2a688a70a7e 0x9140be84f915fe 0x15362ee82930bb2 0x2c0e3a582b510f9) (w 0x2bf447f854d15c9 0x153643289011096 0x2bf62ea8aff0ea5 0x914425817d054a)) (q (w 0x280443e4b0589f2 0x1acc2ee8293056a 0x1774063829315fe 0x13e458288ff0882) (w 0x2b94122884b02fa 0x235c432854d095a 0x2bfa119c2331202 0x1f7c331454d82fa))) (q (q (w 0x36c4b348199032 0x2c1656785d495ff 0x15ee2bd80530e61 0x236a398c4110c7d) (w 0x8cc4714b078bca 0x2c2614088328467 0x2c2e20284070c6d 0x144a4c5c98b0e99)) (q (w 0x107e13285cb083e 0x23ea586c4571155 0xc7c47682370a66 0x26fc37f86cb09ee) (w 0xbf43a682d30d4e 0x177414982b510fa 0x100c42582450bb2 0x115c47f4b0f9172))))))) (q (q (q (q (q (q (w 0x22e446b8b0f1623 0x14a2119c8e30466 0x8cc4324b0f8b2e 0x8cc2f389008467) (w 0x2c4e0be85148467 0x9ee0be827b14c1 0x29862b783e70b5d 0x436131810d0591)) (q (w 0x2c56009800f0075 0x2c5e169814f0641 0x2c6620285050cbd 0x145258dc4f91181) (w 0x13e44784b1d8686 0x22404681c4963f 0x6bc1b58b149643 0x284e37f8a129647))) (q (q (w 0x2322592c2fd10f9 0x101c0c64b278802 0x13f431e4405880a 0x18f629a89c8880f) (w 0x2172594c45710b1 0x1aac3af4b2b89f2 0x20ca596c6470ece 0x13dc50f4b2f94a6)) (q (w 0x2cc6152827a943f 0x3ca599c4510fd5 0x15440f14b3581b6 0x255c48c85fe8aa3) (w 0x1afc0864b378ada 0x2ac43b387610d56 0x1c12086c24505b6 0x443634ab18022)))) (q (q (q (w 0x2cee16d827a9673 0x125624a86450e15 0x2c92385c44f1191 0x212c59d88ff14a6) (w 0x2840844b3d8466 0x294c43e40a18266 0x191433c80a10502 0x191c2ff81ed091e)) (q (w 0x1afc3b682c9058e 0x1d7c35386af1252 0x2cf40868b3b11fe 0x1184122823305b6) (w 0x212c41687b511c6 0x3da050c84b0542 0x1234553410d8246 0x2a9e22888c88267))) (q (q (w 0xa844258a471659 0x28611980a11096 0x3c00980110dbd 0x115442842338ffa) (w 0x65c49685d48dbf 0x24b62bc85fe8ffb 0x2192596c5790e8d 0xb6455740a18142)) (q (w 0x24ac5654aaf848a 0x230259dc1970baa 0x5f40e04b3d8bca 0x2d060178033167f) (w 0x2d0e24080ff08e1 0xd3a5a2c69903c5 0x197a5a3c3330702 0xb4c5784b4989ee))))) (q (q (q (q (w 0x2d2e22788c695e3 0x27225a6c6db06b9 0x113c4504b4f8a72 0x2b0e0478ac296a3) (w 0x98a5a9c47f0c8d 0x274c3234b5593a6 0x2d5e4c686b293a7 0x3320b3c1670aa1)) (q (w 0xb4c13d45518132 0x9ee42588ff054a 0x15bc2b886530cb1 0x138422785b9003e) (w 0x5340a887bb1192 0xc9c581803f10fa 0x265c36581c50e96 0x1d3435689bf0e76))) (q (q (w 0xb4c41687b502fa 0x18a447d82370542 0x284480827b1096 0xb6c59840a191c6) (w 0x1f842f88a4684f7 0x1d7c357876d0c8e 0x212c05082a11096 0x2c0e0cb8aca8143)) (q (w 0x17fa5acc45b10a1 0x18025adc2dd0aea 0xc7a248c49105be 0x14cc2ef41b98372) (w 0x286050886496bb 0x1bd25afc2d315f1 0x22ca37ac04100a6 0x13fc3604b61889a)))) (q (q (q (w 0x2d9624e842e96c7 0x24c04b805709e9 0x1e5424e843480af 0x29725b3c029005a) (w 0x112c45a405780ae 0x2da60be8b2094bb 0x16ba5b5c34313e1 0x24dc32d4b6d8e76)) (q (w 0x2dc6226883896df 0x2dce26284c11629 0xd3a512c17d1449 0x112c4634b758936) (w 0x2de652b8a2496ef 0x13c25bdc497085d 0x19f43b640e581ca 0x1d84340846e96fb))) (q (q (w 0x10bc23c864696ff 0x141c49a4b81931a 0xa843d349359632 0x2e0e2b688449633) (w 0x78a5b6cb6d0ed1 0x98a5c2c15f03d6 0x108c131493d927a 0x2e262018470970f)) (q (w 0x25525c5c3370855 0x2e3e2218b8d87b2 0xe25c8c5970a55 0x24ca5c9c0110026) (w 0x10c1c8493389fe 0x2e5e1578288972b 0x2e6627e82470d81 0x24ba175c2eb1259)))))) (q (q (q (q (q (w 0x91c32f492d82f2 0x3c384492f89fa 0x143a384c8170022 0xe941a34b9b96de) (w 0x2e762e68260868f 0x2e7e52b86ab0a22 0xba417383a90de9 0x28921d4c5ff0bfa)) (q (w 0x1cda37ac4f916de 0x2e8650d8b6f9372 0xb94150817d173d 0x16bc4ba85d49747) (w 0x2e9616b8ade92eb 0x2e9e12182e514c9 0x1aca5d4c17d1095 0x102432f4bab8d82))) (q (q (w 0x1d9c52b850e975b 0xdbe199836e975f 0xa025d8c3f90725 0x19a5d9c2fd1756) (w 0x247a179c2f305ea 0x9b217ac35906b6 0xd6e15d83598182 0x181a368c17f0da1)) (q (w 0x5625dac57905ce 0x1bfc3b04bb78286 0x2eee2b6801a9773 0x2ef61a2833f1261) (w 0x5f43634bbf8162 0x3cc09f81589783 0x1b3418f4bc381ee 0x2f160be8237173e)))) (q (q (q (w 0x1b323a5c2370e95 0x1d9c2ff47558eaa 0x1e363c68262978f 0x2cd601480271669) (w 0x6f25e4c6250f6d 0xaf42ee4bcb832e 0x75c10f8240979b 0x174013802b03a6)) (q (w 0x13ec27e863680bb 0x3cc06c8158979f 0xa40138bd181ee 0x29a43994bd380b6) (w 0x2f5e59a873c97ab 0x5f438bc7170ba9 0x2f6e1fc839497b3 0x3ba5eec5d50e09))) (q (q (w 0x5340638029004e 0x2f8622b8bd497bf 0x2f8e0bf82e104c1 0x4561928115063d) (w 0x2c5a5efcbdf0641 0x13fc5104b178602 0x1f3c3c24a218b12 0x2f9e2f7821c97cb)) (q (w 0x34005800917c1 0x240068bd497c3 0xeac2fe4be98016 0x8725f5c5771626) (w 0x2fb6169870d0bd2 0x2f9a5f7c7671339 0x24006800b05fa 0x2fce29d85de97e3))))) (q (q (q (q (w 0x3dc5fac13f01c5 0xa4013800901e6 0x98415e8bc097ef 0x2426a87af13ae) (w 0x90c14a800d0016 0x10cc23c82e50f12 0x2d9c386843717ee 0x3400580090826)) (q (w 0x9c2a18bda89ab 0x17bc3db49d7805a 0x272a5b3c2fd043a 0xa024e5c29505fa) (w 0x90c14a83050196 0x2422687048197 0x13543ca800d0016 0x1d56172875489ab))) (q (q (w 0x1f2c52a847909e1 0xc840a680ef018e 0xa5401480270eaa 0xaf436387890486) (w 0x2c004843717ee 0x13543db8625001a 0x2fc43c444d585ca 0x2438684d50eab)) (q (w 0x178c3db800d0016 0x178c3db44d58f6e 0x194632886ca8f97 0x26fc2198b870f29) (w 0xa0452a86b308f2 0x1cf43db8985018e 0x1f2c38682e509aa 0xa54004800b001a)))) (q (q (q (w 0x1edc3aa87890486 0x1b1c0db827c8867 0x98418f82bd018e 0x1ad43278bd301de) (w 0x1ebc3b3876d0d56 0x12343aa8be1133a 0x17c386879505ca 0x2c00485e30bda)) (q (w 0xa540148027001a 0x5643cf87890486 0x17e3db843300b6 0x110213ec5370a55) (w 0xa401380ef176e 0x10cc02f80d900b6 0x10cc224879e80b7 0x2c5ea805b0f32))) (q (q (w 0x16da02dc009001a 0x271202fc23707d2 0xb445ef44338c5e 0x1e14014802b04e2) (w 0x13563c4828100b6 0x9ba3aac4850c01 0xa401587998576 0x26cc5ee805b0f0a)) (q (w 0x2c00484d50d9a 0x1e643d744d5801a 0x135435d875b0baa 0x16c3c280290056) (w 0x1e1414987ce8057 0x1e22015c02b00b6 0x2c004802b16ce 0x92c5f3402b801a))))))))) (q (q (q (q (q (q (q (q (w 0x3400587890056 0xc7a015c7b70012 0x1b2a02dc217041e 0x13562ff8217931a) (w 0xb945444789863e 0x8a40d947b7846e 0x1f3e06d89ba8f97 0xaa120c2210481)) (q (w 0xd4c4d649bb966a 0xe3e1ef838e96cf 0x7412482470c6d 0x38414847758eea) (w 0xcfc3ba8654970f 0x763bd801d075a 0x1dd6169824514c9 0x9940fb82e30039))) (q (q (w 0x26fc514896f04d2 0x9a200ec17d1372 0x2732170c2e102fe 0x274c4af477b8a6e) (w 0x258e2a08962939b 0x17724e9c2b50055 0x112c5eb4a659792 0xac006800b0012)) (q (w 0x274e4e98a649783 0x112439e82b51375 0xac006800b0012 0x26ec4e9879e9377) (w 0x10944b749d397d2 0x17543a989b9003a 0x2cd415886c702fa 0x2fa4015844d0e7a)))) (q (q (q (w 0x2c00489d30e0a 0x139c1c6401d801a 0x743d18367088a 0x1e7c39e80db01de) (w 0x116422b844d0dce 0x245f489d30e0a 0xa4013800d0016 0x17200ec02b005a)) (q (w 0xa843c089d70a8a 0x2f044dd86e70f3e 0xa8c3d78a690f2a 0x2c004801d0526) (w 0xab45f28009801a 0x2601580090f0a 0x992005c0e10515 0x24c2006c179048e))) (q (q (w 0x9e0bd801d82ea 0x764ab87470039 0xa61a2833f1259 0x1752015c2e50c0d) (w 0xb614c824314fe 0x2e9a02ec4530dcd 0x2403344e7852e 0x128600484a080cf)) (q (w 0x12922c0c0090b01 0x243b744a58012 0xf6004803c8d8f 0xea3a3c0091281) (w 0x2403e403b8012 0xe6004803880fb 0x1ea03cc00900f1 0x2458a407b8012))))) (q (q (q (q (w 0x1e060048b228edf 0x2dca3c2c0091725 0x2417947958012 0xbce11a86628013) (w 0x1e7e45f8b031105 0x213442f8adf109d 0x21723d1c83110b6 0x24fc4f847af8b12)) (q (w 0x8c28a492d8baa 0x4c3894931804a 0x1c4e4008011001e 0x14aa4a0c5771405) (w 0xfe427649bb8352 0x1aac5ce851293a7 0x103c39849d794ae 0xef409480668e63))) (q (q (w 0x299628486c0877b 0x19a534c53b12fd 0xa2a53fc2ef05e2 0xc7a581c28d0f96) (w 0x15842ab4b158c9e 0x2cd615985da9647 0x25a60be89690e99 0xe525b9c2d710cd)) (q (w 0x9921b7c39306de 0x10ba2e6c5130b9a 0x190412a4b938182 0x24415680f484ab) (w 0x166440f4ba78126 0x157c2b38a4e8b33 0x266a527c097012a 0x2dbc287499b891a)))) (q (q (q (w 0x2f061f483430b5e 0xc825e4c48d0c99 0x15b44c94bd3842e 0x2f562b385109327) (w 0xc7a49fc93f0a25 0x201440841f183e2 0xc9a35cc29d0d72 0xf442d74805846e)) (q (w 0xb5c2ff43c5878a 0x2f5e02085b887a3 0x2f6e4928ba30ecd 0x20444d784c309dd) (w 0x209c22680970126 0x16c25eec0570c4a 0xbca2bac575046a 0xad42ef42f38462))) (q (q (w 0x3d405380c497bf 0x24c048805501ee 0x29e5ee882e80ab 0xba4249c4930c01) (w 0x203424b805897bb 0x118c2ab4059814e 0x45e08b8320814f 0x16404b860f09dd)) (q (w 0x15e41780570126 0x151402cc2bd0bbd 0x2f962a0897e97c3 0x17525f3c5710ca9) (w 0x5c41354be9854e 0x13e44f9851105a2 0x114435c4bf18ace 0x1ae602b88170baa)))))) (q (q (q (q (q (w 0xeb417182e50af5 0x5f45ec896f04d2 0xac411982e10ff2 0x3bc07a8ba70156) (w 0x1d4039877900ee 0x13dc0498091010e 0x1ae43a989bf1372 0x1a3c141408781b6)) (q (w 0x24e4f1819c8123 0x1442170c5e31055 0x264a2bdc4fd02ba 0xa0a347c343091a) (w 0x2e2c28747798486 0x8e24f1c81b09ee 0x84619083270422 0x208a273c56d09cd))) (q (q (w 0x293e417856d149e 0xa22505c2fd1415 0x2ad435c4ba78346 0x1cc03b823305ca) (w 0x2ad64158a4f00ea 0x20325fbc0c104e1 0x205c22b89af1726 0x294455a8bf980ae)) (q (w 0x16642e14ab5904e 0x25c04a855f0ace 0x24941194095905e 0x1ae43a9898d17f2) (w 0x209c03a807300ee 0x200204ac095012f 0x206c0be802d010e 0x20242a1863d0ff2)))) (q (q (q (w 0x205c228845b1022 0x209c15185bb00ae 0xb942b38ab51046 0x8cc4118095012e) (w 0x20ac03a807300ee 0x18d2043c82717f2 0x2ad402b80870b5a 0x208a043c82f0bc6)) (q (w 0x187c311882b124e 0xf4410b874a812b 0x28fc415409785ae 0x21c417861f0c46) (w 0x166452782e08b33 0x27f404342e1905e 0x5f45cf87668b33 0xaf43fc82e50056))) (q (q (w 0x15424685bb8526 0xb8402b8817101a 0x1d403985990466 0x2944415808700ee) (w 0x2ac172878c8c6b 0x200421782930486 0x26bc31a8a530bba 0x294441582e1010e)) (q (w 0x1d403985990466 0x2e8c3fc459980ee 0x8cc2dd80548c6b 0xb8403a807300ee) (w 0x15c40b880d091a 0x21c2cc861f1056 0x17ac40f4055905e 0x202429c881b0b12))))) (q (q (q (q (w 0x15c40b8a051436 0x8dc15d85df05c2 0x20bc2cc86231046 0x12341708a4b010e) (w 0x20ac02b8817101a 0x15441785990c3e 0x13dc4cd45bb810e 0x14ec404881b0d73)) (q (w 0x177c2dd87f90a8a 0x205c40680550576 0x187c41582e100ae 0x15641780870b32) (w 0x8cc41780950b31 0x1cc04380551446 0x278a02bc07700ea 0x26bc15e85df0a76))) (q (q (w 0x295c043805505c2 0x1d9c31a80570ece 0x154511823300ae 0xb842cc861f1056) (w 0x1cc03b882f010e 0xb6c2ff405580ea 0x1ce15b826e80af 0xb5c3a540758182)) (q (w 0x36c156828c80ef 0x2561878288810f 0x28ba170c47f1331 0x16ee1728599852a) (w 0x271a31ac0110edd 0x44363476f80aa 0x1b1e02a800f0026 0x4c36a46958d2a)))) (q (q (q (w 0x1b5602a8011001e 0x1fe61c883d30729 0xd1a0b3c1ed02cd 0xa843ba41ed865a) (w 0x1dd627c8b22868f 0x2f62400c7a11031 0xd417a4809854a 0xa6011802885eb)) (q (w 0x2f12013c023004d 0x15ac368480d8542 0x1f962a587e48da3 0x18d2408c1330bf9) (w 0x384220463580aa 0x8ae1158634902f 0xd4240cc1471285 0x206e1c883930766))) (q (q (w 0x44009800f0e19 0x27045af481f80aa 0x3ca411c2a10e9a 0x209e0ac811f0086) (w 0x2272415c1a70511 0x1214465482f88aa 0x216a4cdc133115a 0x143a3d7c85f0f5e)) (q (w 0x5f42cc49af89ee 0x1540078784938f 0x278e2b6888c8f0b 0x1e8e42782d70f45) (w 0x20d23e1c7c31065 0x139c4334a2382fa 0x28be44688351112 0x280251fcbb90bf9))))))) (q (q (q (q (q (q (w 0x92c4264a01852a 0x137c08e4a4b909e 0x4140568b4305be 0x10140c681e9073e) (w 0x2b0c48e869b0d8a 0x57c0f583e3041a 0x14442d785b1067e 0x159c27c899313ee)) (q (w 0x1cec3b38a570ed6 0x25344a487610d02 0x12344d087690e5e 0x4760d8852a815b) (w 0x2b0a1cfc1a503a5 0x28c08343e3829e 0x10160fd823e820f 0x1e2068c0d100f1))) (q (q (w 0x116442840dd81ba 0x17262a185c889bf 0x195402d81631689 0xb1c1d781110ac6) (w 0xf445ad8acb0592 0x263416b824b1332 0x1d4449487530d42 0x2152088c75b0c9e)) (q (w 0x17520b1c85108a6 0x209c07a469b931e 0x263e2a18ab88d8b 0x170a527c363087d) (w 0x158c42e4a518442 0x2ae606f8290956b 0xcd61eb83350745 0x8721d1c66b0ce5)))) (q (q (q (w 0x154008800f0026 0x126c24f8066843b 0x206429543d780aa 0x19ae02a828d0a5a) (w 0x19ce02a80131671 0xbe240cc21707a1 0x9bc591c2050252 0x15453f4b3986b2)) (q (w 0x2d1631789b694ff 0x2d6e518893b0501 0xff2088c1110ba9 0xed627884f3076a) (w 0x1c12088c29d0221 0x134c2688011158e 0x1344007470580aa 0x1c1602a870509a6))) (q (q (w 0x2ac602a80131561 0x2bda5afc20704e1 0x13e45ea4ba38562 0x178c2f388d6978b) (w 0x2ce60608b3897ab 0xa8c48b4bd9855a 0x4841ac4bf9848a 0x1eee15887ba97f7)) (q (w 0x4c008803d0a5d 0x2ff602a8635001e 0x16745ffc3650a5d 0x1540334c018a6a) (w 0x250e02a894280cf 0x1602250c0550941 0x154252458180aa 0x29f602a8a7c894b))))) (q (q (q (q (w 0x4a563c055158d 0x154007401380aa 0x4602a8010801f 0x1e523c0c0550f01) (w 0x154004479580aa 0x15602a83bc8013 0x13620f8c1f703e1 0x7de27c89f30ace)) (q (w 0xafe13582bf04e1 0x4421dec3990cc5 0x13dc4ca411185fa 0x6c414449958e9a) (w 0x28944bc875e9807 0x301e29f8a7a980b 0x30262a282b30bbd 0x270618f89c104c1))) (q (q (w 0xa32354c6a90edd 0x8ec2e14c0b8356 0x16a42d58784981b 0x30461eb842e981f) (w 0x1a5629581b10d29 0x1cf2609c98d153d 0x1cf6009800f0022 0x6bc00885a91575)) (q (w 0xdac007803c9577 0x8dc5444c1586d2 0x30661558a82982f 0x134c0708527088d) (w 0x307634286589837 0x171c2df8203047d 0x16742cf8784983f 0x3c00987029843)))) (q (q (q (w 0x308e11085c48e07 0x14c2612c3fd09e9 0xb941904c2786d2 0x2e1e1898b869853) (w 0x2ae46078c270071 0xf255ccb870522 0x166c13e4c2786d2 0x30ae06b828e84fb)) (q (w 0x14c25ffc5a917fd 0x2ae41888619182a 0x13942154619970e 0x30b60d3828e982b) (w 0xb6c5554ac7958e 0x30c65be82c8985f 0x28ca619c2db00ae 0x6c41488ab9087a))) (q (q (w 0x134430d86170d8e 0x85c578461b89a6 0x28942b08ba08d8f 0x134c26887849467) (w 0x2b9a55cc92312ce 0xf8c1924ae781fe 0x30d606c878487c7 0x30de21f844106d6)) (q (w 0x2461cc18904e5 0x30421783b9094a 0x16944e44c3b921a 0x30f612986fe8b4b) (w 0xa8c61fc9a5124d 0xe7e0c2839e9883 0x310e1d983b909e9 0x147a381c0110e05)))))) (q (q (q (q (q (w 0x311e0ca8c458b2a 0xc1e18383091239 0xc2654589770ba9 0x25de0be82a10381) (w 0x31262b084f91735 0x21d44398a7910e1 0x2142625c86910ee 0x115c46e4c4d88a6)) (q (w 0x238c55388fe989f 0x314615c826a954f 0x238a49fc93f0ba9 0x13fc28f4c53889e) (w 0x3d408f80c498ab 0x27c447940c581e6 0x279e12289e698af 0x237a62bcc5711f1))) (q (q (w 0x242445188c5089e 0x316e050889298b3 0x317618983110021 0x1da453b87e11201) (w 0x29023f0c5e7126e 0x23ec11b858905ae 0x2404476889311ea 0x2fa44254c5f9096)) (q (w 0x318e5f4883a98c3 0x1f5c479856111f1 0x229422988c698cb 0x18c03282f898cf) (w 0x218c3a6884880c7 0x1fa44804c699122 0x227c22c88b08fd3 0x22dc22688c698d7)))) (q (q (q (w 0x31be22b88e298db 0x115c4704c719172 0x1f843f44c73916e 0x1f8619b85e70bda) (w 0x23b43f886b911c5 0x31d645c88a71202 0x17fa63bc91907a1 0x27a447c4c798fae)) (q (w 0x27c447d49e991e6 0x113447f49f191ea 0x13e43474c7b9192 0x229c48088fb11c6) (w 0x225a63ec8b911ea 0x238a63fc44d08b2 0xa5443c4c819622 0x65c4994c838546))) (q (q (w 0x321e22a88bc990b 0x9b2644c00f0035 0xb944064c8b856e 0x1fc44b4884a901b) (w 0x1d1a646ca7710ca 0x2192647c013001e 0x2182648c87d0532 0x23c447e88f7185e)) (q (w 0x113c4534c2f911e 0x3256511884e9927 0x23ea3bec2450ef9 0x232264bc8f50ac6) (w 0x20ea64cc8a70896 0x22e23cfc86d0f3e 0x11343994c999932 0x30ce1228c329937))))) (q (q (q (q (w 0x324647f8c910ba9 0x21942ea82451279 0x17c43f04c9d9126 0x327e14e85d48fc3) (w 0x2302650ca7f04e1 0x2382651c8b1089a 0x32344804aef95de 0x329631989c2991b)) (q (w 0x10fa116c22d1845 0x2cec4244c23968e 0x224443d88eb11fa 0x191c5be82c69677) (w 0x329e156826e96fb 0x1ff2654c2ab04dd 0xb5c5be47fd853e 0x158c2c487b696fb))) (q (q (w 0x32ae22d88e28f6f 0x26845384cad914e 0xbf459d4caf8c02 0x23f4424887b053e) (w 0x5f4431429f9122 0x32ae65588fe9677 0x24043f489191341 0x2fd407947e991ea)) (q (w 0xa223aec0f70eba 0x292a5fac1a70562 0x25c42ea4a4b92a2 0x32c616d82cc92e3) (w 0xa22659c0d50071 0x21c265ac29101ce 0x216265bc86b08ae 0x7940b74cb980ae)))) (q (q (q (w 0x32ee25c843e83cb 0x32f62d581a90a61 0x32fe446864710bd 0x1752660c45111c1) (w 0x92c43c493d927a 0x331617e886a9987 0x1b0a60ecc1d0301 0xbf43cf4cc78d6a)) (q (w 0x78a3cfc88310da 0x85616682c9042a 0x226a402c8051081 0x422664c8d913da) (w 0xa8c4324ccb826a 0x2c9e59388b8999b 0x224c4808c9707a1 0x221c2468880999f))) (q (q (w 0x2c944494cd19122 0x2ad655a885e99a7 0x20ea66ac5630b61 0x35c3c24b7196e2) (w 0xb5c172884e99af 0xb5c4ce884e99b3 0x65c5374cdb8c02 0x2dc61538b7094df)) (q (w 0x3376440844d1105 0x337e47c848d11b9 0x2a9444b8c871151 0x321e11b8a40954b) (w 0x13dc0be897b0e99 0x33862b6834692f7 0x2662671c2fd10e5 0x15b404b4ce596ae)))))))) (q (q (q (q (q (q (q (w 0x21043a6885a812f 0x28be517884e99cf 0x23ec4258ba510f9 0x210a5d2c89311da) (w 0x2b7e43a88e515be 0x219262fc5f118bd 0x2402670c84b19c2 0x162460b4ce9974a)) (q (w 0x23ec42588f5192e 0x22fa64bc90111da 0x1f92675c8af089a 0x263463c4a0d941a) (w 0x33be1728aaa99db 0x1bd266fccdf1165 0x2cec4244cf18486 0x158c26c8aaa9677))) (q (q (w 0x21f41218a2089b3 0x23f2510c8fb1096 0x2402679c8f1141a 0x227267ac8f5141a) (w 0x22ca67bc8bf089e 0xa744854cf98892 0x33ee22c88689217 0x33f622b84591135)) (q (w 0x33d267fc4531149 0x33d6449890105ae 0xa22554ccfd1551 0x159c4454cfd855a) (w 0x283e27c8a0e9a03 0x2372681c4f911e5 0x18cc5e64d0588aa 0x342650d88489a0f)))) (q (q (q (w 0x181a48cc9191789 0x24ec5374607975e 0x23d443e8893190a 0x1112642c8ed1096) (w 0x21aa685c03d0072 0xed2686c839032e 0xb944304d0f827e 0x5a2679ccf31a23)) (q (w 0x5a60b982470326 0x1cf20b9c4970855 0x44009800f00ba 0x64e0078ab080bb) (w 0x2ac64798a3111f1 0x1872689c3531461 0x125c5c94d158b42 0xb6c12282c69a2f))) (q (q (w 0x2d865b088c29a33 0x305a069c0d30071 0x11644404c1785ae 0x5f45e24d1b90fe) (w 0x347e3f0842a9a3b 0x2fc2690c5e91005 0x22ba5f8c9b9131a 0x15dc2874d23921a)) (q (w 0x1f844864d25868a 0x124e17684929a4f 0x34a601a80330a41 0x263417481170c01) (w 0x45e3ad864f0ea6 0x1472695c3af0a1d 0x3c3394d2d8786 0x22c04683248ce7))))) (q (q (q (q (w 0x7f40a784e29a5f 0x2ab20fec6f1123a 0x3542204aad98fe 0x91442c4d0b9a16) (w 0x107c3604d31910e 0x1c2220fc9b9137e 0x91437f47098026 0x144c4bc85989a67)) (q (w 0x34de22c88b89a6b 0x150c66688a71a4e 0x23fc4d98c610baa 0x34ee22688c89a73) (w 0x224c1e885f10fe1 0x34e43b389010bea 0x34dc4534d398bce 0x2c2c61e86369a6f))) (q (q (w 0x34f604f80b4987b 0x48608f812104d9 0x2e4a69fc29913b5 0xf4453a4d4188f2) (w 0x240447d898d0ada 0xb441354a759a72 0x29d653a875284d7 0x21f445c87cf1a75)) (q (w 0x17546668c9f1a2e 0x22e253ac8ff14ea 0x238c47f84571a4e 0x26344924a7594ea) (w 0x29d443287870ea6 0x23ec480856d11fe 0x133c3b74a759a72 0x129c0438af70996)))) (q (q (q (w 0x2f40ab8ab68997 0xa8c42d44cf856e 0x29d62f38a749a2f 0x3272097c12f02a5) (w 0xa20a9c89305a6 0x83c2d84029815e 0x1c9c39d85911516 0x29d62f68a749517)) (q (w 0x229264ec9991105 0xc5430e4d3988b2 0x20e04080830b42 0x21aa6a1ca6f10f1) (w 0x35164408d0d1596 0x24ee537893b13f1 0x350c4744d4786ae 0x3c0088bba9a87))) (q (q (w 0x30d661a84409777 0x17f430082d713c5 0x5040a380f49a93 0x21ac226886c9a97) (w 0x1fb627f87ec9a9b 0x220a0abc15709dd 0x2b7a6a7c87f08a6 0x13dc42d4adf94e2)) (q (w 0x34ae1d58d2a9aa3 0x87611989bd0439 0x354e45f85891185 0x21126aac29d10e9) (w 0x239c6abc87714de 0x356e50d88349ab3 0x16445204d5d911a 0xbf46184d5f8462)))))) (q (q (q (q (q (w 0x30c612582d707a2 0xa24a2c9450e69 0x351c43d40298162 0x2c644888a51092) (w 0x1f9438a895b0fa5 0x33d61a18cf492b7 0x22e26a3c44b1181 0x17b429f88a719ea)) (q (w 0x125c68f4cf594ea 0x238a67accf51ac3 0x14fc63a4d6388aa 0x21f263aca750bda) (w 0xd4c64689c31276 0x224c4258a67087e 0x1034248801c991b 0xcec32d89b9131a))) (q (q (w 0x92c39187270682 0x212c43e87d312b6 0xd5c41687f30f6a 0x238c44988a714a6) (w 0x23d43f88c8d1192 0x29d453385410a7e 0x17b44808cf50bda 0x216c16d8790803b)) (q (w 0x159c2ee829313fa 0x222442088e511d6 0x7653a8541003a 0x1fc41a3890d10c9) (w 0x150463a884b1126 0x1f8453a862f0bda 0x762f68901003a 0x283442d83431a45)))) (q (q (q (w 0x23ac2b382d712d2 0x222442088e5113a 0x14fc53387e1003a 0x221a00eca750a82) (w 0xaec3ae4491889e 0x358c45c475d8182 0x17c400e4791914e 0x256e63b8608803b)) (q (w 0x289a63acc171071 0x229a63bca1b0e42 0x256e2b688b912b6 0x240262fc01d18bd) (w 0xd0c4534c8d8bda 0x256c47d4cf59172 0x29d44498c5f0a8a 0x17b448085ed003a))) (q (q (w 0x2b7e56f888a98bf 0x317a644c0111911 0x162447a4d239a4e 0x240467088929acb) (w 0x34144504ce191f6 0x35a622788dc9acf 0x21646b5c44f10a1 0x19941808d189adb)) (q (w 0xd5c1e781e3100e 0x674290851f1266 0x18fc0c6869d0d12 0x5fc32f840b081a) (w 0x34a46b6824502f2 0x2a2c35f8931133e 0x1da43b08a570e4a 0x13dc0da83d10ece))))) (q (q (q (q (w 0x5cc683451f8ada 0x317c00e85490fc2 0x358462d401d94ea 0x317c691801d0a8a) (w 0x31200ec5ed14ea 0x31d2344c785001e 0x744764a999532 0x158450d401d8bda)) (q (w 0x31d631589c298bf 0x22f2691c44b1185 0x726b6c89b0896 0x37c581401d8bce) (w 0x35be2b0885c9607 0x215441d8a331181 0x213c519888a9ae3 0x262c6ab4d73906a))) (q (q (w 0x211444688e710be 0x8dc0be89c09317 0x35d600e85d89aaf 0x177a6bbc01d0bbd) (w 0x1ad45004d79855e 0xaec15e8c5a9af7 0x2eac5374d779aee 0x2ee44934d7d8496)) (q (w 0x35de2f68d769aff 0x214c45987a71071 0x35dc3178d749b03 0x36162f88a669b07) (w 0x17626c3c5ed1171 0xabc6704d898c4a 0x33826c5c5df0566 0x178415e82bb0bda)))) (q (q (q (w 0x33a2670cd83003a 0x74670862500b2 0x745ef8d771b06 0x92c6c2865e99c3) (w 0x15b41e8876710e6 0x239c45f840117be 0x361c6c1801d19c2 0x361615785da99c3)) (q (w 0x746708d891125 0x35ec4324ce19aee 0xf444bf824b0ece 0x23ec2b68ba510fa) (w 0x746ba86251b16 0x35dc22080c71b06 0x18944764ba599c2 0x35dc00e8ba50bb2))) (q (q (w 0x746c44a7794ee 0x29de53b89011aee 0x2ee25d2c2bd0bb5 0x187c2ec4ce189fe) (w 0x98c69986a69aeb 0x35ee31485d89aef 0xe3a5e0c5611781 0xe3e19b803f06a6)) (q (w 0x17626c1ca670d81 0x179c53b4d8b8c56 0x336e5dc8cda94ef 0x315204dc09b0429) (w 0x24726c6c5950336 0x2341934d8f8b1e 0x2ee43234d918116 0x1526c9c245091a))))))) (q (q (q (q (q (q (w 0x6c43c040558412 0x1e0626184a68413 0x5a2658c2451961 0xab426541698a06) (w 0x28061218a008997 0x2eea623c4ff188d 0x24c43a24bbb8026 0x2df61228b7c8e8b)) (q (w 0x30ea1d4c08f0751 0x16ac08e4c3b856e 0x2c0e00a8b02823b 0x36562b8817f12ad) (w 0x2a8a6cbca771205 0x15b447b852107f2 0x211c02181d3031e 0x228c14982a102e2))) (q (q (w 0x108c225826304ce 0x1a9c39385ff1332 0x7437f865b0ec2 0x231445a840111d2) (w 0x23f41698d97048a 0x23a427b8a77111e 0x29dc395401d94ee 0x18a452c401d803a)) (q (w 0x2a8e2c488b08e57 0x1664131817915d1 0x443734ae9852a 0x294a373c00f0026) (w 0x16245e04d978c3e 0x5240a183ea9b33 0x10c2a283d509ae 0x95c2f680a1154a)))) (q (q (q (w 0x17021f5cadb003a 0x1dca1dbc5c7076e 0x135e317853f07f2 0x229c26b856d11f5) (w 0x112c1e887030abe 0x91448086ff0ec2 0x12fc45c88c90802 0x741f584bd0976)) (q (w 0xfac25e88930bce 0x13dc47644bb803a 0xfac25d84bd09af 0xac4616401d803a) (w 0x2c605888c687d7 0x361a25dc53f0bbd 0x23242f688e30892 0x1c8c4fc47738bda))) (q (q (w 0x29dc25e886495b7 0x29dc25e88b89b0f 0x1acc537884a9b37 0x92c0dd86c10a82) (w 0x270c200862f10fa 0x366c53b84bd0c5e 0x268c2f88c969b37 0x240447d82d712b6)) (q (w 0x13dc6cd8a77097a 0x179c53b84bd1192 0x12f44764c979b0e 0x224a64bcc9714ee) (w 0x12f664b8a77097a 0x199264bc243147d 0xbd431f851d0b1e 0x32c32f840b081a))))) (q (q (q (q (w 0x102e39286b50486 0x28a2206c2310b61 0x2a140154d879742 0x15cc1f3848f0b5e) (w 0x15ce121865e891f 0x177a064c0c90ef1 0x342447c4d9b8a82 0x3676127863e9a13)) (q (w 0x21ec424858918ed 0x2d543004d9f91e6 0xe401d828c96ab 0x36863b7828c8077) (w 0xa3238dc0db0e35 0x368e185830d0c6a 0x23ec4538d9911e9 0x366653388ed11c6))) (q (q (w 0x217a4edc29513b5 0xa6c4184d6f9ade 0xc2c4154da5852a 0x2a461598a909057) (w 0x218c47c8a331091 0x2c0c0624da791e6 0x36a626580db056a 0x36ae43f805f1069)) (q (w 0x18cc54885f118f9 0x36a43b94a918bce 0x17826d6ca91008a 0xad46d48443070e) (w 0x18cc5488dad01b6 0x229a3b9c7730bce 0x11544504a919ac6 0x20be41788ae9ac7)))) (q (q (q (w 0x236a6d4c9db10a5 0x36b646e889b16d6 0x23b447d895b1201 0x2f842fa85e71126) (w 0x35666ac888c92b7 0x1dcc2fa85e719d1 0xecc1ff477392b6 0x21721ffc3930722)) (q (w 0x150402c495b8ace 0x17d43b98c5b1b5f 0x2124537887a9b63 0x29bc41f4db39122) (w 0x1e426dac88710e2 0x1dcc6d889fb0a7e 0x8ec0d381d48ee7 0xad46d08af68f23))) (q (q (w 0x20743314da181b6 0x1dca331c7a50fc6 0xa545aa47738bda 0x288443247a58486) (w 0x1dbc14547e391ea 0x176240ec2b3142e 0x28865e68a178a92 0x174c2fa801d0979)) (q (w 0x13fc2ac401d8ee6 0x12e42fa8a76897b 0x20aa00ec773003a 0x1e1440e47738566) (w 0xaec4a947738ee6 0x14b41158528903b 0x20ae1598a828457 0x10fa53bc6330bb1)))))) (q (q (q (q (q (w 0x33c44314db186d6 0x33c647c887b1092 0x8ac3b789430a55 0x2be657c884a9287) (w 0x36de47d8a1b1095 0x89611282270a55 0x87e111821f0a55 0x88e1ec83dd0a51)) (q (w 0x2daa113c9610021 0x2a1452f496196de 0x2f0627c8bc09b73 0x1d3a090c12102b1) (w 0x166c5fe4dbb8576 0x36f66dd8aa497fb 0xacc6dfc66b1505 0x169c4dd4dc18356))) (q (q (w 0x2ff62998bfc8b4f 0x23aa6e1cce71111 0x1c8402f40b18162 0x371639389ce8e43) (w 0x1d8e16b87630d65 0x1e326e3c0b90861 0x48c21746498c92 0x372e0ac811f1b93)) (q (w 0x1e926e6ca57133d 0x35444c947a585ca 0x37466b588549b9f 0x14ba6e9c1510641) (w 0xb9449e4dd58352 0x23c42b388fc9baf 0x217c50288509bb3 0x32e44434ddb90b2)))) (q (q (q (w 0x26346578c689973 0x1dd44794c69937e 0x20244244ddd91f2 0xc441f54ddf90c6) (w 0x216c16d88ea87d7 0x8f40c481d69bc3 0x378e22d88a483af 0x16ba18cc3191795)) (q (w 0xa2a5e5c3e90b12 0x332c1664de5855a 0x217c55588629997 0x37844444de790ba) (w 0x217c16d888c9bc3 0x251c63c4de991f2 0x241c43049478aae 0x29144e74deb9906))) (q (q (w 0x15602a8b5e948b 0x21225afc9931121 0x2d1c2984b839706 0xdba5a3c76f1286) (w 0x2da43fb4ded8086 0x10c3c84def8ff6 0x33cc47e4df18562 0x37ce02181d099e7)) (q (w 0x3ba5ffc1ab17fd 0x36b44564df58086 0x2164512883e9b5b 0x14f46ea4df791b6) (w 0x37e669987509bab 0x22025b7cb6f1409 0x30b45674dfb87a2 0x92c6c14c2d8526))))) (q (q (q (q (w 0x37fe5b5887e9bfb 0x380644382fd10e1 0x21c2701cc9f10d5 0x38167018457193e) (w 0x222a703c3431145 0xbf443a4dff9bfe 0x35c6f24e099116 0x8d42b285b09bcb)) (q (w 0x1a1e36986868acb 0x23621f1c11507c5 0x69413e46d39b6a 0x36a66d4886a9b6b) (w 0x289a705c29d1359 0x2a6445b47218e42 0x1dc10b86029533 0x22cc41c821785ae))) (q (q (w 0x383645b888110d6 0x327a6c0cd811101 0xb5c4274e0f9366 0x175467687529c23) (w 0x3c00886ec99db 0x116445046ed8026 0x33ec4354e139166 0x32260098c8899f7)) (q (w 0x22ca1f8c3f11539 0x381c45a4a999532 0x219c02b884c953b 0x8dc328831e9c0f) (w 0x2fcc00e465185ca 0xaf45f94e15857a 0x260615d89809c2f 0x116422a88ff11c6)))) (q (q (q (w 0x386e20188d69c33 0x30c15d8bfb01ed 0x1964398849481ef 0x34ac12c82ed0d82) (w 0x263427c89a113e6 0x26e45e281790da2 0x6140d181d285db 0x1802071c03901c6)) (q (w 0xd8c40d4bfb9336 0x6143b8801101c6 0x100445d40198032 0x36ec5a840e38806) (w 0x387e30f88fa9c3b 0x2f845a84e2193fa 0x2b9c05182549c47 0x11c40ba83a5065a))) (q (q (w 0x14442878b2d08de 0x1d9c3b08a570d02 0x36ec4738a9f147e 0x2084711884516a2) (w 0x102425787a90fce 0x319427c825704ea 0x365c47c847f0a96 0x387c47c47a991f6)) (q (w 0x370629d8dc09b2f 0x182c004834d0869 0x33e4711c35b0182 0x18ca5a8c9fd16a2) (w 0x23bc26d8a530bd6 0x1123d4cb510f52 0x18545634b51870e 0x238423d88b6958f)))))))))) (q (q (q (q (q (q (w 0x307267cc99b11aa 0x16c42bd81ef036e 0xcac1ae41b792ae 0x5f42b68b9e9c4b) (w 0x38a62f488929c4f 0x38ae17282d31202 0xa840be8b9d12b1 0x1aac52b89631096)) (q (w 0x212a4acce2b1172 0x294c5e6887d138e 0x385c42549c78c56 0x18242b688ed1626) (w 0x22e41b88cf511f6 0x11544ac88e28c13 0x38ac4e349599172 0x22e422a88e30d56))) (q (q (w 0x271c3048900938f 0x2f9a304ca5712b2 0x116447f49598ade 0x2402304c8b90c12) (w 0xda41a749c78bca 0x2f9e2f48900973b 0x1d342cc889305ca 0xad4425887d02fa)) (q (w 0x235a2ccc6ab057a 0x366c4254e2b975a 0xa54172826102fa 0x90c48086ab0b32) (w 0x9d412b89b31922 0x2e3e5c784408b33 0x1c943ee83730a39 0x15842d7873914ae)))) (q (q (q (w 0x13dc1f488f51aca 0x23ec47188a711da 0x14ec30f862b0bca 0xdce5e6872b0a8a) (w 0xd34486472b80b2 0x17ac4794c9194fe 0x10ac1c089129c5b 0x180e16b86028703)) (q (w 0x2b2a3cdc21f0f35 0x38c5464b25964a 0x38be24287e8951b 0x38c646a8567119d) (w 0x21ea3f8c7f11201 0x38c4544abf957e 0x2dcc43d40e3951a 0x2d5e5ab89f2951b))) (q (q (w 0x38e59385ed01c5 0x22ea593c53313f5 0x2dce45e88c708fe 0x1e12719ca471201) (w 0x7741634e359802 0x38e62f988f49c6f 0xfee1fd8065047d 0x2f1a406c56d1019)) (q (w 0xee42544bc7973e 0x3dc693890d1726 0x54408783269c77 0x21f42f6886e821f) (w 0x17b44164e3d895e 0x164c2ab4e3f9026 0x36461045938736 0x2b12610c9670c7a))))) (q (q (q (q (w 0x50409048199032 0x48615d8a3515ee 0xaec07b80c117a1 0x8ac0a4844297a3) (w 0x52411542238446 0x89c01c4149887a 0x307a01cc0d901aa 0x2402115c3b707f6)) (q (w 0xf21fdc8b9091a 0xadc06c80d50032 0x2140e740198086 0xee4217408582da) (w 0x150431940d58862 0xaf40b6cbcd0bbe 0x294c30a828a9c83 0x14d41c94e43856a))) (q (q (w 0xdc02e87b307f2 0x44009800f007a 0xfe422187b29c8b 0xf401b87850726) (w 0x64c0088013001e 0x391c221805c9c8f 0x4c007803d0f0a 0x323a723c1930022)) (q (w 0x5f44b84c8f8022 0x1742a18673054a 0xcdc5c98233191e 0x8cc4a5896e92e3) (w 0x1d4c16882e51372 0x3cc14985d51472 0x11e424e8429103e 0x4c00780370f0a)))) (q (q (q (w 0x1b544b883370022 0x252e3a3873c8853 0x1724b8c3f90719 0xdc21489710e8e) (w 0x44009800f007a 0x1743a387b280bb 0x64c0098011001e 0x110c722405d9c8e)) (q (w 0x3c01e878500ba 0x1760c980110026 0x174399844d1295 0x64c0088013001e) (w 0x1cf40608c9a80bb 0xa8c119844301e6 0xf401b87850526 0x10a60088013001e))) (q (q (w 0x193c1908c2917d9 0xbec11985d50eb6 0x3cc147814d0182 0xdc3c2863501ea) (w 0x3c22687330852 0x64c39e80110026 0x8742f986ec851f 0x26e44df817d144a)) (q (w 0x19cc11985d50ea6 0x6c14782b1055a 0x4c007842900ba 0x2fb210ec1930022) (w 0xa3e055893d1bae 0xa3c5b28927103d 0x90c2ea8753131a 0x1ecc214805d0036)))))) (q (q (q (q (w 0x4c007844d0e66 0x1c4c0c9873d0022 0x292440f421d843a 0xa3e5c98479093a) (w 0x1ccc147821d0465 0x6c39e87b3089a 0x44007801300ba 0x4c3a381930852)) (q (w 0x2ec202ec011001e 0x206c37341938a7e 0x1cf401b803d0896 0x4c0078733191e) (w 0x107c348421d8022 0x5f40cb84f7037a 0x8dc10e85390daa 0x1c4c11986730486))) (q (q (w 0xa4c15a82bb057a 0x112c37381930036 0x323c39e84490e12 0xdc01e805d0e66) (w 0x6e008800f0026 0x6c344881d0e05 0x323c39e84490e12 0x4c00780370e66)) (q (w 0x1c0a00dc05d0022 0x47c0ac819392a6 0xdc3c280f501e6 0x1740098011001e) (w 0x90c20486f4823f 0xa3e2f18702843b 0xaec38984e70465 0x1b541f6867314a6)))) (q (q (w 0x174147881f15c2 0x1894381428f823e 0xa3c2eb83ff0853 0x3c01e8037023e) (w 0x16b402e80110026 0x1c24214805c806f 0x3c3a3873d089e 0xdc37380130022)) (w 0x2eec0be8bc6807b 0x8cc14985ad05ca 0x17415e86730576 0x23f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8053252101),(3,15089733908562725355524),(4,139101912670389),(5,968378385838825631),(6,1387139475112747028),(7,113261375897747),(8,113261375938718),(9,113262785314974),(12,4706051406344565178889937043660951),(13,116562058395806),(14,136904634491092),(15,17717329929),(19,188186834760201105790816354310),(20,25692219556204164505796614),(21,1711436585126035509),(22,544968543952085028),(27,927852035835150449),(28,72846340961481334256582807),(29,873799495061880978),(30,1157538365610115185),(32,12396644407632502292552),(34,13423149193),(41,15089778950057228369924),(42,1067474619869798548),(43,1711436585125765173),(44,16712007849),(45,1441184869865873447),(46,136353267695774),(47,13577312605487772540969),(49,138552223965370),(51,13691617436),(56,14942214005766452543494),(57,99517145055380),(58,117110136447140),(59,11806479219253901189161),(60,106663500832914),(61,106664373272722),(62,113812473921682),(65,77380661380303428932550838),(66,72542338389438828110987400),(67,118209782390950),(72,138665908974841367788668502024),(73,1338772745269375909803418336673796),(74,1148520721666203814),(75,563012079788154921),(77,52178243255081260601996605983754985491),(80,1144037462735388731),(83,896301837887633380293108015195),(86,20771479618803674140389415926234136580),(88,5111736737223203106542903112990818),(89,1243022086335799314),(90,1243039678521843730),(98,7822248248550400082056),(100,93694961005834405761302547),(101,1396163716932083743),(102,1252047977422446610),(103,16712007737),(104,106663500832919),(105,106664910143639),(106,14295867540),(110,968380583385489559),(113,14363033683),(114,9445746397716004659349),(123,1121513417351602312),(131,10404224894390134603803),(134,995396683255939208),(135,11806353087127515013147),(136,37783396483962196598063108),(138,1441185969377509405),(139,1697925783156621341),(142,1148545463831945391),(143,7600891819967514648689),(144,9187487473233670086792),(147,14295793821),(151,1297089471455658007),(153,981901275388715101),(157,130869688240410236721250326),(164,8560329704325131124887),(169,76773652545038829685743636),(171,1013431976714698909),(172,123156108132508),(177,963880283500650548),(179,1342132618984276011),(180,15237474504785585840163),(182,9372081033454781137065),(185,123709756711108),(192,10773132750418941878306),(197,94569275629730),(198,14499438098204019703812),(201,9187491971885562183838),(204,1612349146650828835),(206,10846928735012546469922),(207,6004321182253668927820097734909960),(217,1035923583082487970),(219,4103821697397706847359063525757714185425387524),(220,96716353235677842633973797),(221,140754200363189),(223,17181909049),(235,72846340749793457857699976),(242,788225053687054499),(244,1342104578082299938),(246,1459212463790161989),(248,1441211808303480877),(251,563010433741979690),(252,1914088669464338473),(254,4371425195095786384578469203107781320043003910),(260,8523364145387386757278),(264,792373507637275007030577659936),(266,6369414459848786694579663816376346),(267,37783101313557161318998057),(269,11437481256048577101871),(270,34156102417220446567440425),(271,127558852419759),(273,1044962122110001350),(274,127558852403371),(275,8892375605648972603550),(277,5192893617573409747063214485913768),(278,9445818463005819003055),(281,927840490963058740),(284,11216124826914795126824),(287,97318457409704),(288,131954214576300),(298,1338782651207984607975840436764676),(309,101167217803325),(315,27918278712),(317,563016477834649641),(318,1148550411634155686),(335,76171477256712379035877500),(351,74961259975859206752632996),(368,1711436584387829819),(373,208915598319661),(374,8458074322074875739739718055673860),(377,2292105426830165765949484571869188),(378,2089303612203088261587729672962052),(379,112712626946228),(387,118477608298068373619736582),(388,544996034964029478),(395,1144036913717919918),(396,732891635421364703096220229668),(408,128451984265228652957433923),(410,119860459299015),(419,486445388564701225),(423,112163609419970),(424,116561924366530),(428,117110606332085),(429,136903493386421),(430,12027664488512367419458),(438,1035941177416278210),(439,70126184003807081819349128),(441,139104932929705),(446,128651249950725),(448,8597173648478468382903),(453,8560329699926614810820),(455,8560194518261319639049),(463,70126220762172394527023240),(465,2285845),(468,940872212773681076105990701060),(472,128452353245149422426865732),(474,77380107905923623541080224),(475,633898146676441619514552549552),(478,145655974592827369775372087065332959723524),(482,1657386792527847503),(488,208915598770235),(490,1044957722989633672),(491,123709890928812),(497,435580206971835991750816982075888315187204),(501,1148518522038853782),(502,140754200109225),(504,8560302673930334273705),(509,1144052858045079645),(510,1080978823360118984),(514,97318457401512),(515,1769969080590188548),(517,4694460689036342772768895390291027060418723844),(518,1657386792662171695),(527,126034132639500296744484900),(537,136905372786913),(558,130857387474983),(564,20771418766623103065175181218470658098),(583,4612194985664930488373),(584,1008908576951443514),(585,1711436583582212125),(586,1947341606001797778061369811271684),(592,1067481769648562348),(594,139103053717676),(595,14899929271),(605,136905372541112),(606,13355938164705535516714),(613,120410953146549),(614,995364245246279736),(615,1013420429225042077),(618,176480005750844),(619,17047535715),(620,37783101322572609528234026),(623,900818889641467956),(628,1085495069049020623),(655,37222440809607870646201986000391462966),(678,126038375449184045097173033),(680,1252047977422446613),(690,1657386792662163501),(697,1896069324696117301),(698,1657393389933281325),(701,195720317820963),(704,132507057873052),(713,109411771653785653128945743),(716,15533302562923433353269),(722,9408897951063156121801),(723,1058473471284469929),(733,1387177408398270500),(740,77380144848943669944123561),(742,107605761446326966176481300),(744,237501088940082),(769,1711436585126035515),(771,4612172461069388251196),(772,1896155095327383605),(780,9408879927315576176802),(781,1148544913539522743),(795,14351864145614343290884),(796,1657393389933281360),(797,1153058409308160169),(798,1085498367583903945),(799,14647012050793696116740),(800,14794586003383372529668),(801,14942159955973048942596),(802,14794631044877875544068),(803,1711436584052023349),(804,527421698712905554112838803506),(805,19932323896),(806,1711436585461702748),(807,3547457),(808,37783101241483074405310505),(809,3252489),(810,14315015698961427202052),(811,14499483139698522718212),(812,14610163604140780027908),(813,233103042428978),(814,14942204997467551956996),(815,231453774987314),(816,14351918195407746891782),(817,579387977797812130688010534940),(818,14610172612439680614406),(819,235302065684530),(821,8560329686730864517286),(822,3252501),(824,999917328669417622),(825,927837192025522216),(826,3252503),(829,3514715),(830,3547451),(832,3383643),(834,3252517),(835,2679077),(837,3252519),(839,4612194979067860787273),(841,3449129),(842,8781695141206379913374),(843,3547433),(844,3186987),(845,563016481055932472),(848,3416379),(850,3416411),(852,68010010358603125854814358),(853,3449141),(855,3547445),(856,20871847992),(858,3449143),(860,4612172463818503004233),(861,3547447),(863,3383611),(864,229254751731762),(866,67707262318292115796443272),(867,14056927925013391515689),(868,2629943),(872,195720250826797),(873,93700237531316250761035872),(874,1035941175671111782),(878,3252551),(879,900818888030855220),(881,1603418372179566597),(882,3187019),(883,927851486079336520),(891,3449173),(892,3514709),(893,3383639),(895,227055728476210),(897,139651802579102),(898,9408956492909435535480),(900,1008919577906888800),(901,139652338819145),(902,1135013769598091388),(904,3514721),(905,927841590474686518),(907,544994935116857380),(908,231460418977890),(909,968375087236718755),(912,279807698139006029708369780777),(914,3449191),(915,3481959),(917,16980582569),(918,3416427),(919,3481963),(920,14647124667723489001476),(925,3481969),(926,963883581633183830),(929,1860040527677153333),(930,107605171330660042675683368),(931,118210520432786),(932,3800299527601094262825),(933,11806425146921314607145),(934,169328750534697),(935,136904701452472),(938,1711436583985127484),(939,828761848514101396),(942,75263528436841002149675144),(943,11363757331797856657449),(945,170982447611963),(946,1121498024120860724),(951,113262516822174),(952,70124486727690471777525896),(953,9187406393047214530718),(954,1630365194897940554),(956,11437233557519181594646),(957,1085498367583641769),(958,1414164371814653978),(960,140202833797303),(963,25233924149),(964,4612172441276031369264),(966,37782916629923850497703956),(968,72846340749794557503545480),(970,8302039254095380144290),(972,136901345706132),(973,9445818460808339390639),(975,767592345487607844760214749240),(977,594280738954618922648581677108),(978,563000534647611412),(979,4612194957624632320041),(980,616566681865619798739657646167),(981,1117015867252965428),(983,8855491124149307170868),(987,4612194984016065503273),(989,968374536541307016),(991,968378385838825619),(993,762626076966171254961583095862),(995,8634112177563251892320),(997,1035932928931324066),(999,123709756727479),(1001,13209012797537443446854),(1003,131957099831405),(1006,195720318378052),(1008,1794245),(1009,628946084140046037994810695762),(1010,1603407919570575428),(1012,1144052859521433668),(1014,13355951675504417628234),(1016,139654890078317),(1018,8634085152667758051421),(1020,1044948926493917320),(1022,4464575970687882510377),(1024,569483248557709473859642834972),(1026,792351144575886188716407324704),(1028,544994935116832809),(1030,563012079989465129),(1032,14020507397294648033377),(1035,122060220588191),(1036,4612172439626495483952),(1037,8560244123836442230920),(1038,140204444491957),(1041,508940846713184297),(1043,67707262318292115997835414),(1045,1121523313560445097),(1047,1035944475950366817),(1153,136354475983060),(1154,123159664599125),(1155,100067638714425),(1156,123159665246329),(1157,100066833408057),(1158,14295793845),(1159,828761848581218452),(1160,117111143178387),(1161,14430027959),(1162,824251651279995016),(1163,544989436484976690),(1164,209465354575908),(1165,1040435979809530006),(1166,14462598659850004201478),(1167,1582191371073917402547305542893572),(1168,1008922878186094661),(1169,127008492937417),(1170,208915598770229),(1171,208915598811189),(1172,3383607),(1173,3088695),(1174,544997684500004920),(1175,231452701007907),(1176,23891640325),(1177,1612350796187099174),(1178,69958594530104525375331509517569540100),(1179,3481957),(1180,3984938122718229372978),(1181,3800470670434516787241),(1182,4464382312605236477972),(1183,544989435545452580),(1184,1603350193397932105),(1185,1044962120968954014),(1186,3023211),(1187,4868357698597777092816961115078716),(1188,1630371791967707210),(1190,1630365194897940522),(1191,121510263562434),(1192,102266795630643),(1193,140204444491960),(1194,1035941177416278213),(1195,195720318345252),(1196,14315182367881767813124),(1197,1053941277240696884),(1198,255045269358160792482652389396),(1199,11363757331797856657444),(1200,1661890392088027209),(1201,136905372737705),(1202,70126220762173494508462216),(1203,127008023060630),(1204,486442639785631785),(1205,470968576149796767899684002923542193684484),(1206,3088681),(1207,195719982514212),(1209,1711436584387829820),(1210,4464621033075992297528),(1211,1333094629511577608),(1212,2924853),(1213,463908148974362665),(1214,31132348864501445294325780),(1215,136904768397481),(1216,139104932864181),(1217,4464364296557258113044),(1218,140202833797270),(1219,9445818456959444656288),(1220,33249260510082084213694514),(1221,72544035516921255206125680),(1222,3416445),(1223,8892235968219987648678),(1224,1040453574143271062),(1225,563012082405703748),(1226,3800398606792762212393),(1227,3481897),(1228,208915598639163),(1229,1008926177526521949),(1230,208915598639157),(1231,1603350194404778020),(1232,208915598762076),(1233,136902688022697),(1234,25569468472),(1235,21542936632),(1236,120960574922953),(1237,3088705),(1238,544992184458739750),(1239,195720318345284),(1240,230905831194684),(1241,3449209),(1242,1040453574143320214),(1243,140754200436937),(1244,3416421),(1245,1071984270166581417),(1246,1387175209643450404),(1247,3416373),(1248,18740564065546316900859940),(1249,140754199961781),(1250,140754200436967),(1251,17047576700),(1252,1071984270166909129),(1253,1441184320042999840),(1254,4612100382032457539620),(1255,196819494158374),(1256,196819964190790),(1257,9445818456959444811977),(1258,23891599365),(1259,15532464787827211018276),(1260,11806353087127984930847),(1261,1396149973036736534),(1262,37782326334113491792052260),(1263,1085498367583789254),(1264,23892639749),(1265,1080966173539803194),(1266,12765583798754507153434),(1267,11585118262331840045082),(1268,107603696185707707914534980),(1269,208915598811195),(1270,13208364209366475923529),(1271,13208364211565834723401),(1272,1603421121428668484),(1273,208915598762044),(1274,1603418372716699653),(1275,195720251088973),(1276,13208332681418425950249),(1277,16712007861),(1278,17181909173),(1279,1711436584387829813),(1280,1396148323769294870),(1281,1603340847549096009),(1282,13577312604388260913200),(1283,13577312605488510935113),(1284,1121499673590669476),(1285,1396148323836420118),(1286,1035896640953155644),(1287,563009334230417468),(1288,231454446207012),(1289,486442641329111076),(1290,1044962120432017571),(1291,9445854494003337691304),(1292,1612420071593664610),(1293,1657386792662171689),(1294,881506398875245757379910189092),(1295,255041340459950029028301619241),(1296,1153058409912516808),(1297,837761893560393765),(1298,1603343596931948585),(1299,13208364209366475661353),(1300,1603340847884443689),(1301,14295400517),(1302,14294753301),(1303,594280738954618922648581677114),(1304,1612350796187099206),(1305,508967238213476393),(1306,1121514516997472392),(1307,1071984270166532259),(1308,563016480049299512),(1309,563016481123303480),(1310,959367887847686280),(1311,4612172461069388365874),(1312,563012083210747952),(1313,37782326334113491792052265),(1314,209463877877798),(1315,1144037465285173341),(1316,563016481458847800),(1317,102266796671027),(1318,3023169),(1319,122060220784841),(1320,72846562344937562891083951),(1321,17181909175),(1322,4612100383681657872406),(1323,3449189),(1324,140754200436905),(1325,4612194985665668808784),(1326,1117009263874203721),(1327,1657386792527724585),(1328,1657386792662081613),(1329,1657386792527724589),(1330,1878060973500547109),(1331,15705358435),(1332,136904701288617),(1333,77380661380308926557708457),(1334,140204444623079),(1335,1396172513293557801),(1336,1053944575775555645),(1337,737338),(1338,16644907227),(1339,9372081033455855272160),(1340,111225787599529900138831945),(1341,140204444623080),(1342,75264229462673542297870485),(1343,112162871140533),(1344,1040435979809480854),(1345,1040435979876753577),(1346,3121521),(1347,4612194985665668710460),(1348,4612194985665668546608),(1349,1914091971288031279),(1350,1135009372893061174),(1351,123709488226502),(1352,139653010751573),(1353,136902688047273),(1354,6789163017631221293095),(1355,122060220735683),(1356,623994323983039618283073077307),(1357,14228611156),(1358,1117009269243183173),(1359,1711436585126076507),(1360,13208377722364716834889),(1361,8634031051746929598548),(1362,123159665344712),(1363,139654621561046),(1364,123159531028601),(1365,1711436585461702716),(1366,117661972889721),(1367,11363613216609780801565),(1368,108208159095515022501929030),(1369,963886874597425235),(1370,8855491096657825472564),(1371,905324691513933972),(1372,1148544913002537134),(1373,77077544364569200577241246),(1374,3984978655114875707442),(1375,1135035761172521014),(1376,7342826558471408589560270121779242),(1377,2292152470062705267505270049783812),(1378,11806479189566885912624),(1379,5213210684964062264665008420233366),(1380,9150593986731625611357),(1381,11437260581316170539046),(1382,1144037465285902431),(1383,98967321780281),(1384,8043744285420178628660),(1385,126458199302230),(1386,207264854720562),(1387,126458065084500),(1388,118478825837213285475287046),(1389,15348154993968733937705),(1390,37726237701609613682603340368872850858710633857028),(1391,579425458483194352749836640362),(1392,140754200355017),(1393,139100435595318),(1394,17047724138),(1395,15121510078609214046209153087049875460),(1396,419241834279339531873953099711917963919364),(1397,13577312604388260913193),(1398,206716306628649),(1399,1135030265761988729),(1400,11806425148020826218537),(1401,38365611197765780921311502653806152128594427559940),(1402,15121652085187000624538223610226065412),(1403,118210252177591),(1404,96723437271826642395168824),(1405,1878059874593038386),(1406,64379764447928394629660708),(1407,127008023060663),(1408,13577312604388932247593),(1409,8486470648993630453907),(1410,206720266993785),(1411,139103254167648),(1412,767577836680113498797893812246),(1413,14351949740946371952644),(1414,981901275120279642),(1415,1085496718383702214),(1416,139654620520533),(1417,1603340845535633449),(1418,1950092727538876464),(1419,11806353088777319522335),(1420,563012079788138537),(1421,128657222557782),(1422,1603340846676647972),(1423,136355146301539),(1424,1333096278779002897),(1425,1135028614817333413),(1426,93701122785810777024946214),(1427,136905372786869),(1428,1008905280698359860),(1429,128654940856372),(1430,1603350193733214249),(1431,1153058405079236648),(1432,544968544220520489),(1433,136345952116743),(1434,1153058409375260841),(1435,563012082740985892),(1436,9298154425777735008437),(1437,1135006073419169829),(1438,139102583078998),(1439,10920724722354997215240),(1440,1333096279584350215),(1441,104575662488404121520398365),(1442,136905372737737),(1443,71939609590686176354230430),(1444,231454110531634),(1445,1135024762163830857),(1446,14462634706242028232770),(1447,1121527164602867913),(1448,128106460676233),(1449,14020088499305101877301),(1450,37782326334113491792052244),(1451,170982447603772),(1452,900818889641566260),(1453,2292177235513468507785855307759638),(1454,136905372786872),(1455,76169189333477698096889914),(1456,1080981572541161584),(1457,1878059875398467634),(1458,139103322153108),(1459,896282853212880934),(1460,1333096279584350225),(1461,1603343596932210761),(1462,1715933587817988176),(1463,13171484234766650777648),(1464,963886879765110841),(1465,9298167939327274491990),(1466,8302030245798358851778),(1467,1135024762163732553),(1468,1896077572711030825),(1469,123709756711060),(1470,4612100383681926307882),(1471,14056842373115293614154),(1472,15385543905566645510197),(1473,1135039058767880232),(1474,1342130966160039973),(1475,1148536114761744543),(1476,12765570287955625025562),(1477,14765695045),(1478,1035950523265114309),(1479,1035946125218586774),(1480,1085496718383702182),(1481,14765695157),(1482,1044945627757707433),(1483,1121500773102297254),(1484,229253677752355),(1485,486442641329258546),(1486,8523364148137306939589),(1487,15532644931812305838116),(1488,1607847196761096233),(1489,118210252169385),(1490,140754200363177),(1491,855785096552456355),(1492,139649251450917),(1493,170980635459634),(1494,1896069325300359218),(1495,209464213651524),(1497,29621708112329671178600470),(1498,208915598639149),(1499,123160268906652),(1500,209463542431794),(1502,1724175665335251888982071854546948),(1503,14124447072712326717601454937149063172),(1504,4169459615447751761993),(1505,1008907482070941832),(1506,195721459228708),(1508,14020088508102268952661),(1509,111225344855154132972740681),(1510,17181909161),(1511,1751954682080706564),(1512,9187487473235683352712),(1513,1715905546915610656),(1514,2072666),(1515,7464758664006353824778966415245360),(1516,9298154425777735000245),(1517,68726724927529),(1518,208915598581789),(1519,16712007863),(1520,16711753897),(1521,1387139475112869933),(1522,136905372377257),(1523,17047183484),(1524,25233924137),(1525,14021128846211247677481),(1527,230905831194677),(1528,1878102211830980715),(1529,136904701313193),(1530,104465886994601),(1531,117110606307492),(1532,544989436485001269),(1533,14020534422196785750076),(1534,77078208564475834859372702),(1535,77077581330128137985908905),(1536,1085494517682479270),(1537,1040435979876753583),(1538,37783101309035419548426281),(1539,140204444623049),(1540,136902688039081),(1541,1040432681274646678),(1542,72846562344937562890952873),(1543,1148549312122437783),(1544,123709353722004),(1545,1878069771338784859),(1546,1157548814259364036),(1547,4612194985665668538409),(1548,1040435979809628329),(1549,77077839584549566758051999),(1550,1541591888941272553707278082113540),(1551,77380144857964063808143528),(1552,132506655056073),(1553,1049460773398085829),(1554,633897843965317316849543217312),(1555,1040449724778561682),(1557,855785096552431775),(1558,57430728750770013755875385),(1559,940910601334190783687191593080),(1560,563009331009085466),(1561,4612172441275964235802),(1562,122060220776622),(1563,127008492937390),(1564,6936804533563641110676),(1565,139102516584617),(1566,8377598313280522735265044985069572),(1567,563016481458552885),(1568,68727597834293),(1569,1153045213423902880),(1570,13208350698567593484326),(1571,1612347497383321641),(1572,508965587268436018),(1573,7464521016093318657190533075542070),(1574,900818889641484340),(1575,1080987063992320085),(1576,1121499673456353444),(1577,139653009825865),(1578,1612349146919657510),(1579,13135216819544397938756),(1580,136354475983048),(1581,1144037463138140328),(1582,1148531167496429731),(1583,1657386792662163497),(1584,206725233049721),(1585,1693471118910758998),(1586,138554573144173),(1587,1135024767264325753),(1588,126039814907782820544184412),(1589,1053958874460004458),(1590,1135024768069632121),(1591,139653010104405),(1592,139653010849913),(1593,1135030265627771001),(1594,1139547610023387317),(1595,34156213174254881468768297),(1596,1711499815500619836),(1597,139654621478997),(1598,76776087785534670671347912),(1599,117661166936149),(1600,139654621560917),(1601,136351656124469),(1602,76775423657685629755785329),(1603,563012083210747945),(1604,1080977171944816752),(1605,103366241099924),(1606,16913227900),(1608,959377234233614517),(1609,139651399295063),(1610,837768498012176421),(1611,37782916801080429493280821),(1612,139652339761352),(1614,14020489368602487259222),(1615,25233924151),(1616,918837140468826260),(1617,1053959974776938602),(1618,76776087826070365852328117),(1619,100617461989524),(1620,824258248953856148),(1621,139654621560905),(1622,139653010751609),(1623,1711496513744511068),(1624,11585118260682169860122),(1625,118210520432791),(1626,104465886920853),(1627,1008922876978339894),(1628,114856217842503288603115616),(1629,123709756727494),(1630,1148544911861473449),(1631,114856808138313647308800092),(1632,1135030259722166359),(1633,1116992771199557683),(1634,954863182198333499),(1635,2580791),(1636,886434589628002243432388755543),(1637,52177918696914427649436388845980712978),(1638,139650057314361),(1639,14020669548879184478394),(1640,9298167936026860560442),(1641,139650460467263),(1642,13577366650333441122352),(1643,113261980008599),(1644,102266662002749),(1645,56221692002950627728179250),(1646,963886880973070394),(1647,9298240000219713241181),(1648,1715930288813129778),(1649,1035927976698961979),(1650,170982447480891),(1651,11364230276286700634171),(1652,76776087785532469097709736),(1653,1035945576267456614),(1654,8855491066420986871864),(1655,1711436585461702709),(1656,623994322064434119430143565906),(1657,76171477274750966666559556),(1658,139652205445189),(1659,1035945575461994593),(1660,1135030266031145053),(1661,954873084380127286),(1662,104465887043750),(1663,1135017065582633047),(1664,1053944575775580218),(1665,138554169589859),(1666,1080987063388119113),(1667,9372081033455855206569),(1668,111230473644515311555035244),(1669,122060220678306),(1670,7822239234750920949799),(1671,633897843965326324048529186967),(1672,1116991672023973949),(1673,1612398075589779559),(1674,9445881516150320914622),(1675,1035926878462722105),(1676,11585118262331840045098),(1677,954873084648562746),(1678,1603350194001715241),(1679,14765744341),(1680,16979017745),(1681,1080981565829980233),(1682,1603350193397997645),(1683,14698586293),(1684,196819494387719),(1685,195719647174733),(1686,13208364209366475874383),(1687,175926021652497),(1688,1008908583192756275),(1689,1860040527677186101),(1690,3615868116210773565476),(1691,139652205445241),(1692,1135017065582633045),(1693,139652339015765),(1694,1243039682212888597),(1695,11437526295343385714710),(1696,14295670877),(1697,93700901641122298884218921),(1698,6288071919930440816244659912687672),(1699,1053959967663104073),(1700,1711499812279394396),(1701,105015709786248),(1702,963886880704634934),(1703,963880283903303738),(1704,126455917600820),(1705,8855473100950074122326),(1706,1053942376483864633),(1707,34154442070625181694836777),(1708,93700606493219322716291184),(1709,111228038350008171214241850),(1710,111230030679463161708249146),(1711,563012082740985903),(1712,15101288661),(1713,1080973869248684117),(1714,1144042955796766823),(1715,1080987069293920341),(1716,1080987063388135497),(1717,900818888030871604),(1718,1008923977697722453),(1719,1080992565509857332),(1720,70730056464659653896028246),(1721,70729023446991526161137722),(1722,140204713124072),(1723,242661032893111665791353634836),(1724,136904768413877),(1725,139104932995304),(1726,3800470677031586553897),(1727,4612194979066853892146),(1728,594275298788421643018084974648),(1729,1878129702909657138),(1730,1153058409375260853),(1731,4169459615997909966889),(1732,140204444549345),(1733,139104932921569),(1734,1612347497383387183),(1735,970579147049783329211019296774),(1736,175925887434769),(1737,37782547861691507384213557),(1738,1603343596663513133),(1739,1157562009539018864),(1740,76775645036653104854532181),(1741,136905372401833),(1742,119988322814695694584037380),(1743,5111746631070929961786237422198882),(1744,1121514518541164702),(1745,7600918848713849757846),(1746,98967321255991),(1747,76171182126818298717765742),(1748,93699573259375107755196438),(1749,911184322067966076071631921210),(1750,107603253436822849469349984),(1751,16712081577),(1752,127008492937423),(1753,93701049016916508178088039),(1754,1148550411634155683),(1755,13577947684508252618860),(1756,1715933587683541033),(1757,136904701452469),(1758,9187519003380944634037),(1759,8560329682882506596518),(1760,136904701305001),(1761,11364230279586041364582),(1762,233653133688870),(1763,14295793811),(1764,117108794171540),(1765,123159597818014),(1766,1896084170183860260),(1767,69519876018719794987040820),(1768,963880283500453940),(1769,11806353090426855424029),(1770,8781690621113876734121),(1772,1135043461243666541),(1773,911196412728258923986885705776),(1774,109417084915129651676692554),(1775,76168968220261088685293666),(1776,9298194943330571042877),(1777,1135017065582633057),(1778,104465887043743),(1779,114857251103395486720557108),(1780,9298239979326844829757),(1781,136351657132089),(1782,70126184003807081819349161),(1783,1333164457022914577),(1784,8892375589154754781353),(1785,8560194570494699421860),(1786,905316444572663956),(1787,107603032030833776471711840),(1788,1697910941091848245),(1789,14020480361403232649300),(1790,15385638526235911348279),(1791,107603031922750680258486330),(1792,1008908583326974015),(1793,1693470020338655316),(1794,1693476619422187641),(1795,114854815871939288167710774),(1796,1053944579600760895),(1797,544992184458731558),(1798,5111761495419009377484923523006548),(1799,28253823031),(1800,837768495126519860),(1801,1080980472224227440),(1802,136903896236201),(1803,16711999657),(1804,1144053405720420425),(1805,139652607156307),(1806,75264487748597073952120919),(1807,1157564209167204464),(1808,1139547611030003824),(1809,9482766001495927759029),(1810,12027664488512367419461),(1811,127244054709397895025958953),(1812,17047724090),(1813,15533302544222139375666),(1814,140204644991082),(1815,76776087758453140596891716),(1816,1135035763588440154),(1817,1144052858851377245),(1818,72846303932862655343345815),(1819,94904624722236330264117295),(1820,17047183466),(1821,9298280532616427249800),(1822,819708464871432246),(1823,737297),(1824,1144052860529148073),(1825,1148554809143910550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476017,get4 s2476017 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476017 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ac0758c431849 0x47c386849d16ca 0x1d1c39e844f0e12 0x6c0098011001e) (w 0xf401b86e70b5a 0x113c0c987088037 0x1cf401b86e70036 0x44009805d0e8e)) (q (w 0xdec4bb401b801e 0x1ca44dc86970a26 0x273c0be84f70e46 0x19cc119819706ae) (w 0x2f344fe86d50dce 0x1c0c5fe8c070c46 0x1743a3873d0e26 0x322400780110026))) (q (q (w 0xad401d401b8036 0x44007805d0036 0x9144ca400f8026 0xfe42a183928023) (w 0x6e2428a388027 0x36c0e58b510889 0xde4fd8121010e 0x3a01dc56d153d)) (q (w 0xf603e807b00f2 0x10ba03cc2af10f9 0xabc136407b894a 0x47e64288fa80fb) (w 0x20f20c9caa31165 0xc4c00741cb8e9a 0x2ac19b897c8467 0x5f424e8b650856)))) (q (q (q (w 0xfa423f8a5a851f 0xcc3bc87c486f7 0x134400743ff8062 0x3644b3442989a6) (w 0x1eec0a1882689cf 0x18d602184a701b6 0xc441898bff001d 0x1a2659c8b928ce7)) (q (w 0x12a200cc35f0031 0x1b5621883b90252 0x3a373c403147d 0x4fe22084f3027e) (w 0x1872009c0430025 0x189c261843f1432 0x189c261861c8ddb 0x261426180e48deb))) (q (q (w 0x30c03340e58c4e 0x1c0e215842f069a 0x21b2384c2ad15ed 0x3a386c8830496) (w 0x134426983671baa 0x1c4e2f688ba89a7 0x2ae2399c36513bd 0x3a39ec367197a)) (q (w 0x2e422cfc59f0b3a 0x1d9a3a3c1ab0a6e 0x17cc44983d11c1e 0x17042af857d1202) (w 0x21f429b859711fe 0x1b24592457d8e8e 0x17cc4808893158a 0xa740c7887d0bca))))) (q (q (q (q (w 0x23fc11785c190fa 0x14dc29587470afa 0x1d1c2e0457d8b2e 0x165c29b852b045e) (w 0x2c9466382c68b83 0x334c0ec824b05ae 0xcd42f9855d1126 0x165c294890110fa)) (q (w 0x18b42f88b91031e 0x1d8e3b18b248d93 0x1d8c3c2c5f31125 0x2e440c786c90abe) (w 0x18b4480829d0a6e 0x22e2364c74710fa 0x229a3b1c8c9089a 0x1b242be47b38c7a))) (q (q (w 0xfdc2e1457d91fe 0x23fc2e0857d0afe 0x2a9a1fbc5370b2e 0x238c47f845b0f66) (w 0x10fa1fbc3f70b2e 0x15844ba42238446 0x30c24f842e8afb 0x110c0a4843e8187)) (q (w 0xd3c488803c8293 0x10fc26081488aff 0xcd42ae45c186d2 0x2dfc54f43358be2) (w 0x29bc449455d88fe 0x1b26476887d1096 0x18fa3d9ca931131 0x115444c47bb9732)))) (q (q (q (w 0x36542b881b6903f 0x11ee23d88d6836f 0x209e05f8129085d 0x24461258bab1595) (w 0x252e2c78d2d0b5d 0x294a4b8cb7f0bf9 0x14fc31949758c56 0x30aa4bec5df0bba)) (q (w 0x14dc6df49958562 0x132400749df8356 0xfc1c644c7898e 0xe3623c8470807f) (w 0x219205ec0bd0219 0x210a086cad10bda 0x284439c44c98ace 0x21445b588529423))) (q (q (w 0x8dc2d68dda9433 0x111406c8c0e9547 0x2b841b386330c26 0x248c1ee8148888b) (w 0x370a1eec53906ce 0x184e52586ab1692 0x219255cce1b1171 0x20ea568c893048a)) (q (w 0xf2592c855068e 0x4444e40a98152 0x2d26428887f106e 0x215441d8011117d) (w 0x371437e4b519106 0x25dc1ba896e8dfb 0x13dc0cb89f902fa 0x1c9c4cb86b31372)))))) (q (q (q (q (q (w 0x15044258b7f8d6e 0x219a5d5c5e31af6 0x2eac419874d0bd2 0x150429f85e3114e) (w 0x219435989bf1af6 0x17a43644bab8bc6 0x35ec2a085330bc6 0x14cc2f188ed1756)) (q (w 0x102446b4bab9af6 0x178c4644bb19192 0x18a44fe8baa9777 0x20e2314c62914a6) (w 0x22525d5c83d0806 0x2a925e3c8990806 0xbf44884bed8826 0xe6e1cd83bc97fb))) (q (q (w 0x217a1dec47b1171 0x13dc49c447b9432 0x384464388309273 0x389c3b34a1990be) (w 0x2ffe150892705ca 0x2882612c0e90769 0x2dbc5124c2997c2 0x18ea5b7c2370ac2)) (q (w 0xda4294463b857a 0x243e15c890e9857 0x92c621ccf51891 0x23ec44980e310fa) (w 0x310c47d4c4991ea 0x212c57588a69887 0xf744e44c8791c6 0x21c471e886c87bb)))) (q (q (q (w 0x323e2cf852e9913 0x23d4480891913e5 0x32362f38c8c9233 0x23ec4768bcb114d) (w 0x17f43b4873b11ea 0x3194646842b08f2 0x17b42f3817311c6 0x385402c85450fc2)) (q (w 0x3045e141739c2e 0x2f2e0b985488fc3 0x7a425984111685 0x1a64330863700a6) (w 0x21da0f4c6d70db2 0x14e41ee46d78ae6 0x1b660a5894287bb 0x10f6613843d1501))) (q (q (w 0x3682613c525172d 0x244c1b584a70296 0x326c3df843c9937 0x10f615a84a71226) (w 0x27246c4861f0889 0x522222c53915c2 0x13ac51e414986d2 0x13ae15d8b9317a2)) (q (w 0xb944ee817d1089 0xa5431288dd08fe 0x23e447d85ed11a2 0x217c21e88770486) (w 0x35d42ec805913f6 0x178c47d47bf91f6 0x257c2f7888c9393 0x5f468e871f0d5e))))) (q (q (q (q (w 0x17ac42f88ef052e 0x23ec21e887713fa 0x23e43df853b108a 0x2f4442f4c9b9392) (w 0x1aac6b1874d1166 0x17bc4468d490ece 0x326c31288dd08fe 0x211402289c911f2)) (q (w 0x17b446887bf0a76 0x217a3dfc3dd11f6 0x27263df88c31c3a 0x1aac3a68e171089) (w 0x22344e4899d0ece 0x23e431288dd08fe 0x27262f688d10c3e 0x2f4617282431485))) (q (q (w 0x17824e4c5ef1391 0x294c36b4c9b8a72 0x217c27c89250ece 0x17ac4fe88ef18ca) (w 0x27243df88c30812 0x1b5e2f688d10bf2 0x1efe121817d1425 0x23ec36b85e311f1)) (q (w 0x262c2f488f88daf 0x2f8412b86d714a6 0x217a4e4c8f91c3e 0x272647c89c91c42) (w 0x223265ecd270039 0x17b446889c905c2 0x3564359898d11f6 0x20744c542e18dae)))) (q (q (q (w 0x1b5c47d82e111ba 0x11e41c085de85c3 0x100c4e688c31166 0xa84008817d0812) (w 0x23444e486d711ce 0x23ec17082b50bda 0xda1c0c845111a 0x1ea446180db1c86)) (q (w 0xe0442f895311ba 0x17b446882e1056a 0x2efc13442e191f6 0xe06648835884d3) (w 0x23ea3d4c29b17a1 0x2372170c2e10bde 0x17b431288d108fe 0xb865f082e09317))) (q (q (w 0x27260cb8297167d 0x90c27b82970a99 0x27f45e680a0939b 0x17ac2f98633111a) (w 0x2efe60a84a6967f 0x35a25e8c0db171d 0x228447d8c1592a6 0x1b5c15a8bd11186)) (q (w 0x3046534c9185c2 0xb8460a88a0998f 0x11260ac8fb056a 0x2edc3198a3506e6) (w 0x129c15a85df05c2 0x230c0938a53177e 0x28d21b9cc91182a 0xdcc5638bb7008a))))))) (q (q (q (q (q (q (w 0x2efc09383d906da 0x230c06d84a71226 0xad417086d7182a 0x27f21b9cc9114a6) (w 0x1143ae84eb89d6 0x2e4c1dc857e8ebb 0x5600a80171b8e 0xf41a5882700cd)) (q (w 0x1d41ac890f0312 0x1d7400a80c10576 0x30421882e106e6 0xdcc3d28876802b) (w 0x11e46cb801510be 0x2f3421584310156 0x1ea44c588fa802f 0x211417085490bb2))) (q (q (w 0x217c1b988770dae 0x285a1a5c017002a 0x1b5c47d857f8c3e 0xd2c47c801705c2) (w 0x13fc5b18ada802f 0x31c5c788c28697 0x228435a8779089e 0xb8436b8548904f)) (q (w 0x283459f88ee921f 0x254c30f88f905ca 0x23ec48782bd179a 0xcdc00a885f0dae) (w 0x209c5f7490f802e 0x10bc0cb88f908f2 0x176407388451c3e 0x230c5c785df00b2)))) (q (q (q (w 0x228436b88e7089e 0x21dc14a801705c2 0x243c00a885f06e6 0x23746c488fa802b) (w 0x23ea00ac90f002a 0x129a00bc8d10bda 0x3121b9cda10982 0xad40228b030242)) (q (w 0xb846b340c581b6 0xad44a980151166 0x17ac477482791f6 0x90c42283530696) (w 0x130c42f8bcd087e 0x100c473881d0c4a 0x22cc36b801d11a2 0x209c43b8d05002a))) (q (q (w 0x5445982e11142 0xb844508d2311f6 0x5a00ac0151166 0x106c2874017895e) (w 0x2b82170c5cb0bfa 0xfec471434b8c66 0x106e1e88cd087f7 0x2812413c2371031)) (q (w 0x2bac434490f950a 0x10c48a498b9066 0x22040c98a98922b 0x2dc01e4a17915e) (w 0x2e605c803c816f 0xf206fc0df0079 0x2ec01e410b8216 0x2ee6168906807b))))) (q (q (q (q (w 0x29d22c9c4ff0b25 0xa8432849079796 0x29d628b8a0c8ca3 0x252a54cc4f718ed) (w 0x17e420d494b89ee 0x2b6e27b8d9e8837 0x3124a3c54b128d 0x1440db40c5887a)) (q (w 0x23841f488f880a3 0x22bc34788d8836f 0x2a3a575c89d11d6 0x3721e9c3fd07a6) (w 0x38da040c0810292 0x18fc0c68665060e 0x173c20f40dd8496 0x2bc13241498b96))) (q (q (w 0xac431a43078492 0x107e66c8a3887fb 0x22022e5c03b1119 0xe244864a8f889a) (w 0x224c30f881d1c76 0x2c0e2ee85df109e 0x162459fc5eb1115 0x14725dfc88d16c7)) (q (w 0x16dc6d581c5071e 0x1cec4cb87270a26 0x2fa43a987591372 0x187c443888f0a8e) (w 0x361c4f188910c42 0x13dc28b82a11446 0x7164468237036a 0x15c41f182fb19f9)))) (q (q (q (w 0x1cec3278d5d0b6e 0x1d643ad818f032a 0x223c5f482a70612 0x1f24310861f110e) (w 0x223411b81b50f16 0x28244474195909e 0x26cc4cf8be902e2 0x2a2439c82d114ae)) (q (w 0x65444889e31ab6 0x8dc5df81c5109e 0x1e520cac88d036a 0x71604384a7034e) (w 0x29aa1c7c4c3087d 0x5245cc43e38a86 0x29e459f414982f2 0x189451045479122))) (q (q (w 0x151c310c8870ae3 0x1da439d889310fe 0x2224448888d124e 0xfb631283ec8a8f) (w 0x2ffc41a8be10a8d 0x224a2a3c88d1122 0xaf44a9478b8bda 0x243444047959126)) (q (w 0x26bc43f833708aa 0x278c2a3884f17c2 0x221c448888914ae 0x1d9c01d4a218f2a) (w 0x1e2c44288911442 0x1e563ca8887111a 0x1e54449861f1799 0x287a3cac2bd1b36)))))) (q (q (q (q (q (w 0x20d44278cd91496 0x150414982bb056a 0x22443118a7b0bba 0x21fc44088890c52) (w 0x21fc22a8620943f 0x219a310c881143e 0x20d46b98a99055e 0x287e44585890ac2)) (q (w 0x28864278c070a8d 0x288e2f186210576 0x357250fc5eb143d 0x1da439d89a316c6) (w 0x188c44689e31a92 0x22245118a210bba 0x178c44884850c42 0x224c00e88851102))) (q (q (w 0x278e3178a528c43 0x2c0a50fca1f0bb9 0x22442a38a2f0576 0x224c310861f032a) (w 0x224c50f8889106a 0x28ba2a3c88d1112 0x187c0ca88910eba 0x22242a385490bb2)) (q (w 0x65641a88930c42 0x27f443387a9109d 0x188c448847f14a6 0x17b444281950c52) (w 0x2e2a0cac8351126 0x1ea469a854788f2 0xa3c4484a1f99b2 0x292c64a8867143e)))) (q (q (q (w 0x13dc40e8a53109e 0xa4c3128889106a 0x224c0ca888712a6 0x28d20cac7950c42) (w 0x1e2c442428f829a 0xd9c65d4621890a 0x188631088908f17 0x22443cac5e31125)) (q (w 0x254e4278bff1113 0x2242310c7950c41 0x17b4442847f0bc6 0x224250fc893110e) (w 0x2c4c445856d0bca 0x9943568937144a 0x10bc21580ab066e 0x11e44278a4b192a))) (q (q (w 0x17741498433111a 0x287c2ec853b106a 0x9960ca86211102 0x9921d9c3b307a5) (w 0x2b842ec853b0eba 0x9960ca86211102 0x224a1e9ce171069 0x99650f82650c4a)) (q (w 0x2232510cbff1121 0x370441a843312a6 0x35040ca8a1f04ca 0x18a132c6211102) (w 0x35c03381590c56 0x3cc10280f7147a 0x304663835b008a 0xabc3a78e1714a6))))) (q (q (q (q (w 0x1d724a9c1950c43 0x288e70b8a1f9b76 0x22424a9c19512a6 0x219c13287950f52) (w 0x385c41a8953109e 0x187c4494795832a 0x28843158490945f 0x21fc4468883106a)) (q (w 0x10f45ae874f109e 0x385c3ca82b514a6 0x219a248c953032a 0x1e560ca853317be) (w 0x224413287a907a5 0xf4e0ca87950c52 0x6541e98b27109d 0x37fc2f5889287a7))) (q (q (w 0x1244440819507ba 0x224a3cac3d3111a 0x112c443887f07da 0x295c3ca88830892) (w 0x249c5ff8767106a 0xf4c44684911102 0x224451785d88f2b 0x27ec42747958f2a)) (q (w 0x13e45af47958f2a 0x9942f5888b0bc6 0x21fc1a183d3111a 0x22040ca87950a72) (w 0x1d3a0cac8930922 0xa744474491856a 0xb943aa4795832a 0x267c12c85fe906b)))) (q (q (q (w 0x13dc4dc898d0d82 0x254e0b0818084b3 0xd3a510c66b0511 0x28f61b48a2f8772) (w 0x2a6629a83f30b7d 0x351a581c4c70c39 0x31944fe862f0242 0x18bc5e14b138ace)) (q (w 0x2cfe0608a5301ee 0x11444f8b131162 0x376455f895b0976 0x159c153829b0542) (w 0x2c4e264829318ca 0x27f4317812116ed 0x1144528b3f116e 0x376455f88630976))) (q (q (w 0x2124153829b0542 0x2c4e1498c651626 0x22c25afc567113d 0x159c4604b638ace) (w 0x2e2e2b388da96ef 0xe25dfc45316ed 0x37a01cc36906d6 0x6525e5c59f1856)) (q (w 0x188c0504bef8142 0x30b653d80a0982b 0x239263bcdaf0fad 0x17b40504c918ace) (w 0x325663b825709b6 0x3254718847f1485 0x2c4c26482db048a 0x170a521c5f918ee)))))))) (q (q (q (q (q (q (q (w 0x8843c88dd5070a 0x302c0a3800f0b3e 0x6ac60085351506 0xe163eb855f0562) (w 0x28544b380e11795 0x2f2e3eb853506ce 0x14a21f9c3f30725 0x35c3eb85350b3e)) (q (w 0x31de2288b8a9803 0x89e06b822701a5 0x89a64ac94f09d9 0x14d4600836506c2) (w 0x10cc6ec42278fae 0x17e42288dd89803 0x2f2c5bb84911716 0x18bc15a8c9a9977))) (q (q (w 0x11e405b841e9937 0x55418684ef01e2 0xa340d7876f0db2 0xe1458985350516) (w 0x326c6ec83f9044e 0x107e2fc87d71976 0x5540a584cd09dd 0x256c17285f91626)) (q (w 0x167c528800e899b 0xe1429a855f099a 0x1f5c64d8dd907f2 0x2cc444544cd8bf2) (w 0xb3a36cc2e50ace 0x7ec10086d90216 0x149c00785c3047e 0x133454082910362)))) (q (q (q (w 0x376420f82ad12b6 0x157c65d83f91936 0xe1426487d70a6a 0xb3e5af82270bf2) (w 0xa16142830d191d 0x2a407680b91035 0xa440d8800f0216 0x42e29a8a15050a)) (q (w 0x42e0858da30515 0xa162cf876f0a5d 0x17e414283130fe1 0x2a2142c7d70a6a) (w 0x31a423c84ef028a 0xe4c07682770bf2 0x3c63b83f902aa 0xa4415a81b11bb2))) (q (q (w 0xe1458982850516 0x28545e58b770bf2 0x1f5c113810b0a6a 0x2dc156875681db) (w 0x14d450a838501da 0x3b65af82cf0fae 0x14a4085c59b0fe1 0x17e43eb83610a6a)) (q (w 0x1cca076cb5f01da 0x1f5c5af80ed0b3a 0x17e46ec845301db 0x2e2a0a2c7d70866) (w 0x5160a280ed089e 0x42e2fc810b0fad 0x6c626084c5001d 0x1fc2113c2870a61))))) (q (q (q (q (w 0x205a142c5f90622 0xdac142800f0296 0x186c30e42859226 0x116c6ec42878c46) (w 0x1bd45c582870523 0x1f5c2fc82850fe2 0x2dda076c10b01da 0x2d7a076c0ed028a)) (q (w 0x114422d8b770c7a 0x2c4c2ea410b8fae 0x2d7c273859e828b 0x114422d810b16ee) (w 0x45c64f410b8fae 0x4bc1904117853a 0x24a465785fb1416 0x17543a98751131a))) (q (q (w 0x34bc0f886570cfe 0x340414e837d0aee 0x1b3208bc1170bde 0x3b455f81171c1e) (w 0xbf408585f90fe2 0x2afc3f885ef1a02 0x3004076c5f901da 0x256a085c7d70bf2)) (q (w 0x17bc1e98a430376 0x14cc311810b1716 0x1f5c2fc80ed1bb2 0x3244076c5f90fe2) (w 0x45e1fc85c88217 0x2e52097c3d713a5 0x3ca0f8c35f0692 0x17bc0ca42858172)))) (q (q (q (w 0x2e2c22a8b62850f 0x2460be8090859f 0x1f5c22789e31715 0x2e2c4b187d68643) (w 0x27f44ad437d889e 0x27e439186c10486 0x2e2c317837d0992 0x299c3eb8409089e)) (q (w 0x2afc085835701da 0x1fc2190c5f90642 0xc841bece310bda 0x132c4ad43218bf2) (w 0xf640a18da0870b 0x36c489804501ea 0x36bc1e9c4a7056a 0xc845bb83710fae))) (q (q (w 0x107e5c689128643 0x34d40be8daf0991 0xc8455f8a670fae 0x132e17280ed0bf2) (w 0x265c4ae83751391 0x10c435684c90156 0x14345b185bb1b5e 0x1f5c26583370686)) (q (w 0x17e41908abf14ce 0xb3a265c10b01da 0x2f944fe875d0c5e 0xdc43eb84cb12b6) (w 0x2f4c30042cf8642 0x5c418c87fc8643 0x30415b82710992 0x265c14e810b06b2)))))) (q (q (q (q (q (w 0xb3c6ec8c9f0eb2 0xb944ad82d10bf2 0x28e42e7840316c6 0x17e41678dd9053a) (w 0xe1218cc5f906fa 0xa8c1c2437d85ca 0xb3c6ec837d1472 0x107c486437d8bf2)) (q (w 0x3b4151895b094e 0x17e41678dd906e2 0x107e1568358870b 0x28e416882e512b6) (w 0x38c42018b63070a 0x376418c8abf06fa 0x10ba18cc5f9059e 0x11fc5b18b8b01ca))) (q (q (w 0x1fc42f68e310806 0x17e43eb831908f2 0xb3c5df8dd881cb 0x86428e43198bf2) (w 0x39418c42198a42 0x17e4167829081cb 0x1d4c6fe8d008523 0x1e0455f8c9f0bde)) (q (w 0x3b42fc82cf1bb2 0x2efc1488b8b01ca 0x1fc42fc82cf1bb2 0x131440b40e58bf2) (w 0x6143b8805c8523 0x3cc07a80b702aa 0xd7c1b180430032 0x17615b87e08033)))) (q (q (q (w 0xfe4167c15509e5 0x1f5c31380e516be 0x168400785f90fe2 0x189c53585bf098e) (w 0x17e43f8855f07f2 0x1f5c0728b5f0a86 0x10a45278c348633 0x68465986c486fb)) (q (w 0x8ec03f8043131e 0xb9414e8a388343 0x8ec6f88abe8477 0xdf40d082b712b6) (w 0x11445b18b7703e2 0xc645c5847f08ae 0x3945af87d70a86 0x17e43f885ed1c62))) (q (q (w 0x7c62f78cae8343 0x1fc42f68e3108fe 0x6840a28753131a 0x8bc2e2423b8bf2) (w 0x65c2c381bd0633 0x107c0b88abf144e 0x157c51c82d104e2 0x2c4c264810b14ce)) (q (w 0x5143ac8727132e 0x2d7c1fc80ed0342 0x8ec5c5862701ca 0x3042fc87f10fae) (w 0xc6419340ed9a82 0x13d4263814d0b46 0xb944ce847909da 0xfe431380ed12b6))))) (q (q (q (q (w 0x1f5c2af823b1716 0x2c4c3f880e516be 0x1d6c3278753131a 0x3b62fc81a1028a) (w 0x3b45b1848503e1 0x26343f885ed1c62 0x17e40d081450ea6 0x2d7c60387d681db)) (q (w 0x17e40768dd901ca 0x2142072c5f90fe2 0x212a0a2c83717b6 0x2cfc43280e517b6) (w 0x12ec3118541008a 0x68615a8a530bbe 0x1d744198bdb1099 0x6f60d080e51b5e))) (q (q (w 0x20cc15d8bdb0ec9 0x6840de84bb057a 0x151c2fe41a181ca 0x6f64dc898d0a1e) (w 0x10242ae8553147d 0x1e2c26f41f188fe 0x209c426423b90ae 0xe3218cc85f0622)) (q (w 0x5ec0ba842b15ce 0xd0419d8bc508f6 0x2e6c3838715066e 0xad4525865f0dfe) (w 0x12b426188550812 0x215c3fd87c10f06 0x2b84428885d0bda 0x35bc2ee85ef032a)))) (q (q (q (w 0x14ec41885eb1656 0x33ba1c2c6251b12 0xe14431447b8d8e 0x234460288ce870b) (w 0x2ffc68144c991aa 0x319420487bf002a 0x17ac2f781950992 0x301446044cb8bda)) (q (w 0x132c266c8c71186 0x17742198293070a 0x189430e85e30986 0x132e2f781950bd6) (w 0x340c27c880d11dd 0x319426484090f7e 0x6542f585ed0866 0x132c2f182fb0bde))) (q (q (w 0x1b04365807689bf 0x102442f85e310c6 0x137c42b8b2b0866 0x17bc0ca85eb0bda) (w 0x3a26fc1b51b4a 0x178c6d888630632 0x26142618d6f028e 0x6542f588550866)) (q (w 0x36c461241478bde 0x10cc2ee89850986 0x133218cc62515c2 0x17ac21983190bc6) (w 0x6fc0a385ef032a 0x51e31284cb09be 0x6fe2e8867d0ef9 0x1874256838d0855))))))) (q (q (q (q (q (q (w 0x5e457381bf05f6 0xcec1a085110da2 0x20e438a867b066e 0x2af437f86671736) (w 0x65418c883b0812 0x189457088370bde 0x20f43de87f70efe 0x10cc42285610bda)) (q (w 0x362429d884309f2 0x362429d88310bd6 0x14ec5974147828e 0x2c520dfc6251b12) (w 0xf4430e876d05f6 0x218c1c2823719b2 0x17bc0ca862510be 0x13e42f7819512d2))) (q (q (w 0x10cc0df85eb18ca 0x51c31285dd0526 0x23cc5ff88ee8633 0x10cc2f1831910ba) (w 0x51e2f58147037e 0x17bc0a38a531495 0x1ebc50c41478c4a 0xc663128a52837f)) (q (w 0x2c921c2c5ef1496 0x22fc46088c70ace 0x211400888e6871b 0x14444938b3a8997) (w 0x132c37f87150ec2 0x1024264883c8997 0x6fc43144c98996 0x319453384c9037f)))) (q (q (q (w 0xa4c0ca85ed0993 0x362429f86250bba 0x2d6c43d44cb87da 0xd4c6f08de911e6) (w 0x10fc130895f018e 0x187435782fb0882 0x133428884c30e3e 0x2d6a266c5ef02fa)) (q (w 0x31c17d843f06a6 0x20ec26184410c3a 0x210441988451086 0x137c26681be89bf) (w 0x6545338c650996 0xc641c281470bde 0x14fc31285dd0526 0x178c2f583ed1b12))) (q (q (w 0xcec56c83308997 0x1df407f8ae70cae 0x5e40bf82fd0196 0x72c4af87c30432) (w 0x27d44a08def1a52 0x1acc35383571312 0x1b0c49b89970e4e 0x196c36086ff1692)) (q (w 0x2c40ca8b510cbe 0x2c627b85490c52 0x1e7c4368b7f1075 0x2dfc53741cb912e) (w 0x86644c886f107a 0x2eac4358b7f1129 0x39c4aa84311a8a 0x261421f808305f6))))) (q (q (q (q (w 0x10240e584c30dea 0x8642ee82930806 0x17b431285ef032a 0x3941a38b088397) (w 0x31c6c186b31b66 0x1bd44c285eb05f6 0x152431481cb0162 0x51c2f781950bda)) (q (w 0xa4c6c48319070a 0x2c626586250bba 0x51c05885411851 0x15c2058c6251b12) (w 0x21520e5c4cb028e 0x24ec1a98357071e 0x21440e585411062 0x17bc0ca80b1109a))) (q (q (w 0x13dc2658d890632 0x72e2f58a668163 0x299c2a089691081 0x23ac2f585710216) (w 0x132c058885b0bc6 0x51c2f781951b12 0x16f409f40b1903a 0x42e26185a30b42)) (q (w 0x18940588d890ae2 0x2614687800e827f 0x130c09f85ab0b52 0x18940588d890216) (w 0xe0c07484f28217 0x18942ee84c3087e 0x130c220810b1b12 0x132412281be81d3)))) (q (q (q (w 0x654149881d071a 0x17744db8ae107da 0x17b42f585ef0bc6 0x3a074c0e90c4a) (w 0x16ac2d483b502aa 0x2c430b80e90b36 0x3a42b8410b8c4a 0xb3c00740e98216)) (q (w 0x3a42d185a10b7a 0x2c431286171b12 0x3a62c88d8e8163 0x27ac3b6864f15f1) (w 0x654669890119b2 0x2462085c293002a 0x212c172817d0be6 0x2f7c02c810b10ca))) (q (q (w 0x24040588d8b0bbe 0x212a085c0b11b16 0x54432813f97fe 0x143a0a3c0b11202) (w 0x295c30480ab1456 0x6fe27b87670f1a 0x23b44f582950ada 0x65400a8245114e)) (q (w 0x21f414883728433 0x14ec4328cd90432 0x2404058810b028e 0x13043b942198162) (w 0x2492167c291094e 0xb9414a856d037e 0x90c48088a711da 0x219410c82cf10fa)))))) (q (q (q (q (q (w 0x5405881470a76 0xecc215410b8216 0x2d9424e80eb09ea 0x158457240eb8c56) (w 0x1d3471441478162 0x51c58e871f0d5e 0x2194425817d1172 0x18ac5e680b1114e)) (q (w 0x42c31585dd01d6 0x25c42540eb802a 0x10f404bc90110fa 0x27ec00a80b10a76) (w 0x65407589fd0c56 0x51e38d81c48217 0x23b446b856d1271 0x21f41258901114e))) (q (q (w 0x152400e88b9028e 0x5405881950216 0x27ec4fe862b0576 0x12144c9410b81d6) (w 0x33d446b84f7037f 0x235a10cc90111da 0x240445c8cf51c5e 0x2c408585f50be6)) (q (w 0x42e07589fd0c56 0x2434272849b1845 0x27f44fd810b1726 0x25c47d40eb81d6) (w 0x240409f88fa8217 0x2fa2167c865027f 0x170a18cc6bb0eb6 0x1992112c225080a)))) (q (q (q (w 0x26a198c4b5096e 0x259204dc0b5000a 0x263401d43738a7a 0xd0e1a187dc8707) (w 0x26843b4873b190d 0x179c4808d61070b 0x3594476853911ea 0xe3e23c85ed11f6)) (q (w 0x5cc1c78cf50fd1 0x23b429c85e718ca 0x11e42f688fb1aca 0x17d40858194871f) (w 0xece2f681730bce 0x24621c7c38f1a3d 0x107c66382d102e2 0x3ac09f88651932))) (q (q (w 0x359447685390a76 0x291c1c243b591f6 0x24042b18c7d071e 0x359447685390a76) (w 0xe161da88f511f6 0x23ac47c858911e5 0x112466388ae871f 0xed453e88be876b)) (q (w 0x14e405882af04de 0x5441748804876b 0x8dc52f89d91586 0x21043ef87a10536) (w 0x5c40bd83b510e6 0x193c68e8bc50f5e 0x1da43b68a570e76 0x23343e3803b0ece))))) (q (q (q (q (w 0x23b442085ed0162 0xe3c2a285890b1a 0xfa1dacc650a72 0x297c11b81c307be) (w 0x65c29083530536 0x299c4c9833710ea 0x1c9434980b10fea 0xec3b387690e76)) (q (w 0x151442185ed119e 0x230201fc53911ca 0x331c458844914fa 0x217401f82af04de) (w 0x295c2888a2902e2 0x233c3e3803b0ece 0x239442185ed0162 0x299c2a283b511ea))) (q (q (w 0x546328539071e 0x22742c4889e807f 0x129c56380b8876b 0x312c1f6c71b01b6) (w 0x243405587af0f4a 0xcdc22788bf0862 0x17743b489930e76 0x1f1c5758a9f08fe)) (q (w 0x23b446680b1057a 0xe3c1da8c6514ce 0x1e941f68874880b 0x10c448680ab0f5e) (w 0xcdc2ee844f1182 0x1fd434789930326 0x359405882bd0f8e 0xed41c784050b12)))) (q (q (q (w 0x542a4890714ce 0x35944764193807e 0xaec07b87e0876b 0x27640878ac281ef) (w 0x10f4238898b0536 0x1f3452f8aa509ba 0x2f140bd8237140a 0x24c45028899178e)) (q (w 0x295c39d86810c9e 0x1d9c3b487610eda 0x8dc02280f71022 0x10161f48db887db) (w 0x3dc4cd44c98076 0x22da1f6c04507da 0xfb4452845501ee 0x20e21f6cc65008a))) (q (q (w 0x20dc27c868f01ee 0xfb602283ed1092 0x1cec1bbc37714bd 0x13e44c989a10ed2) (w 0x1cec1bb850e8997 0x13e43b3876914ae 0x27ac2f7826486ef 0x14ec41f84cb06ee)) (q (w 0xfb447088e31136 0x319401f853b0b1a 0x243c32642658326 0x2dbc43143ed828a) (w 0x8dc1f684cb914a 0x11fc5b7885687db 0x5161f684cb028a 0x10c44c580ab0f49))))))))) (q (q (q (q (q (q (q (q (w 0x1cec227883b087a 0x264c3b48839066e 0x11fc54f84f90d1e 0x212441e88371062) (w 0x2ffc42c4145828a 0x2384265c83f07db 0xfc00a8265028a 0x5160c98c650a76)) (q (w 0x210c46784c911b5 0x51447788f3113e 0x64c632853b007e 0x99605888f4828b) (w 0x1214168835b1171 0xd6e05889a113e6 0xd6c0588377114d 0x212c09f88d710ca))) (q (q (w 0xfc29d826518ca 0x540c981450162 0xfe0a280b11202 0xfc2f683850765) (w 0x51602284ea807f 0x212c0a28b6f10c9 0x115445c870b114e 0x14e4453853b11c6)) (q (w 0x51647a88fb076a 0x2ec43df875d10c9 0x14ec42585e701d6 0xed427c85610a72) (w 0xfc43e88f511f6 0x3ac2f48c488327 0x14e401f81450326 0x6520c9c8fb076a)))) (q (q (q (w 0x270c2f4886512d2 0x13e40c981450c56 0xed429d884b0ac2 0x51601f88fb11ea) (w 0xfa0c9c2d31381 0x216201fc1450bc6 0x20fc46d8871043a 0xfc2ec41459196)) (q (w 0xfc02c421d8c66 0xd6e269892284cb 0xdde4ce8cef0fe9 0xe164208bff0029) (w 0xece01f89fb0f5d 0x9961d982650709 0xe1600a85ef0769 0x177c15e82b515bd))) (q (q (w 0xe1400a8589007e 0xfc6ba426584ca 0x541da8265071e 0x17bc704865084cb) (w 0x21746ba88f30fea 0x10f415e82bb1086 0xfc47a85ed0162 0x21a21c2c265002a)) (q (w 0xbf44198e07080a 0x2934551438f832a 0x158c11b847b063e 0x37419c83b08767) (w 0x41407f82f30d7e 0x1d842aa81df025a 0x30cc19088190ed2 0x11fc1f48cef16fa))))) (q (q (q (q (w 0x20f441b88331062 0xecc3bf87f70f7a 0x17bc0ca8cd9071e 0x2d3c21e858b0526) (w 0xaec15e858704ca 0x542b180b10bda 0xaf400a84cb070a 0x212206ec0b10576)) (q (w 0x2384452886316de 0xaec1c2801501ba 0x161c1328b4f057a 0xaec15e82cf0162) (w 0x229c5b7884a81bb 0x362c6ba88e310ca 0x2d3c15e82bb01ba 0x99401f8587002a))) (q (q (w 0x28bc21840dd870a 0xfc06e85de825b 0x22f42f6814481bb 0x37438542cf91c6) (w 0x2f7a19cc8a711c6 0x385c41d4385807e 0x19343b4873b14be 0x231c5b983e90ac6)) (q (w 0xe3e4608897117a 0xec6465844f1131 0x35d42f6838f0812 0x5413280dd0672) (w 0x1d7442843b3807e 0x7c41218aa51c2e 0x21a444c8563095e 0xe142f6844f113e)))) (q (q (q (w 0x5413280dd0672 0x385c3ae82ce880b 0x9941c280dd154a 0x33c2167c015080a) (w 0xb3c47989fb1c2e 0x99419c83851aea 0x17b41c783b3007e 0x99406e83391aea)) (q (w 0x33c2167c03f002a 0xb3c3a78be10576 0x219219cc8f304ca 0x13e42b087bf1b76) (w 0x23d443e8be11096 0x35d41678265002a 0x235219cc03f0672 0xce45d884091aea))) (q (q (w 0x306219cc0dd007e 0x124419c43858ce6 0xce61678265191a 0x87619c85f90439) (w 0x197c051810f004d 0x297c2388bc507ce 0x295c39d86810c9e 0x1d9c3b487610eda)) (q (w 0x15741ce82370bfa 0x2174595840908fe 0x215c08687fb0f82 0x36ec1498c6517fe) (w 0xb3c06e82650e9e 0x17b419c80150bf2 0x9946dd83ed043a 0x43e19c8015059e)))))) (q (q (q (q (q (w 0x36ec418824303e1 0x20ca0f8c4af0ac6 0x17b441e81f10922 0x43c421884b107e) (w 0xce41678265002a 0x7c6339882a821f 0xaf4132874f059d 0xa1a087c10f043b)) (q (w 0x158c10e883b042e 0x22ec23f80151182 0x43c45e88c90bda 0x1244436421781ba) (w 0x3741678265042e 0x35d44634217821e 0xfc08788c9042e 0x90c621410f81ba))) (q (q (w 0xfc6c58900842f 0x4fa10ec10f0162 0x21f42fc80b11b82 0x35e443242cf8162) (w 0x874132803f059e 0xb3e08780b110fa 0x38c45c89350cbd 0x322071c7b50fe6)) (q (w 0x141c295818d031e 0x38c5bd8e2b0a0a 0x1ad405580cb123a 0x90c14a87670f1a) (w 0x1ed43f98cef05ca 0x2c44648563105a 0x3244fd88648193 0x16342c5821d059e)))) (q (q (q (w 0x5413280dd11ea 0x43c0588587007e 0x235c2fa8cce8193 0x158c2fc85fd090a) (w 0x2b42065c8f511f6 0x1e60ca824b00f2 0x14e42a28c751909 0x38e2f48e19114e)) (q (w 0x151447689750fc5 0x43e47d80e30a72 0x43c4ba821710f9 0x23d447d80e310ca) (w 0x240455c8d8b0826 0x32e20980cb191a 0x2b7425680371599 0x1ed43f98a1b0e6a))) (q (q (w 0x13e447d8561105a 0x238c1de8ab911ae 0x21942f481951096 0x23ec5e48c8c806f) (w 0x38e06588e311ea 0x238c47d8bc91201 0x85e5198864821f 0x229c5f0884b1b76)) (q (w 0x23ec06488e31782 0x9966cc821d91ea 0xda08fc5e9023d 0x212c064811f1b0e) (w 0x23d447d856111da 0x104c10e826517c2 0x23d406580e3021e 0x212c50f8216806f))))) (q (q (q (q (w 0x35e410b40cb91f6 0x385c47d884b0196 0x2192065c8f50192 0x212c47a8b6f01ee) (w 0x14e4453853b008a 0x22e447188fb0196 0x28d40938bb68197 0x21f4071cbd1094e)) (q (w 0x238c45380450e42 0x27f2087c8ed036a 0x361c432811f9c46 0x23ec08781278ac2) (w 0x23ea087c8ed09fe 0x324c47a80c9024e 0x238c064810f1192 0x212a087c8f511da))) (q (q (w 0x22e4065810f0e56 0xcdc5d087dc8197 0x11e40b9884b0856 0x32401d89a111ae) (w 0x24042b188e31172 0x23d447d80370196 0x98a093c981021f 0x1f7438f86af05a6)) (q (w 0x2d9421580ab066e 0x17a41498079032a 0x1e6315849d0bba 0x22e4087812710ca) (w 0x23d447d8561006e 0x23ec67788f4824f 0x85e09388651202 0x21f431b824f0cbd)))) (q (q (q (w 0x195424a839d08ca 0x34ac4a482af02ea 0x295c3968bf1178a 0x212c6db87390e6e) (w 0x20b43da87f30192 0x13e408784db006e 0x15842fe811b042e 0x23ec47a8aab05ce)) (q (w 0x27b201bc1271202 0x2fc447688c90e46 0xae453488a701d6 0x43c06480371346) (w 0x49c48088f509f2 0x268c4534037842e 0x29a446488ed1542 0xdc47d87670e4a))) (q (q (w 0xdec471410f91ea 0x229c39580eb1202 0x158446b810f1526 0x23d447d80c902e6) (w 0x286c47d410f8572 0x23ec50388e2824f 0x212c2b08126842f 0x23d447d80c9021e)) (q (w 0x43e01b87690e76 0x23ec01b8b790ecd 0x876087886511ea 0x874132cbe11095) (w 0x87410b88a6843b 0xdc3b4873b0192 0x23d447d89010ac6 0x8765128264842f))))))) (q (q (q (q (q (q (w 0xf7442587b711d9 0x23ec432890117c2 0x85c47a810f01d6 0xb3e27c8e2a84cb) (w 0x370443e824302e6 0x1cec06481271096 0x219448085630ed2 0x1c9455088ed021e)) (q (w 0x23ec47a80370ece 0xb3a093c2651192 0xa543c680ab16f6 0x4fc604887d0486) (w 0x1d9c09388a705ca 0x23d447d8563006e 0x85c08788651202 0x4fa093c2651192))) (q (q (w 0x229c087886517c2 0xdc3b381270c12 0x32a093c10f10ca 0x18242b08b6b00f2) (w 0x1d9c52b88f511f6 0x49c0878865006e 0x1e410e88a680f3 0x1d9c52b810f10ca)) (q (w 0xde47d88f5006e 0x1e601b85e5027d 0x32e31485e5006d 0x17cc0ca410f9202) (w 0xdc4328d79012e 0x2d1447d85391b16 0x14e46c5813e812f 0x1e204bc097168a)))) (q (q (q (w 0x33a2093c5d90a7e 0x17944e180970be6 0x21942ec853f006e 0x3e41654127824e) (w 0x198432b81e30602 0x10437786f10d32 0x143c2dc8175074e 0x1cec35f899f165a)) (q (w 0x1da43b0858f14ae 0xf4460b8d5f0ece 0x15b427b819505ae 0xdc2a585f3046e) (w 0x136c1b8890111f6 0x1fcc3da882d1096 0x23b4093862f0c56 0x17cc01b4097812e))) (q (q (w 0x18842a440f98b5a 0x4fc08588651af2 0x65404b85ad0bf2 0x25c07540f981f2) (w 0x25c07c8c990b5a 0x3e62d68037138e 0x3e447d862f13f9 0x294c3a1887c8217)) (q (w 0x5f427b896f0e2a 0x18bc04b884b19ea 0x2ae407c88fb11da 0x27140858865003a) (w 0x42e07c88fb0c5e 0x1c8c4e483750fa5 0xb944e68d350d22 0x24043178a5310fa))))) (q (q (q (q (w 0x5f404b88a70c52 0x10cc47684f71096 0x219408580f911f6 0x49c4e1875c824f) (w 0x3e447d862f0216 0x3e65488097812e 0x2e3a085c6090ecd 0x39e215842f01ce)) (q (w 0x16643b389f31c71 0xb942fc887d027e 0x3e445c84eb10ca 0x13ac04b8c5b008a) (w 0x43c02280f91172 0x43c21e80e2821f 0x11404b80f91172 0x229c04b8c5281c7))) (q (q (w 0xcd2071c0e31192 0xda07cc23f00ca 0x37343b3410f8be2 0x25c065897c824f) (w 0x652065c2af01c6 0x388c2f48ab917fa 0xaec4fe8cbd12fa 0x32c43e81970536)) (q (w 0x13dc07180971096 0x32e0718dbb11da 0x275a071c5f318b5 0x92412386ab04d2) (w 0x2f6c4ee87670af2 0x5f415082e5133a 0x49e093803a827f 0x1e6065807910c9)))) (q (q (q (w 0x38c48087f117b5 0x32c43280790c52 0x25e04b80799096 0x2b9c20383971239) (w 0x19a065c4fb020a 0x10c2071c205024a 0x335c14541738172 0x180448042179806)) (q (w 0x16340f0421d9c66 0x18fc19687750ab6 0x13e432e86590d3e 0x24b4516893c83c3) (w 0x22e444982d311f6 0x23fc6668ad11622 0x23d42f488e310ca 0x94437f423f8bca))) (q (q (w 0x11ba134c4fd04cb 0xa2e1ae83c9079a 0x22e44f883371219 0x1d6461d8c608597) (w 0x22e42f282cb126e 0x8fe11f88ff1902 0xb2e4328ccd187d 0x292414983811671)) (q (w 0x22e41658b9308f2 0x240447f88e308ae 0x23ec11f8cab114e 0xb2e1998528847f) (w 0x25a167c2d71471 0x25c15e85ed1b36 0x17b4087c10f0bda 0xce623c8a3a866b)))))) (q (q (q (q (q (w 0xdd604387cb15ed 0x18120b4c1df02d1 0x1eea1c0c3ad0756 0x1b043dc877709f6) (w 0x59c658438f848a 0xe3c33b869d0212 0x1ac03480470d42 0x914360898d00ae)) (q (w 0x2bc2848266871f 0x15c4df86c1071e 0x91416d8485131a 0x1f3c14c87fe871f) (w 0x100420e880f04c6 0x26fc16d8245071e 0x1214409848d102a 0x258c4f586d6871f))) (q (q (w 0xe5c3a687f6872f 0x209400e89bf131a 0x121440a8813071e 0x26343238413091a) (w 0xe3c5c0880a871f 0xe5e34e8214871f 0x17c440984670e62 0x27cc07685090d82)) (q (w 0x1a844c680570c02 0x99c0bc87b90eee 0x9141c780ab0092 0x20521c7c9bf05b6) (w 0x20b471f80b116a6 0xe3e4c6838f104a 0x191a1d5c54b01c9 0x1bc08443ad99f2)))) (q (q (q (w 0x17e405883ac8767 0x22e21d6c335131a 0xb6c1d688d70eaa 0x23ea1d6c335131a) (w 0x15c10e856d12c6 0x263416d85f9012e 0x17ac072421d866a 0xf264c68057077b)) (q (w 0x57c658421d843a 0x247a1e6c4670e62 0x15a1f6c7eb0f5a 0x22ea1d5c98d0756) (w 0x2e1468c4401889a 0x9141e68a64880b 0xb6c30080570d42 0xecc0b343cd931a))) (q (q (w 0x42409a8d1913ce 0x91420e80af0d82 0xb6c30080570d42 0x854242898d0926) (w 0x19e4337869f0136 0xbac5cc86450cba 0x841c786a1048a 0x180408c8057075e)) (q (w 0xb6c133898d05b6 0x15c072854b137e 0x191204dc245131a 0xebc1c7866f05d6) (w 0x263416d860100ae 0x26c20e809f016a 0x263430081190042 0x26fc12282db04ce))))) (q (q (q (q (w 0x122c1e686588137 0x18041d78023071e 0x263402b81f505b6 0xeac10a409f8136) (w 0x125404f84670006 0x1a844df8263083a 0x7d432e869f09b6 0x15c1d785090d82)) (q (w 0x8c4c682db0c02 0xe122838f0136 0x42403781350809 0x9144f98215014a) (w 0x1a7c32286790d42 0xebc1c780230cba 0x15c0fa82db0c02 0x119c037c09b131a))) (q (q (w 0x1a8468c89e702be 0x263416d86010136 0x18046668aae813f 0x26fc4c682db04ae) (w 0x2be1e4821d11fe 0x1bc002815f1995 0x142433c86c1013e 0x18040fa83af0c8a)) (q (w 0x914471897300ae 0xe3c350898d05b6 0x2bc1e4809b0046 0x146668002800b) (w 0x87447f8257015e 0x349c36a40038792 0xaf406083591726 0x1be19b8a74800b)))) (q (q (q (w 0x390204dcdaf012d 0x25a04fc0970e56 0xcec04940af857a 0x24bc28782430492) (w 0x357c4e78a571c56 0x249417287230ece 0x1fcc315890104b2 0x27c04b81b50f6a)) (q (w 0x3142049c4f706ae 0x14442ff817105a2 0x1772084c7150ec2 0x27ac3c240af815e) (w 0xde04d88fb006e 0x267c060817100e5 0x219401b876714ae 0x15b44648bb10126))) (q (q (w 0x25c29d80eb11da 0x43c04d88fb114e 0x27c057862b1202 0x86201bc09700b2) (w 0x7445c809f0c56 0x26c47d80af006e 0x2194085892480e7 0x1cc01b88a714d2)) (q (w 0xde480856d012e 0x23ea049c62b0bb5 0x27c04980370136 0xaf404b80730a76) (w 0xde04b8be1012e 0x26a2039c8b918f6 0x1972049c06707ae 0x18042fe82e90aee)))))))) (q (q (q (q (q (q (w 0x122c244865c8137 0xf4217409b8136 0x2be060880a813f 0x17ac416410b889a) (w 0x17544d58d90821f 0x4d605880368233 0x2094152864b16d1 0x17544b68b2082cf)) (q (w 0x8560728a3a83eb 0x46613882d10231 0xc92057c459015d 0x204c20186c104f2) (w 0x1ffc22b88150f16 0x22c06080871016 0x201c085880f011a 0x193c0e1818f015e))) (q (q (w 0x1d4c3ac875b132e 0x22408c84f90baa 0x1a40878663011a 0x1b4025806b008e) (w 0x16da057c2a70092 0x202c41080c912c2 0x1d3c0608b5d100e 0x198c046808f0576)) (q (w 0x12c035804700d2 0x2bc412804900da 0x15842da4119821e 0x324046808f0433) (w 0x11c03486630b5a 0x124036804b00d6 0x209408c8798843b 0x13546c840af815e)))) (q (q (q (w 0x1ce208cc2e50542 0x159c08c426796f2 0x1ac02380690cc6 0x1fec024806d0096) (w 0x87208cc10f015e 0x11c034866304ce 0x124036804b00d6 0x208408780af0ff6)) (q (w 0x59c08c88290c52 0x16ca057c0af0ff6 0x208406485611422 0x23404780cf0a66) (w 0x198c27c80af02e2 0x1ac0238069021e 0x33e024806d0096 0x18a441080c90431))) (q (q (w 0x26e439c8bc51052 0x23c59086910d26 0x11c0348663011a 0x124036804b00d6) (w 0x43c0578171019e 0x5c415381f4819f 0x2be0678825015e 0x364436686931bdd)) (q (w 0x6d412b82a105ca 0x43e225880e819f 0x30404388071016 0x1ffc157826f0976) (w 0x70c0b8818f032e 0x200404680891642 0x1b4023804b015e 0x1fec034806b0092))))) (q (q (q (q (w 0x11e06786cd0d26 0x12640185ef1059 0x11c025cd9105ae 0xdd40b58086808f) (w 0xb44504844b101e 0x1ffc14980af036a 0x1c2408740698536 0x1db4327832305f6)) (q (w 0x7440980690eaa 0x201c0228b3f1016 0xa4c14d87ff0976 0x22c06787fb008e) (w 0x11e05781b5011a 0x1cda034c2e51b21 0x23c2b685b90706 0x208440a8e3f011a))) (q (q (w 0x2c44164047808e 0x20b2023c04700d7 0x11c036c8290bc6 0x28d40a18dca808f) (w 0x193c0254089894e 0x11c41282a70eb6 0x1b4023882517d2 0x12e2f18828808f)) (q (w 0x1b603a81891821 0x203c226810b1016 0xa8c3ff87fb028e 0xa4c02387f7053a) (w 0x1b6060806c8117 0x203c047c635100d 0xa743ff845108b6 0x1fdc149808b102a)))) (q (q (q (w 0x116c047408b808e 0x1fdc1558147102a 0x1b4405408f808e 0x203c228844d102a) (w 0x23e02387f7011e 0x20a2057c08b0ba9 0x364403482d31a42 0x22c057875b0c9e)) (q (w 0x34fa034c08f0ff6 0x2b14024408f818e 0x1a43ff808b011a 0x20b4025808b134e) (w 0x12403588248093 0x28145428a9e8097 0x201c410856d1c7e 0x1cac54985411052))) (q (q (w 0x23402588150bbe 0x12441280470fee 0x209402387f7057a 0x10a461b40478092) (w 0x12e08688588093 0x3672034c5350f35 0x2fa43de406b849a 0x273c393875900da)) (q (w 0x113422887d10fb6 0x1e1a045c033006a 0x2364e787270eb2 0xcc01a808b0f82) (w 0x2be4bb87bc8117 0x1fca067c44f0fb5 0xa8c3e0410b8bda 0xdc05887da821b)))))) (q (q (w 0x1bf421d410f895e 0xd404587eb021e 0x1f6420480330062 0x2b1c1b6408b8216) (w 0x291401d410b87b2 0x1f643f787db0fce 0x17b430f80b10c46 0x4663f98033006a)) (w 0x1fac01980350119 0x8d8232 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8053252101),(1,229256563482677),(2,9298280532616427249833),(3,15089733908562725355524),(4,139101912670389),(5,968378385838825631),(6,1387139475112747028),(7,13825851550),(8,463915845555757097),(9,1085491218744918185),(10,16712073328),(11,1080925489730412631),(12,41210773945498444511106604845443227817),(13,4612231004015783542840),(14,136904634491092),(15,17717329929),(19,188186834760201105790816354310),(20,25692219556204164505796614),(21,1711436585126035509),(22,544968543952085028),(27,2081017),(28,8892375605649576878231),(29,1711436585461620827),(30,959373385405841557),(31,1121528264315969647),(32,12396644407632502292552),(34,13423149193),(35,17),(36,140203236450478),(37,1008923976355536948),(40,61151708623732728287013357033615392772),(41,15089778950057228369924),(42,1067474619869798548),(43,1711436585125765173),(44,16712007849),(45,1441184869865873447),(46,8265100711259654029448),(47,13577312605487772540969),(49,138552223965370),(51,13691617436),(52,9445818460257040015535),(53,14647012062340782800900),(54,123709353795753),(55,887277853250215996),(56,14942214005766452543494),(57,17047404756),(58,117110136447140),(59,11806479219253901189161),(60,139654688669864),(61,139102516510868),(62,1121499673590669460),(64,8560329699923527458967),(65,77380661380303428932550838),(66,72542338389438828110987400),(67,118209782390950),(68,9187487473235683369096),(69,6912925703),(70,141294156816391),(71,11437661435768269627445),(72,138665909085562366276973805576),(73,1013427027637010588),(74,1148520721666203814),(75,17047691432),(77,122417759324477207351525380),(79,990909029030469794),(80,1144037462735388731),(83,896301837887633380293108015195),(84,873787398487720084),(86,20771479618803674140389415926234136580),(87,10921229125513061138439),(88,17114800353),(89,1243022086335799314),(90,1243039678521843730),(91,106664775925909),(92,117111008805013),(93,7010573492159891054649),(94,995396684866625672),(97,123709353795741),(98,75263897380746169545056424),(100,136905305702511),(101,1104010762571534303660703532665869193321693188),(102,1252047977422446610),(103,123151141380103),(104,106663500832919),(105,106664910143639),(106,14295867540),(110,1121528264315822191),(111,968380584794800279),(113,112162870960277),(114,15704498285),(115,8486493184036211065017),(116,118478899786350502980222982),(117,1121528263711842504),(118,128651250049133),(123,1121519466813235336),(124,589330793994064302261084176552),(131,10404224894390134603803),(132,124528546714099962027540578),(133,349852647002596779718345780633672122441878),(134,98964167139335),(135,1121448540125192199),(136,37783396483962196598063108),(138,1441185969377509405),(139,77380144848953015792959657),(140,141303955120135),(142,1148545463831945391),(143,1139547609218228405),(144,9187487473233670086792),(147,4612194981816639905828),(150,995412629060599956),(151,77380144799411771429953708),(153,981901275388715101),(154,2040033),(157,130869688240410236721250326),(159,309512818251381411047735869444),(162,4746638510285263324147231394365527),(163,8302003208256535044265),(164,1878047777616207907),(169,76773652545038829685743636),(171,1013431976714698909),(172,123156108132508),(177,963880283500650548),(180,124825538942345436901744675),(182,9372081033454781137065),(185,117111143284898),(192,10773132750418941878306),(197,94569275629730),(198,14499438098204019703812),(201,18740527172058169481756708),(202,16711630906),(204,1612349146650828835),(206,10846928735012546469922),(207,6004321182253668927820097734909960),(208,9187564044874708656182),(216,123710025162926),(217,1035923583082487970),(219,9298240000213807407177),(220,96716353235677842633973797),(221,140754200363189),(222,1878118150991347810),(223,4612194979067458134084),(226,8302003207706644914338),(229,17114644579),(235,72846340749793457857699976),(240,270890882529158414176164976298085683268927740102885380),(242,788225053687054499),(244,2121217031292210508619400947748094243642788652831612125188),(246,1459212463790161989),(248,77078208523943437877567657),(251,563010433741979690),(252,1914088669464338473),(254,4371425195095786384578469203107781320043003910),(260,8523364145387386757278),(264,792373507637275007030577659936),(266,1053911040402358328),(267,1040444776372437175),(269,11437481256048577101871),(271,127558852419759),(273,127558852731078),(274,596759038729728527849284264104),(275,8781690619464139595927),(277,5192893617573409747063214485913768),(278,9445818463005819003055),(281,1148531167496429742),(284,11216124826914795126824),(285,571996308160109676049000472628),(287,139654621692128),(288,131954214576300),(298,1338782651207984607975840436764676),(300,126035128889809657284673589),(306,1860040527677186083),(308,227054654545955),(309,101167217803325),(315,27918278712),(317,563016477834649641),(318,1148550411634155686),(322,7859186774893921484936),(323,17114800186),(325,7018520887577743580537522093613122),(327,1121514516997275681),(328,123709488029855),(335,76171477256712379035877500),(351,74961259975859206752632996),(357,1071984270166761667),(359,563016480049291320),(368,14021128846213328314451),(373,208915598319661),(374,8458074322074875739739718055673860),(377,2292105426830165765949484571869188),(378,2089303612203088261587729672962052),(379,112712626946228),(387,11363577186163292930067),(388,544996034964029478),(395,1144036913717919918),(396,20871847977),(400,4612100383681993441312),(408,119687161433097691044380678),(410,2040027),(412,995364245246672952),(417,1603340848153141321),(419,486445388564701225),(421,76776087826070366322426057),(423,112163609419970),(424,116561924366530),(428,117110606332085),(429,9408911461311208562857),(430,12027664488512367419458),(439,70126184003807081819349128),(441,69822882502625414641688712),(443,114856586948542439355195445),(445,37783101322573159217193033),(446,140202162593966),(448,1711436583045472316),(450,77077581330124838243049641),(453,8560329699926614810820),(454,623992510446745257549851443259),(459,8032611661429480801512135193804826),(461,17780270328602092265278209970992627716),(463,70126220762172394527023240),(465,2285845),(468,940872212773681076105990701060),(470,15385706070337602936885),(472,1008926176720928855),(474,1144042963648520303),(475,633898146676441619514552549552),(478,17113784429),(482,1657386792527847503),(488,208915598770235),(489,1121514518138511528),(490,1044957722989633672),(491,123709890928812),(494,136904701567177),(497,77380661380295731948413097),(501,1148518522038853782),(502,5030334710891531416292169246457872),(504,8560302673930334273705),(505,8892375592454497812616),(507,9372063014658963726505),(509,1144052858851328093),(510,1008924527521357993),(511,1396215943801511943),(512,981902374631850069),(517,4694460689036342772768895390291027060418723844),(518,1657386792662171695),(525,114856217959600177449631837),(527,117110606323893),(532,140202699579566),(542,136904701567159),(546,9408961005855985819849),(558,130857387474983),(564,20771418766623103065175181218470658098),(583,4612194985664930488373),(584,136904701452471),(585,1711436583582212125),(586,1947341606001797778061369811271684),(592,1067481769648562348),(594,139103053717676),(595,14899929271),(605,136905372541112),(606,13355938164705535516714),(611,140202833862830),(613,8264952085322172080224),(615,1013420429225042077),(619,17047535715),(620,37783101322572609528234026),(628,1085495069049020623),(655,37222440809607870646201986000391462966),(678,126038375449184045097173033),(680,1252047977422446613),(686,37782916796577929981739082),(690,1657386792662163501),(697,1896069324696117301),(698,1657393389933281325),(701,195720317820963),(702,4464621033075925188664),(703,77078356174462170967900328),(704,132507057873052),(713,13355929156956256428111),(719,132507192058014),(722,9408897951063156121801),(723,1058473471284469929),(736,1044962122244219075),(741,114856808138283408859815994),(742,107605761446326966176481300),(769,1711436585126035515),(771,4612172461069388251196),(777,127247928854483225361580114),(780,9408879927315576176802),(781,1148544913539522743),(784,9187518997331751395509),(788,16980582641),(794,8265109729455031902377),(795,14351864145614343290884),(796,1657393389933281360),(797,140754200354985),(798,1085498367583903945),(799,14647012050793696116740),(800,14794586003383372529668),(801,14942159955973048942596),(802,14794631044877875544068),(803,1711436584052023349),(804,527421698712905554112838803506),(807,3547457),(808,4612194975766976831529),(809,3252489),(810,14315015698961427202052),(811,14499483139698522718212),(812,14610163604140780027908),(815,231453774987314),(816,14351918195407746891782),(818,14610172612439680614406),(821,8560329686730864517286),(822,3252501),(824,999917328669417622),(825,77077581330124838779936937),(826,3252503),(832,3383643),(834,3252517),(835,2679077),(836,1135024216569479349),(837,3252519),(842,8781695141206379913374),(843,3547433),(845,563016481055932472),(848,3416379),(850,3416411),(852,68010010358603125854814358),(853,3449141),(856,20871847992),(858,3449143),(860,4612172463818503004233),(861,3547447),(863,3383611),(864,229254751731762),(868,11438125366461595041960),(872,195720250826797),(873,93700237531316250761035872),(875,136905305677936),(878,3252551),(879,900818888030855220),(881,1603418372179566597),(882,3187019),(883,37782916801080430097506354),(886,886442146041676781092074217570),(890,9408924975959052574910),(891,3449173),(892,3514709),(893,3383639),(895,227055728476210),(897,990909029500231852),(898,9408956492909435535480),(900,118210252169397),(902,963872587053187123),(904,3514721),(905,140202094575702),(907,544994935116857380),(908,231460418977890),(909,968375087236718755),(914,3449191),(915,3481959),(917,16980582569),(918,3416427),(919,3481963),(920,14647124667723489001476),(925,3481969),(926,1148544913002537129),(930,107605171330660042675683368),(931,1085496718316200105),(932,3800299527601094262825),(933,11806425146921314607145),(934,169328750534697),(938,1711436583985127484),(939,828761848514101396),(942,9187437925391364694184),(943,11363757331797856657449),(945,139652339761273),(951,113262516822174),(954,1630365194897940554),(956,11437233557519181594646),(957,1085498367583641769),(958,1414164371814653978),(960,140202833797303),(962,17047576634),(963,25233924149),(964,4612172441276031369264),(968,72846340749794557503545480),(970,102258474164279),(975,767592345487607844760214749240),(977,594280738954618922648581677108),(978,563000534647611412),(979,4612194957624632320041),(980,563000534647611433),(981,1117015867252965428),(983,8855491124149307170868),(985,9187460434592535363656),(987,4612194984016065503273),(995,8634112177563251892320),(1001,13209012797537443446854),(1006,195720318378052),(1010,1603407919570575428),(1014,13355951675504417628234),(1016,139654890078317),(1020,1044948926493917320),(1026,792351144575886188716407324704),(1028,544994935116832809),(1032,14020507397294648033377),(1036,4612172439626495483952),(1039,981894676439842901),(1041,508940846713184297),(1047,1035944475950366817),(1050,1711436583985127477),(1092,12483264570),(1153,136354475983060),(1154,123159664599125),(1156,123159665246329),(1157,100066833408057),(1158,14295793845),(1160,29621708125842119395303462),(1161,14430027959),(1162,905324141758120086),(1163,544989436484976690),(1165,1040435979809530006),(1166,14462598659850004201478),(1168,1008922878186094661),(1169,127008492937417),(1170,208915598770229),(1171,208915598811189),(1172,3383607),(1173,3088695),(1174,544997684500004920),(1176,23891640325),(1177,1612350796187099174),(1181,3800470670434516787241),(1182,4464382312605236477972),(1183,544989435545452580),(1184,1603350193397932105),(1185,1044962120968954014),(1186,3023211),(1187,594249001847615632919595925564),(1189,13578415989046484197455),(1190,1630365194897940522),(1191,121510263562434),(1192,102266795630643),(1193,10773132754267501035557),(1194,1035941177416278213),(1195,195720318345252),(1196,14315182367881767813124),(1203,127008023060630),(1205,470968576149796767899684002923542193684484),(1207,195719982514212),(1208,37782916783066031587999818),(1209,1711436584387829820),(1212,2924853),(1213,463908148974362665),(1215,136904768397481),(1217,4464364296557258113044),(1218,140202833797270),(1219,9445818456959444656288),(1222,3416445),(1224,1040453574143271062),(1225,563012082405703748),(1226,855784545857093791),(1227,3481897),(1228,208915598639163),(1229,1008926177526521949),(1230,208915598639157),(1231,1603350194404778020),(1233,136902688022697),(1234,25569468472),(1238,544992184458739750),(1239,195720318345284),(1240,230905831194684),(1241,3449209),(1242,1040453574143320214),(1243,140754200436937),(1244,3416421),(1245,1071984270166581417),(1246,1387175209643450404),(1247,3416373),(1249,140754199961781),(1253,1441184320042999840),(1255,196819494158374),(1256,196819964190790),(1257,9445818456959444811977),(1258,23891599365),(1259,15532464787827211018276),(1260,11806353087127984930847),(1261,1396149973036736534),(1263,1085494516138827945),(1264,23892639749),(1266,12765583798754507153434),(1267,11585118262331840045082),(1268,107603696185707707914534980),(1269,208915598811195),(1271,13208364211565834723401),(1275,195720251088973),(1277,16712007861),(1278,17181909173),(1279,1711436584387829813),(1280,1396148323769294870),(1281,1603340847549096009),(1282,13577312604388260913200),(1283,13577312605488510935113),(1284,1121499673590669476),(1285,1396148323836420118),(1286,1035896640953155644),(1287,563009334230417468),(1289,486442641329111076),(1290,1044962120432017571),(1291,623994323983120707270722519124),(1293,1657386792662171689),(1294,881506398875245757379910189092),(1295,9187518997331482943656),(1296,1044962119492493478),(1297,1121523315103940789),(1298,1603343596931948585),(1300,1603340847884443689),(1304,1612350796187099206),(1305,508967238213476393),(1307,1071984270166532259),(1308,563016480049299512),(1309,563016481123303480),(1310,8523391175782385115333),(1311,4612172461069388365874),(1312,563012083210747952),(1316,563016481458847800),(1317,102266796671027),(1319,122060220784841),(1321,17181909175),(1322,4612100383681657872406),(1323,3449189),(1324,140754200436905),(1325,4612194985665668808784),(1326,1117009263874203721),(1327,1657386792527724585),(1328,1657386792662081613),(1329,1657386792527724589),(1331,15705358435),(1332,136904701288617),(1334,140204444623079),(1335,1396172513293557801),(1336,1053944575775555645),(1337,737338),(1338,563008784206168124),(1339,9372081033455855272160),(1340,111225787599529900138831945),(1341,140204444623080),(1342,75264229462673542297870485),(1343,112162871140533),(1345,1040435979876753577),(1346,3121521),(1347,4612194985665668710460),(1348,4612194985665668546608),(1349,1914091971288031279),(1350,1135009372893061174),(1351,954865383704813626),(1353,136902688047273),(1354,6789163017631221293095),(1355,122060220735683),(1356,77380144857966264375173321),(1357,14228611156),(1358,1117009269243183173),(1359,1711436585126076507),(1362,123159665344712),(1363,139654621561046),(1364,123159531028601),(1365,1711436585461702716),(1366,117661972889721),(1368,108208159095515022501929030),(1369,963886874597425235),(1370,8855491096657825472564),(1371,905324691513933972),(1373,77077544364569200577241246),(1375,1135035761172521014),(1376,7342826558471408589560270121779242),(1377,2292152470062705267505270049783812),(1378,11806479189566885912624),(1379,5213210684964062264665008420233366),(1380,9150593986731625611357),(1381,11437260581316170539046),(1382,1144037465285902431),(1383,98967321780281),(1384,139650460450867),(1385,126458199302230),(1386,207264854720562),(1387,126458065084500),(1389,623992508675650630100859060327),(1390,37726237701609613682603340368872850858710633857028),(1392,140754200355017),(1393,139100435595318),(1395,15121510078609214046209153087049875460),(1396,419241834279339531873953099711917963919364),(1398,206716306628649),(1399,1135030265761988729),(1400,11806425148020826218537),(1401,38365611197765780921311502653806152128594427559940),(1402,15121652085187000624538223610226065412),(1403,118210252177591),(1405,1878059874593038386),(1406,64379764447928394629660708),(1407,127008023060663),(1408,13577312604388932247593),(1409,9445881514501254660270),(1410,206720266993785),(1411,139103254167648),(1413,14351949740946371952644),(1414,981901275120279642),(1415,1085496718383702214),(1419,11806353088777319522335),(1420,563012079788138537),(1421,128657222557782),(1423,136355146301539),(1425,1135028614817333413),(1427,136905372786869),(1428,1008905280698359860),(1429,128654940856372),(1430,1603350193733214249),(1432,544968544220520489),(1433,136345952116743),(1434,1153058409375260841),(1435,563012082740985892),(1438,139102583078998),(1440,1333096279584350215),(1441,104575662488404121520398365),(1443,71939609590686176354230430),(1444,69520614163239159378624584),(1445,1135024762163830857),(1446,14462634706242028232770),(1447,1121527164602867913),(1450,37782326334113491792052244),(1451,170982447603772),(1452,900818889641566260),(1454,136905372786872),(1456,1080981572541161584),(1458,139103322153108),(1459,896282853212880934),(1461,1603343596932210761),(1462,1715933587817988176),(1463,4169446099149700636713),(1464,963886879765110841),(1466,8302030245798358851778),(1467,1053959968938369110),(1471,11474338724744826101801),(1473,1135039058767880232),(1475,1148536114761744543),(1476,12765570287955625025562),(1477,1053965466496508000),(1480,1085496718383702182),(1481,14765695157),(1483,1121500773102297254),(1485,486442641329258546),(1486,8523364148137306939589),(1487,15532644931812305838116),(1489,118210252169385),(1490,140754200363177),(1491,855785096552456355),(1492,139649251450917),(1494,1896069325300359218),(1495,209464213651524),(1497,29621708112329671178600470),(1498,208915598639149),(1500,209463542431794),(1501,16980295766),(1502,1724175665335251888982071854546948),(1505,1008907482070941832),(1506,195721459228708),(1510,17181909161),(1511,1751954682080706564),(1514,2072666),(1515,7464758664006353824778966415245360),(1516,9298154425777735000245),(1517,68726724927529),(1518,208915598581789),(1519,16712007863),(1520,16711753897),(1521,1387139475112869933),(1522,136905372377257),(1523,17047183484),(1525,14021128846211247677481),(1526,123159665246293),(1527,9372067508909453508776),(1528,1878102211830980715),(1529,136904701313193),(1530,104465886994601),(1531,117110606307492),(1532,544989436485001269),(1533,14020534422196785750076),(1535,68727060471849),(1539,140204444623049),(1540,136902688039081),(1541,1040432681274646678),(1542,72846562344937562890952873),(1543,1148549312122437783),(1544,123709353722004),(1545,1878069771338784859),(1546,77682671474279299411148859),(1547,4612194985665668538409),(1548,1040435979809628329),(1549,77077839584549566758051999),(1550,1541591888941272553707278082113540),(1551,77380144857964063808143528),(1552,132506655056073),(1555,75264229494189942858244277),(1557,1071984270166909123),(1558,75264524646612465062576187),(1559,940910601334190783687191593080),(1560,563009331009085466),(1564,6936804533563641110676),(1565,139102516584617),(1566,8377598313280522735265044985069572),(1568,68727597834293),(1570,13208350698567593484326),(1571,1612347497383321641),(1574,900818889641484340),(1575,1080987063992320085),(1578,1612349146919657510),(1579,13135216819544397938756),(1580,136354475983048),(1581,1144037463138140328),(1582,1148531167496429731),(1583,1657386792662163497),(1584,206725233049721),(1585,1693471118910758998),(1586,138554573144173),(1587,1135024767264325753),(1589,1053958874460004458),(1590,1135024768069632121),(1591,139653010104405),(1592,139653010849913),(1593,1135030265627771001),(1596,1711499815500619836),(1599,117661166936149),(1601,136351656124469),(1604,1008923976489754678),(1605,103366241099924),(1607,8892375605648435757214),(1610,77379554490085115948474562),(1611,37782916801080429493280821),(1614,14020489368602487259222),(1615,25233924151),(1616,918837140468826260),(1617,1053959974776938602),(1618,76776087826070365852328117),(1619,100617461989524),(1620,824258248953856148),(1622,139653010751609),(1625,118210520432791),(1626,104465886920853),(1627,1008922876978339894),(1628,114856217842503288603115616),(1630,136904634491061),(1631,114856808138313647308800092),(1632,1135030259722166359),(1633,1116992771199557683),(1634,954863182198333499),(1635,117110270763172),(1636,886434589628002243432388755543),(1638,139650057314361),(1641,139650460467263),(1642,13577366650333441122352),(1644,102266662002749),(1645,56221692002950627728179250),(1646,963886880973070394),(1647,9298240000219713241181),(1648,1715930288813129778),(1649,1035927976698961979),(1650,170982447480891),(1651,11364230276286700634171),(1653,1035945576267456614),(1654,8855491066420986871864),(1657,76171477274750966666559556),(1659,1035945575461994593),(1660,1135030266031145053),(1661,954873084380127286),(1663,1135017065582633047),(1665,138554169589859),(1667,9372081033455855206569),(1668,111230473644515311555035244),(1669,122060220678306),(1670,7822239234750920949799),(1672,1116991672023973949),(1673,1612398075589779559),(1674,9445881516150320914622),(1675,1035926878462722105),(1677,954873084648562746),(1678,1603350194001715241),(1682,1603350193397997645),(1683,14698586293),(1684,196819494387719),(1685,195719647174733),(1688,1008908583192756275),(1689,1860040527677186101),(1691,139652205445241),(1692,1135017065582633045),(1693,139652339015765),(1694,1243039682212888597),(1696,14295670877),(1697,93700901641122298884218921),(1700,1711499812279394396),(1701,105015709786248),(1702,963886880704634934),(1703,963880283903303738),(1704,126455917600820),(1705,8855473100950074122326),(1706,1053942376483864633),(1707,34154442070625181694836777),(1711,563012082740985903),(1717,900818888030871604),(1718,1008923977697722453),(1719,1080992565509857332),(1720,70730056464659653896028246),(1722,140204713124072),(1723,242661032893111665791353634836),(1724,136904768413877),(1726,3800470677031586553897),(1727,4612194979066853892146),(1728,594275298788421643018084974648),(1730,1153058409375260853),(1734,1612347497383387183),(1737,37782547861691507384213557),(1738,1603343596663513133),(1746,98967321255991),(1747,76171182126818298717765742),(1748,93699573259375107755196438),(1750,107603253436822849469349984),(1751,16712081577),(1752,127008492937423),(1753,93701049016916508178088039),(1754,1148550411634155683),(1757,136904701452469),(1758,9187519003380944634037),(1760,136904701305001),(1761,11364230279586041364582),(1762,233653133688870),(1764,117108794171540),(1767,69519876018719794987040820),(1768,963880283500453940),(1769,11806353090426855424029),(1770,8781690621113876734121),(1772,1135043461243666541),(1774,109417084915129651676692554),(1775,76168968220261088685293666),(1777,1135017065582633057),(1778,104465887043743),(1779,114857251103395486720557108),(1781,136351657132089),(1782,70126184003807081819349161),(1784,8892375589154754781353),(1785,8560194570494699421860),(1786,905316444572663956),(1787,107603032030833776471711840),(1788,1697910941091848245),(1789,14020480361403232649300),(1792,1008908583326974015),(1793,1693470020338655316),(1794,1693476619422187641),(1797,544992184458731558),(1798,5111761495419009377484923523006548),(1801,1080980472224227440),(1803,16711999657),(1810,12027664488512367419461),(1814,140204644991082),(1818,72846303932862655343345815),(1821,9298280532616427249800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476017 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e01980351359 0x1c2425386150c61 0xa743de87c5028e 0x26b43f58293054e) (w 0x22c3ea8033006a 0x1fac2fc808d0f82 0x115c3e841678232 0x1ef40a38c3b0fb6)) (q (w 0xd44d68293054e 0x1f0408c87eb0066 0x1f540b387ef011a 0x382c3e2408d8116) (w 0x1fac0198035011a 0x116c3e6408d8232 0xcc01a8dc48233 0x1dbc043810c82cf))) (q (q (w 0x43438480ba821b 0x22c3ea80db001e 0x2bdc0a5810c8177 0xa4c253891306c6) (w 0x43604587d50286 0xa4426080bb1359 0x1f3422d87db094e 0x1f540198035021a)) (q (w 0xac438d408b8116 0x59c3ac8c9e8177 0x18d2045c08b0f8a 0x134468a410d8f02) (w 0x22e04587ea8287 0x22a0b3c5ef0fe5 0x6263e0808d13fa 0x236045808d0bb9)))) (q (q (q (w 0x23414982b307fd 0x34a439486bb0116 0x1a5c0c480af0312 0xcc0178d290e52) (w 0x2c43f9408b89ee 0x161c5a787cc811b 0x1da439d8a1b140a 0x18cc2f687d9153e)) (q (w 0x1f6c04587df046e 0x1fbc2b685ad011a 0x6262f68632815f 0xdec06e85eb14ed) (w 0x1f7c29d856d0b5a 0x1fbc04687db0116 0x7d61b38222832f 0x6243ec81970f9a))) (q (q (w 0x16b405787bd0a76 0x2be046808b0fbe 0x2bc3f386230fe5 0x2bc30f87f2815f) (w 0x1ef414b8090815f 0x1f143e082430c76 0xbc018843d13fa 0x22c3ef80af0066)) (q (w 0x1f5405880ce8123 0x1fba057c7f30122 0x17b430f87d913fe 0x36ec3e08ae10fe6) (w 0x22c3ef808d0fb6 0x2363b080af0f9a 0x1f64204810f0875 0xc401a87f30bda))))) (q (q (q (q (w 0x23437d80910faa 0xd422687ea806b 0x14f40fa408d8fa2 0x1242d589ba8123) (w 0x248c22c87cc815f 0x1fac04587df0986 0x2343ea87d1006a 0x1f7c29e8118811b)) (q (w 0x33e01a87eb0116 0x1f4401a84570fd5 0x248a046c08d0fb6 0x2343f9410f8986) (w 0x46657f8aa8811b 0x14b20c4c59f0d29 0x22c3ef853d0356 0xac43358216832f))) (q (q (w 0x6ac29e819706ca 0x1f520cbc08b0fbe 0xd43f580db08a6 0x302a0cbc1970f9a) (w 0x22c3ef81970562 0x1f040b88cc6832f 0x1d644cb8b410382 0x1fac019802f0baa)) (q (w 0x1ef4153808d006a 0xbe01a87eb032e 0xa22019c61b094d 0x6ac158853d0ce6) (w 0xa7435883fe832f 0xd43f5802f0f8a 0x85e01a8b328383 0x88c4868a3d1725)))) (q (q (q (w 0x33c10b87d50122 0x22e046808b0fbe 0x1f04045806d0fb5 0x1f22045c08d0382) (w 0xa740188a0b02ce 0xd43f5802f0f8a 0xc604587bc805f 0xd43f58319005d)) (q (w 0x13046d8402f8062 0xd666e888e8063 0x223a045cc5d0511 0xf5c381408d9986) (w 0x59e48582ce819f 0x17f20e0c02f04a9 0x11c4b542178836 0x11c32a4219805e))) (q (q (w 0x9560238656843b 0x14a133c0470cb1 0x11c3224053808e 0xbc023807084f3) (w 0x11c017866080e3 0xbc0238664852f 0xbc023891c85d3 0xc9601786368633)) (q (w 0x2bd21b1c02f0c7d 0x2bca1b6c02f008e 0x6321bac047005e 0xbc320418d805e) (w 0x1e01780068707 0x2b0a1c7c02f0c85 0x11c24a43ab805e 0xece0178b0a875f)))))) (q (q (q (q (q (w 0x9a17ac04705e9 0x1cc2013c02f008e 0x11c56e43c9805e 0xbc05643cd805e) (w 0x11c08840ad808e 0xffe0178bce8223 0x1016017804715cd 0x7f6017804703f9)) (q (w 0xa6023802f0051 0xbca203c02f1879 0x102a179c02f008e 0x2ba2205c02f008e) (w 0x11c60e441b805e 0x11c01782ec883b 0xbc0238bbc85db 0x10ee02389588867))) (q (q (w 0xe6a028c04700a1 0x7a21cdc047005e 0x3a20f4c02f008e 0x4fa074c02f008e) (w 0xcc209fc047005e 0x32a198c02f008e 0x782065c02f008e 0xfb20f0c047005e)) (q (w 0x11c04d43ed808e 0xbe017806a808f 0x215a035c3250439 0x374a04dc8550812) (w 0x13dc46c446585c6 0xf24240826688cf 0x234a23bc47708e6 0x231447f84af0bda)))) (q (q (q (w 0x23437f447b91be 0x14c07e818c8903 0x1b8436d8d9502f2 0x3f62c8840c80a7) (w 0xfae06d83eb0e09 0x103647f830911d9 0xeba24ac0e50bf9 0x53c17943af8236)) (q (w 0x8ce18882328983 0x230a264c4050591 0xadc61c4017802e 0x133606084a50c16) (w 0x53e0a8814f0735 0xe6a269c6dd05d1 0x40c0edc1dd03b6 0x160c30640ff81fe))) (q (q (w 0x55406880ee83bb 0xba4345819c8737 0x232c5f0881e89ab 0x17ac06444df826a) (w 0x22ec4d183b089cb 0x4a413943b1826a 0x2e4c0e683b90952 0x177c07b890d0182)) (q (w 0xec43958be501d6 0x137c45582b91346 0x29e42f588ce81d7 0x234401b80b11196) (w 0x7345f08898839b 0x215c01587690e76 0xae468856d01d6 0xae0158e171199))))) (q (q (q (q (w 0x2354075c61f006d 0xae5e68daf0056 0x73602c854109c9 0x281c39c87190855) (w 0x187c46a856d039a 0x1ecc5e6802b08f2 0x385c46684f7057a 0xdc02c854111a2)) (q (w 0xac09a88ca8057 0xac26f88aa8057 0x15b411b87888057 0x73631189fc80b3) (w 0x25e468e43b1806e 0x17ac53988cf0ebe 0x235401b802b107a 0xa841d888570c52))) (q (q (w 0xac41e83b110ae 0x26340de88108763 0x32427c8a1b0e6e 0x232c015883d119e) (w 0x23442b680370162 0xae01b85eb0762 0xdc01585e311a9 0x166c0348c1e8057)) (q (w 0xac455b41bd8a6a 0x12a62f688c88763 0xfbe1a683ef0729 0x74e0e981ff03a9) (w 0x74c0d180d30509 0xfbc03387f90692 0xe42142c0430562 0x1eac1a482a316ce)))) (q (q (q (w 0x63c0d180c10172 0x246c4ca80f3117e 0xac44818d4b01ae 0xe462e989090086) (w 0x7541108cb51785 0xac4142800f034e 0x37241d841d58086 0x174c4848903017e)) (q (w 0x24241c881d4817f 0x75605f85d31206 0x5ba110c2b11785 0x68c0c181cf03f6) (w 0xd2403382210172 0x10c1588903069a 0x73e48480bf0ba6 0x68c0c1808502dd))) (q (q (w 0x158459e40858562 0x7a40f641839186 0x1fb425e8a610b62 0x252c59e81e98b12) (w 0xca40c189af1516 0x10ac252808501a6 0x365401d800d118e 0x1a94396873b0e4e)) (q (w 0x1d644dc898d137e 0xa8c3c389150ea6 0x10c3cb837102b2 0x2ac45e88c31176) (w 0x241406087ab0182 0x2fc25485d31206 0x7542a1853d117e 0x240c21881cf1212))))))) (q (q (q (q (q (q (w 0xd72006c1cf0ba6 0x26b42c7859109a6 0x1eac19482a30612 0x63c0d180c10172) (w 0x352c06b899501e6 0x230c45f800d0256 0x10c0ea85430a7a 0xdc42e989030562)) (q (w 0x17cc441400d9212 0x61c1a68066810b 0x329c3ab84310252 0x2e4c15680c106b2) (w 0x34742f988c080cf 0x175444187531372 0xa9446380b984f6 0x19c3d5883b1776))) (q (q (w 0x174c4818909001a 0x2fe5dd88c6801b 0x2fa069c17d1305 0xa64121893d05ca) (w 0x21b421880ab01e7 0x4ae1b283f28253 0x2322079c0f310d9 0x4f405441598bd6)) (q (w 0x4ac00780d101de 0x6a40d2853d0086 0x24b40ac88c08153 0xcdc14c80a91186) (w 0x272c04240d18692 0x280404240ef829a 0x193c0778df5018e 0x23043a8875b1252)))) (q (q (q (w 0x21b414c892d0baa 0xdfc29740ef866e 0x166c464413d8b86 0x8f40e88207027a) (w 0x21b406880ef1186 0x9f2068c53d0086 0x292446188c90152 0xa6406884a5118e)) (q (w 0x10bc23c834910da 0x154433a82e88153 0x1de410d83cf0272 0x90c290830904fe) (w 0x1d4449487590e4e 0x231a068c2990baa 0x37cc11e84a51472 0x97c23c80d1031e))) (q (q (w 0x144c0b880f3085e 0x2b4c2ea87531372 0x21b414c80a9117e 0x3ca054c543066e) (w 0x3bc46140d18156 0x1c4a054c0d10152 0x231c46188c90076 0x2a6054812881a3)) (q (w 0xa6405480b91075 0x179458d40b990da 0x2e44638afd01df 0xa64054883b02fa) (w 0x144a054c86d0486 0x318c3a989b901de 0x241388c8b02e2 0x2e60608431066e))))) (q (q (q (q (w 0x144c4cc80851635 0x17543a989b9131a 0x172042c86d053a 0x10c15b805d817a) (w 0x26346508c9c817b 0x318c042875302e2 0xd3405c88c7017a 0x3042188479066e)) (q (w 0x3405487ab1726 0x362e989031212 0x59c5c585f3110d 0x2c1a042c1b51476) (w 0x9c40b8893f09f2 0xd340428aef0012 0x242c48180c1066e 0x11442e98909036a))) (q (q (w 0x3042188479001a 0x240c5c985d31206 0x24240da80670ba6 0x2e4a033c5d31206) (w 0x17602182b700ba 0x240c4848067107e 0x19e00684510ba6 0x2162e985e3154d)) (q (w 0x1e7417687530f0d 0x17ac55340a991b6 0x24140428aef0152 0x3422880670f56) (w 0xfd41ca400d8ba6 0xa9406940678a86 0x23d449688fa810b 0x2e614e88768153)))) (q (q (q (w 0x2f650d8a07106d 0x24ec53a81a11241 0x236c44d883f06ae 0x22f42f5853f0a82) (w 0x268c66440d385ae 0x1d9c60b8725107e 0xb5c55585630b12 0x17ac46d40ef8a2e)) (q (w 0x34c46e88bd01de 0x8dc2728a4081df 0x14cc29d88dd107e 0x1d842f5837681e7) (w 0x216469880150dfe 0x236423380ef01a6 0x17b4015840901e6 0xdc0ca82d7117a))) (q (q (w 0x17d42f78acc81a7 0x305a069c0d301df 0x20ec2b685eb007e 0x180a01fc1950a8a) (w 0x13942b680f396da 0x5c01f889707d2 0x17b4015847f095e 0xfe06985ef032a)) (q (w 0xe3435c80f71151 0x22fc44b804516ee 0x14cc29f85410bd6 0x12bc2f78195007e) (w 0x34c2fc85ed0056 0x17b4015403f806e 0x5a069c4af006e 0x15b446e41298ada)))))) (q (q (q (q (q (w 0x34c46041298252 0x17ac01b413991b6 0x251a0a6c139027b 0xb5c27c8c3108da) (w 0x35c20b3cc8902b3 0x5452b8df701a6 0x32243b38dc11b0a 0x17b4015815907a2)) (q (w 0x3bc0ca8129007e 0x5660a6854b0192 0x60e41f80d31075 0x34e46c80d3117d) (w 0x6ec00a87b70095 0x564069814d007e 0x4a40b34159806e 0x152c06480ef032a))) (q (q (w 0x53401b85ed0056 0xfc0ac8183166a 0x1d9c235865e81df 0x2e92094c3d11862) (w 0x3945ed4159807e 0x152c01f8d850096 0x29ba0b3c1590306 0x60c2cd80d316ae)) (q (w 0x68e64482d7159a 0x1d241178c07076d 0x8aa0d4c19505ae 0x34c295822915c2) (w 0x20c0d1861d0352 0xcd456685ef032a 0x5640c181671912 0x534077803f095a)))) (q (q (q (w 0x17b46d78632807f 0x32f2077c03f0bf2 0x17e431980a1164e 0x17d40ca85ed007e) (w 0x13e423440ef81de 0x188c064802b08c6 0x4e401f80ef159a 0x1da439782430eea)) (q (w 0x12c2b182e506ee 0x4e431180c9002a 0x2b346e08c890bd6 0x7da0a6c03f01de) (w 0x5660c082e703d6 0x53629d897f0299 0x5666a9819902b1 0x6d40ac85eb0271))) (q (q (w 0x1a143b38725024e 0x1da439d80fd05d2 0x53406985f901a2 0x2b3431188c30ada) (w 0x22f425884b3007e 0xbe20acc0ef0056 0x59e2fc81e70bde 0x6040af85eb1581)) (q (w 0x2824654812502ce 0xba434281591912 0x1da439d872f01fa 0x12c4068856d024e) (w 0x17e445e88c30966 0xac01f8acd0c46 0x34c27b81b501de 0x254a068c257029a))))) (q (q (q (q (w 0x295c342899f02ce 0x17fc6af876705d2 0x42416881250dfe 0x13dc0da8a091952) (w 0x2f5a07ec56d04ae 0x1d1419d833d03de 0xbc37789af133e 0x295c32f873b0d0a)) (q (w 0x1d9c3b482e9052e 0x15b427b85ff1abe 0x237407e8c8904d6 0x102425b84b50f3a) (w 0x2b3431180d1095e 0x6d4077802b007e 0x34615c814d01a6 0x230a07ec2d7050d))) (q (q (w 0x2372084c8bd024e 0x3f408484af166e 0x2b3431180d102e2 0x34c077802b007e) (w 0xbd429040d1829a 0x102c32f84d50492 0x4963928409096e 0xcac0c682490dfd)) (q (w 0x34c26a852082b3 0xc641e481590ae6 0x49445e84b305d2 0x267c4ea83c502f2) (w 0x295c392873b135e 0x1d9c3b487611abe 0x12c2b6892705ca 0x188c27b80d1002a)))) (q (q (q (w 0x3bc015803f159a 0x12e0a680d3036a 0x17f200bc01711b9 0x1cdc4c6872d014e) (w 0x4e42b18a1b09f2 0x12c0c1802b0192 0x3bc5668623002e 0xe242164017807e)) (q (w 0x2b342f58016807f 0x115445b401781de 0x2c4053c8e10097 0x2dbc71640d1914a) (w 0x212402280f710c6 0x23e445280d11c2e 0x10fa068c0b111c2 0x82c0a740d39a26))) (q (q (w 0x34c256842909c6 0xcdc0f5842b08f2 0x37744a689e912ae 0x295c392872d0e22) (w 0x16bc39c87370e7e 0x17b401587b118ca 0x32405888e111f2 0x2c40db88f309fe)) (q (w 0x34447585eb114a 0x229405888e11696 0x229405888e10096 0x3462f58c648097) (w 0x36cc5bf89fd10c5 0x17bc31188a510f6 0x15044248a6d11d6 0x12c3118a530096)))))))) (q (q (q (q (q (q (q (w 0x12e02586230bb2 0x17ac069c0c91b4d 0x12c29f85451386 0x5c453e826e81df) (w 0x2c0439c8a570a22 0x2c44798c6501a6 0x13dc47c85451092 0x12c29f853911d6)) (q (w 0x4962f580ef0bae 0x6e209cc16b0365 0x144417d81950586 0x63c5cb80950dfe) (w 0x1cb43278933097a 0x1cd43a08a570e4a 0x34c58087390e6e 0x17ac47980c918ca))) (q (q (w 0x175c09288c70812 0x17b4015823701de 0x14fc47c85451092 0x12c29c88eb09ee) (w 0x23ac2a288f915b6 0x14fc2f58c650a72 0xaec6d340958096 0x301c5f085df0192)) (q (w 0x2d32025c0950096 0x27440cc894b031a 0x12a04ac7230e6e 0x17bc448404b8bd6) (w 0x12e025890081a7 0x1dba077c3d70859 0xf6414681258296 0x5361ff85128297)))) (q (q (q (w 0x9cc5e182f10329 0x5c4055829b158a 0x14542138871046e 0x193c21e883f008a) (w 0x236429d8a570dee 0x13dc2ef87670eda 0x15b44c98aa50bfa 0x100c20982bb1242)) (q (w 0x17ac6d6414f890a 0x295c47185ad0826 0x56642c89270ece 0xac0a78a6d11b9) (w 0x23720b3c0370bda 0xac0a788e3039a 0x53e2098167003a 0x65436983ad0d65))) (q (q (w 0x29b452c80c50bde 0x237401b8d6d0c46 0x104c0a7885902b2 0x56620386ee829f) (w 0x59e4718c07029d 0x53c2fc85ed0695 0x24441f416b82ce 0x3243b4873b1436)) (q (w 0x17e41a585a50bfa 0x59c46e856d029e 0x29a464b88588347 0x6a46dd81448353) (w 0x21c42f588db09f2 0x59c46e856d029e 0x68c45e802b0806 0x516209816b1336))))) (q (q (q (q (w 0x5146bc81f10995 0xdc0b388dd029e 0x28a4604883e828b 0xa1a0b5c85914ae) (w 0x5ac3b3860505b6 0x23742b6814f10b2 0x104c4cd8d7902ce 0x16e411a874482d7)) (q (w 0x252c341804114be 0x1c9439d83250de6 0x934127802f14ae 0x1d9c3b4833f068a) (w 0x1e742fe8993147e 0x13dc2b6814f06e2 0x5ac438816711ba 0x238c015899b0806))) (q (q (w 0x104c0a2801d11b2 0x29042f587c6828b 0x20fc47180fd046e 0x53c0a285450a72) (w 0x12520a2c16711ba 0x17cc5f7414f8be6 0x5ae2488aa482cf 0x86408080fb03c1)) (q (w 0x2b40af84b308e2 0x286c4208843097a 0x16c4288899303de 0x1cbc34083e70dc6) (w 0x1d8452d8a570e76 0x125407287670ed2 0x51424680c914ce 0x188c2f6802b0806)))) (q (q (q (w 0x177c5f085eb006e 0x294c3118015056a 0x42c25340ad806e 0x294c05680c51226) (w 0xdc06d82b50826 0x115452c8b48815b 0x17b40158403028a 0x178207dc0370c46)) (q (w 0x270c07d853f056a 0x3ee01b85ef0c46 0x49c19780530515 0x22fc3cb89cf1a4a) (w 0x63c22a844915a6 0x1d9c3928a570512 0x1d84340847108de 0x14e201848d0eaa))) (q (q (w 0x14a080c44915a5 0x364c0ca830f056a 0x51407d80150202 0xac05680170806) (w 0x702029c0370bda 0x5ec0ba832d080a 0x15b44d78d251076 0x22fc3cb8c090212)) (q (w 0x9d42098449154a 0x14c237876714ae 0x1a0423886ff0146 0x123407d87550ec2) (w 0x2b400b8403028a 0x40401b85ed0056 0x51405680fb002a 0x28e2f78cd880a7)))))) (q (q (q (q (q (w 0x14e02980fd006d 0x2b61b58227088d 0x306c5c340fb8466 0x3f62d485ab001e) (w 0x14c21e841302d5 0x2a1407280bc80a7 0x40629d80c9092a 0x342a084c4491ae1)) (q (w 0x14ac615860f035a 0x12408085ab0bb2 0x2fb4080c5eb0b5a 0x5ae01b8145091a) (w 0xdc0b58a6d0029 0x3246dd810882d7 0x5ac53680150bd6 0x5ac5f08145006e))) (q (q (w 0xdc0b58a6d088a 0x5ae5dc899c8213 0x21b442a8ad30486 0x100c0a2848d0892) (w 0x42401b85ed0056 0xe842ae41a380a6 0x1bac18c85890966 0x1c0c6894b012a)) (q (w 0x2a2c127833f068a 0x264c0b087250e76 0x1d9c3b4898d147e 0xec22a856d024e) (w 0x1b7a003c403091a 0x1c42f8623136e 0x213442d87831aa2 0xdc2f6802b028a)))) (q (q (q (w 0x68c21b810900a6 0xb6c1de8604812b 0x197c3b385ef032a 0xac2018145091a) (w 0x25420d1c0370bda 0xdc0e581a30bde 0x25604a810900a6 0x1a0d1c037039a)) (q (w 0x21b445f879715a6 0xac0a280150892 0x17b40d1810900a6 0x5dc1924007806e) (w 0xffc4c98511065a 0x152c1d041a99262 0x2a241b180dd0dd2 0xc8a0bbc1ef02ee))) (q (q (w 0x5dc4ab82f319c6 0x19a40598427065a 0x100c24682dd0352 0x25412b810900a6) (w 0x193c37b80070346 0x1d9c52b89310eda 0xac0a284131022 0xf32029c0370bda)) (q (w 0x264c19683a10b1a 0x8741d586e507fe 0x1d9c52b893100a6 0x11c408181051686) (w 0x104c40887610d02 0xf041f38195091a 0x17b401584030aba 0x14e0a284e1006e))))) (q (q (q (q (w 0x296a084c6e30f1d 0xba20bbc3c10796 0x16e405982130cda 0xe941f3842714b6) (w 0x16e2059c48d02ee 0x2cc02981a985e6 0x95c4fd810902ee 0x295c2ae8455012a)) (q (w 0x1da439d87670dee 0x11c408181051686 0x104c40887610d02 0x6542018145091a) (w 0x15b401b85ed0056 0x2562f7803680a7 0x17ac06e405380a6 0x1da439d84dd0c72))) (q (q (w 0x17b401581a30076 0x14c0038145006e 0x20ea003c1a3002a 0x1a029c85517fe) (w 0x35c07a4007826a 0x26414040b382aa 0xe64241846e81bb 0xa146f8800e81eb)) (q (w 0x21043d4885a828b 0x17745e681a10576 0x110a0bbc007115e 0x14d450a85c101be) (w 0x4c419341a386ce 0x197c1ba4131863e 0x164c1ce81e8835b 0x13941bd41b38fda)))) (q (q (q (w 0x15b443e85ed10de 0x21f20dbc8690b5a 0x35d443e41b994f6 0x6e45ff88768377) (w 0xaf441982bb109a 0x64a0dcc1bb10f6 0x21344338cd31496 0x21ec2f1887c8327)) (q (w 0x70643580070377 0x72e43d861f10f9 0x17642998bff0dad 0x27f44268bcd1066) (w 0x6842f5887c839b 0x7042ec8bcd0a92 0x2b8a0d0c1cd06e2 0x21ec314887716de))) (q (q (w 0x21345e688330342 0x68609a887113fa 0x177414985e30325 0x176429f8877046e) (w 0x21345e6883302fa 0x64e0d0886913fa 0x21dc43a80c91465 0x21ec2f48192839b)) (q (w 0x21a429f887717fe 0x1764419884d0342 0x7320c9cbcd13fa 0x68641986290bca) (w 0x59a0dcc1b90bbd 0x2afc43b86230c5e 0x68443d8bdb17fe 0x59e41982570326))))))) (q (q (q (q (q (q (w 0x4d443881b70395 0x59c2a08a9310ee 0x59e0c981b90bae 0x133419b899310f5) (w 0x13dc5c9843108f2 0x15045f9887710e6 0x3040c981b90bae 0x49c43841a18382)) (q (w 0x21ec43e81710162 0x14fc08f887704de 0x68450f875d10e6 0x7040608d2710de) (w 0x64e0c981b90bae 0x59e0c981671099 0x1bfa0c9c5970b85 0xbe19f850b005e))) (q (q (w 0xa7441e814710dd 0xac4698293054e 0x68622d8898828f 0x6de2bd824d04fd) (w 0x29ca0dcc3050631 0x6c425341c18582 0xac15188d28397 0x5162a18144839b)) (q (w 0x1740e6c1cd10ad 0x232c01588d30342 0xac46988cb161a 0x684153883c8343) (w 0x10020d0c02b11a6 0x73401588d3028e 0x1b441e41478342 0x22ac01588d3054e)))) (q (q (q (w 0x51e0e681a1028e 0xf420d0c57704a9 0x1d4c4c681cd81ca 0xac46981cf8baa) (w 0x17ac46a8885028e 0xae46b85e30bde 0x51e1fc86270379 0x6f61f0858f0b5d)) (q (w 0x98a0e8ca971965 0x30464541138226 0x36c268867083ab 0x2da0f0c7090466) (w 0x7a60d787571322 0x2f8a04ec09d01b9 0x54405a40dd8546 0x224c169821104c6))) (q (q (w 0x104435183830cde 0x26fc20183c9081e 0x7ae3ad864f0ea6 0x1d440f584d70dfd) (w 0x3404888a683d7 0xe6403541ed88b6 0xdc47f406b873a 0x7c60ca888e83df)) (q (w 0x2a7c2ff82e510b1 0x2d41d180cc83ef 0xa546d48465013a 0x394609409d90a6) (w 0x3365368036816b 0x7ee2f985e918c9 0xac53780b50d65 0x2d604a81950bda))))) (q (q (q (q (w 0x1b4c42c80030d65 0x65405a875d040f 0x6d40588275012a 0x6d4314857e816b) (w 0x2d62f580b50096 0x106a105c5e30095 0xcec05288310d56 0x1d740d6876702a2)) (q (w 0xc840948a0d1862 0xbf416b847f1332 0x210c41f877f106e 0x299c07285410526) (w 0x188c53d804b0bba 0x92c13a84130c52 0x6542f6802b0162 0x281c00a40a5812a))) (q (q (w 0x65430187690e76 0x12c0648c65012a 0x1012094c04b08fe 0x28c42b282c906aa) (w 0x1c9439d86bf0332 0xf943b387690ec2 0xbf412580f30c06 0x10aa079c56305ae)) (q (w 0x2374079847900de 0xb5c09488db0f3a 0xac04a81950096 0x29406480b10bda) (w 0x1bc395857e80df 0x3fc164406f814a 0x1cbc35f87ed097a 0xb5c30187690ec2)))) (q (q (q (w 0x12c23f856305fa 0x1e3c44d88a10e56 0x3240378837113e 0xac058824b014a) (w 0x2d404a81950bda 0x17c4015406f8bd6 0x188c2f58176814b 0x39c23c81ef00de)) (q (w 0x12c2e982b502ce 0x30542ee40b18c52 0x4d404a81950162 0x18a402281351c76) (w 0x214c09081668163 0x1aac35a874d14de 0x22bc09989990ece 0x2c44568839003a))) (q (q (w 0x11409a8095032a 0x2c6314804b000e 0x65457889fb10b5 0x27ec67340b5812a) (w 0x152405a86cd0d56 0x210404a819519c6 0x48205ac0b111ce 0x370c05a8135008a)) (q (w 0x39e04a86cd0d56 0xb4c150828f1009 0x3ce4208095032a 0x39c079812110b5) (w 0x11409a88e7016a 0x2ee44f540b58162 0x65402580e789ee 0xac20480951a62)))))) (q (q (q (q (q (w 0x3ce09a88bd0bda 0x65452989fd040d 0x5207fc135012a 0x177c022853f13d6) (w 0xc42c82bb01ee 0x22b404a8195131a 0xfa090c135000e 0x331c022807d1646)) (q (w 0x4d404a80f70182 0x132c00a403f97be 0x5203ec1350a7e 0x22401b862301e6) (w 0x2f7c01f807d008a 0x3fc09086b30da6 0x1c4568517012a 0x2b1a03ec1350096))) (q (q (w 0x22f40b984a701b6 0xbec700851f174e 0x5e4202877d1862 0xaf43ce88591b2a) (w 0x1afc2f6802b179a 0x13dc4a0899f0ec2 0x295c4d7833b066e 0x2540ca89eb0ece)) (q (w 0x226c2b68e1711b2 0x4d400388ad17c2 0x36bc0b68015000a 0x12c00388ad057a) (w 0xfc3ae40f3826a 0x14cc616403f9b76 0x2540ca807711ba 0x1e9c00a4077907e)))) (q (q (q (w 0x1dc0b382b516ba 0x236401f88590542 0x20fc090807d0d96 0x12c00388ad01e6) (w 0xfe09a8095032a 0x654529861f0141 0x34c46ab4077812a 0xa8404a819505a6)) (q (w 0x18a400a813510b2 0x380409a883f007e 0x27f203bc03f00ee 0x1dc01b803f0c3e) (w 0xfa03bc135012a 0x5b201fc0770e56 0x82a03bc1350e56 0x178c0f7407d800e))) (q (q (w 0x3fe3108a2281e7 0x10dc6de4121812a 0x3832090c1350242 0x11fc07b80150ada) (w 0x4d404a85ed0056 0x2c9c0258007007e 0x36ec4fd853b008a 0x4d46528129806e)) (q (w 0x18446134133964e 0x4cc30d85dd087e 0x4a64fd8129055e 0x1c09480ff1151) (w 0x3fe09080950096 0x4862ac81db0aad 0x3fc094c0eb13f9 0x11dc23e847281ff))))) (q (q (q (q (w 0x2f342668b928267 0x5de0a884c082e7 0xd641378b230869 0x4d407b80950712) (w 0x66606082bb0bbe 0x4820d6c5ed0055 0x5cc0024121928a 0x1609a80f7008a)) (q (w 0x3194003837b1129 0x4a4022c0c90096 0x1407f801d0056 0x3de01f813d002a) (w 0x4f404a80eb142d 0x3fc07b8be113fa 0x1c075804a8253 0x662075c9fd0252))) (q (q (w 0x3ae07b80eb023e 0x113c4548daf0161 0x12c0028007112a 0xaec07586290976) (w 0x1e7a002c03f01fe 0x1d9c35a86130812 0x294c2f580e50c0a 0x17742a082930162)) (q (w 0x1404a8cd914f6 0xac23f8623180e 0x18a4025803f0bda 0x3346d7813500f2) (w 0x21445ff883680f3 0x187c0258053089e 0x1401f8a53002a 0x282058c49100f2)))) (q (q (q (w 0x25a066c135000a 0xcb401340b18162 0x20c46e78127074a 0x9e01f847f000a) (w 0x3a4247857504cd 0x14042818363031a 0x41401382450cbe 0x11c423781090206)) (q (w 0x295c204844f1686 0x1a043b4873b0ece 0x2540ca89990ec2 0x54029803f08fe) (w 0x4d400b800500f2 0x2c6442040278096 0x187c025802710b6 0x5404b85ed0056))) (q (q (w 0x6540588bdf14a6 0x9e03c8005012a 0x14e01f8e1719ed 0x138a058c0271812) (w 0x6f41a083e902ee 0x15b44c98897140a 0x295c27b851f13aa 0x191c38787370ece)) (q (w 0x12c00b847f0006 0x6542f6802b0c3e 0x1401f8135012a 0x2f340588c0904ea) (w 0x1e400a8037004e 0xfc0138c091ba2 0x36040254017800a 0x20e41508079012a))))))))) (q (q (q (q (q (q (q (q (w 0x22e42f1800510a6 0x25a013c8951812 0x5a058c72b0bc6 0xe1c48940e987a6) (w 0x5c09a8bdf0112 0xe5a075c0e90113 0x1afc340836d0366 0x5fc4a583c90e5e)) (q (w 0x1da43b0899302f2 0x11fc66d87230e6e 0x13dc6af81270ada 0xac1228003124e) (w 0x2144450878f0bda 0x3ac1598c0902da 0x9c058804b19b2 0xfc09a8095032a))) (q (q (w 0x3a2013c079000a 0x1772058c02706e2 0x36c48984a70216 0x3ae01b80e98566) (w 0x145c01383710162 0x1e400a4027802e 0x3de21e80168163 0xad404480770a91)) (q (w 0x1de03c80f717be 0x2f7c04480e90a91 0x22603b801700f2 0x82404585d70239) (w 0xda407080df1576 0x110407d861d06d6 0x22430d80fd087e 0x22ba03bc01700ee)))) (q (q (q (w 0x5c0138077087a 0x5c07b80ea804f 0x104c00b8135018a 0x1f40134017804e) (w 0x65400b8c090142 0x5e0028135012a 0x140ca8be10141 0x20e2013c095026a)) (q (w 0x11fc45988530ca2 0x1e4002803f000e 0x59c04a819505fa 0x17b4015820b002e) (w 0x106a03bcbe1004e 0x5443558613081e 0x1e943b380010132 0x25cc3d18a550642))) (q (q (w 0x1e42e98cd908fe 0x2540ca82fd1496 0x59c01f80051b4a 0x17b4015820b002e) (w 0x1dc01383dd0826 0x13940f7400197c2 0x65417e8822804f 0x5400b8167012a)) (q (w 0xca420d407780f2 0x10c44f3834f020a 0x2ac35586bf01aa 0x1e943b387610042) (w 0x17b4015847f12e6 0xc365846503de 0x292c2e9872b0096 0xbf42098001000a))))) (q (q (q (q (w 0xa5404a819505a6 0x1f601f801702ce 0x7bc2f181010095 0x42e9842f08f2) (w 0x158405e4089807e 0x7bc2f580c91086 0x1e42e986ad0e76 0x222045c03f0002)) (q (w 0x2d404582630156 0xa5403b80b100fa 0x292c0b3819505a6 0x40028095002e) (w 0x1466c805880ef 0x59c04a819505fa 0x9c02f4059802e 0xfc2e986cf0e76))) (q (q (w 0x48402f402780f2 0x32442e8d6f1656 0x1e442f8783007e 0x179404a8195000a) (w 0x276408a85e70056 0x8dc02c804b004e 0xbf401f8da51062 0x5c0b38095032a)) (q (w 0x4428807910be 0x1dc42d8e17000a 0x1bc0664027800a 0x59c01380010a2e) (w 0x17e04a8195002e 0x1bc02f872b1a0d 0x1e409a80270a2e 0x9e000801702ce)))) (q (q (q (w 0x1e401f85e30089 0x17b401580270002 0x385c00a80970bd6 0x401f882f00f2) (w 0x2c5c04e4045804e 0xa543d286b50c9e 0x331442987670eda 0x33e40038cd917f6)) (q (w 0x1401f81350096 0x7400b8167086e 0x65401380450a2e 0x15fc395801d812a) (w 0x403c8037003a 0x82a000c0450a2e 0x2540ca86cb0006 0x25c427e80ca803b))) (q (q (w 0x2e0c23f8cdb1862 0x8c420485e30096 0x20ec0c1877f046a 0x7458b874b063e) (w 0xbf40158a4b05a6 0x5401f81671b4a 0x65400b81350bda 0x1e40028001012a)) (q (w 0x20c402c820a803b 0x540b38da5003a 0x25c03c8005002e 0xfc5f08d6a802b) (w 0x140008855002a 0x1d9c4b9820a803b 0x17b4015801d05a6 0x2540ca85d303de)))))) (q (q (q (q (q (w 0x385c00a4027807e 0x227428c89d0806f 0x113c32f82bd1526 0x5400280951496) (w 0xfe00b803f0e4a 0x197c28d8a9300a5 0x5452582bd007e 0xac20480050002)) (q (w 0x2b2c2e981ef0bda 0x7414a80270d6a 0x65400b816705fa 0x22fa002c037012a) (w 0x22a470b8a9300de 0xaf42f1804b000e 0x59c2e981ef000a 0x600a8001002e))) (q (q (w 0x7ba002c24b1765 0x29fc59140078baa 0xee40ea80751876 0x166c3bd4015921a) (w 0xee40a284aa802f 0x13cc27683950246 0x17b41fc84c70166 0x7602185430562)) (q (w 0x1bd40a185a3001d 0xde0008cf2804f 0x11ba01fc0e503ed 0x102423d88fd1592) (w 0x42f6802b118a 0x231452e88a2808b 0x150c6f6404b8002 0x5600a8b9280a7)))) (q (q (q (w 0x1661e88a9f110d 0x106a02fc3fd1551 0xf24351821102a2 0x100c121802d02f2) (w 0x4b404f402d8822 0x17462c406f807a 0x4dc08340758002 0x240a03bc46f08ea)) (q (w 0x17ac0f740798002 0x22600088e880fb 0x22d2045c00110c1 0x446240958002) (w 0x26600088a2812f 0x18c204ec00111f9 0x447b409f8002 0x2c600088788143))) (q (q (w 0x1eb205ac00111e1 0x446f40bd8002 0x3260008846818b 0xafa065c001154d) (w 0x414f40cd8002 0x37e0008c2e81ab 0x3442070c0011905 0x46a140e98002)) (q (w 0x3de0008dd881d7 0xfda07dc0011539 0x400c40fd8002 0x3fe0008b1e8033) (w 0xfb201ac0010069 0x404641018002 0x41e000823e811b 0x1202084c00107d5))))) (q (q (q (q (w 0x423d410b8002 0x476000840c822b 0xa32000c0011bd5 0x27208fc0db0562) (w 0x4ea090c8630546 0x135416284b70872 0xc6c18e81df0cbe 0x1d9c3b683c3041e)) (q (w 0x147462a8a8909b2 0x217c6f38ab5150e 0x72093c85d09fe 0x762a18df10c4e) (w 0x9d44f78851024e 0x17bc427885d036a 0x3b41e8412790ca 0x33640938723131a))) (q (q (w 0x26c43285ef109e 0x345c56780010056 0x333204dc8550242 0x7462640ed8bda) (w 0x404d88650f5e 0x26e0768855159e 0x3b642c845110a9 0x407683fd16b1)) (q (w 0x47a076c859159e 0x49e25381b1034e 0x2b3c00080ed0136 0x74c1208a828137) (w 0x38d2094c1ab06e6 0x14f460581290f22 0x2e8c092811e825b 0x3b615180ec824b)))) (q (q (q (w 0x4a6021853d0251 0x4b209ac0db1815 0x10c05981ab0086 0x4de66681ee825b) (w 0x7c209dcc6b0169 0x355405a413d9a36 0x516636809c8287 0x2720b3cd170111)) (q (w 0x17ac07e416d95de 0x5ce6a680b081fb 0x1e205cc0b90141 0xac409a407580ea) (w 0x5de29e8672826b 0x2a6205dc0bb0389 0x14f41c2417f8b3a 0x4ae29a812a8307))) (q (q (w 0x2720cacc6103dd 0x8c20e419998e6 0x6f60128432834f 0x1e207ac40301e9) (w 0x377c04e405f80be 0x74e7018094838b 0x14200cc2b70031 0x125c015404d809a)) (q (w 0x76e25c802a80a3 0xaa0efc4bf0055 0x1184255402b8932 0x81e23085f683ef) (w 0x13203bc5cf00ed 0x8a4384404d809e 0x293c0074209810e 0x6bc510420b8362))))))) (q (q (q (q (q (q (w 0x84e1228d76841f 0x36c489814b094d 0x3fc20489108297 0x86604b80b103e2) (w 0x242c058829b0191 0x88666c8c788437 0x89e2018bb90ea9 0x8a627f805b1889)) (q (w 0x218c04d8cd90d35 0x17bc2f1885d0116 0x28c2ff409b8bd6 0x28e2ea8753131a) (w 0x3641418c0f08b9 0x178c43140d9818e 0x17bc11088628457 0x1d4c4c685ad0bc6))) (q (q (w 0x58e09a81628443 0x45678a8302ee 0x5de04d808b0526 0x5dc2ea85eb0441) (w 0x40e741778116 0x22c2f1801710c6 0x217c2f7884f0bd6 0x8aa00bc09b02ee)) (q (w 0x2c143a9898d039a 0x17bc42785eb0116 0x5fc6334017802e 0x2b20bbcc6501ca) (w 0x2b611985a90c36 0x178c2f5855f02ed 0x17ac07b82330c22 0x51c66041778bc6)))) (q (q (q (w 0x2c0a0bfc8c71832 0x5fc67f41cf8c4e 0x3dc63280e5118e 0x5c2f585e302ee) (w 0x5dc056870882ef 0x121416740ad802e 0x3462f180d082ef 0x3de0f785e301ed)) (q (w 0x384150877b0191 0xf2413340e18116 0x886224809682ff 0x7a2115c4550131) (w 0x82404380db062e 0x7c20f4c2ad0e12 0x74422042318bde 0x42608484a683a3))) (q (q (w 0x38e10280e301dd 0xdba077c4ff1af9 0x7da119c39307b6 0x101a030c06500c2) (w 0x6b40f7406584ca 0x6c42e08d0a847f 0x2920d2c52b034a 0x12143734241890a)) (q (w 0x6e618181b884bf 0x2402132c4b30631 0x1a32135c7f1124a 0x81403d4271871e) (w 0x304149826f04da 0x9b6153884a80f7 0x1f72139c4a31725 0x32b4079427d866e))))) (q (q (q (q (w 0x9fe2f18b93093a 0x2f9c364892b000d 0xd240068cb312ce 0x2e4c25281870862) (w 0x107c5b281d517ee 0x3cc03d85f90182 0x2203dc5e304fe 0x54a004c07b04e6)) (q (w 0x17a40558865026e 0x1ee0f78b650012 0x1ea079c2b10251 0x32b40f7407b8bc6) (w 0x1ec065412980f6 0xac61081ea8197 0x238c3da80cb085e 0x41c2d68c5b036a))) (q (q (w 0x7bc4de817901ba 0x1d4c4df82630156 0x224c169807b000e 0x24568813710ca) (w 0x280a003c1290bd2 0x178c00340098ade 0xae0bc81b2800f 0x1ee12282d90225)) (q (w 0x32e0038d3703dd 0x37621d80410351 0x372083c5f31101 0x1a1c71240dd8dde) (w 0x317c28e894b0302 0x26e439d8727009a 0x4743a9875902ba 0x7bc2ea87170152)))) (q (q (q (w 0xed447a84f90ac2 0x21f2026c8ed11f6 0x44e136829d0176 0x248a039c00700e5) (w 0x10208ecdd50362 0xd9c08e412982b2 0x5d40948a5e823b 0xd143ac87510e76)) (q (w 0x2a42ea8717067e 0x23d427c85610f6a 0x474425826d11f6 0x136c2c383b50b16) (w 0x47647d88f506e2 0xe2c62f853d1095 0xcdc3ac83df0e76 0x2a402685d50afa))) (q (q (w 0x23ec47a843706e2 0x24f2026c2570226 0xb4c05487170052 0x1345688865026e) (w 0x224c2b084f9023a 0x7bc47a88b911f6 0x32c00385e900e6 0x5940ce40298bca)) (q (w 0x1ce0938ace809b 0x2a615081270191 0x32e5d1830b0395 0x772089c0070ec5) (w 0x1314647411d85ee 0x229c29a8367136a 0x2444063818f08b2 0x100c14e84f9000a)))))) (q (q (q (q (q (w 0x22e443e88f51126 0x44c014800717aa 0x472002c5e919a6 0x641ca8351129e) (w 0x150c009804306be 0x18b422c88a707f2 0x47600388b90052 0x23b420180ef1096)) (q (w 0x22e443e88f51126 0x1c2f4800517aa 0x160f785e50226 0x3be14989df159d) (w 0x44e38482ad0295 0x229a094cdf90ba9 0x113422c88c90346 0x1c45c80050052))) (q (q (w 0x121c1988b888053 0xcfc0de8363080a 0x25ec20b8010826f 0x44c432811d1096) (w 0x113446485e91126 0x22e4002802911da 0x1a9c50e4005800e 0x140f740118e2a)) (q (w 0x8c2e68782800b 0x32010c0250042 0x1c63840238232 0x3812002c1ef000a) (w 0xa7465b40079366 0x162f18004804b 0x372014c02f05d1 0xc9411a82d50262)))) (q (q (q (w 0x992017c33f037a 0xfe402940dd8962 0xd9c06c84428227 0x4662018ab281b3) (w 0x219a008c6ff0021 0x4e4043411d8f2a 0x37409941318412 0x10440c6836d00d6)) (q (w 0x13e4008406b881e 0x8c2008c40302fa 0x76c49140dd9a66 0x215461088508267) (w 0x110209cc44d08b2 0x90c12f814b83b6 0x4d411188690072 0x13e440488370a6e))) (q (q (w 0x3084452813b01ca 0x1409c84591a76 0x14dc2d381a48073 0x6f40a6413b8b2e) (w 0x124c5f58307043a 0x26344df814905d6 0x5f457687531372 0x4ec452878f106e)) (q (w 0xa8c22c8d3b1842 0xe600280390272 0xbb400181071161 0xa8c083c5d50ea6) (w 0xe43c98853116e 0x13b201cc00509b6 0x16fc26382030942 0x14d41fc80690b8e))))) (q (q (q (q (w 0x4e6313859b0bd6 0x23a0a6c0051a71 0x21a422082fb0d66 0x1e0426186f50006) (w 0x53422c8aad027a 0x4e400b859b0bde 0xbec04741538072 0x130c37a886b0882)) (q (w 0x114c35988a90f02 0x225445b88810006 0x17bc2cd813902a6 0xe60028039002e) (w 0x121409f408f83de 0x4fe06d80c90296 0x7c407d82db0c0d 0x4e424280f701fe))) (q (q (w 0x23c0d685eb0bde 0xe404e808b012a 0x140a24039800a 0x52e0028900811f) (w 0x6f40658ba90a25 0x1b04121824910fa 0x124c449821d0766 0xc0a48d2505d6)) (q (w 0x17543a989b9131a 0xa8c47684f70f6a 0xe44328d3b0296 0x48600281208197) (w 0xee4424804300cd 0x48c12281f70022 0x17bc4e984f31122 0x23cc090808f0986)))) (q (q (q (w 0x6b431385eb002e 0x4600283f90196 0x39400b82a31475 0x8b400740678bd6) (w 0x12140334027804e 0x460658011035a 0x2e6c16d84250425 0x17bc0008a4b027a)) (q (w 0x5340728aad0f02 0x6b420180170022 0xe406585eb14ce 0x19e15188528023) (w 0x22dc3c984db020d 0x444298067000a 0x19e1f880528023 0x26c2065c2450461))) (q (q (w 0x108c12e825b13ae 0x3da083c005013a 0x48e12281f10be6 0x12140e041498116) (w 0x143c38e86f9084e 0x25404e81070292 0x7c42e7808909ee 0x41e002808b048a)) (q (w 0x2f6c064854300cd 0x1c04091845f086e 0x41c19b833f064a 0x25404e80bd09b6) (w 0x92412383f906e2 0xe400880050116 0x89c052803680cf 0x13dc04a809d01d2)))))))) (q (q (q (q (q (q (w 0x19c01c80110112 0x10840b54037800a 0x22c04e8037082e 0xe404484f7012a) (w 0xde00280670022 0x19e211841902d5 0x2d5435384150dfd 0x274074806704c6)) (q (w 0x4fa033c0050116 0x19c12180b1024e 0xdc04c844b012e 0x254045809d017a) (w 0x4401c808909ee 0x740f74037800a 0x4404582a10192 0xe600280370002))) (q (q (w 0x26422580a9012d 0x25401b80010072 0x6b2008c0110116 0x238417288e30036) (w 0x140088b2908ae 0x17ac23f82148037 0x22dc45c81ad006f 0x14008801b115a)) (q (w 0x7bc008c01101da 0x6b4065825e8037 0x1f407b80ff0036 0x4404e808b012a) (w 0x4d463f4011800a 0x113411d88548037 0x4442f8a49090a 0x6a01cc00510c6)))) (q (q (q (w 0xa4c0008acf025a 0x20d4099401b8072 0x310422688c31c26 0xa8c2ea8753131a) (w 0x4400d814b0073 0x51408788a48037 0x5c01c800508b2 0x23ea00dc0110036)) (q (w 0xe6432814b1882 0x23ac27b8bf901a5 0x20d400281ad0806 0xa8c2ea8753131a) (w 0x6c01c81ad002e 0x3104459401b8022 0x6c01cc853116e 0x66400dc0050022))) (q (q (w 0x29246274067800a 0x6b46374107890a 0x6c03380ed020e 0x1400880390022) (w 0x37201cc1ef0037 0x100c033c5eb01fe 0x6b424285fd0ec2 0x2842b680950072)) (q (w 0x6c04e808b0022 0x14d42df4011800a 0x14d4112401b87f2 0x7c0cf403987f2) (w 0x23d413d8784803f 0x17543a989b91a3a 0x219400289011096 0x1754176875281bb))))) (q (q (q (q (w 0x2404008841309b6 0x219407e88f50f6a 0x7b447140fd800a 0x37606e88fb01fa) (w 0x3207ec0051bc5 0x310448041079842 0x376002886501ba 0x9146998d3d0109)) (q (w 0x1d4400884131122 0x19bc00b88490baa 0x7142b4856b04f2 0x1ec42f588f31a06) (w 0x2cc2042c5ef000a 0x212404280d305b2 0x21600280dd002e 0xc44c280811285))) (q (q (w 0x142cd88c70dea 0x20420481288103 0x340c0d685ef1122 0x1862040c0050bd6) (w 0xb4463887b0356 0x34cc1698afb0812 0x6d43d881ad048a 0x17ac479856b1b6a)) (q (w 0x1d4c4df875111f2 0x142ea875b0c9e 0x14470800501a6 0x99c03d8210805b) (w 0xd6c452834105a6 0x10241e488c70d46 0x166c3d881ad1a66 0x34c00281b511f2)))) (q (q (q (w 0x143c28886d102f2 0x1d6c4dc89bf0c9e 0x23cc2ea87530ea2 0xb6002802d0bd6) (w 0x1ee3a88d3301a5 0x36d429b80810059 0x23e42f58d03010a 0xb600280dd002e)) (q (w 0x2062f585ef1115 0x39454f85ef1971 0x202091c1ad0bd6 0xc010808185da) (w 0x17543a989b9137e 0x4426d80170826 0x48a093c02d01ba 0x3742ea8753131a))) (q (q (w 0x38b2016c127005a 0x1400b8849144a 0x1ee002807a8247 0x2bc659852502dd) (w 0x101416c82cd03b2 0x99c0698369035a 0x43c21f88a50012 0xf2446384c3130a)) (q (w 0x1ec2e78409081e 0x1444368817102f2 0x26e40d68d0311e6 0x17ac00287530d42) (w 0x37400b812301a2 0x26e44df80210b5a 0x2601685d50ea6 0x378a057c00502d9)))))) (q (q (q (w 0x238404280af0e7a 0x2600280dd0012 0x24001803b0101 0x26e44c689bf0042) (w 0x104c01685d50ea6 0x37400b81ad0022 0x861e486a28013 0x15e42ff81f30a21)) (q (w 0xc3c2826a805b 0x17543a9898d10ca 0xeba040c0050296 0x34ac0bc811b02fe) (w 0x292412c899f0bfe 0x263417589b90ada 0x21627b85d50ea6 0x1d4c17685eb11c9))) (q (q (w 0x104c47587a10baa 0x2c12068c00509b6 0x37627b801700f6 0x5a4202854f0599) (w 0x15a42b589d10d7e 0xb4c1a387230d4e 0x22441a9854d0e9a 0x231c26185ef087e)) (w 0x3742e78409081e 0x13dc00b81ad1092 0x142f588f30f62 0x1bb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12215287865),(1,229256563482677),(2,253),(3,1896138602653859961),(4,127005673594936),(5,968378385838825631),(6,15034138745),(7,13825851550),(8,1736884),(9,1085491218744918185),(10,14295670953),(11,17114234932),(12,574472188238824595774655340713),(13,77380144857966264375320777),(14,77078319244936978246328489),(15,49187399526128531896209837796287168553),(16,1373647919697379332),(17,1040454673453473913),(18,1008922876978339897),(19,5192928280801351680883021185663134),(20,68623119490258335372828330798369456132),(21,151404599881235030769198111992803726821815731202765593471804022788),(22,1711563579859943469),(23,2256072898905774559765602913131959806272142362053611503620),(24,127008694264015),(25,140203236450487),(26,117661972774970),(27,9408402494072256421944),(28,596759038729724020950652248232),(29,1711436585461620827),(30,959373385405841557),(31,14020579461489446854747),(32,12396644407632502292552),(34,104581492371173281245364298),(35,14943574136288721600516),(36,140203236450478),(37,117661972889720),(38,10846928737761728200743),(40,123709890928730),(41,72846267097939997462438057),(42,1067474619869798548),(43,1711436585125765173),(44,14020534404598761095259),(45,1441184869865873447),(46,1008923428009713833),(47,1008922877045842041),(48,1135028616360730715),(49,138552223965370),(50,1022656044101626319253721800708),(51,1860126841890291765),(52,9445818460257040015535),(53,3858174576317575318835701598245988517380587524),(54,123709353795753),(55,959376684813295778),(56,222656339492894),(57,8302003207706577412153),(58,123159665090729),(59,856739739850376759401481920540),(60,15034138836),(61,13909993517658279657525),(62,1925240),(64,139650057314360),(65,77380661380303428932550838),(66,2535600816101920730804137826361348),(67,118209782390950),(68,15436021862),(69,12080578612),(70,102266796179507),(71,14363033724),(72,127008023060649),(73,1013427027637010588),(74,14228062292),(75,14362280022),(76,13422755912),(77,140203169054772),(78,16912449656),(79,141304291885280),(80,16107110512),(81,9408650194252395806776),(82,1925210),(83,1135030265627770953),(84,8302003207702550356021),(86,1148544910854299700),(87,15034138748),(88,12214796342),(89,1013411083510341768),(90,15704457322),(91,106664775925909),(92,131953610063929),(93,1013428125940752553),(94,983045),(95,14362312790),(97,123709353795741),(98,15033368672),(100,11275272232),(101,140195786039347),(102,7859159752197920850084),(103,1013427027637084332),(104,631418941572165947793326145589),(105,140204644991034),(106,9298194943330705801340),(108,767599901901300349525719179314),(110,5172571586330795858248707915702328),(111,114857251103395487124193400),(112,8892402627244991643705),(113,8301994212053269061797),(114,15704498285),(115,4612194981815633010738),(116,98964436090941),(117,11438017253677828890665),(118,123157382897721),(119,8892371075659320991801),(121,1080990917652308137),(122,12765628835850292469837),(123,15704457325),(124,589330793994064302261084176552),(125,116561655300165),(126,109959485268065),(127,15704457315),(128,36270652577777240387076114),(131,1085494518823329913),(132,1148536114761769080),(133,15237848374478392541266),(134,9408807862025024102569),(135,1148544913673740489),(136,4612231016108666576900),(137,72846267147482891898396841),(138,123159664590943),(139,77380144848953015792959657),(140,117661971996755),(142,102266795671609),(143,118209782292646),(144,12080611385),(146,1004420928229531817),(149,1085494517682479240),(151,77380144799411771429953708),(152,8486470648443740422309),(153,1040455223410761818),(154,127008022913193),(155,3858152796584435672251392558029353611125997572),(156,1148550411634614473),(157,8892389116449130209449),(158,116561655840826),(161,128655075131449),(163,9408924972110761762984),(165,2080892),(167,208919759659100),(171,1013431976714698909),(177,69822845604632017857617972),(179,126455917625401),(185,117661972742198),(187,4612231004015783534648),(192,10773132750418941878306),(193,9408879919618994905257),(196,8892375605648637223070),(197,94569275629730),(198,1769950939722170372),(201,72846488553457669969150128),(202,25235013800),(203,1148544912062865577),(208,14499703851815465615364),(211,22971509232241996432949276),(214,2089050),(219,107605835413450544845873187),(220,215509514051639),(221,12214829110),(223,4612194979067458134084),(224,1531994),(230,208922913775675),(231,9408924975959052370094),(232,122060220735650),(233,206722414592084),(235,72846340749793457857699976),(239,123710024704090),(240,1148536115969843381),(242,788225053687054499),(244,76775312909667193155133608),(247,2080888),(248,12483231802),(250,127558852731081),(252,1914088669464338473),(253,16107659373),(254,65139311478969251879728871630248149038),(259,1144052859522203739),(261,1013428127148654750),(263,1044962119492493475),(266,1053911040402358328),(267,14020534418896506036332),(268,4746613741813070789366387751452710),(269,12215189561),(270,1747438439814627332),(271,127558852419759),(272,117655798030421),(276,108210667253658274253701167),(277,109959216635989),(278,9445818463005819003055),(280,17113743418),(281,72241878047169870420320392),(284,11216124826914795126824),(287,983130),(288,129201005633621),(298,1769956437951479812),(303,4612172461069321281586),(307,1783467236833591300),(308,227054654545955),(310,139649252007993),(312,1328598176239861764),(315,27918278712),(316,1805985234970443780),(318,195726291075179),(322,70125556782979528468537500),(325,7018520887577743580537522093613122),(328,123709488029855),(357,1071984270166761667),(359,563016480049291320),(368,14021128846213328314451),(372,217708537167902),(374,126035128862781461175377924),(395,1144036913717919918),(412,995364245246672952),(417,1603340848153141321),(423,112163609419970),(430,12027664488512367419458),(438,225330175238654026754770034692),(446,140202162593966),(448,1711436583045472316),(461,8301908620568121475208),(463,70126220762172394527023240),(468,940872212773681076105990701060),(471,237712598388891330330898038788),(475,633898146676441619514552549552),(484,1787979085415464964),(486,562164749229097570219685738814962668101636),(488,208915598770235),(490,1044957722989633672),(491,123709890928812),(497,77380661380295731948413097),(509,1144052858851328093),(514,225328059175747842285173432324),(527,117110606323893),(586,208922913775708),(592,1067481769648562348),(595,14899929271),(611,140202833862830),(612,427409774362777320231329489211355457404932),(615,1013420429225042077),(628,1085495069049020623),(686,37782916796577929981739082),(704,132507057873052),(713,13355929156956256428111),(719,132507192058014),(741,114856808138283408859815994),(798,1085498367583903945),(804,527421698712905554112838803506),(807,3547457),(809,3252489),(815,231453774987314),(832,3383643),(836,1135024216569479349),(848,3416379),(850,3416411),(852,68010010358603125854814358),(858,3449143),(860,4612172463818503004233),(863,3383611),(864,229254751731762),(872,195720250826797),(886,886442146041676781092074217570),(890,9408924975959052574910),(902,963872587053187123),(904,3514721),(907,544994935116857380),(914,3449191),(915,3481959),(918,3416427),(919,3481963),(925,3481969),(931,1085496718316200105),(945,139652339761273),(960,140202833797303),(1001,13209012797537443446854),(1006,195720318378052),(1010,1603407919570575428),(1014,13355951675504417628234),(1036,4612172439626495483952),(1092,12483264570),(1157,100066833408057),(1158,14295793845),(1161,14430027959),(1163,544989436484976690),(1170,208915598770229),(1171,208915598811189),(1172,3383607),(1176,23891640325),(1177,1612350796187099174),(1189,13578415989046484197455),(1190,1630365194897940522),(1194,1035941177416278213),(1195,195720318345252),(1207,195719982514212),(1218,140202833797270),(1219,9445818456959444656288),(1222,3416445),(1225,563012082405703748),(1227,3481897),(1231,1603350194404778020),(1234,25569468472),(1239,195720318345284),(1241,3449209),(1244,3416421),(1246,1387175209643450404),(1247,3416373),(1255,196819494158374),(1257,9445818456959444811977),(1261,1396149973036736534),(1264,23892639749),(1266,12765583798754507153434),(1269,208915598811195),(1275,195720251088973),(1285,1396148323836420118),(1287,563009334230417468),(1289,486442641329111076),(1307,1071984270166532259),(1309,563016481123303480),(1323,3449189),(1325,4612194985665668808784),(1327,1657386792527724585),(1329,1657386792527724589),(1331,15705358435),(1336,1053944575775555645),(1349,1914091971288031279),(1350,1135009372893061174),(1351,954865383704813626),(1354,6789163017631221293095),(1357,14228611156),(1359,1711436585126076507),(1364,123159531028601),(1366,117661972889721),(1368,108208159095515022501929030),(1373,77077544364569200577241246),(1381,11437260581316170539046),(1383,98967321780281),(1386,207264854720562),(1387,126458065084500),(1403,118210252177591),(1407,127008023060663),(1415,1085496718383702214),(1430,1603350193733214249),(1443,71939609590686176354230430),(1456,1080981572541161584),(1461,1603343596932210761),(1464,963886879765110841),(1466,8302030245798358851778),(1480,1085496718383702182),(1481,14765695157),(1485,486442641329258546),(1486,8523364148137306939589),(1487,15532644931812305838116),(1494,1896069325300359218),(1495,209464213651524),(1498,208915598639149),(1500,209463542431794),(1506,195721459228708),(1516,9298154425777735000245),(1518,208915598581789),(1528,1878102211830980715),(1530,104465886994601),(1542,72846562344937562890952873),(1544,123709353722004),(1547,4612194985665668538409),(1552,132506655056073),(1557,1071984270166909123),(1560,563009331009085466),(1571,1612347497383321641),(1574,900818889641484340),(1578,1612349146919657510),(1579,13135216819544397938756),(1586,138554573144173),(1592,139653010849913),(1610,77379554490085115948474562),(1615,25233924151),(1617,1053959974776938602),(1631,114856808138313647308800092),(1635,117110270763172),(1641,139650460467263),(1642,13577366650333441122352),(1646,963886880973070394),(1647,9298240000219713241181),(1648,1715930288813129778),(1650,170982447480891),(1653,1035945576267456614),(1654,8855491066420986871864),(1661,954873084380127286),(1665,138554169589859),(1668,111230473644515311555035244),(1670,7822239234750920949799),(1682,1603350193397997645),(1689,1860040527677186101),(1691,139652205445241),(1693,139652339015765),(1696,14295670877),(1700,1711499812279394396),(1703,963880283903303738),(1711,563012082740985903),(1726,3800470677031586553897),(1727,4612194979066853892146),(1734,1612347497383387183),(1738,1603343596663513133),(1753,93701049016916508178088039),(1754,1148550411634155683),(1778,104465887043743),(1789,14020480361403232649300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476017 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x171c263823d025d 0x150c02183e30466 0x231c22988a507f2 0x45a08dc0050c4e) (w 0x8f43ee834f0abe 0x304424d83370666 0x98c055842f0862 0x47a055c9b9137e)) (q (w 0x282c4e7887b031e 0xb4c05586b30e46 0x31c4488353048a 0x130c4c285ef087e) (w 0x34447980dd0236 0x17ac0088009002e 0x2ae00280810c4e 0x17ac05580e50145))) (q (q (w 0x21444640a38102 0xe4dc800313c2 0x6b4463840900f5 0x2ae00285d509ee) (w 0x10fc1a985eb1561 0x1d6439380ab0986 0x5c06880a30baa 0x1400880090102)) (q (w 0x2ac2f780028157 0x34405185d50ea6 0x104c26d8081002e 0x236a001c0090022) (w 0x26340728a9f05da 0x164c2b482668147 0x8a40bc806b0792 0x26fc06982d3137a)))) (q (q (q (w 0x1d64393872d0d4a 0x23cc368875b0c9e 0x17ac03d87531372 0x140d685d509ee) (w 0x5e4010823880d7 0x8a4130832702fa 0x173c03582e302a2 0x2384479807b0da2)) (q (w 0x1c9c32789e10146 0x1d643ad89b9137e 0x4420985d50ea6 0x5c0d680030012) (w 0x2042f585ad09ee 0x17bc65f4021800a 0x1d4c4c6847f0076 0x237201dc1ad0baa))) (q (q (w 0x44209803b010a 0x26e44f08081002e 0xc01085d50ea6 0x116c015403b8012) (w 0x315c4798a8b0e2e 0x1cb435284f718ca 0x36544f087590e76 0x17543a989b911f2)) (q (w 0xec47085eb000a 0x2400884130042 0x20400b81ad0006 0xdc46c4021800a) (w 0x2040d6802111d6 0xe00280090006 0x2122004c5790341 0x142c24021800a))))) (q (q (q (q (w 0xde00288a48057 0x23aa01dc00511c1 0x1447c406b800a 0x20600288b680f7) (w 0x27a042c0050139 0x14479409d800a 0x18e0028062813f 0x37a051c00501a9)) (q (w 0x1462b40ab800a 0x34e0028cde81a3 0x36ca06ac00517b1 0x1468440dd800a) (w 0x45e0028d0281bf 0x1a2208dc0051519 0x141fd411f800a 0x29e00280a68247))) (q (q (w 0x81a022c0050089 0x1400e4127800a 0x160028060803b 0x1922030c00303dd) (w 0x4a62f781f105b6 0xcdc042808b0196 0x295c2f580f70a1e 0x17ac07f84950ece)) (q (w 0x1840d6847f0022 0x4b600180c5010a 0x143c19b81290109 0xf540ab41298116) (w 0x150c0218053050a 0x295c094405387f2 0x3dc07f80cb0022 0xc03085eb0116)))) (q (q (q (w 0x1d9c02b82308253 0x3dc04580850252 0x15e00180610bd6 0x15a030c30d0015) (w 0x494064412981da 0x129c48983d90542 0x4a404580570002 0x4940398000824b)) (q (w 0x2a4045407380ae 0x15c000812500e6 0x2a609481ee80e7 0x14a092c2a300ad) (w 0x44c2a18285093e 0x2a40008011189a 0x2b3c092807310aa 0x25a008c1ef00ae))) (q (q (w 0x3243b38109175a 0x484150803f0196 0x15c0008a6701da 0x4400b85eb035a) (w 0x34cc3b08924807f 0x13fc3c080970812 0x59c05a80f703e2 0x17bc01f81210546)) (q (w 0x440d685eb002e 0x3bc008c0570002 0x7ba00bc0570002 0x4400b80e10b36) (w 0x172c443401180ae 0x17f424288ac802f 0x114c05f403f953e 0x7bc092886480a7)))))) (q (q (q (q (q (w 0x1cc092809a80e7 0x1cc3c0812c8153 0xa8408480c881c3 0x2a4039809b01c2) (w 0x3b62f5807281c3 0x32c2f78ce10155 0x22404d8011016a 0x2a407080970812)) (q (w 0x2ae0768073035a 0x103c4a5818d0371 0x1cec4ed81790822 0x1ad43928b9f0cbe) (w 0x249c06387670ed2 0x4b44c284f70ada 0x3a405e8001035a 0x22400880a1010a))) (q (q (w 0x2ac05480b10486 0x35fa063c0730136 0x31c04b840909ee 0x440508085035a) (w 0x2a405882430112 0x26e039809b0156 0x456780f302c5 0x26c00881250006)) (q (w 0x25c20480668007 0x21405089270ec2 0xa840648001026a 0x22c02b8073035a) (w 0x6008809b0006 0x4c4663400384ae 0x350416740118002 0x52c44980578002)))) (q (q (q (w 0x224c09182ce80cf 0x115c040407380ce 0x19c039803b0117 0x874170806480e7) (w 0x26bc16f83af067e 0xb43a88a3b0bfe 0x1d4c4dc84f7131a 0x349451d84850baa)) (q (w 0x13dc2ea87531372 0xb3c12080e48137 0x22e43da88930136 0x1cc26d806711da) (w 0x1445c940678296 0x22041a1887e80a3 0x26340e6888680e7 0x175451d875308fe))) (q (q (w 0x26e03381ad01ca 0x2a600083391725 0x2ae0008bf11115 0x19c2f580e50151) (w 0x107c1028c108153 0x31e00080c1198e 0x304437680550459 0x3043138b9306fa)) (q (w 0x255202ac00107f2 0x130c486843f0106 0x32e00080c70c4e 0x39415683d10155) (w 0x38600080ab931a 0x142508155004d 0x6b41fc89d3130e 0x1626186270bd6))))) (q (q (q (q (w 0x9e4c683d10279 0x189c26180830009 0x1c341e88a8e800b 0x9c00281190d82) (w 0x3940d6898d01c2 0x19c2f5809b14ce 0x22a002c2770152 0x3f4000803b00ba)) (q (w 0x2013c0050076 0x29c01b408383c2 0x28c05780110106 0x9e013800500ce) (w 0x75c263812f1929 0x10c1f183950666 0x189c1fc85430026 0x20204dc001056e))) (q (q (w 0x2fc06580a788b2 0x19c04d803708a6 0x23a070c027000a 0x32a074c0c70f02) (w 0x1c9c04080bf00aa 0x35f435b84030812 0x6b407481bb01ba 0x17ac04f84ff1112)) (q (w 0x384010802700ce 0x2372002c00500d6 0x352400b847f13d6 0x6b42ea8753131a) (w 0x2ba00bc00500ce 0x402e80a30106 0x19c07e803b0116 0x200bc0170076)))) (q (q (q (w 0x15623c80279726 0x22ca045cd411a91 0x3524242888113d6 0x6b42ea8753131a) (w 0x16054800500ce 0x27e000806d0145 0x2042ea840315a9 0x20c0dd824b013e)) (q (w 0x140358889035a 0x2dd2051c01700ce 0x24345c9843f0666 0xdc05380010986) (w 0x19c00b80050146 0x25bc19b80e280cf 0x1d4c0b880631372 0x27c2ea8cc7083e))) (q (q (w 0x400b800500d6 0x160028067011e 0x2c3c10a4017820e 0x13bc05b847906c2) (w 0x379406b831701e2 0x624107807f02aa 0x5c1fc8535055a 0x22e2031c001000a)) (q (w 0x1b40004067890a 0x167c606800e80d7 0x40368016813f 0x406185808147) (w 0x8040ff80cc814f 0x14d40538193019e 0x2053c00107f2 0x26cc0ca405180a2))))))) (q (q (q (q (q (q (w 0x49c02840a98ece 0x5c03180a3014e 0x2dc1cd4051800a 0xe7c0958361013e) (w 0x14d415b80430026 0x37ea04fc00107f2 0x27c00240a3890a 0x133c2c0409f802e)) (q (w 0x29e000809f002e 0x75c1ca83bb0055 0x41fc82b70086 0x1429a809f014e) (w 0x87c07c402b802e 0x165c0c98b0f0072 0xd201cc3f90a6a 0x167c2e1822f1032))) (q (q (w 0x206466e403583be 0x5542cf85c3045e 0x140b9803509de 0x27e0338a3a806b) (w 0xd466e8479059d 0x3084072809f01ca 0x14403183f90a6a 0x1400b802b0072)) (q (w 0x337405483d0806b 0x1401a8c210abe 0x13c2015c0510056 0x80c18a81410942) (w 0x171c0c184c7039e 0x189c0a380690036 0xfe401585eb0b36 0x40028535002e)))) (q (q (q (w 0x1d4c4c6808a802f 0x6e00080170baa 0x352410b856d01a5 0x4cc2ea8753131a) (w 0xae00d8017000a 0xac66e82d719d9 0xae00d8017014a 0x1d4c4c680671a91)) (q (w 0xac00d80170baa 0x22ca01ac5eb0057 0x1d4a028c8810222 0x401a85d50156) (w 0x12143c9805080c7 0x5c6768a3b0236 0xd4072802b035a 0x7a200bc01b00c6))) (q (q (w 0x42f580050e8e 0x7240e3826e8037 0x30ac04e83b7007a 0x4ec2748b91146e) (w 0x42f585970a6e 0x16c0c881e28057 0x92c565869f058e 0xf4416b8579008e)) (q (w 0x1ed4449884b10fa 0x263435089290c9e 0x17543a987510eb6 0x5c00d8cd30056) (w 0x142f580a50a96 0x4f40bb88b88037 0x17ac05280170036 0x6c02b8d4e8037))))) (q (q (q (q (w 0x5c00d8aad002e 0x121401388b88037 0x26340528d4908f2 0x17ac00d85d50ea6) (w 0x6c6a084948037 0x1ca015c9a50002 0x26342ff8a7105ae 0x5c13b80e51372)) (q (w 0x17f200bc02b0036 0x5c0a5401b8146 0x60c0a380ae8057 0x194c00f40358002) (w 0xbfc03882e90d1a 0x17543ac89970602 0x23a00fc3c7046e 0xc7c1688001083e))) (q (q (w 0x37c11b8a5f003e 0x193c041803500f6 0x17543ac875b0e76 0x145c1b881830042) (w 0xc00080ad04ea 0xdc0198052803f 0x18f405f401f803e 0x245c2cd81ad0812)) (q (w 0x2d1a010c5eb022e 0x1bd4018849b00fe 0x243401d8b930092 0x204000859b08b6) (w 0x2fc3a986c10806 0x8401b84530baa 0x92c0d685eb022e 0x14015801f0376)))) (q (q (q (w 0x362010c0171112 0xac00f81bb0496 0x1d444948889000a 0x45a018c0170baa) (w 0x2fc20486c10bd6 0x6ec12581ad0062 0x1d4c4448005003e 0x1601580170baa)) (q (w 0x243419b85eb01a1 0x401b84590102 0x17543a989b90056 0x1600b80050042) (w 0x20e200ac0150001 0x940024017854e 0x8614e81ba803f 0x400985430031))) (q (q (w 0x6614e8cfa8027 0x47a012c29d02e5 0xae00080050526 0x34ea018c01500bd) (w 0x5445c80310176 0xa7443e40338002 0x1413680050066 0x1341ce82708067)) (q (w 0x17ac65189330fda 0x39c2b68d5f04a6 0x46413a81b504d2 0x33ac00e8b61035a) (w 0x337416b80330306 0x2784000806d0176 0x1d8452b87250e5e 0x33744f587670ed2)))))) (q (q (q (q (q (w 0x60c05d806d16c2 0x40198031003a 0xc403680bb011e 0x1b405d8aad0002) (w 0x7a00ec0010062 0xcc04d801f80ba 0x2018c001003a 0x104531401f803e)) (q (w 0x19434186ef0302 0x26bc4a58d25067e 0xc2b6899f09ee 0xd414e8872806b) (w 0x744201815b023a 0x9404884c303a6 0x1c944d9873b1262 0x1d9c3b4876114ae))) (q (q (w 0x7c26d806b0036 0xdc401880b90ada 0x840da8033035a 0x6200fc005003a) (w 0x1400e801f002a 0x20c1538836803b 0xac00b845916e2 0xcc002801d1216)) (q (w 0x31c200bc1c1000b 0x2aa200ec00100ba 0x232200ec01d002a 0x1b445c844d0026) (w 0x1b469b8001003a 0x53a009c001003a 0x30400ec42f08f2 0x1d4c4c6801f8002)))) (q (q (q (w 0x8648580050baa 0x1d4c4c6801f18e1 0x7e0098005032a 0x962af803901c9) (w 0x107c10282f10125 0x1aa2015c001198e 0x21c57b80db00c2 0x1d8c018c001055a)) (q (w 0xae00f80050056 0x17543a9898d0039 0x76060890b000a 0xce00080130056) (w 0xa2c360832f00ed 0x9e436d84f70cf2 0x15dc00488ed0fa6 0x2ed451d8bdd004a))) (q (q (w 0x11344c686a50e4e 0x1d4c3ac8403090a 0xcc3da81951172 0xdc400b802b1216) (w 0x7c00980050582 0x7c0638d368013 0x4009801d0012 0x260a580091a6e)) (q (w 0x1e01f80070ecd 0x54217890b0671 0x12009c0010182 0x2004c0090bde) (w 0xab4000401d856e 0x961558000803f 0x2015c1850001 0xc154403385de))))) (q (q (q (q (w 0xde0608000806b 0x201cc0870001 0x354000403b921a 0xe00181a6807b) (w 0x201fccc70001 0x1bc0004041883e 0x603a8000808f 0x5400881fb0025)) (q (w 0x31c2009c009000a 0x3400280130bde 0x4d40d7818a8027 0xcc006803f0072) (w 0x8c00280130082 0x54010400d8026 0x242c51d4013801a 0x240fd80048043))) (q (q (w 0x5c00680070047 0x7ec01040078026 0x304423c80330082 0x1401b806b085e) (w 0x28ea006c0070012 0xc3c69b4013853a 0x1400f803115ee 0x4a00fc00d000e)) (q (w 0x4e45c887d090a 0x95400181b9036d 0x1c9c494802d1296 0x1c5c4dc898d0e76) (w 0xa743a987590ea2 0x21ac0e98ad7115e 0x122424587931166 0x3352001c009090a)))) (q (q (q (w 0x50c2c48c55152a 0x7400288730be6 0x1cec3928a3b0172 0x242fe87670ed2) (w 0x10c0e8829d0056 0x28ec00380130986 0x7c01181b50006 0x21a2009c017001a)) (q (w 0x74c22c8013193e 0xc2fe87671366 0x7c00b800d036a 0xde41d440138046) (w 0x143c686894b0386 0x1cec4cb872714be 0x22bc11b89b9131a 0x1d643c988b315ae))) (q (q (w 0x175424280030ea6 0x8c009890b0042 0x3400384db0012 0x2a6a001c01f002e) (w 0x340028007890a 0x6451d4009802e 0x7c00680910012 0x82001c0230006)) (q (w 0x7c0118003000e 0x1d8c002800d002e 0xe00285ef001a 0xc00285ef0295) (w 0x2f2002c0850007 0xc0f740078006 0x3ac23c8ce48013 0x140648011004e)))))))) (q (q (q (q (q (q (w 0x2ebc1e8400d8006 0x940864011800a 0x7c400a800c8027 0x3600180090bde) (w 0x40c08285950201 0x27941e6839d04d2 0x25c08a80450812 0x13fc2f781f1001a)) (q (w 0x1cbc2c987610d02 0x31423f85fd0ed2 0x3dc0d68089016a 0x1c00180090bd6) (w 0x20c1104015800a 0x5404a86b90132 0x17ac07b8089018a 0x5e00180050012))) (q (q (w 0xd742ca819b0a45 0xe740c686db03fa 0x1d9c392855d01ea 0x1dac38887610d02) (w 0x17f43b4872f0b26 0x93c126840308fe 0x1400384ff04be 0x363401487e48033)) (q (w 0x10dc00c84b3178a 0x1c9452b87610b5a 0x1da439785930ece 0x100c05a847f0bfa) (w 0x5404a86b9035a 0x17ac07b8089018a 0x1c00b80b10012 0x5403c8003000a)))) (q (q (q (w 0x1d843c0810a802b 0x3404a85ff0806 0x2d427f80f7035a 0x7c416b80890bd6) (w 0xc00480150bde 0x154302400d800a 0x42c0f8876105ae 0x13fc07b80c70bde)) (q (w 0x5404485eb016a 0x6b400680970812 0x6600180050012 0x27dc6238253026d) (w 0x7e434082690fba 0x1d8452b87250cbe 0xb5c30287670ed2 0x1c242840909fe))) (q (q (w 0x3dc0648231000a 0x6b404a8089016a 0x64025809b0006 0x3404b80150bd6) (w 0xea006c0030012 0x1643b38a5704fa 0x17ac07b80b5035a 0x5600280030012)) (q (w 0x36d402382cb0861 0x4e42cd80370a6e 0x2e7200cc00d0012 0x9c01d843f0936) (w 0xcec264401d8986 0x5ec36187670702 0x644509865f1736 0x7404b82190812))))) (q (q (q (q (w 0xbf400c80c90436 0x31c04c80b1011a 0x7c416b80150272 0x3fc07b81ad001a) (w 0x1400380090bd6 0x5600485ef0006 0x14d400a81f500f1 0x254062822b001a)) (q (w 0x73200cc003002a 0x3fc0f8808d1772 0x8fa00ec003000a 0x1f407b401f8006) (w 0xb5c50740218006 0x2d407b81f101f6 0x242f585ef0272 0xc00c8015001a))) (q (q (w 0xc050400d800a 0x20c004400d801a 0xc00981ee802b 0xc445fa40018002) (w 0x82c189800a8027 0xba005c013004a 0x4dc35e804f006a 0x1a04032864f077e)) (q (w 0xd1412982510e76 0x1db40078d5f067e 0x4407387690ec2 0x6c04a80b305ae) (w 0x17bc035804303e2 0x22427b856d04ea 0x136c01281b506e2 0x2c04b84090026)))) (q (q (q (w 0x1c0f781ad0002 0x60028003001a 0x2e2c485eb0169 0xe9c01f81370129) (w 0x255c5968a5f02e2 0x94452b873b0d02 0x1da43b08d5f04a6 0xb5c00880e70ece)) (q (w 0x15b42f781f113d6 0x4064808909ee 0x6b400a80970812 0x34003800303de) (w 0x1ac00b4001800a 0x25407d81be801f 0x4e0018005001a 0x17bc0f8800b182d))) (q (q (w 0x4c00780c90ada 0x13dc0f781ad0002 0x1400680030112 0x17bc01e80268003) (w 0xb1c0af836c8017 0x1cec35f89571296 0x1d846af8a570e4a 0x30c407387670ed2)) (q (w 0x2344f582d705fa 0x4058808903e2 0x1c0f781ad0ada 0x17bc0018005001a) (w 0x22000c00303de 0xc05a400f8bd6 0xcdc01d4015801e 0x31423f8992802f)))))) (q (q (q (q (w 0x3fc01d810f066e 0xc0068005003e 0x6600780090002 0x1400489eb0461) (w 0x7200dc00d0006 0x8e04b8409007e 0x1d9c52b8bc502e2 0x5400280190036)) (q (w 0x17bc0078003003e 0x5c4c940198012 0x3400180ff08fe 0x5e007801f000a) (w 0xa4455d81af03c9 0x79c2028c310162 0x56c5e283d702e2 0xcec0238a570856))) (q (q (w 0xda43b383370682 0x7c421f89eb0022 0x5c06285ef0986 0x24000809901fe) (w 0x1c01080050006 0x340078015003e 0xc011801e8023 0x2f140b885ef001e)) (q (w 0x4400d876714ae 0x1400a80090032 0x457f808c8023 0x17bc00440178006) (w 0x2642f780168037 0x295c07f825f16d6 0x25424284950ece 0xc010800d0022)))) (q (q (q (w 0x1400a800f0012 0x5ec0644017803e 0x2341298197026e 0x7c001816103e2) (w 0x60048001000e 0x97c00b80970bde 0x2643b086810b1a 0x295c5e289f716d6)) (q (w 0x12144c984950ece 0x7c008809501fe 0x1400780090006 0x1e00a800d0042) (w 0x5c04b800104bd 0x3fc4c98a5b074e 0x253410687610d02 0x295c5e2873b19aa))) (q (q (w 0x12543b4872f0ece 0x1c00c8095090a 0x540108005003e 0x17bc007800d0006) (w 0x2c00940018012 0x7c007800101fe 0x102400e80090006 0xc00f8017012e)) (w 0x1b001e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h63 h64 h76 h96 h114 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476017 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3986,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u70 Z1097 70),(R u57 Z2067 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z312 71),Z4079,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1345 u59 59),Z2333,Z3477⟩,⟨⟨Z593,(R Z4167 u63 63),Z593,Z593⟩,(R u32 Z1537 32),(R u57 Z2502 57),Z3725⟩,⟨Z866,Z1828,Z2783,Z3906⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4007,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1144 71),(R u44 Z2128 44),Z3293⟩,⟨⟨(R u1 Z379 1),Z4109,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1386 32),Z2371,Z3531⟩,⟨(R u70 Z673 70),(R (R u32 Z1610 32) u64 64),(R (R Z2618 u52 52) u59 59),Z3784⟩,⟨Z925,(R Z1875 u5 5),Z2840,Z3927⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4042,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1213 u96 96),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3323⟩,⟨⟨(R u76 Z463 76),Z4127,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1428,Z2413,Z3591⟩,⟨(R u71 Z720 71),(R u50 Z1705 50),Z2691,Z3832⟩,⟨(R Z975 u52 52),(R u7 Z1962 7),Z2907,Z3947⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4060,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1291 u58 58),Z2276,Z3382⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,(R u32 Z1492 32),(R u44 Z2453 44),Z3651⟩,⟨(R u1 Z800 1),Z1775,(R u50 Z2754 50),Z3873⟩,⟨(R Z1025 u5 5),Z2017,(R (R Z3103 u108 108) u123 123),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1103 70),(R u57 Z2076 57),(R u125 Z3187 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4084,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1370 u89 89) u123 123),Z2337,Z3500⟩,⟨(R Z602 u5 5),Z1546,(R u50 Z2548 50),Z3739⟩,⟨Z882,Z1841,Z2807,Z3910⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4011,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1153 71),Z2161,Z3301⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4113,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1399 u12 12),Z2379,Z3564⟩,⟨(R u70 Z679 70),Z1640,(R (R Z2641 u113 113) u123 123),Z3792⟩,⟨Z931,(R u6 Z1920 6),Z2849,Z3931⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4046,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1226 57),(R u44 Z2224 44),Z3333⟩,⟨⟨Z490,(R Z4131 u63 63),Z490,Z490⟩,(R Z1451 u61 61),Z2418,Z3614⟩,⟨(R u71 Z730 71),Z1721,(R Z2696 u114 114),Z3839⟩,⟨Z982,(R u7 Z1971 7),Z2911,Z3951⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4065,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1295 u58 58),Z2287,Z3412⟩,⟨⟨(R u76 Z559 76),Z4155,(R u76 Z559 76),(R u76 Z559 76)⟩,(R u32 Z1497 32),Z2471,Z3665⟩,⟨Z814,Z1786,(R u50 Z2759 50),Z3877⟩,⟨(R u6 Z1060 6),Z2028,(R u125 (R u121 Z3138 121) 125),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1118 7),(R u57 Z2083 57),(R u125 Z3241 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4088,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1374 u89 89) u123 123),Z2345,Z3509⟩,⟨(R u6 Z642 6),Z1578,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3762⟩,⟨Z900,(R Z1849 u108 108),Z2813,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4032,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 Z1172 32),(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z3313 u96 96)⟩,⟨⟨Z440,Z4118,Z440,Z440⟩,(R u76 Z1409 76),Z2384,Z3572⟩,⟨(R u7 Z694 7),Z1661,(R (R Z2646 u113 113) u123 123),Z3817⟩,⟨Z942,Z1926,(R (R Z2881 u52 52) u64 64),Z3935⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4051,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1234 57),(R u44 Z2229 44),Z3341⟩,⟨⟨(R u76 Z501 76),Z4136,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1481,Z2425,Z3619⟩,⟨(R u32 Z755 32),(R Z1744 u114 114),Z2707,Z3858⟩,⟨Z1000,(R u7 Z1978 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4069,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1320 u89 89) u122 122),(R Z2299 u61 61),Z3422⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z4159,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,Z1513,(R Z2484 u108 108),Z3690⟩,⟨Z845,Z1799,(R u50 Z2766 50),Z3895⟩,⟨(R u6 Z1073 6),Z2042,(R u125 (R u121 Z3148 121) 125),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4003,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1129 7),(R u44 Z2121 44),(R u125 Z3252 125)⟩,⟨⟨(R u1 Z370 1),Z4104,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1379,Z2361,Z3517⟩,⟨(R u6 Z651 6),(R u32 Z1589 32),Z2607,Z3778⟩,⟨Z913,Z1860,Z2834,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4037,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1186,(R u44 Z2179 44),Z3318⟩,⟨⟨(R u76 Z451 76),(R Z4122 u63 63),(R u76 Z451 76),(R u76 Z451 76)⟩,Z1416,Z2409,Z3578⟩,⟨(R u7 Z703 7),Z1694,Z2681,Z3828⟩,⟨Z953,(R u70 Z1949 70),(R (R Z2885 u52 52) u64 64),Z3939⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4055,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1274,(R u44 Z2237 44),Z3375⟩,⟨⟨(R u76 Z507 76),Z4141,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1487,Z2434,Z3641⟩,⟨(R Z789 u96 96),Z1760,(R Z2722 u61 61),Z3862⟩,⟨Z1004,(R u71 Z2002 71),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3961⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4074,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1333,Z2329,Z3446⟩,⟨⟨Z583,Z4163,Z583,Z583⟩,(R Z1531 u96 96),(R u57 (R u50 Z2493 50) 57),Z3713⟩,⟨(R u50 Z854 50),Z1812,(R u50 Z2771 50),Z3900⟩,⟨Z1079,Z2054,Z3158,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3987,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u70 Z1099 70),(R u57 Z2070 57),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z313 71),Z4080,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1346 u59 59),Z2334,Z3488⟩,⟨Z596,(R u32 Z1539 32),(R u57 Z2503 57),Z3733⟩,⟨Z872,Z1831,Z2793,Z3907⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4008,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1146 71),(R u44 Z2130 44),Z3295⟩,⟨⟨(R u1 Z385 1),Z4110,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1388 32),Z2372,Z3547⟩,⟨(R u70 Z674 70),(R (R u32 Z1611 32) u64 64),(R Z2620 u59 59),Z3786⟩,⟨Z926,(R Z1900 u69 69),Z2841,Z3928⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4043,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u57 Z1220 57),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3325⟩,⟨⟨Z466,Z4128,Z466,Z466⟩,Z1433,Z2414,Z3593⟩,⟨(R u71 Z721 71),(R u50 Z1707 50),Z2692,Z3833⟩,⟨(R Z976 u52 52),(R u7 Z1965 7),Z2908,Z3948⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4061,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1292 u58 58),Z2278,Z3384⟩,⟨⟨Z526,(R Z4146 u63 63),Z526,Z526⟩,(R u32 Z1493 32),(R Z2459 u64 64),Z3653⟩,⟨(R u1 Z804 1),Z1777,Z2755,Z3874⟩,⟨(R Z1027 u5 5),Z2019,(R u125 (R u121 Z3132 121) 125),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3993,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1110,(R u57 Z2078 57),Z3200⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4085,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1371 u89 89) u123 123),Z2339,Z3501⟩,⟨Z618,Z1571,(R u50 Z2551 50),Z3746⟩,⟨(R Z894 u114 114),(R Z1846 u108 108),Z2809,Z3911⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4012,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1155 71),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3302⟩,⟨⟨Z421,Z4114,Z421,Z421⟩,Z1403,Z2380,Z3566⟩,⟨Z686,(R u1 Z1644 1),(R (R Z2642 u113 113) u123 123),Z3801⟩,⟨Z933,(R u6 Z1923 6),Z2850,Z3932⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4047 u63 63),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1229 57),(R u44 Z2225 44),Z3335⟩,⟨⟨Z493,Z4132,Z493,Z493⟩,(R Z1452 u61 61),Z2419,Z3615⟩,⟨(R u71 Z732 71),Z1724,Z2700,Z3840⟩,⟨Z987,(R u7 Z1974 7),(R u57 Z2926 57),Z3952⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4066,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1317 u89 89) u122 122),Z2289,Z3413⟩,⟨⟨(R u76 Z565 76),Z4156,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1499,Z2477,Z3670⟩,⟨(R u65 Z821 65),Z1789,(R u50 Z2760 50),Z3878⟩,⟨(R u6 Z1063 6),Z2033,(R u125 (R u121 Z3142 121) 125),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1120 7),Z2117,Z3245⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4089 u63 63),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1375,Z2348,Z3510⟩,⟨(R u6 Z644 6),Z1579,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3763⟩,⟨Z902,(R Z1850 u108 108),Z2818,Z3917⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4033,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 Z1174 32),(R (R Z2168 u105 105) u122 122),(R Z3314 u96 96)⟩,⟨⟨(R Z442 u12 12),Z4119,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1410,Z2386,Z3574⟩,⟨(R u7 Z697 7),(R u65 Z1670 65),Z2678,Z3823⟩,⟨Z947,(R u70 Z1944 70),(R Z2882 u52 52),Z3936⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4052,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1235 57),(R u44 Z2231 44),Z3353⟩,⟨⟨(R u76 Z503 76),Z4137,(R u76 Z503 76),(R u76 Z503 76)⟩,(R u32 Z1482 32),Z2427,Z3620⟩,⟨(R Z761 u12 12),Z1746,Z2712,Z3859⟩,⟨Z1001,(R u71 Z1991 71),Z3052,Z3958⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4071,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1321 u122 122),(R Z2300 u61 61),Z3424⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z4160,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,Z1525,(R Z2486 u108 108),Z3691⟩,⟨Z847,(R u44 Z1801 44),Z2767,Z3896⟩,⟨(R u6 Z1074 6),Z2043,(R u125 (R u121 Z3149 121) 125),(R Z3977 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1130 7),Z2122,(R u125 Z3253 125)⟩,⟨⟨(R u1 Z373 1),Z4105,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1380 32),Z2366,Z3519⟩,⟨(R u6 Z653 6),(R u32 Z1592 32),Z2610,Z3780⟩,⟨Z916,Z1866,Z2837,Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4038,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1196,(R Z2196 u59 59),Z3319⟩,⟨⟨Z457,Z4123,Z457,Z457⟩,(R u76 Z1417 76),Z2410,Z3579⟩,⟨Z709,(R u50 Z1696 50),Z2682,Z3829⟩,⟨Z972,(R u70 Z1950 70),Z2890,Z3942⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4057,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1275,(R u44 Z2240 44),Z3376⟩,⟨⟨(R u76 Z510 76),Z4142,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1488,Z2435,Z3644⟩,⟨Z792,Z1763,(R Z2725 u61 61),Z3864⟩,⟨Z1013,(R u71 Z2003 71),(R (R Z3100 u122 122) u123 123),Z3963⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4075,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1339,Z2330,Z3456⟩,⟨⟨Z584,(R Z4164 u63 63),Z584,Z584⟩,Z1534,(R u57 (R u50 Z2496 50) 57),Z3716⟩,⟨(R u50 Z858 50),(R u44 Z1814 44),Z2777,Z3901⟩,⟨(R u70 Z1086 70),Z2059,Z3178,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3988,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1100 70),(R u57 Z2072 57),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4081,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1353,Z2335,Z3491⟩,⟨Z599,(R u32 Z1540 32),(R u57 Z2505 57),Z3735⟩,⟨Z873,Z1832,(R Z2804 u114 114),Z3908⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4009,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1148 71),(R u44 Z2132 44),Z3296⟩,⟨⟨(R u1 Z386 1),Z4111,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1390,Z2374,Z3559⟩,⟨(R u70 Z676 70),(R (R u32 Z1612 32) u64 64),Z2630,Z3787⟩,⟨Z928,(R u6 Z1912 6),Z2843,Z3929⟩⟩,⟨⟨⟨Z190,Z4044,Z190,Z190⟩,(R u57 Z1223 57),(R (R Z2221 u108 108) u123 123),Z3327⟩,⟨⟨Z472,Z4129,Z472,Z472⟩,Z1445,Z2415,Z3596⟩,⟨(R u71 Z727 71),(R u50 Z1710 50),Z2693,Z3835⟩,⟨(R Z977 u52 52),(R u7 Z1967 7),Z2909,Z3949⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4062 u63 63),(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1293 u58 58),Z2281,Z3385⟩,⟨⟨(R u76 Z554 76),Z4153,(R u76 Z554 76),(R u76 Z554 76)⟩,(R u32 Z1494 32),Z2464,Z3661⟩,⟨(R u1 Z806 1),Z1778,Z2757,Z3875⟩,⟨Z1031,Z2023,(R u125 (R u121 Z3136 121) 125),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1113 7),(R u57 Z2080 57),(R Z3210 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4086,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1372 u89 89) u123 123),Z2341,Z3505⟩,⟨(R u6 Z638 6),Z1572,(R u50 Z2560 50),Z3756⟩,⟨(R Z896 u114 114),(R Z1847 u108 108),Z2810,Z3912⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4013 u63 63),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1156 71),(R (R Z2165 u105 105) u108 108),Z3304⟩,⟨⟨Z428,Z4115,Z428,Z428⟩,(R u76 Z1404 76),Z2382,Z3568⟩,⟨(R u7 Z688 7),(R u1 Z1647 1),(R (R Z2644 u113 113) u123 123),Z3803⟩,⟨Z937,(R u6 Z1924 6),Z2859,Z3933⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4048,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u57 Z1231 57),(R u44 Z2226 44),Z3337⟩,⟨⟨(R Z496 u12 12),Z4134,(R Z496 u12 12),(R Z496 u12 12)⟩,(R Z1453 u61 61),Z2420,Z3616⟩,⟨Z739,Z1730,Z2703,Z3841⟩,⟨Z993,(R u7 Z1976 7),(R u57 Z2927 57),Z3955⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4067,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1318 u89 89) u122 122),Z2291,Z3415⟩,⟨⟨(R u76 Z567 76),(R Z4157 u63 63),(R u76 Z567 76),(R u76 Z567 76)⟩,Z1500,(R Z2482 u108 108),Z3675⟩,⟨(R u65 Z824 65),Z1795,(R u50 Z2764 50),Z3879⟩,⟨(R u6 Z1067 6),Z2034,(R u125 (R u121 Z3143 121) 125),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1124 7),(R u44 Z2118 44),Z3247⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4102,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1376 32),Z2351,Z3512⟩,⟨(R u6 Z647 6),(R Z1581 u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3775⟩,⟨Z905,(R Z1851 u108 108),Z2819,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 Z1178 32),(R (R Z2169 u108 108) u122 122),(R Z3316 u96 96)⟩,⟨⟨(R Z443 u12 12),Z4120,(R Z443 u12 12),(R Z443 u12 12)⟩,(R u76 Z1411 76),Z2393,Z3575⟩,⟨(R u7 Z700 7),(R u65 Z1679 65),Z2679,Z3826⟩,⟨Z951,(R u70 Z1946 70),(R Z2883 u64 64),(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4053,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1237,(R u44 Z2234 44),Z3372⟩,⟨⟨(R u76 Z504 76),Z4138,(R u76 Z504 76),(R u76 Z504 76)⟩,(R u32 Z1483 32),Z2430,Z3627⟩,⟨(R u76 Z772 76),Z1749,Z2716,Z3860⟩,⟨Z1002,(R u71 Z1993 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3959⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4072,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1322,(R Z2301 u61 61),Z3425⟩,⟨⟨(R (R u76 Z578 76) u108 108),(R Z4161 u63 63),(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,Z1526,(R Z2487 u108 108),Z3696⟩,⟨(R u50 Z849 50),Z1803,Z2768,Z3897⟩,⟨(R u6 Z1076 6),Z2049,(R u125 (R u121 Z3150 121) 125),(R Z3978 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4005,Z35,Z35⟩,(R u71 Z1139 71),Z2124,(R Z3262 u123 123)⟩,⟨⟨(R u1 Z376 1),Z4107,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1382 32),Z2367,Z3521⟩,⟨Z656,(R u32 Z1604 32),(R (R Z2615 u52 52) u59 59),Z3782⟩,⟨Z919,Z1869,Z2838,Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4039,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1202,Z2214,Z3320⟩,⟨⟨(R u76 Z459 76),Z4124,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u76 Z1421 76),Z2411,Z3581⟩,⟨(R u71 Z714 71),(R u50 Z1699 50),Z2683,Z3830⟩,⟨(R Z973 u52 52),(R u70 Z1951 70),Z2891,Z3945⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4058,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1277,(R u44 (R Z2247 u12 12) 44),Z3378⟩,⟨⟨Z513,Z4143,Z513,Z513⟩,Z1490,(R u44 Z2440 44),Z3645⟩,⟨(R u1 Z795 1),Z1768,(R Z2749 u113 113),Z3866⟩,⟨Z1019,(R u71 Z2004 71),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3964⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4076 u63 63),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1343,Z2331,Z3467⟩,⟨⟨Z587,Z4165,Z587,Z587⟩,(R u32 Z1535 32),(R u57 (R u50 Z2497 50) 57),Z3721⟩,⟨(R u50 Z860 50),(R Z1822 u52 52),Z2781,Z3902⟩,⟨(R u70 Z1089 70),Z2060,(R (R (R Z3179 u58 58) u61 61) u64 64),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3991,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1102 70),(R u57 Z2074 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z315,Z4082,Z315,Z315⟩,Z1365,Z2336,Z3495⟩,⟨(R Z601 u5 5),Z1545,(R u57 Z2506 57),Z3737⟩,⟨Z876,Z1835,Z2806,Z3909⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4010,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1152 71),(R Z2142 u58 58),Z3298⟩,⟨⟨(R u65 Z396 65),(R Z4112 u63 63),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1393 32),Z2377,Z3563⟩,⟨(R u70 Z677 70),(R (R u32 Z1613 32) u64 64),Z2639,Z3789⟩,⟨Z929,(R u6 Z1918 6),Z2845,Z3930⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4045,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1225 57),(R (R Z2222 u105 105) u123 123),Z3331⟩,⟨⟨Z474,Z4130,Z474,Z474⟩,(R Z1450 u61 61),Z2416,Z3613⟩,⟨(R u71 Z729 71),Z1715,(R Z2695 u114 114),Z3837⟩,⟨Z978,(R u7 Z1968 7),Z2910,Z3950⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4063,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1294 u58 58),Z2283,Z3388⟩,⟨⟨(R u76 Z556 76),Z4154,(R u76 Z556 76),(R u76 Z556 76)⟩,(R u32 Z1496 32),Z2470,Z3663⟩,⟨(R u1 Z811 1),Z1780,(R u50 Z2758 50),Z3876⟩,⟨Z1057,Z2025,(R u125 (R u121 Z3137 121) 125),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1116 7),(R u57 Z2081 57),(R u125 Z3240 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4087,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1373 u123 123),Z2343,Z3508⟩,⟨(R u6 Z641 6),Z1573,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3759⟩,⟨Z898,Z1848,Z2812,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4014 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1163,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3307⟩,⟨⟨Z431,Z4117,Z431,Z431⟩,Z1405,Z2383,Z3570⟩,⟨(R u7 Z691 7),(R u1 Z1653 1),(R Z2645 u123 123),Z3806⟩,⟨Z939,(R u6 Z1925 6),(R (R Z2880 u52 52) u64 64),Z3934⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4049,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1232 57),(R u44 Z2228 44),Z3339⟩,⟨⟨(R Z498 u12 12),Z4135,(R Z498 u12 12),(R Z498 u12 12)⟩,(R Z1475 u89 89),Z2421,Z3617⟩,⟨(R u32 Z749 32),(R Z1742 u114 114),Z2704,Z3854⟩,⟨Z998,(R u7 Z1977 7),(R u57 Z2928 57),Z3956⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4068,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1319 u89 89) u122 122),(R Z2297 u61 61),Z3417⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z4158,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,Z1512,(R Z2483 u108 108),Z3689⟩,⟨(R (R Z840 u89 89) u113 113),Z1798,(R u50 Z2765 50),Z3881⟩,⟨(R u6 Z1069 6),Z2038,(R u125 (R u121 Z3144 121) 125),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1127 7),(R u44 Z2119 44),(R u125 Z3251 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4103,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1377,Z2356,Z3515⟩,⟨(R u6 Z648 6),(R Z1584 u96 96),Z2594,Z3776⟩,⟨Z907,Z1854,Z2833,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4036,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 Z1181 32),Z2170,Z3317⟩,⟨⟨(R u76 Z450 76),Z4121,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u76 Z1415 76),Z2395,Z3577⟩,⟨(R u7 Z701 7),Z1693,Z2680,Z3827⟩,⟨Z952,(R u70 Z1947 70),(R (R Z2884 u52 52) u64 64),(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4054,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1269,(R u44 Z2235 44),Z3373⟩,⟨⟨(R u76 Z506 76),(R Z4139 u63 63),(R u76 Z506 76),(R u76 Z506 76)⟩,(R u32 Z1485 32),Z2433,Z3632⟩,⟨(R u76 Z778 76),Z1754,(R Z2721 u61 61),Z3861⟩,⟨Z1003,(R u71 Z1997 71),Z3096,Z3960⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4073,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1330,(R Z2302 u61 61),Z3445⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z4162,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,(R Z1528 u96 96),(R u57 (R u50 Z2490 50) 57),Z3710⟩,⟨(R u50 Z852 50),(R u44 Z1810 44),(R u50 Z2770 50),Z3899⟩,⟨(R u6 Z1077 6),Z2051,(R u125 Z3155 125),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4006,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1142 71),Z2126,Z3291⟩,⟨⟨(R u1 Z377 1),Z4108,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1384,Z2368,Z3524⟩,⟨(R u70 Z670 70),(R (R u32 Z1609 32) u64 64),(R (R Z2616 u52 52) u59 59),Z3783⟩,⟨Z924,(R Z1874 u5 5),Z2839,Z3924⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,(R Z1210 u96 96),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3321⟩,⟨⟨(R u76 Z460 76),Z4126,(R u76 Z460 76),(R u76 Z460 76)⟩,(R Z1423 u96 96),Z2412,Z3589⟩,⟨(R u71 Z717 71),(R u50 Z1701 50),Z2690,Z3831⟩,⟨(R Z974 u52 52),Z1958,Z2906,Z3946⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4059,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1286,(R u44 (R Z2248 u12 12) 44),Z3380⟩,⟨⟨Z516,Z4144,Z516,Z516⟩,Z1491,Z2444,Z3649⟩,⟨(R u1 Z798 1),Z1774,Z2753,Z3868⟩,⟨Z1022,Z2011,(R (R (R Z3102 u108 108) u122 122) u123 123),Z3967⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4078,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1344 u59 59),Z2332,Z3470⟩,⟨⟨Z590,(R Z4166 u63 63),Z590,Z590⟩,(R u32 Z1536 32),(R u57 Z2499 57),Z3722⟩,⟨(R u50 Z863 50),Z1826,Z2782,Z3905⟩,⟨(R u70 Z1095 70),Z2061,(R (R (R Z3180 u58 58) u61 61) u64 64),Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
