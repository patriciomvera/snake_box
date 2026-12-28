import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2476082 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 139653681234026) (lf 1433647) (lf 1433647)) (lf 972891882211819716) (lf 130857387475110)) (node (node (lf 663569) (lf 14362386518) (lf 663569) (lf 663569)) (lf 11437233557518980268054) (lf 53331750412361) (lf 140203773485263)) (node (node (lf 1946378261) (lf 14362484822) (lf 1946378261) (lf 1946378261)) (lf 35738221977645) (lf 14564384981) (lf 1157564759124213952)) (node (node (lf 30239724216359) (lf 128655343566906) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933595545760) (lf 69825364418591) (lf 3244337))) (node (node (node (lf 303109) (lf 3506547) (lf 303109) (lf 303109)) (lf 12819226795) (lf 129207314784459) (lf 8121098281)) (node (node (lf 1220629) (lf 1187975) (lf 1220629) (lf 1220629)) (lf 35737953542185) (lf 6107619411) (lf 679987)) (node (node (lf 4228128799) (lf 100066832859176) (lf 4228128799) (lf 4228128799)) (lf 106115557138589) (lf 1794139) (lf 3383707)) (node (node (lf 8486285992611741450374) (lf 116561655005256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 111063963566275) (lf 1843297) (lf 3522875))) (node (node (node (lf 13490266249) (lf 3473789) (lf 13490266249) (lf 13490266249)) (lf 106114751783081) (lf 13758980293) (lf 7584194667)) (node (node (lf 10256777031044682629126) (lf 14362402902) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12953526453) (lf 990910679573102740) (lf 208915598770236)) (node (node (lf 15101075617) (lf 105565196386356) (lf 15101075617) (lf 15101075617)) (lf 69823350956063) (lf 123709890977997) (lf 3358995)) (node (node (lf 58827831861283) (lf 136353669906516) (lf 58827831861283) (lf 58827831861283)) (lf 954875284611965060) (lf 8302034753247350751392) (lf 3260743))) (node (node (node (lf 1679533) (lf 1187973) (lf 1679533) (lf 1679533)) (lf 29140480991253) (lf 7449731147) (lf 62129856929895)) (node (node (lf 972878685320429704) (lf 17046757502) (lf 972878685320429704) (lf 972878685320429704)) (lf 11584834533905444192282) (lf 999917878962077846) (lf 140754603065566)) (node (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 1826911) (lf 3211553)) (node (node (lf 3288703019) (lf 138553095848026) (lf 3288703019) (lf 3288703019)) (lf 118211393151171) (lf 7315677253) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 138555109113976) (lf 3154468903) (lf 3154468903)) (lf 972891882211819656) (lf 843817)) (node (node (lf 1712273) (lf 15033475168) (lf 1712273) (lf 1712273)) (lf 104465954168998) (lf 62128917192777) (lf 1144045712696983758)) (node (node (lf 4093878293) (lf 15435874321) (lf 4093878293) (lf 4093878293)) (lf 68723839311901) (lf 136903762043081) (lf 3195139)) (node (node (lf 88859811084653856798556166) (lf 139650460008506) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1597507) (lf 140202833862875) (lf 3506485))) (node (node (node (lf 1351813) (lf 3408249) (lf 1351813) (lf 1351813)) (lf 16040583343) (lf 129207314768067) (lf 61030076801099)) (node (node (lf 10182981046450943836164) (lf 12080701492) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11511308769138242404404) (lf 6107586579) (lf 2039989)) (node (node (lf 6375596059) (lf 116559507521576) (lf 6375596059) (lf 6375596059)) (lf 9298023808194401697964) (lf 1558297154224275482) (lf 3178765)) (node (node (lf 3288670247) (lf 126457259802696) (lf 3288670247) (lf 3288670247)) (lf 5704818755) (lf 12986944728738332016672) (lf 3277119))) (node (node (node (lf 368669) (lf 3383707) (lf 368669) (lf 368669)) (lf 864788446912512144) (lf 14832771277) (lf 8389533805)) (node (node (lf 118209782145171) (lf 15033491552) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184553) (lf 52232641372183) (lf 17249050861)) (node (node (lf 2885984291) (lf 119858847760436) (lf 2885984291) (lf 2885984291)) (lf 69823216672815) (lf 139103053766869) (lf 3227925)) (node (node (lf 129204361732267) (lf 123159664394326) (lf 129204361732267) (lf 129204361732267)) (lf 47834057990211) (lf 843875) (lf 3260747))) (node (node (node (lf 647185) (lf 12080685108) (lf 647185) (lf 647185)) (lf 11363464596172608782372) (lf 14027448523) (lf 69826572574823)) (node (node (lf 50031738740763) (lf 12080783412) (lf 50031738740763) (lf 50031738740763)) (lf 104466222637210) (lf 48934106603593) (lf 140203706269886)) (node (node (lf 3557105701) (lf 128655075131446) (lf 3557105701) (lf 3557105701)) (lf 1144019871287656622) (lf 53332690034719) (lf 3359011)) (node (node (lf 7315365933) (lf 15033303136) (lf 7315365933) (lf 7315365933)) (lf 7896134315035445444742) (lf 565285) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 58829979623499) (lf 8121016361)) (node (node (lf 5570207763) (lf 917509) (lf 5570207763) (lf 5570207763)) (lf 104465886920854) (lf 123709085573321) (lf 1144045712428351662)) (node (node (lf 10805813397) (lf 1187952) (lf 10805813397) (lf 10805813397)) (lf 106115557187765) (lf 15101272277) (lf 3293443)) (node (node (lf 100617059377319) (lf 119859653066816) (lf 100617059377319) (lf 100617059377319)) (lf 5033746499) (lf 122610245099727) (lf 3424567))) (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (lf 62126769446959) (lf 1679437) (lf 131407546245323)) (node (node (lf 12147990677) (lf 12483354682) (lf 12147990677) (lf 12147990677)) (lf 136901614297269) (lf 1531272257522516036) (lf 2039929)) (node (node (lf 1318945) (lf 126455112319016) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 122610379350171) (lf 3293453)) (node (node (lf 828759099802173604) (lf 138551887888456) (lf 828759099802173604) (lf 828759099802173604)) (lf 97926090784102505085681668) (lf 1585320401054597152) (lf 3408193))) (node (node (node (lf 1286289) (lf 3506559) (lf 1286289) (lf 1286289)) (lf 3557187619) (lf 15906611405) (lf 8389500973)) (node (node (lf 14563942551) (lf 15704580202) (lf 14563942551) (lf 14563942551)) (lf 1531963) (lf 12617969311018801217558) (lf 210015244632158)) (node (node (lf 6644097059) (lf 12080513076) (lf 6644097059) (lf 6644097059)) (lf 106115691405495) (lf 139103322218701) (lf 3227927)) (node (node (lf 129204361715875) (lf 136353804124246) (lf 129204361715875) (lf 129204361715875)) (lf 98531217785703672605851654) (lf 7181492323) (lf 3342673))) (node (node (node (lf 1695889) (lf 12483338298) (lf 1695889) (lf 1695889)) (lf 11363464596172608667668) (lf 13893198023) (lf 61030076833871)) (node (node (lf 10404369013426501156891) (lf 12483436602) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1548349) (lf 66526426882121) (lf 141304358969569)) (node (node (lf 99517413531813) (lf 139650191573046) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568160) (lf 69825498701903) (lf 3408169)) (node (node (lf 15906218155) (lf 128658296356966) (lf 15906218155) (lf 15906218155)) (lf 8486466157489704943750) (lf 61029808365639) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 12175328513094859710530) (lf 991305)) (node (node (lf 10134659219) (lf 16912449541) (lf 10134659219) (lf 10134659219)) (lf 66524279136309) (lf 5839167571) (lf 7583965233)) (node (node (lf 14832607389) (lf 16912621692) (lf 14832607389) (lf 14832607389)) (lf 103916399665325) (lf 15101272265) (lf 3449251)) (node (node (lf 127005338427555) (lf 12885819456) (lf 127005338427555) (lf 127005338427555)) (lf 97322144410151951708749891) (lf 1008928926708973774) (lf 3211577))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (lf 91882494582086001678942224) (lf 5436448837) (lf 1071986469458493610)) (node (node (lf 30238650327059) (lf 13422878792) (lf 30238650327059) (lf 30238650327059)) (lf 12416639145) (lf 1531272257522401300) (lf 16711884985)) (node (node (lf 10625756950164884652048) (lf 138549740404776) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 35738356211759) (lf 122060556427418) (lf 3244303)) (node (node (lf 828759099802157192) (lf 123159530176596) (lf 828759099802157192) (lf 828759099802157192)) (lf 117111747322053) (lf 141302345474257) (lf 3457347))) (node (node (node (lf 1417349) (lf 1089543) (lf 1417349) (lf 1417349)) (lf 3691405331) (lf 5436465223) (lf 138554371817644)) (node (node (lf 828750302433935496) (lf 16644104312) (lf 828750302433935496) (lf 828750302433935496)) (lf 34638576115755) (lf 122609976533143) (lf 141304358887647)) (node (node (lf 11208532131) (lf 102266795671606) (lf 11208532131) (lf 11208532131)) (lf 140200686117047) (lf 9298167940976811344028) (lf 3195163)) (node (node (lf 1053937981860438178) (lf 126458467762266) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007083520195) (lf 7181459491) (lf 3490133))) (node (node (node (lf 113261375783046) (lf 13422862408) (lf 113261375783046) (lf 113261375783046)) (lf 34638441930775) (lf 16040714439) (lf 110621361574202983892762670)) (node (node (lf 102265051635858) (lf 13422960712) (lf 102265051635858) (lf 102265051635858)) (lf 33539064504349) (lf 66526963769417) (lf 141304224751809)) (node (node (lf 810742502000967812) (lf 117660227125306) (lf 810742502000967812) (lf 810742502000967812)) (lf 141300197744801) (lf 52232909938719) (lf 3260715)) (node (node (lf 12684992677) (lf 139653412798566) (lf 12684992677) (lf 12684992677)) (lf 48933703852103) (lf 15973802182) (lf 3440993))))) (node (node (node (node (node (lf 548883) (lf 3424613) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 16643981424) (lf 3288719403) (lf 3288719403)) (lf 7969930299079227113608) (lf 925799)) (node (node (lf 1187977) (lf 14630469637) (lf 1187977) (lf 1187977)) (lf 11437260579666835849238) (lf 62128917192783) (lf 140203773485231)) (node (node (lf 4093878299) (lf 14630469649) (lf 4093878299) (lf 4093878299)) (lf 35738221977629) (lf 123709622509769) (lf 1157563659344150720)) (node (node (lf 56628540153895) (lf 12483166266) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933595480224) (lf 105784551419033653416149022) (lf 3375413))) (node (node (node (lf 565253) (lf 3539315) (lf 565253) (lf 565253)) (lf 16040452267) (lf 120410416439491) (lf 7583899689)) (node (node (lf 46732801122323) (lf 11274616839) (lf 46732801122323) (lf 46732801122323)) (lf 66524816023605) (lf 5839151171) (lf 203416228479026)) (node (node (lf 6375612447) (lf 102265856147496) (lf 6375612447) (lf 6375612447)) (lf 139101174472885) (lf 52232909905995) (lf 3178761)) (node (node (lf 8486322024707295297670) (lf 117661166649416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 53332690018385) (lf 3277117))) (node (node (node (lf 237585) (lf 3506557) (lf 237585) (lf 237585)) (lf 106114751766697) (lf 14832738507) (lf 68727060930667)) (node (node (lf 12282159251) (lf 14630469639) (lf 12282159251) (lf 12282159251)) (lf 12416622761) (lf 1761367) (lf 25502392380)) (node (node (lf 1008911880453062800) (lf 109963242962996) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 69823216705591) (lf 139103322218715) (lf 3522835)) (node (node (lf 10994520702001000833058) (lf 138552693194836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 9445746397716005191840) (lf 3342663))) (node (node (node (lf 918828892453732484) (lf 11274616837) (lf 918828892453732484) (lf 918828892453732484)) (lf 33538930286629) (lf 6375989319) (lf 69826572574827)) (node (node (lf 972878685320413320) (lf 11274616849) (lf 972878685320413320) (lf 972878685320413320)) (lf 105016045559963) (lf 122060220711062) (lf 140754603065534)) (node (node (lf 29139809902627) (lf 119858981978166) (lf 29139809902627) (lf 29139809902627)) (lf 140200551833775) (lf 53332690034775) (lf 3277089)) (node (node (lf 3020251173) (lf 139652607492186) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 7315677221) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 139654620758136) (lf 4228243499) (lf 4228243499)) (lf 972891882211803272) (lf 8121098343)) (node (node (lf 1543675923) (lf 15435874309) (lf 1543675923) (lf 1543675923)) (lf 104465954168982) (lf 101553310987325458780586000) (lf 1144045712696983726)) (node (node (lf 10537361557) (lf 15436226662) (lf 10537361557) (lf 10537361557)) (lf 68723570810925) (lf 14564384969) (lf 3219847)) (node (node (lf 96218610196643) (lf 109964048269376) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 123710025162959) (lf 3522869))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (lf 8781505959783715651750) (lf 981897982156300482) (lf 61030076801067)) (node (node (lf 10537312403) (lf 12214255623) (lf 10537312403) (lf 10537312403)) (lf 11511308769138242404392) (lf 1744981) (lf 2072789)) (node (node (lf 4228112407) (lf 117659019165736) (lf 4228112407) (lf 4228112407)) (lf 9298023808194401697948) (lf 1558295504352788506) (lf 3195149)) (node (node (lf 89462576903014139050622984) (lf 128656283091016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 46734412161093) (lf 1585320401457315872) (lf 3309887))) (node (node (node (lf 630813) (lf 3408255) (lf 630813) (lf 630813)) (lf 864788446778294416) (lf 15906513101) (lf 68727060930637)) (node (node (lf 963870385950048390) (lf 15435874311) (lf 963870385950048390) (lf 963870385950048390)) (lf 16711688377) (lf 12617996333166656897094) (lf 1153060608667254972)) (node (node (lf 6644080675) (lf 123157382692916) (lf 6644080675) (lf 6644080675)) (lf 69823216672799) (lf 121510733455517) (lf 3277077)) (node (node (lf 102815948431523) (lf 126458199326806) (lf 102815948431523) (lf 102815948431523)) (lf 56630687883331) (lf 876643) (lf 3342667))) (node (node (node (lf 253959) (lf 12214255621) (lf 253959) (lf 253959)) (lf 11363464596172608782356) (lf 14027448519) (lf 69826572574799)) (node (node (lf 50031738707987) (lf 12214255633) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844155546) (lf 66526426882133) (lf 141304359002361)) (node (node (lf 3557138469) (lf 12214730806) (lf 3557138469) (lf 3557138469)) (lf 1581121) (lf 53332690001999) (lf 3211559)) (node (node (lf 11879686315) (lf 136354475212896) (lf 11879686315) (lf 11879686315)) (lf 8486430125394151096454) (lf 1603340847549022244) (lf 3391835)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 58829979639883) (lf 991345)) (node (node (lf 1812127763) (lf 1089648) (lf 1812127763) (lf 1812127763)) (lf 1515577) (lf 123709085556937) (lf 62129856946225)) (node (node (lf 12684894365) (lf 16643981329) (lf 12684894365) (lf 12684894365)) (lf 106115557187757) (lf 14564368585) (lf 3326211)) (node (node (lf 127005338443943) (lf 123158187999296) (lf 127005338443943) (lf 127005338443943)) (lf 5570617411) (lf 140202699612375) (lf 3506487))) (node (node (node (lf 581639) (lf 3539321) (lf 581639) (lf 581639)) (lf 62125695672361) (lf 5436448843) (lf 130307900137643)) (node (node (lf 14295474325) (lf 12885426183) (lf 14295474325) (lf 14295474325)) (lf 106115288719529) (lf 1531272257522515988) (lf 206716306915384)) (node (node (lf 53330676293663) (lf 128654135607336) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244535) (lf 121510733373595) (lf 3326221)) (node (node (lf 792726454291169416) (lf 139651399532616) (lf 792726454291169416) (lf 792726454291169416)) (lf 112713432342723) (lf 141302345490653) (lf 3440961))) (node (node (node (lf 1417361) (lf 3539327) (lf 1417361) (lf 1417361)) (lf 3557187603) (lf 8707854109071898132676) (lf 139104127639757)) (node (node (lf 14564139159) (lf 917511) (lf 14564139159) (lf 14564139159)) (lf 34638710399019) (lf 12617996332616565440534) (lf 210015244632126)) (node (node (lf 3422904355) (lf 136351522422836) (lf 3422904355) (lf 3422904355)) (lf 106115691405487) (lf 139103322218653) (lf 3277079)) (node (node (lf 129205167055019) (lf 138552827412566) (lf 129205167055019) (lf 129205167055019)) (lf 98531217821735768159698950) (lf 6913024067) (lf 3375445))) (node (node (node (lf 1433735) (lf 12885426181) (lf 1433735) (lf 1433735)) (lf 12148056213) (lf 14966972619) (lf 69826438291535)) (node (node (lf 120407060603027) (lf 12885426193) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 53332287332425) (lf 141304358969537)) (node (node (lf 6641602578041397330052) (lf 105565599039546) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806208975238779502624) (lf 69825498701855) (lf 3457321)) (node (node (lf 11879686309) (lf 15435956326) (lf 11879686309) (lf 11879686309)) (lf 1646665) (lf 56631493189671) (lf 3342687)))) (node (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 113813212455107) (lf 991273)) (node (node (lf 10403094675) (lf 16912523388) (lf 10403094675) (lf 10403094675)) (lf 35737953558569) (lf 6107603027) (lf 13577312605488510795824)) (node (node (lf 8117414157133615939732) (lf 17046683665) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 16711950553) (lf 3482023)) (node (node (lf 127005875298467) (lf 136352327729216) (lf 127005875298467) (lf 127005875298467)) (lf 13356277955) (lf 1144037465621479638) (lf 3359035))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (lf 91882494649641645491191824) (lf 7315529805) (lf 129758144315562)) (node (node (lf 47832446984211) (lf 14227767303) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 14832836821) (lf 140754200232120)) (node (node (lf 12953329821) (lf 139649252048936) (lf 12953329821) (lf 12953329821)) (lf 35738356211743) (lf 120960977551514) (lf 3260687)) (node (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (lf 918844288368394372) (lf 141302345474209) (lf 3342661))) (node (node (node (lf 1679493) (lf 1106053) (lf 1679493) (lf 1679493)) (lf 3959840803) (lf 6376005711) (lf 130307833036972)) (node (node (lf 972865490509791368) (lf 16912449543) (lf 972865490509791368) (lf 972865490509791368)) (lf 11584834534455804051498) (lf 122060287959238) (lf 141304358887615)) (node (node (lf 11476967587) (lf 105565330604086) (lf 11476967587) (lf 11476967587)) (lf 140200686117039) (lf 9298167940976811278492) (lf 3244315)) (node (node (lf 1053944578930204834) (lf 128657491050586) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118211393167559) (lf 893027) (lf 3539285))) (node (node (node (lf 139273) (lf 14227767301) (lf 139273) (lf 139273)) (lf 34638307581975) (lf 16040845519) (lf 140203773485287)) (node (node (lf 119857237680274) (lf 14227767313) (lf 119857237680274) (lf 119857237680274)) (lf 68723570860085) (lf 12691900403601495457864) (lf 141304224555201)) (node (node (lf 810742502202318980) (lf 119859250413626) (lf 810742502202318980) (lf 810742502202318980)) (lf 141300197630113) (lf 69825364451407) (lf 3309867)) (node (node (lf 15906218149) (lf 15704391786) (lf 15906218149) (lf 15906218149)) (lf 99135164195684672269221896) (lf 15973802150) (lf 3490145))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4228259887) (lf 16912449648) (lf 4228259887) (lf 4228259887)) (lf 936859236700815496) (lf 991335)) (node (node (lf 1319057) (lf 14630821978) (lf 1319057) (lf 1319057)) (lf 11437260579116744491030) (lf 53331750395977) (lf 140203773452495)) (node (node (lf 2214830101) (lf 15033171985) (lf 2214830101) (lf 2214830101)) (lf 68723839311925) (lf 136904298930391) (lf 3162371)) (node (node (lf 56628540137507) (lf 136351925076026) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933327044768) (lf 123710025195735) (lf 3391797))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (lf 12819226791) (lf 129206509461699) (lf 8120770601)) (node (node (lf 46732801187861) (lf 11275395112) (lf 46732801187861) (lf 46732801187861)) (lf 66524279119913) (lf 5839151123) (lf 2072825)) (node (node (lf 2080595991) (lf 105564391079976) (lf 2080595991) (lf 2080595991)) (lf 139101174472877) (lf 52232909840411) (lf 3227913)) (node (node (lf 1384489) (lf 119860189937736) (lf 1384489) (lf 1384489)) (lf 46734143692867) (lf 53332689952801) (lf 3309885))) (node (node (node (lf 368657) (lf 3539325) (lf 368657) (lf 368657)) (lf 797232803100295312) (lf 15906480331) (lf 8389501035)) (node (node (lf 14429642899) (lf 14630838362) (lf 14429642899) (lf 14429642899)) (lf 16711622837) (lf 52232775720983) (lf 208915598770236)) (node (node (lf 1335331) (lf 116560312827956) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 123709890977949) (lf 3178773)) (node (node (lf 10994736874783114616866) (lf 139652204838996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47834058006599) (lf 9445746397715736690848) (lf 3457353))) (node (node (node (lf 253969) (lf 11275378728) (lf 253969) (lf 253969)) (lf 33538930286613) (lf 7449731143) (lf 62129856929871)) (node (node (lf 1269787) (lf 11275477032) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 1777753) (lf 140754602934462)) (node (node (lf 3557072931) (lf 123157516910646) (lf 3557072931) (lf 3557072931)) (lf 864796144299327662) (lf 53332690034767) (lf 3293473)) (node (node (lf 7315234859) (lf 126458870415456) (lf 7315234859) (lf 7315234859)) (lf 127008023044291) (lf 6644342821) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 7449468971) (lf 139654889193596) (lf 7449468971) (lf 7449468971)) (lf 1663051) (lf 7584145481)) (node (node (lf 1812111379) (lf 15436128358) (lf 1812111379) (lf 1812111379)) (lf 101167352037526) (lf 101553901283135817486237712) (lf 1076488969238724782)) (node (node (lf 12684861595) (lf 15704342545) (lf 12684861595) (lf 12684861595)) (lf 68723570810909) (lf 16711885015) (lf 3227907)) (node (node (lf 100616656707747) (lf 116561118134336) (lf 100616656707747) (lf 100616656707747)) (lf 5033730115) (lf 140202833862871) (lf 3359031))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (lf 1450033) (lf 1053955576194228418) (lf 13355938164705535475786)) (node (node (lf 12147925139) (lf 12214919222) (lf 12147925139) (lf 12147925139)) (lf 106115288719541) (lf 48933972369429) (lf 2072757)) (node (node (lf 6375596055) (lf 119858042454056) (lf 6375596055) (lf 6375596055)) (lf 9298010295745849426076) (lf 12765570287405265141786) (lf 3244301)) (node (node (lf 97318121824421) (lf 13422690376) (lf 97318121824421) (lf 97318121824421)) (lf 5704851525) (lf 1585320401457250336) (lf 3350935))) (node (node (node (lf 630829) (lf 3441023) (lf 630829) (lf 630829)) (lf 3691421747) (lf 14832738501) (lf 68727060930605)) (node (node (lf 12416376981) (lf 15436144742) (lf 12416376981) (lf 12416376981)) (lf 16711622825) (lf 103366625961301253300994070) (lf 2089087)) (node (node (lf 2886000675) (lf 126455917625396) (lf 2886000675) (lf 2886000675)) (lf 96111964126363120197550110) (lf 139103053766861) (lf 3162391)) (node (node (lf 129205167038635) (lf 128657222615126) (lf 129205167038635) (lf 129205167038635)) (lf 56630687948871) (lf 811075) (lf 3178833))) (node (node (node (lf 9961593105864873607174) (lf 12214902838) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11363446580124630417428) (lf 14966989007) (lf 69826572574767)) (node (node (lf 10404224882845128286226) (lf 12215001142) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366643761306) (lf 53332287348809) (lf 141304359002337)) (node (node (lf 95119098552483) (lf 136351656640566) (lf 95119098552483) (lf 95119098552483)) (lf 35738356260897) (lf 69825498701911) (lf 3227943)) (node (node (lf 11611234469) (lf 138553498501216) (lf 11611234469) (lf 11611234469)) (lf 8486466154191170060422) (lf 1892455) (lf 3440987)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (lf 91277957943850287122169894) (lf 58829979607107) (lf 925769)) (node (node (lf 3422740499) (lf 16643981317) (lf 3422740499) (lf 3422740499)) (lf 35737953558581) (lf 1008921229322190992) (lf 7584211025)) (node (node (lf 14832378013) (lf 16644186232) (lf 14832378013) (lf 14832378013)) (lf 106115557187741) (lf 16711885013) (lf 3350935)) (node (node (lf 127005875314855) (lf 126456722931776) (lf 127005875314855) (lf 127005875314855)) (lf 6644359235) (lf 140202699612367) (lf 3522871))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 62126769446957) (lf 5167996997) (lf 130857723322570)) (node (node (lf 7822230220957683957892) (lf 12886007872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953526455) (lf 12544182333624451366932) (lf 17249018073)) (node (node (lf 53330676293661) (lf 11275206696) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244511) (lf 122610245001371) (lf 3162383)) (node (node (lf 828755251310133384) (lf 117661971955796) (lf 828755251310133384) (lf 828755251310133384)) (lf 117111478853827) (lf 141302345490641) (lf 3522881))) (node (node (node (lf 1679505) (lf 57349) (lf 1679505) (lf 1679505)) (lf 3959873587) (lf 1695823) (lf 139104127639725)) (node (node (lf 10805747849) (lf 1106032) (lf 10805747849) (lf 10805747849)) (lf 33539064487979) (lf 122610110881991) (lf 210015244501054)) (node (node (lf 6644129827) (lf 138550545711156) (lf 6644129827) (lf 6644129827)) (lf 140200686117051) (lf 9298167940976811344076) (lf 3326231)) (node (node (lf 129205167022243) (lf 139652339056726) (lf 129205167022243) (lf 129205167022243)) (lf 113812943986883) (lf 6913024035) (lf 3391829))) (node (node (node (lf 1695879) (lf 12885991488) (lf 1695879) (lf 1695879)) (lf 846777897163456660) (lf 16040714443) (lf 69826438291503)) (node (node (lf 120409073885339) (lf 12886089792) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311931) (lf 66526963769429) (lf 141304358772929)) (node (node (lf 774711505958748292) (lf 109963645616186) (lf 774711505958748292) (lf 774711505958748292)) (lf 11806208975238511067168) (lf 52232909938767) (lf 3195179)) (node (node (lf 12685025453) (lf 136354877866086) (lf 12685025453) (lf 12685025453)) (lf 44535120453701) (lf 13208364209366475784230) (lf 3375457)))) (node (node (node (node (lf 73733) (lf 3424627) (lf 73733) (lf 73733)) (lf 16040468655) (lf 120410416455883) (lf 598057)) (node (node (lf 10403111059) (lf 17046683653) (lf 10403111059) (lf 10403111059)) (lf 66524816023607) (lf 5704933443) (lf 811091)) (node (node (lf 2214846491) (lf 17046839422) (lf 2214846491) (lf 2214846491)) (lf 139100906021021) (lf 16711885001) (lf 3514795)) (node (node (lf 127005875364007) (lf 138551351017536) (lf 127005875364007) (lf 127005875364007)) (lf 13624713411) (lf 1144037465621479630) (lf 3391803))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318524526761) (lf 7315497029) (lf 130857655943338)) (node (node (lf 47832447049751) (lf 14228185172) (lf 47832447049751) (lf 47832447049751)) (lf 16711622839) (lf 14832804037) (lf 2072701)) (node (node (lf 15100813469) (lf 100067638165556) (lf 15100813469) (lf 15100813469)) (lf 69823350956087) (lf 122060489179290) (lf 3293455)) (node (node (lf 32438613270563) (lf 128657088397396) (lf 32438613270563) (lf 32438613270563)) (lf 954873085387358340) (lf 141302345375905) (lf 3162439))) (node (node (node (lf 1417373) (lf 1187845) (lf 1417373) (lf 1417373)) (lf 1482805) (lf 7449747535) (lf 138554371571884)) (node (node (lf 972878685320429716) (lf 16912539772) (lf 972878685320429716) (lf 972878685320429716)) (lf 11584834534455804051482) (lf 122060287959190) (lf 141304358756543)) (node (node (lf 11476983971) (lf 109963377180726) (lf 11476983971) (lf 11476983971)) (lf 105015911309487) (lf 9298154428528259072156) (lf 3277083)) (node (node (lf 1053944579064422562) (lf 14630649946) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486189767) (lf 811077) (lf 3359063))) (node (node (node (lf 270353) (lf 14228168788) (lf 270353) (lf 270353)) (lf 11437260579666835947558) (lf 8781650092566125297862) (lf 131407411994831)) (node (node (lf 1286173) (lf 14228267092) (lf 1286173) (lf 1286173)) (lf 68723570860077) (lf 123709622509781) (lf 141303956119745)) (node (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (lf 7121298999747529801888) (lf 69825364451359) (lf 3457327)) (node (node (lf 15906349229) (lf 136355146301546) (lf 15906349229) (lf 15906349229)) (lf 110514274869385) (lf 15503769766) (lf 3514795))))) (node (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 17046683760) (lf 7449485359) (lf 7449485359)) (lf 972888033719779464) (lf 843849)) (node (node (lf 1450129) (lf 15033171973) (lf 1450129) (lf 1450129)) (lf 105015642742935) (lf 62128917192781) (lf 140203773452463)) (node (node (lf 4093911069) (lf 15033573472) (lf 4093911069) (lf 4093911069)) (lf 68723839311917) (lf 15101272279) (lf 3187075)) (node (node (lf 56628540203047) (lf 138550948364346) (lf 56628540203047) (lf 56628540203047)) (lf 9445602263833815416992) (lf 123710025195727) (lf 3424565))) (node (node (node (lf 1220741) (lf 3375481) (lf 1220741) (lf 1220741)) (lf 16040452263) (lf 129207314800843) (lf 1925227)) (node (node (lf 10182836931262867980292) (lf 12080021511) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 66524816023593) (lf 6107586627) (lf 2040021)) (node (node (lf 4228112411) (lf 109962437656616) (lf 4228112411) (lf 4228112411)) (lf 139101174472861) (lf 1558297154224275530) (lf 3260681)) (node (node (lf 26940786663461) (lf 123158724870216) (lf 26940786663461) (lf 26940786663461)) (lf 46734412128323) (lf 1585320401457315920) (lf 3162431))) (node (node (node (lf 630801) (lf 3359103) (lf 630801) (lf 630801)) (lf 864788446912544912) (lf 14027432133) (lf 68726792478797)) (node (node (lf 14429905047) (lf 15033171975) (lf 14429905047) (lf 14429905047)) (lf 12953526441) (lf 52232641470535) (lf 208915598770236)) (node (node (lf 2617548835) (lf 117659824472116) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 121510733455565) (lf 3195157)) (node (node (lf 102816082665643) (lf 119861129461846) (lf 102816082665643) (lf 102816082665643)) (lf 56630687899719) (lf 9445746396616225063072) (lf 3195211))) (node (node (node (lf 385041) (lf 12080021509) (lf 385041) (lf 385041)) (lf 31339638464533) (lf 7449862223) (lf 62129856929839)) (node (node (lf 50031738724379) (lf 12080021521) (lf 50031738724379) (lf 50031738724379)) (lf 104466222637226) (lf 53332287348821) (lf 1153061708313116862)) (node (node (lf 29140078370853) (lf 126456051843126) (lf 29140078370853) (lf 29140078370853)) (lf 1144019871287689390) (lf 69825498701915) (lf 3326241)) (node (node (lf 3288703013) (lf 128657893703776) (lf 3288703013) (lf 3288703013)) (lf 127008023109831) (lf 892965) (lf 3211609)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 58829040083011) (lf 7584145449)) (node (node (lf 3422724115) (lf 15704563818) (lf 3422724115) (lf 3422724115)) (lf 855785096552431766) (lf 114912858317001) (lf 1144045712696787118)) (node (node (lf 14832345243) (lf 917521) (lf 14832345243) (lf 14832345243)) (lf 95507501207548606221221916) (lf 123709622493385) (lf 3260675)) (node (node (lf 127004935774371) (lf 117660629778496) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 140202833862863) (lf 3408183))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (lf 35737416622121) (lf 1053962173398212802) (lf 13355938164705535475754)) (node (node (lf 14295408787) (lf 12482723847) (lf 14295408787) (lf 14295408787)) (lf 101717107974313) (lf 48933972254741) (lf 1745077)) (node (node (lf 6375858207) (lf 123156577386536) (lf 6375858207) (lf 6375858207)) (lf 9298023808193998979228) (lf 122610379350219) (lf 3260685)) (node (node (lf 6789194545579406164104) (lf 136352864600136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5704884293) (lf 12986944728738332016672) (lf 3375425))) (node (node (node (lf 9887797121271134814212) (lf 3473791) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959857203) (lf 15906480325) (lf 8389501005)) (node (node (lf 14563860629) (lf 15704342535) (lf 14563860629) (lf 14563860629)) (lf 9150449853405433594024) (lf 12617996333166656897046) (lf 69826438225983)) (node (node (lf 3422871587) (lf 128654940913716) (lf 3422871587) (lf 3422871587)) (lf 96114251527134608588390430) (lf 139103053766813) (lf 3211543)) (node (node (lf 102816082649251) (lf 14362214486) (lf 102816082649251) (lf 102816082649251)) (lf 98530627489893313900199942) (lf 811043) (lf 3244369))) (node (node (node (lf 1433745) (lf 12482723845) (lf 1433745) (lf 1433745)) (lf 11363464594523139899412) (lf 16040730831) (lf 69826438324327)) (node (node (lf 10404368998033204142098) (lf 12482723857) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466155389082) (lf 66526963769431) (lf 141304359002305)) (node (node (lf 99517145063587) (lf 138550679928886) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238779568176) (lf 53332690001951) (lf 3309863)) (node (node (lf 12684992683) (lf 139653010145376) (lf 12684992683) (lf 12684992683)) (lf 8486466157489772093574) (lf 7449927751) (lf 3490139)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 12175256455500821782594) (lf 925737)) (node (node (lf 82814444134824463330082835) (lf 16644087928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 31339772813353) (lf 1008921229322158224) (lf 7584210993)) (node (node (lf 14832345237) (lf 16912449553) (lf 14832345237) (lf 14832345237)) (lf 139101174472891) (lf 136904298930377) (lf 3416479)) (node (node (lf 100617059360931) (lf 128655746220096) (lf 100617059360931) (lf 100617059360931)) (lf 6644392003) (lf 140202699579599) (lf 3178809))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (lf 62126769446953) (lf 7315497035) (lf 130857723322538)) (node (node (lf 1237015) (lf 13422362631) (lf 1237015) (lf 1237015)) (lf 136902151184567) (lf 1531270608053633044) (lf 17249018041)) (node (node (lf 10625612834976808796176) (lf 136350717116456) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 69823350956091) (lf 122060556427466) (lf 3211535)) (node (node (lf 828759099802173576) (lf 119860995244116) (lf 828759099802173576) (lf 828759099802173576)) (lf 117111747289283) (lf 141302345474265) (lf 3547567))) (node (node (node (lf 1286277) (lf 1105925) (lf 1286277) (lf 1286277)) (lf 3691405347) (lf 5436465227) (lf 138554371817676)) (node (node (lf 14564139169) (lf 16643981319) (lf 14564139169) (lf 14564139169)) (lf 33539064487963) (lf 122610110881943) (lf 1720444884026638398)) (node (node (lf 87650737709102135901454371) (lf 139650057355316) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691372719) (lf 8265136760400524181660) (lf 3162395)) (node (node (lf 837765199746654370) (lf 123159932829786) (lf 837765199746654370) (lf 837765199746654370)) (lf 118210990497987) (lf 7181459523) (lf 3424597))) (node (node (node (lf 1695919) (lf 13422362629) (lf 1695919) (lf 1695919)) (lf 1499191) (lf 14966972615) (lf 110620845065368920025317422)) (node (node (lf 120409073868947) (lf 13422362641) (lf 120409073868947) (lf 120409073868947)) (lf 33539064504365) (lf 66526426865737) (lf 141304224751841)) (node (node (lf 810740302977712260) (lf 116560715481146) (lf 810740302977712260) (lf 810740302977712260)) (lf 11806208974138999439392) (lf 69825364451415) (lf 3244331)) (node (node (lf 15906250925) (lf 138553901154406) (lf 15906250925) (lf 15906250925)) (lf 48933166964805) (lf 131407143297191) (lf 3408225)))) (node (node (node (node (lf 172037) (lf 3473779) (lf 172037) (lf 172037)) (lf 11745452199) (lf 120410282221763) (lf 8121098313)) (node (node (lf 84672462880915) (lf 17046741118) (lf 84672462880915) (lf 84672462880915)) (lf 66524279136297) (lf 5704933395) (lf 811059)) (node (node (lf 2214846487) (lf 98967321215016) (lf 2214846487) (lf 2214846487)) (lf 106115557138605) (lf 9150593986187843240136) (lf 3547567)) (node (node (lf 6715398561535624495238) (lf 139650862661696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624729795) (lf 1144037465621446862) (lf 3440955))) (node (node (node (lf 9740205138888510980100) (lf 3441021) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751783085) (lf 14027432139) (lf 1941613)) (node (node (lf 10256632915856606773254) (lf 14362001415) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 106115288703145) (lf 121510330671253) (lf 25502392428)) (node (node (lf 123708011454621) (lf 102266661453876) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956079) (lf 123709890978005) (lf 3326223)) (node (node (lf 58827831877675) (lf 14227996756) (lf 58827831877675) (lf 58827831877675)) (lf 954875284410613892) (lf 9445746397716005191888) (lf 3227975))) (node (node (node (lf 1679517) (lf 1089553) (lf 1679517) (lf 1679517)) (lf 33538661834773) (lf 5302214727) (lf 1957999)) (node (node (lf 972878684649324680) (lf 17046683655) (lf 972878684649324680) (lf 972878684649324680)) (lf 11584825526706189451290) (lf 118761685827734) (lf 140203773386943)) (node (node (lf 93469629776035) (lf 116560447045686) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866551) (lf 9298167940976408625308) (lf 3178785)) (node (node (lf 1417261) (lf 136354072559706) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 811045) (lf 3408215))) (node (node (node (lf 401425) (lf 14362001413) (lf 401425) (lf 401425)) (lf 11437260579666835947542) (lf 1712209) (lf 131407411994799)) (node (node (lf 2214830107) (lf 14362001425) (lf 2214830107) (lf 2214830107)) (lf 68723570860061) (lf 119311441764553) (lf 1157564759124410592)) (node (node (lf 30239321546787) (lf 126456320278586) (lf 30239321546787) (lf 30239321546787)) (lf 9445602264933595545776) (lf 69825364418639) (lf 3178801)) (node (node (lf 8707709976289488486564) (lf 138554169589866) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614601) (lf 130857387475110) (lf 3375461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27044e884e713d5 0x13d427589c8941f 0x26d427789b89423 0x27ca507ca0f1422) (w 0x280a508c6050c26 0x2844509c9f50c06 0xa6414e8940942b 0x13bc27889a6942f)) (q (w 0x272427c89a29433 0x182c4df4a199432 0xa9c4904a1b9376 0x256a50fc95b143b) (w 0x182c4b34a218546 0x289650786b29447 0x137a513c61313d1 0x63c2fe4a29818e))) (q (q (w 0x182c14e89989457 0x184c4f54a2d8d66 0x28c638c883e945f 0x1cdc0364a338d7e) (w 0x1c2441b8736946b 0x61c51bc00500da 0x108c1d04a39830a 0x269a51ec3d51477)) (q (w 0xf7c26d4a3f875a 0x290e18286c09483 0xd0c3694a458c92 0x292618882e8948f) (w 0x109c525c5950a6d 0x19543298062949b 0x195651789e88ca7 0x2852517c6eb0dc5)))) (q (q (q (w 0x1bac3704a4f8d0e 0x294e424878c94a3 0x13c38288350e51 0x18ea52bc00514ab) (w 0x1c140024a598852 0x13c385872a8e0b 0x57a52dc7370e57 0x11140314a5d844a)) (q (w 0x297e31b863d03fa 0x2952530c54d00c5 0x1f4a52ac00502d6 0x180c4f24a638e42) (w 0x1c240024a6593d2 0x9aa533c70b0146 0x26e2534c7170f0a 0x298c3ee4a3f947e))) (q (q (w 0x29b626784b314d7 0x14e2537c615134d 0x205c4034a7181ee 0x2f405d8a38900f) (w 0x29d630189e894e7 0x14ea53bc2bd0511 0x8a403c4a79888a 0x20e4424880894f7)) (q (w 0x172c322862c94fb 0x172c320862e94ff 0x2a0e0ea863c9503 0x2a16343847900f1) (w 0x70a53dc47914f5 0x17340024a878406 0x9a2385c70b0e12 0x1de2544c24f05f6))))) (q (q (q (q (w 0x2a2e3ae8779901e 0x12d2546c4ff09bd 0x20943df4a8f8936 0x2a461ef85fc8f7f) (w 0x1f84549c82d1099 0x2a361ef8a8c952b 0x2a5e010801f04d9 0x1db23cdc7210f35)) (q (w 0x164c271476d904a 0x2a6e42488469533 0x20f43ea4a9d904e 0x1f643fe8788953f) (w 0x2a8e38e87d89543 0x18a54eca9d0d65 0x20a43594325864a 0x1e2a552c7d50e2e))) (q (q (w 0x14fc29c478b8e3e 0x2aa6214853c954f 0x2aae39088470da5 0x1372556c2ad0515) (w 0x159c36a4aaf8ac2 0x2ace1aa8a489563 0x9f455aca530f05 0x8400f824d04da)) (q (w 0x1b4c3348890956f 0x8c00f8a8e9573 0x2aee41e883a951f 0x12e443d4abd9052) (w 0x2afe011801f0d4e 0x2b062c884270a79 0x1a8c3c188491031 0x1c6e38d87729587)))) (q (q (q (w 0x12d23b9c2f50d85 0x1a4c3604ac58932 0x1ec441f86d306de 0x1c8438b8719108e) (w 0x8c00f8ac48d27 0x1e143498786958b 0x7c18282710f06 0x211c36a46938042)) (q (w 0x19ac3684ac78e42 0x132c23286d09593 0x2b1e56387829597 0x1cdc3acc8370eb1) (w 0x1b4a39bc06d01de 0x1eca566c6d508ce 0x1d5a567c82b105a 0x1c644154757906a))) (q (q (w 0x1e3442487ae95a3 0x2b4e1ef84e08f1b 0x2002549ca930da5 0x161426e4801907a) (w 0x2b5e41e878495ab 0x16bc56cc45d0da1 0x2b7656b87b095b7 0x210a531ca63108d)) (q (w 0x2b7e3ec86c30e3a 0x11dc570c22500f1 0x137426f828d0516 0x1b4454d87f495c7) (w 0x2b9e1ef85f895cb 0x165c574c6850dc1 0x2bb62b686d495d7 0x17ea577c35f05d1)))))) (q (q (q (q (q (w 0xd441454af1832a 0x2bd632285ea95e7 0x1f5a57bcac510f5 0x2b7c5624af99462) (w 0x28c6518878695bf 0x1b0a556c3591559 0x2bf61388afb9462 0x1b4257fca9b0ffd)) (q (w 0x3dc1774b018ce6 0x2c1632486be9607 0x2c1e19e828b10d5 0x1fda584c39b07d5) (w 0xb723eac7d5107a 0xcc45764b0b85f6 0x1b438a873e961b 0x12e239fc7f30e2b))) (q (q (w 0x2b623f9c023003e 0x20d43af445b88b6 0xc1444c474d8e9a 0x2c3e32486c095b3) (w 0xd3439d880f0f51 0x21243ee47a980da 0x1f8641687e09623 0x2bb454aca950995)) (q (w 0x2c5619e86d49627 0x226458bc3050d85 0x158458a889d0dd6 0x1c64423883f09ba) (w 0x9b43c187870e42 0xb2c4358873049a 0x2dc010801f057a 0x2c6628686a910ce)))) (q (q (q (w 0x2bf6010801f15f9 0x19243688aff0bd5 0x1bcc44e88910cd2 0x172457e830510e6) (w 0x13cc43b83df1116 0x2bf257fc0230042 0x1bf44398b1b860a 0x22642b08aff110e)) (q (w 0x1a9426e84df10f6 0x1aa443380b70d4e 0x2bfe44a887f0a1a 0x9b4579824d10d5) (w 0x1c7417d878910de 0x2c6c3ec8afd10e6 0x7c35288990fe6 0x2bfc353887b0042))) (q (q (w 0x219c05b887f1632 0x2c5257ec8950d52 0x2b641b74aff8ada 0x8dc0d5827b0dd6) (w 0x2b66010801d1122 0x60c32f85fb1115 0xcf455b86d302fa 0x1dc43d88ad9113a)) (q (w 0x1e143908717108e 0x218c126826d0f06 0xb2c166886b10e6 0x219c010801f057a) (w 0x1a9c43d47718d52 0x1a9444c478589ce 0x1aa443388479636 0x1f5c3248a32956f))))) (q (q (q (q (w 0x1e163c28abf957e 0x21cc37c88991122 0xcc45834ab7956e 0x2264448889d0d26) (w 0x1bf437b86f110e6 0x2bf43b88ab7110e 0x22543548867016e 0xb2c42388728d27)) (q (w 0x1aec35488670ee3 0x145457b4ab78a1a 0x2bcc4354ad989ca 0x9b4544824d10de) (w 0x22643ec871d0f12 0x7c35d86a515b2 0x211c43980b70042 0x219c55b887f0ee2))) (q (q (w 0x1a4e44a86930d52 0x1dc643386a91129 0x217442b850d15c5 0x139c56f4847816e) (w 0x217654d883890af 0x224444e8a451572 0x222c42b88870de2 0x22641988195060a)) (q (w 0x1a94145828d10f6 0x218c423887f0d4e 0x2dc14a82a110d6 0x217435f48578526) (w 0x158432486d5156f 0x211c435827909ba 0x211e14980b70a1a 0x2244423878510fd)))) (q (q (q (w 0x1bcc4438899113a 0x215c43986fd0df2 0x1dc634988950ee2 0x139444c8abf1121) (w 0x1dc414986bb0d4a 0x17ea349c8950d26 0x81c1ba477182fa 0x211e1a18aec8f0b)) (q (w 0x180242bc17d04f9 0x205c3e2486b8786 0x2ae60c6828c8f8b 0x1aca55fc29d0d65) (w 0xf742fc4ad98546 0xb1c0a080e095bf 0x2bde1ac86e495c7 0x206431685230d45))) (q (q (w 0x1b1441c87211012 0x20262a78a608a47 0x29863038609124d 0x29844d4861d1261) (w 0x26b430e893494c3 0x2c1e30e887895fb 0x249a58cc6031395 0x2bf430a8b1b8c2e)) (q (w 0x2c7622683be95fb 0x2c7e3708a7b0dc9 0x2c8609f85530b85 0x17ea591c2b30511) (w 0xc9c1924b258332 0x2c9e0ca81b6864b 0xca6195805d0651 0xcae1ce8441077d))))))) (q (q (q (q (q (q (w 0x3ac20a841114ad 0x704294852701ce 0x1fc440841c1837e 0x2ca603686770e7a) (w 0x2442595c61511f1 0x191435f4b2d8c26 0x2cc61e384ca965f 0x2caa382c7070e09)) (q (w 0x245448887078a3a 0x28cc4154b2b965a 0x1ca6394804e9057 0x9a2519cb2d1229) (w 0x2cb6151824f05e6 0x9fa599c2f306e1 0x296c0364b35849a 0x1c2641b870894b7))) (q (q (w 0x1e4259bc0050ed6 0x2ce613e8a939526 0x9fa59dc6450d81 0xa4c3594b3d8666) (w 0xab61568386967f 0x12642598af90d89 0x2d0e2b686d09683 0x2ac238fc71f0f69)) (q (w 0x10b429e47b5866e 0x2d1630989149563 0x1b425a3c19b0c01 0x12642594b498cbe) (w 0x2d3615d828c9697 0x169a5a7c6630da1 0x12642584b518ac6 0x2d561d684b096a7)))) (q (q (q (w 0x209a5abcaa51695 0x12645364b599622 0x1aa448a84eb14db 0x2d6e05b89010142) (w 0x2d7604480830815 0xe8c5ae83ad11f1 0x1f7439087d30962 0x240424c84eb099e)) (q (w 0xb140714b5d816e 0x20c5ad8b5d122a 0x19ec0ec4b5b810a 0x247447886e305de) (w 0xcc419e83331216 0x14c140827f0306 0xefc201405380de 0x134c27483c311f2))) (q (q (w 0x1e4c38e87e3099e 0xb2c47288f500a6 0x2740718293059a 0x93400980150132) (w 0x15443088ed0196 0x22404280831142 0x2dc47e89010932 0xaf405a80e280a7)) (q (w 0x14443080530186 0x2d6c47480850106 0x23f42b085b300a7 0x209c59f80e280df) (w 0x29b43ee80a10e42 0x1bc48a84eb099e 0x12642b080850106 0x1be05b88fd1202))))) (q (q (q (q (w 0x2d7448a86eb00a5 0x144037859f0abe 0x23f42b0807100aa 0xc140b4827080a7) (w 0x2d2a037c6a51232 0x1c7447c87d909d2 0x1bc1df87890816 0x224041805510c2)) (q (w 0x239447a801511fa 0xb3416580a1016a 0xa4c35488e901b6 0x214041805110c2) (w 0x21407080531202 0x2d5a02ac08300a6 0x38406d82930142 0x13ac02980850106))) (q (q (w 0x23f44808055122a 0x132c53584b080a7 0x15624c83c7075a 0x1be3ef883d1035) (w 0x1e4a029cb2b00a5 0x382038c7e30ffa 0x2a9425943c7818e 0x1c8641688048e3b)) (q (w 0x21343c4c82d0f21 0x1e4619e8b1504fa 0x13cc3ecc4890b4d 0xf7c28484088fbb) (w 0x242a402c0890106 0x23e45a288050c06 0x14e48880530c2a 0x9a2402c24d04d1)))) (q (q (q (w 0xaf407048a182d2 0x23d655d87f691e3 0x14a47cc5ab0d86 0x1b42029cb450d4e) (w 0x242e35f890190ba 0x244248ec85d0d85 0x1a4431a405380a6 0x21143c5826894d7)) (q (w 0x2c5a536c6c302d2 0x20a438bc7171076 0x2cae17d86c2954b 0x1c6638c87871141) (w 0x2ac259fca7d0c5d 0x1afa5a2c01501ee 0x1ff43fd4b578c86 0x2d6e3778af68ff7))) (q (q (w 0x9f239cc73900d9 0x1b42539c27f14e6 0xcdc3694b5d952a 0x205640b881496bf) (w 0x1f625b0c3c30995 0x27455847d989da 0x1edc3ca4b63802a 0x20fc3c4827e8f2b)) (q (w 0x2d9e06384dc96cb 0x2d925b4c4ff1481 0x2d961268b17052a 0x2bf2472c61711c9) (w 0x20b44014b6b859a 0x2db633d86e09007 0x20b43eb4b6f8de2 0x1afc57c84b08faf)))))) (q (q (q (q (q (w 0x2dce32483ad16e3 0xa425bac83f0d89 0x93c1344b7786be 0x1cec407875296f3) (w 0x1c0a5bdc06d017e 0x2df637486e106aa 0x1be351806f0995 0x1cd25bfc39d0859)) (q (w 0x172c4f84735906a 0x181c4d14b818b92 0x2e1646c80789707 0x2e1e127824d12b1) (w 0x2d56279849b16a9 0x25dc4ba897d12f6 0x2e2e1b086e29713 0x169a570c03915c1))) (q (q (w 0x1a8a1fbc3f707ea 0xccc13e481b9036 0x2e3e14d8255171b 0x2e464c082f5132d) (w 0x132a5c9c4e716a5 0x2e562b585af08b2 0x154e2a8855300c5 0x25f411b833706dd)) (q (w 0x2e5e49789e913de 0xd2c5ccc5810da9 0x1b0c08385aa9737 0xa425cec83f0ff2) (w 0xcdc4ad4b9f8336 0x2e8e52386d31743 0xa225d2c1951645 0x20d43de4ba7832a)))) (q (q (q (w 0x195c03086588f7b 0xb9c0868a5e8caf 0x12844db465985de 0x2eae32489be9753) (w 0x1aea5d6c47b00f1 0x180c4df4baf8dfa 0x1ba25d9c9bb1763 0x7541734bb58b26)) (q (w 0x2ee633786d0976f 0x2eb25ddc5090d75 0x17f42fc84db0326 0x1ba25d6c3df0a12) (w 0x20ec3604bbd8cbe 0x1042054bbf907a 0x10428e80e09783 0x2f160ae82e69787))) (q (q (w 0x5e25e3c04101b1 0x42c05a4bc982b6 0x147435d4bcb8136 0x2f3e0e982e6979b) (w 0x1aea384c7090009 0x21745ab4bd18a1a 0x1f7a5eacb4f17a7 0x190c3604bd79576)) (q (w 0x20f441d8b0e97b3 0x2f7625084ca97b7 0x1fc43984bdf8aee 0x15cc36a4731809e) (w 0x9f25f1c34b17c3 0x1b0a5f2c2130422 0x16343724be7861a 0x1cd639a806c97d3))))) (q (q (q (q (w 0x1bcc5f5c6131381 0x2fbe1ee807897db 0x2fbc5f8c6151341 0x23f42fd85f90326) (w 0x271433489bb117a 0x20a25f6c65f17da 0x1040db4bbf977e 0x2fb65f689be97df)) (q (w 0x2f325f9c2c706fd 0x2fae4df8beb0592 0x2fb64df8bf117da 0x26fa405c83d1015) (w 0x2fd64e08bf18c26 0x9a43c3c82d0f0d 0x268430a89be97ef 0x2fee02080e297f3))) (q (q (w 0x20f441d8b05137d 0x26d45a18bfd9096 0x23f445e8bb3175a 0x270c4e28bed1372) (w 0x2fd437986f90dfa 0x2efc35948fd97d6 0x203640b880c975b 0x102247ec8fd17f1)) (q (w 0x20ec35f4bbf8082 0x19f431a483b907a 0x4ec1c34beb884e 0x2ffe28d86ba97db) (w 0x382600c3e70c01 0x1841974c038082 0x301e08c855f180b 0xcaa604c1eb048d)))) (q (q (q (w 0x11045bf432b8056 0x2f2e0138bca96ff 0x5da0b9c02902e5 0xa40ba41778052) (w 0x5e6014817882eb 0xeea1e0c02b0781 0xac1df43bb8056 0x68601c81a0877f)) (q (w 0x50a0d1c0390345 0xa40bd4143810a 0x91e043824682f7 0x67a065c0370195) (w 0xec53d419f8072 0x2a1e0f08a8694f7 0x922125c0870495 0x21c1224249810e))) (q (q (w 0x2d601380b4848b 0xef224ac0890929 0xec1f543bd8056 0xfbe01d83ee87d7) (w 0xfa21f6c03b07d9 0xec1f843e98076 0x226044849687e3 0x2c2224bc02b1639)) (q (w 0x21c6044b098076 0x2c760f68bc8810f 0x1232053c01f014d 0x7401e448d8102) (w 0x7600e803e807b 0xec201fc0810915 0xcc1e843b18046 0xf4e01983d287a3)))))))) (q (q (q (q (q (q (q (w 0x6221e7c033079d 0xbc05f41898062 0x2a600f80a8817f 0x4da09cc07d0271) (w 0x1fc11c413780fa 0x8ee03f823a8473 0x2a12060c02f0181 0x13bc56c448b8076)) (q (w 0x2b6637d8b20950b 0x2f32590c2cd1785 0xec58f4bc3859a 0x289651289ea963f) (w 0x1251cc0311471 0x1c3c002470d8e1a 0x1c4638880048e1f 0x13a002c7130009))) (q (q (w 0x1cb402747138e5e 0x13e399804e8e5b 0x1b2397c73b00d9 0x1d0404b406d8e7a) (w 0x25e3a180968e67 0x8520abc76902ad 0x1ee41cc42158efa 0x1cee40f86a28733)) (q (w 0x1a8a39ec8190d45 0x20843514741903a 0x1a8e41186a28e87 0xe6210ac8170429) (w 0x1ff43f14399902e 0x1df63fe87ee8ed3 0x25a3d0c7b70f41 0x21243f440978f6e)))) (q (q (q (w 0x1cce42487328f6f 0x1cf20abc84902ad 0x20f43ce473d9092 0x1ee641e87ea8f3b) (w 0x1d023f1c83d1035 0x20d43d34741905a 0x1d1e41b87468f4f 0x1f1a3bac8370ee9)) (q (w 0x209439247c7906e 0x1d2641287488e4b 0x1c323a8c8250ea1 0x203c393470d904a) (w 0x1f0640787c08e4f 0x1c3a3e4c80f0f91 0x203c389470f901e 0x1cbe407872e8e27))) (q (q (w 0x1c423b2c7f10ec9 0x1fc403647118fe2 0x1d563d6875480db 0x123b3c7ad0ecd) (w 0x1eb402740058f5a 0xde01b8018809f 0x6203ac0750031 0xe400c4035806a)) (q (w 0xee01d80188073 0x62039c0730031 0x22c400c47ad918a 0x1fae45280188fd3) (w 0x623f7c8cd0031 0x22e400c47f19152 0x203e46880188ffb 0x6240bc8e10031))))) (q (q (q (q (w 0x232400c481991b2 0x207646e80189037 0x6240fc8ad0031 0x22f400c4821916a) (w 0x209646080189047 0x1e200cc8d50031 0x3c03c400d801a 0x460088078801f)) (q (w 0xf203cc85b00f1 0xb400e403d805a 0xb603d803c803b 0x21a00ec07b0039) (w 0xa458e403d842e 0xd6012803480f7 0x1eb203cc86100f1 0x21c43f44087910a))) (q (q (w 0x1fa643287ea8f5b 0x1fc23f5c88d0fdd 0x21e43fe47ef90d2 0x1ff6447880e8fe3) (w 0x2062407c89f102d 0x222440d4817912e 0x206e44d881c9033 0x208240ec86d103d)) (q (w 0x21f4411481f90ea 0x208e44088249043 0x15200cc8930031 0x139c5a0405589d2) (w 0x1e363c6836e904b 0xccc14d818304fa 0x7b40b9482d84aa 0x18d40f8863c82e7)))) (q (q (q (w 0x20de21483a0906b 0x20f6199829b06dd 0x212612782a11141 0x14bc2a5883500c5) (w 0x21860b48a8890b7 0xa220b9c15b02e5 0x21c64b6881702ba 0x221631a88350cb9)) (q (w 0x223e01d80390c01 0x19244308a310d81 0x13bc4a9489385f6 0x18da450c94b128e) (w 0x229612281f703d6 0x14e029854710b5 0x1b5242dc0750b3d 0x19144fd48a98686))) (q (q (w 0x198431648ad8c92 0x22d63228a009163 0x22e636a88a91741 0x22f619b834312b5) (w 0x137a460c46d0111 0x75a462c03b006e 0x1dc239863d106a 0x27f45c08af49193)) (q (w 0x26144548a0a919b 0x66430048d192da 0x88c113815e91ab 0x237630d893a91b3) (w 0x1ff455f8abd1675 0x238640b881f103a 0x2bd6243848314b5 0x186c49784ef1255)))))) (q (q (q (q (q (w 0x75432c4b1d8d66 0x249430b89989677 0x11b423b84089683 0x2f262cb80109743) (w 0x278a604c25504f9 0x302e4f789d50ac6 0x30362b3856d138d 0x30344eb85771391)) (q (w 0xbcc4244c0b9816 0x247c14c89209093 0xa7c152893c981b 0xa944a04c0d981a) (w 0xa8c48f4c0f924a 0x29a607cc0f054e 0x28da608ca350e8e 0x184c49a4c138b9e))) (q (q (w 0x28d260bc61b182b 0x2b1c4244c198eb2 0x1f5c3f64ac7866e 0x3fc08285290966) (w 0x116c3978763026e 0x306e24d85a70b56 0x14a40468465146d 0x12cc26585cd0b9e)) (q (w 0x1f5c3f087410f72 0xd1460d87f90fee 0x126c36a86d1068e 0x4da60dcac7049e) (w 0x1c140748c1d8ebe 0x14a42d5808d0202 0x1fec25985cd0b9e 0x21443eb87410f72)))) (q (q (q (w 0x2b1c60d884d1096 0x27444a9849b049e 0x235c48989df130a 0x270444a89eb126e) (w 0x295a60dca0f182e 0x23745054c1f85ee 0x304e2e68c1291bb 0x306e46e8c0b1835)) (q (w 0x30864f2867b13cd 0x26e44db85631369 0x25242b189469847 0x272a613c94b184b) (w 0x186c4954c298b92 0x30b62e487e29857 0x26ea617c61b123d 0x1b9460d4c318b92))) (q (q (w 0x30ce1d784b09837 0x28c17b87050e52 0x2de42e685cf014a 0x2a7c56b87e304da) (w 0x1a944f04c35849e 0x30e635289d2986f 0x30ee1e880050f85 0x1d8a61ec03308be)) (q (w 0x1f2609b84190f92 0x1fd42d385ab08ae 0x3a461e84cb1622 0xeb41d780a50146) (w 0x17242e685cf0b96 0x2d2c42485290a4e 0x1ee43f18a8f0962 0x126c1278a9f15ae))))) (q (q (q (q (w 0x31063898762987f 0x10cc17b8c43826e 0x149c4248b7901ce 0x1a8c3f6878b0a52) (w 0x5a424d824f0e82 0x28c61d4c458102 0xcc2588b4b075a 0x30ee2e785cd0b92)) (q (w 0x39c0758433183d 0x1e2c294852716f2 0x30ec3e987db0f6e 0x126c62285cd0b9e) (w 0x20422c803302d2 0x4dc3a680be983f 0x1d3608f80e701d6 0x1fb43eb8c3b0e81))) (q (q (w 0xa5c150874d0a52 0x1164349811f183e 0x132c26785a70b56 0x93c61f87df0fee) (w 0x1a944f64c1f8936 0x1ac461c8c1f187f 0x1f8c4254c459816 0x30fa624c8a9188f)) (q (w 0x313661c8c4b89ce 0x1a9449c4c45988a 0x311661b8c45189f 0x2dea3a8c7510e71) (w 0x17541e84c51868a 0x315635289c298a7 0x173c61e4c45988a 0x182461e4c578b92)))) (q (q (q (w 0x316662b87e304b6 0x311462dc6a512a9 0xfcc1d483d0988b 0x25ec24d8b890962) (w 0x3fc0764c5d92ee 0x123262fc11f0126 0x31741f983af0cd2 0x1fb43eb8b890962)) (q (w 0x1f443ae8c5f0a52 0x84c38a872f0f86 0x1b543688459023e 0x132c26785a70b56) (w 0x22bc3ef87f71096 0x139c4bd849b11de 0x1d6a62ec97712fa 0x1f8c07682510e1a))) (q (q (w 0x132c2678c57024a 0x84c60c80ec98bf 0x1b442d5812108c2 0x2c4442887f50daa) (w 0x2940518c5f0ed2 0x14a429383f30752 0x1ee45c484b11696 0x126c2738c5d153e)) (q (w 0x23bc49f897b12f2 0x25dc4c4886f115e 0x1b946058c4512fa 0x117c61d4c199836) (w 0x1ee454784cb0a4e 0x212c3eb87e10e82 0x306e1278499109a 0x1b544f78c1f1275))))))) (q (q (q (q (q (q (w 0x316260dc6b11836 0x149c1d683a90116 0x12c45a584cb099e 0x212c3eb87e10f72) (w 0x247c43386d5109a 0x312c24c8c1b12ae 0x31546058c39186e 0x2940518c5e9837)) (q (w 0x14a429383f30752 0x1f845c48b931696 0x126c4268a9f0f72 0x25e427386d518ba) (w 0x21bc457893f12f6 0x302c4be89771312 0x2e2630d89ea92f7 0x186c4ef4c45925e))) (q (q (w 0x93c3f14c4b925a 0x316462b891f18bb 0x30ae61589d098b3 0x22c1c883ad18b1) (w 0x2a3c25985270962 0x186c4e04a8f8f72 0x2a3c62fc92918b3 0x30ac25084cb099e)) (q (w 0x212c3eb87e11896 0x283c46e86d5109a 0x2376605897b1836 0x25ee2e485cb1841) (w 0x172c498867b1265 0x307c6274a8f8b92 0x30dc61f8c5b0d62 0x19ec4de4c1b9872)))) (q (q (q (w 0x30862e485cb1376 0x20b260dcc1b18a9 0x313462a482d846e 0x25ec3704c1b9836) (w 0x93c35988290fc6 0x24bc4f5894b054a 0x30ae30d893092f7 0x1b8260fc61b183d)) (q (w 0x1d32547cc1f151e 0x2c7426785290532 0x1da43be85ab150a 0x1cf43a187f5104e) (w 0x126460f8937151e 0x30d44144a8f849e 0x5a41528c1f8d66 0x240c49689df1897))) (q (q (w 0x2a3c441c8831186 0x186c4a94a8f8932 0x2a3c62ac91f189b 0x307a547c49912f6) (w 0x251c15281690936 0x21fc47f88bf138e 0x2a3e54789d11256 0x20a43f18c210dc1)) (q (w 0x128412782a50d66 0x26dc4da89451382 0x306c5078a8f1252 0x30fc2b18c36951f) (w 0x22fc6254c1b9872 0x2744495887f11fe 0x21fe24d897b0ac6 0x21fc4e384991105))))) (q (q (q (q (w 0x308c60d8a0f184e 0x19ec4c0487f951e 0x220e2e485cb12fe 0x261c352861b1309) (w 0xcc446e887f1246 0x1f42d7487f9832 0x39c09b45af8102 0x1cbc3b185290b56)) (q (w 0xcc1a286d108ca 0x254246ec12b0b5e 0x3ac52b497b8c2e 0x25ee4bd891e951f) (w 0x1b5260cc5cb0fc5 0x1fec26584cf11ba 0x20c43dc8b111536 0x2c7246ec829104e))) (q (q (w 0xf0c2fc4b1d854a 0x2c7456388dc9837 0x24e450684a109de 0x27b44aa8a0913a6) (w 0x302c35386ab13c2 0x166e2cd82d110fe 0x1f8c43fc84b0da1 0x2c762e8866f11bb)) (q (w 0x1d6a60fc34304fd 0x1d2607780a90e92 0xdc407f808d023a 0x2682610c26b05ba) (w 0x269a611c4e709da 0x308e61189b909d2 0x1e7c3f681c105b5 0x309e3ea84b08383)))) (q (q (q (w 0xbdc61bc16704d1 0x312e063828a9873 0x169a62dc2a50d65 0x11fc2d34c61890a) (w 0x319609b85b098c7 0x296a633c50116cd 0x280a634c9091196 0x1a9c5044c6b8c2e)) (q (w 0x24e2636c6ab0c36 0x1c32636cc6d0d56 0x173c3864c6f8952 0x31ce60a893698e3) (w 0x106263ac9390d4a 0x4dc2d6843308ae 0x1c2400287610f96 0xe5c56385cb0b9e))) (q (q (w 0x149c07380eb01d2 0x159c3a08ac78a52 0x225446b89df0936 0x1ee43fd86a51382) (w 0x93c426884b10a2 0x31c15a828a98ef 0xb4435288d11336 0x234636a83370662)) (q (w 0x277263cc6a513bd 0x2ad44244c7b8c06 0x23442b38c78956b 0x1fec56348d198ee) (w 0x212c42887410f72 0x226446d824f109a 0x312a563c5670936 0xcdc4b7899d056e)))))) (q (q (q (q (q (w 0x2b1c36a88a90662 0x270c4f08a090ace 0x186c63a48d191a2 0x30e61278c38958f) (w 0x166c63a8ac711a1 0x5a461a459b98da 0x13d4359882911a3 0x126c3528a0b054a)) (q (w 0x24ec50689c513c6 0x166c44e88df1236 0x19a44f4459b98da 0x1e844294ac793ca) (w 0x2e242cd8c3e986b 0x31322cdc59b125e 0x2e2648f89550d4a 0x185c4df459b8b36))) (q (q (w 0x1cde1068736987f 0x308261fcc3f1251 0x1e1c127833705e6 0x1c7c425879d109a) (w 0x1a9c4e14c2190a6 0x16b2636c6a5189b 0x1aac62f4c75826e 0x31de30d8a0898bf)) (q (w 0x71416f808d01dd 0x24e263cc7590eea 0x40416e4c7798ee 0x3401c4c7d84d6) (w 0x317c63b4c7f8022 0x2941354c5f98da 0x31de12782f918db 0x3206179813306e1)))) (q (q (q (w 0x1d02641c499099d 0x712642c49d0bae 0x2652545c0ef1516 0x28c25a4c878cd2) (w 0x32140e24c89875a 0x323627a86b29917 0x1cd422dc45b0b4d 0x323e2d581370ebe)) (q (w 0x302648cb6712d9 0x1d4613f8be50ea2 0xe9e24e83a70961 0x1c3424f80a30e39) (w 0x1cd439c8729074e 0x1ca41d784b88e3b 0x2a7c38e4c938e6a 0x1c7627a86b31052))) (q (q (w 0x27f264ac0e50a71 0x185c2464c978b96 0x326e3358a029933 0x18943ad87250039) (w 0x8440d582e101de 0x6aa312c207041a 0x121c0a6801d0476 0x3bc2d882e1090a)) (q (w 0x1dfc3948759026e 0x1cd451a87230ebe 0x15cc2b886250e3a 0x1c6c3ce86d30daa) (w 0x1fec4138a9b105e 0x30e463b8a971062 0x20a456b826d0146 0x8ee12784f50d66))))) (q (q (q (q (w 0x31aa312c4f5191d 0x1dfe63987258c36 0x312c5074c6b8d4a 0xf9c63f4c9d8956) (w 0x109c31e4c9f8336 0x142c1ef84de9943 0x142c30c89269947 0x15b449580c709ba)) (q (w 0x31c6514ca58ac2 0x329e30b8a069947 0x32a64cf833312e1 0x55a655c49913a9) (w 0x31c38e828f02fa 0x18944b78571056a 0xd1c1a1834505a6 0x236c127823b0662))) (q (q (w 0x209c54d8899122e 0x30e463b88310ff6 0x13d4359882915ae 0x12644e9869d06d6) (w 0x12c41d5801c82af 0xdfc0a8822d0356 0x93c17881570fc6 0xcc4417871b153e)) (q (w 0x1c741a1896f056a 0x15c439a87290e46 0x20c43fd8c770c4a 0xd141a388271536) (w 0xdac46d81690476 0x1acc4148ad71872 0x2de444c891709ea 0x1acc4148ad702d2)))) (q (q (q (w 0x5a4596401d89ea 0x20a456b801d133a 0x212a00ec4f50d66 0x312c4b7415791a2) (w 0x274a0d5c3310686 0xb2c24c823b97a2 0x148449c801d1412 0x23443ef84ce85a7)) (q (w 0xa2c2b684e7016e 0xd0c0d5896f13a6 0x226448b88db0662 0x18961658bd08357) (w 0x55e273815715d9 0x9fc36a80b7155d 0x8ea38dc78f1096 0x236c16981ab02ae))) (q (q (w 0x28241658899122e 0x55e2908939003a 0x137438d80c712dd 0x1b544e985610a1a) (w 0x1e0c56b8a9b15da 0x55c4ce83371092 0x93c290801d1412 0x2b6c649401d9272)) (q (w 0x2c4454f88510fea 0x2dc26787df0ed2 0xd141c0828b0262 0x139c2b68331068e) (w 0x115463f41578932 0x2d2a0d5c19d0336 0x55c576884d0fae 0x99431289d309ce))))))))) (q (q (q (q (q (q (q (q (w 0x236c17882f905ee 0x26741498899122e 0x282414b896f0542 0x55e49c801d054a) (w 0x28d211dc34718a1 0x28c38489f70356 0x9bc2e785c90b9a 0x133c3ef8ad70fc6)) (q (w 0xd14144828b016e 0x236c1278331068e 0x246444c889b122e 0x1d6c07741ab8932) (w 0x294051870d024a 0x133c2e785cd05ba 0x1f843a0879d04de 0x2bb4426884b0f0e))) (q (q (w 0x15b427384990356 0x55c31289d302d2 0xa844b78a09133a 0x741498297054a) (w 0x226446d824f0a42 0x5740eb401d9272 0x127424f870882af 0x31ac00e8a0c8357)) (q (w 0x279a00ec59b18be 0x27a2169c9e90cc6 0x7600e892f0c2e 0x1c2a24ec56d1905) (w 0xf7c271459b8b9e 0x1ca41d387088e17 0x226e33189508e47 0x23464a886691299)))) (q (q (q (w 0x28d200ec01d1711 0x116a391c7350e46 0x1c8e391845b8ae2 0x1c8c4cd82b51939) (w 0x323446b891312da 0x2a5c13581630146 0xbec5bc8c771872 0xd0c1a38331049e)) (q (w 0x1e1c3eb8337068a 0x20e454d883f15a2 0x246659588430ff6 0xcc42b68c4b13a1) (w 0xcb407e8136952f 0xe1439a81f50ebe 0x169c098845d0702 0x2a5c557c5ab0da2))) (q (q (w 0x244c4cd896d193a 0x246414982a511ae 0x20e44218a9b0ff6 0xcc435e82d11656) (w 0xcdc1a28343068e 0x2a5e55d8b2a9233 0x328c4f24adb9052 0x289427b8611134e)) (q (w 0x27ac1528adb0d66 0xd0c255891912ca 0x2896625892a9233 0x1acc1498aaf0ada) (w 0x210c5688a9b0ff6 0x13d4595883f1072 0x228c49b8921124a 0xb4448c892f11c6))))) (q (q (q (q (w 0xd0c1a383310d7a 0x1c8a48cc337068a 0x21825c4c8bf11fe 0x2cac41f88618f0e) (w 0x2f445e689a298a3 0x16bc017823a98bf 0x317c2b68499099e 0x5a430e826f0146)) (q (w 0x1f843c38343049e 0x210c3fd845b107e 0x2cac17d88391536 0x1aea62fcc510526) (w 0xa4c62f8c6b89ca 0x5ac3914c5f98a2 0x24aa649ca9b02ca 0x324c64ec4e70c4a))) (q (q (w 0x2de463b826b0146 0x238c1a28347049e 0xcdc49288a310c6 0x1cd43cb82aa9927) (w 0x238c358845b0557 0x24946498c9d1146 0x1e1c54d87fb18be 0x20fc41c88430fae)) (q (w 0xd0c1a382fb1656 0x2c023cbc337068a 0x132a62fc57f152a 0x15fc5654c9388ca) (w 0x18745e689a69597 0x24bc4c98965056e 0xd0c19b89190f2e 0x28c3914797803a)))) (q (q (q (w 0x9ac46b891302c6 0x32345bc8c771872 0x2b443c3824f05f6 0x210c3fd88391536) (w 0x2cac41f87d70fe6 0x127c05184b28e47 0x12cc0b181aa9233 0x3bc0528c9d84de)) (q (w 0x28d43ac8919195b 0x1c8c15288d71226 0x1f5c12782fb0fe6 0x1c8e595883f0f0e) (w 0x31dc13580a301dd 0xa5c6484caf849e 0x244c51a8759195e 0x139450784f511ae))) (q (q (w 0x12ac29082fb0e46 0x1c8e595883f0f0e 0x24dc6468ca51819 0x2cac41f8ad10e46) (w 0x1c8e2b885730ac2 0x321406388ab0e19 0x14340e2871b09ba 0x1d6c3ae8b890ef2)) (q (w 0x31dc61c8caf02c6 0x1e1c290824f16f2 0x1584369820d15da 0x1f5c48c86d50ae6) (w 0x22cc31288be9713 0x32462868b6698ef 0x1cbc51a875d1959 0x148463b8c9111fe)))))) (q (q (q (q (q (w 0x2941374c779232 0x3bc656c169194b 0x22ac475872f0eba 0xa8448c852118ee) (w 0x1e1c1278b89052e 0x1584369820d15da 0x1f5c36a85710ae6 0x12cc0a481aa9713)) (q (w 0x1d7407780a504de 0x238c451872f146a 0x14843f989191712 0x20fc3c387d71576) (w 0x83416e88430ff6 0xbec127879b05b6 0x1b542b885730da6 0x2e2659588391536))) (q (q (w 0x1d043bc862b0389 0x32bc0b184ad0eba 0x93c5bc8c3904d6 0x263a3bcc20d0f0e) (w 0xa4c35d4c779922 0x148417d87791963 0x32ba3bcc4e5107e 0x228c397875d1962)) (q (w 0x2e24272877911c6 0x8342b985710e46 0xb7416d86d30daa 0x20e43c3879b1536) (w 0x93c17d8b2b107e 0x32bc16e47238a42 0x20fc41c87870f36 0x1cbc3ae8b2b049e)))) (q (q (q (w 0x1d5c394477985f6 0x32be54b884a9713 0x9ba3bcc779159a 0x59c0778cb18146) (w 0x55431581c50092 0x1d043cd82dd05b6 0x93c41f88390f0e 0x1d743bd8b2b1967)) (q (w 0x1b4c566872f00da 0x32bc463890505f6 0x264c31289c90932 0x231c29087790542) (w 0x1de6622892f120a 0x1b4a65ac8610f3d 0x19b44f44cb7995e 0xb723bcc779196e))) (q (q (w 0x93c17d8129196a 0x2186430884c996b 0x1b5265accb50daa 0x27242c08cb7995e) (w 0x32d415089930c4a 0x1c8c4978c450ef2 0x2e52391c01d0f2e 0x1eac3b2806d026e)) (q (w 0x31c43ad434f869e 0xd3c10582df01de 0xe3c48c8499049e 0x139c5a580a51726) (w 0x1d9609085aa869f 0xd3e273834f025e 0x3bc2b7811d0b55 0xb6c0aa870d0eb6))))) (q (q (q (q (w 0xe3c052834f05ba 0x2e4c5a589190e82 0x18944ea84e70932 0xa941508a0b133e) (w 0x1e6c3fd8c51052e 0x20e442187d70fc2 0x246c49d8b2b107e 0x1c8c4f7889d11be)) (q (w 0x1484127801d05f6 0x129404984ce869f 0x1d0431582de8e47 0x31e40548091011a) (w 0x2463978a350e96 0x18ae4af8c911369 0x18b23bcc6a71175 0x31e420786470bae))) (q (q (w 0x1ce451a870d0e56 0x93c17d85710d9e 0x2742207c345068e 0x175e2b0856d18ce) (w 0x2aba0b3c16704dd 0x20e44218a9b0ff6 0xcc435e86479656 0x235c1498345068e)) (q (w 0x175c19b899b1226 0xa944e0834312da 0x74168834f18a2 0x1b043248a028f2f) (w 0x405447ab85f6 0x24639780910e96 0x9ba622cc9b0da1 0x31140488c7182d2)))) (q (q (q (w 0xd141a38521049e 0x1b443c3891311ae 0x27041a1896d0bae 0x28d2048c04d054a) (w 0x18c0ef872b188a 0x225c44a85470a96 0x175c48988d7122a 0x2334650800e98f3)) (q (w 0x21c440b819b032e 0xed414582890186 0x9bc05084c10746 0x274427689af02d2) (w 0x13944b689151896 0xd1c0488c7890e3 0xd0c4b689c1068a 0x32642d64091854a))) (q (q (w 0x1f440b4826f020a 0x12c2768c450e2a 0x21c4625809113a2 0x2a6c3fd86d10cbe) (w 0x210c40187870f36 0x1e5c3d5883f1072 0x235c489896d0bae 0xcc412782fb1382)) (q (w 0xa4c1a28343068e 0x741a78c51054a 0x1cac22d8a348097 0x22c25284ce8123) (w 0x1af416886468f2f 0x191e1a283470662 0xcdc4c688fb0ef2 0x18944da8c6b0ada))))))) (q (q (q (q (q (q (w 0x31441498337131a 0xd3c00e804b0d4e 0x1de656d86b28097 0x1de43d5c4ef1449) (w 0xcc43bcc925056a 0x21c61a18921066e 0x15842b68c671255 0x228c4718646919b)) (q (w 0x24844668337124a 0xa4c3d589290686 0xd0c490833110e2 0x210c3fd85aa8c8f) (w 0x2456353893690e3 0x7402589290c8e 0x30844c6404b869e 0x26d42b086250daa))) (q (q (w 0x2bb413b85210c56 0x143438d464790c2 0x15b459589b51576 0x31f2430ccb7049e) (w 0x20fc41c87870f36 0x21844af4a2597ce 0x32bc57646478c8e 0xa844c68625136a)) (q (w 0x1d22323cc590c8e 0xb7436a808d0ae6 0x1e1c3cd8a9b04d6 0xbec595883f1072) (w 0x28923a4c521049e 0x1d24512c24f05f6 0x1a9c2eb896c8e93 0x2b6e00788168baf)))) (q (q (q (w 0xa5c15285d7196d 0x1cda323c6470e92 0xb7416d86d3011a 0x1e1c3cd8a9b04d6) (w 0x15c4595883f1072 0x238c12782fb0ae6 0x1cde65b8a251146 0x1d2648a88cd1819)) (q (w 0x32da466c00f0fd1 0x191c49487370e92 0xd3c290801d0096 0x186c35389ea8097) (w 0xd3c025892f1372 0x4bc2b58a348097 0x282c35389c4825f 0xd3c025893b0c36))) (q (q (w 0x49404980ee8097 0xa943538a0a869f 0x11841cb8a368c8f 0x1d2642e86d48e6f) (w 0x3072512c567196d 0x116c2d58735020a 0x314400e4c1d8b5e 0x311635389b89843)) (q (w 0x1cda3bcc779125d 0x28c3a085270296 0x1a9c49447378936 0x1b443bc89370e6e) (w 0x1edc54d8b7904d6 0x20fc41c89210f0e 0xd1c1a18345066e 0x159c5128b2b0662))))) (q (q (q (q (w 0x238c43188a3125a 0x7417d8c21125e 0x16b239bc04b049e 0x1d8c20c81370866) (w 0x39c38a872f0f96 0x1b442308629072e 0x2a6c3fd85270a52 0x20e442187410f6e)) (q (w 0x126c2b38b2b107e 0x27044ef88d71226 0x1de61a28347049e 0x30862b08c911815) (w 0x2abc2738c4b138d 0x26dc4b189911842 0x1f2262cc8c31206 0x12c42d585a70872))) (q (q (w 0xe5c0738c6b0f93 0x149c29484610c52 0xd1c127849b0e82 0x2aba633c5670fae) (w 0x23ec45d898d18d6 0x31642b386d118ce 0x210c3db8a9b0ff6 0x1de4595883f1072)) (q (w 0xd1c19882d10d7a 0x314c2694779868a 0x1ce411d87090f7e 0x11841cb80eb146a) (w 0x13b43a085270a52 0x2abc62589d10942 0x1edc54d87fb0da2 0x20fc41c88430fc2)))) (q (q (q (w 0x244c4b6899b1656 0x1af44ef889511ae 0xd1c198824f05a2 0x12c3bc85d7068a) (w 0xa8414b82a5003a 0x1de435387370526 0xa5c149804b003a 0x175e39b82a1054a)) (q (w 0x1b4423080eb1825 0x1edc54d85270a52 0x2cac41f88390e82 0x1a9c61089b90936) (w 0x24144eb896513d6 0xd142eb88c7110e 0x12c127801d068e 0x175e39b82a5052e))) (q (q (w 0x277c3bccc21196d 0x27aa609ca2512c6 0x175c60989650ef2 0x12c00e8297054a) (w 0x13d415545d78e6e 0x126c2938aaf08c2 0xaae2b386d10526 0x238c14987ab155d)) (q (w 0x24bc49685671146 0xaac4948915124a 0x24943db8a9b0ff6 0xcdc41c88431242) (w 0xcc41a38343068a 0x228c4968a251656 0x1cdc2eb892f11c6 0x12c168801d0d7a)))))) (q (q (q (q (q (w 0x1f242ec87048557 0x169c09b84570ebe 0x275222bc3970b56 0x3a422b84e71896) (w 0x149c29480e701d6 0x1d044b88a0b1842 0xa4c14b82a50542 0x27bc1278c510936)) (q (w 0x1f5c4f188df113a 0x1fec41c87b7107e 0x24ea2ebcb2b1086 0x191e4e2864718a2) (w 0x175e49d83310bae 0x30842938c6b08ad 0xa843a089711416 0x126c1498297054a))) (q (q (w 0x22744f7824f18a2 0x20fc3eb89e311be 0x210c3fd88390f6e 0x3ac07486471656) (w 0x1e6c2eb82dd01ce 0x24ec4f18b2b1072 0xbec127804b0556 0x193c395404b803a)) (q (w 0x219c1a38345146a 0x2532075c8e7114e 0x250c51a867515ce 0x219c327861d0e56) (w 0x15cc32f88e7114e 0x2bb436986d5128e 0x116c17e82ff01d6 0x2a6c3fd86c30d7e)))) (q (q (q (w 0x20a441388311576 0x3ae4a58c8d09ea 0x2d0c3cb84650475 0x2a6c5a584cf0996) (w 0x1fe43fa87d70fc2 0x15b427384990b56 0x239c4538625128e 0x4c419b89410686)) (q (w 0xcc436182f10702 0x25041a1893d056e 0x139c557423b866e 0x229c31289470ada) (w 0x1fec4a082b711ce 0x8ec41c88431536 0xd1419b893d0477 0xb4419883470686))) (q (q (w 0x18944a042ab8d7a 0x47c09b44578ee6 0x16ac21e87130ec6 0x1f843fd8b93099e) (w 0x2bb442688510fae 0x115c4a3856d0932 0x1afc15588e710ce 0x1b0c17f82fd0ee6)) (q (w 0x1dcc4a082cb18d6 0x4400787ee88af 0x254a232c8e9001a 0x252c48f80eb08ae) (w 0x24f412a871a88af 0x251c2b08c910a1a 0x2aec54d8aed0daa 0x254c15584571072))))) (q (q (q (q (w 0x3ae4a5891f01d6 0xd1c1a283370475 0x8ee35e82d10662 0x1b544a385611921) (w 0x1cac3cc42ab95da 0xbf417f82a90c9e 0x2aec36186bf0ee6 0x9dc11d82ab1096)) (q (w 0x8ee4a988e710ce 0xa4c5768bd1128d 0x8ec49e834312a6 0xaa6075894b185e) (w 0x16ac21e80bd1885 0x139c24c8b93099e 0xbfc5e889470ada 0x1fec36186bf05fa))) (q (q (w 0x21443eb87e11576 0xa6c154884d1096 0x219c48f823b127a 0x3ac149894b11ce) (w 0x1b02075cc2f12a6 0x10ec52d423b8ca2 0x1afc2d3845b05fa 0x1b541a283470d86)) (q (w 0xaae0258c548553 0xaaa21dc255183d 0x255c07589450d4e 0x28d200ec04b003a) (w 0x3192025c347068a 0x6ec31b40eb95ea 0x115e3ba81c48557 0x175e1a18b6712c9)))) (q (q (q (w 0x1d8a312c19d0c01 0x31d2323c1370e5e 0x6742fd473795ea 0x1e6630d89388ef3) (w 0x21aa3d5c3e50bf1 0xf4426947c982fa 0x1fbe05480030116 0x24da435c0e70a51)) (q (w 0x188c4d748e98c2e 0x167623b859c922b 0x47c09b84871881 0x1dfa557c5ab0b4e) (w 0xbdc0b34c138d4e 0x11ac24a4167849e 0x307e19b86d485ef 0x2902610c5c90e81))) (q (q (w 0xe541e84c2f8a12 0x31c28688f0872b 0x310630189f691e3 0x139c628c4990995) (w 0x2dc6414c538786 0x1a9430b8a0498ab 0x313e3bf8c4f0efe 0x71262cc60913e5)) (q (w 0x3fc13782df02c6 0x3fe024824f020a 0x169a57ac08115e9 0x16b2632cb2b11ea) (w 0x9ba633c08100fa 0x1c6a635c01f0042 0x128c2654c759576 0x3fc34a85ac98f3)))))))) (q (q (q (q (q (q (q (w 0x1cbc3ba87630e6e 0x26fc5a7866b0096 0x31ac19b8345068e 0x16b207fc6d1049e) (w 0x1d84025813708ba 0x28c25687410b36 0xd1c647816904de 0x1e1c6358337068a)) (q (w 0x32b4368824f05f6 0x20fc3c3879b01fe 0x20e454d824f05f6 0x2cac42187fb18ce) (w 0x26d425287ee81ff 0x16b462580a90912 0x1c5432387470f86 0x26fc33586690096))) (q (q (w 0xd0c1a3833112be 0x27ca22ec337068a 0x25ac4d689cf1946 0x1232252c66b0ce6) (w 0x191c3e885ad0d2a 0x139c27984a50e2a 0x1340b38c1d08ba 0xd0c1a380ff0092)) (q (w 0x1f843c38337068a 0x20e454d86d1107e 0x2cac42187fb18ce 0x12430b88d28093) (w 0x28c413540498596 0x25ac64889ce809b 0x554256874081ff 0x203419b840f01d6)))) (q (q (q (w 0x31ac42187fb1082 0x1cbc3b1883f0f0e 0x28c07782df068a 0x15c402587590ace) (w 0x1e6c17d8347014a 0x3ae1278b2b1072 0x168c3a0838f0961 0x6f434d81ab0e1a)) (q (w 0xb7c075864d0466 0x31c405180a501de 0xd1c02587390eb2 0x1f5c3678571068a) (w 0x20e43cd8841102a 0x2cac41f878718d6 0x15b407f824f05f6 0x3ae1a185610ace))) (q (q (w 0x3fe4758c9111fd 0x3ac4558c91117d 0x15842b6862b01fe 0x263a024c3430092) (w 0x3ae15e84e71896 0x30742b0856d18ed 0x3ac22d804b193a 0x1f5c3c38a9b0ff6)) (q (w 0x2cac41f88391086 0x22f443988f31166 0xd1419b8049131a 0xbec1278331068e) (w 0x3ae5188b2a8093 0x1584315829710c1 0x32920b3ccb70ada 0x127c0d580ef02c6))))) (q (q (q (q (w 0x28d43bd875d1966 0x1e1c635806d0e5e 0xb6c10682dd107e 0x6ae12788390f36) (w 0x22fc1428c911155 0x1c6a0dec02f0062 0x23fc07f850d052e 0x2a6c36981bd0356)) (q (w 0x20fc41c8abb0f12 0x15c42b681671656 0x93c65b85610ae6 0x304c0248a2505f6) (w 0x212a024cc4f0efe 0x59e17d80ff97b6 0x17e20dec49916c1 0x24c4573892b18a6))) (q (q (w 0x1f7432f8669124e 0x324449542338da2 0x24d411985610ada 0x3ba119c3431242) (w 0x157c27980fd1232 0x14e429e89270886 0x24a4334893115ce 0x24d4496865f01ca)) (q (w 0x15844958a350eb2 0x2b343698129041a 0xb7416d86d515da 0x2a6c3fd8233144a) (w 0x210c3eb87e10f36 0x24a4595883f1072 0x12447188a31826 0x93c62786bd05f6)))) (q (q (q (w 0x198c22b40498efe 0x58c094820d146a 0xb6c36a8acd0da6 0x2a6c61c8b7905ba) (w 0x1ec43d787870f3a 0xbcc1508b970f66 0x1be44c989e9066e 0x2414463824f05a2)) (q (w 0xbec58740fd925e 0x5a4658859a8467 0x1264207c74105bf 0x26e444388c708af) (w 0x117462589c888bb 0x2a6c368866b0096 0x3ac119883f1072 0x24bc48288c7049e))) (q (q (w 0x7407e89ed05f6 0x1dfc1a189650662 0x15fc4e4445d8092 0x115a252c5611922) (w 0x26e402582fb049e 0x12e4638887120a 0x272222bc50d0bad 0x129422b87870096)) (q (w 0x11742b08b2b107e 0xd0c4b282b71826 0x1c044f489ed125e 0x743bf804901fa) (w 0xbec07f86d48097 0x6ac24d840e81ff 0x1e6c16e8129146a 0x8cc41f88390f0e)))))) (q (q (q (q (q (w 0x1b5456686d30cda 0x12c35389b902ce 0x221c463824f13d2 0x27b417d892f120a) (w 0x12400e877f01fa 0x12604580c0803b 0x24ea025c49b0961 0x7600e80fd994e)) (q (w 0xeea0d5c8711655 0x247a1cec39d0882 0x180c4a6440f8c2e 0x7600e897a88af) (w 0x2e4a22ec8f50d7d 0x193436044a58746 0x290217ec2fd095b 0x186c50145a38a06))) (q (q (w 0xa94150899a8baf 0x19362508c188c57 0xbe612782f91949 0x1f8a339c04f0fa1) (w 0xbc26847378ba2 0x19b436947638066 0x1d021a2c3450fdf 0x1a9450248618b96)) (q (w 0x160e39f8582944b 0x1bf439fc2cb0d75 0x2c3e24c89289463 0x21125b0caa30e85) (w 0x1edc29347a18f42 0x17645334b979072 0xadc5d745d9990a 0xcdc4b5899914cf)))) (q (q (q (w 0x185c65b8baf8686 0x146c5d74c138a36 0x306635389be975f 0x1b4386877b1915) (w 0x28c094820d0e72 0xb743698acd02c6 0x2a241358c3905b6 0x20e43c3879b1536)) (q (w 0xbec1278b2b107e 0xa84518899882c7 0x22444698c1902c6 0x304c5d7851b121e) (w 0xb7c51a41638c2e 0x2aae555883885bf 0x313c00e81630e49 0x19ac1e28b5c82c7))) (q (q (w 0x31cc28d8a668e4b 0xd0c19b8921124a 0x5240f181c496bb 0x23408080a88293) (w 0x1d2c3bd814904de 0xb74094872f00da 0x20e43c3879b05b6 0x2b343318233107e)) (q (w 0x2a5c42583450da6 0x238c17d824f01fe 0x13ac64140ff9146 0x126c2cd8740838b) (w 0x9bc17c80a301de 0x28d43ae877b0292 0xb74094872f00da 0x20e43c3879b05b6))))) (q (q (q (q (w 0x2b343318233107e 0x59c36a83450da6 0x238c17d824f01fe 0x24d45ae88a310c6) (w 0x3fe00e8c4f02c6 0x2c020a4c49b0a51 0x50407141678af6 0x3c008803685f3)) (q (w 0x65415d81b48af7 0x9fc10782808ef7 0x165c34286e8841f 0x9ac55084b290c7) (w 0x173c12887e29147 0x8ee185823a9543 0x1d0252ac16514a9 0x18a580c5cf04a2))) (q (q (w 0x14e429e81190886 0x3c006881896bb 0x1a7c1344819920e 0x83c19d8734920f) (w 0x180c4fc4baf84fe 0xba40f782ee9827 0x9fc534878e983b 0x27e4304893a94d3)) (q (w 0x313e3018a069873 0x9fc629c7950d45 0xf2c1e68a3698cf 0xb3458387e898d7) (w 0x2c1e06d80d90a3a 0x940058009000e 0x11cc29d4c71804e 0x31de39e883898e7)))) (q (q (q (w 0x31c263ec2370fd1 0x295a069c0d301ae 0x1faa06bc3af0752 0x1bcc3724c718c0e) (w 0x185400c4c8b86aa 0x101c17b840a991f 0xbde015802500b6 0x1faa64cc14301c5)) (q (w 0x8dc41e4c9b8c06 0x327630b8018907b 0x1fa238cc7190f65 0x326c00c4ca18c2e) (w 0x6e410c8246994b 0x1640128029036a 0x17342e78704995b 0x9c0128c989963))) (q (q (w 0x4c406c4cb380ae 0x186443c4cb5816e 0x1f8c2f084b0996f 0x186c3f44cb9953e) (w 0x2aec65c86be9977 0x32f630d88169973 0x36a65fc33d04f9 0x2dc013802509ca)) (q (w 0x2a943594cc18262 0x33160e986369987 0x331e1a48be50da5 0x33260b5830104d1) (w 0x332e0c88357051d 0x1e2666c2fb1759 0x158c3ec4ccf8d0e 0x334e2c486e499a3))))))) (q (q (q (q (q (w 0x1c9266ac2410455 0x6cc43247258afe 0x8040c0824719af 0x5f402c80250052) (w 0x336e0848b4a99b3 0x336c1b881051695 0x337621c8b5299b7 0xdba66fc6ed0dc1)) (q (w 0x2d2a670c375020e 0x15b42d54ce389d6 0x2f861a38be099cb 0xb9a19ac3351901) (w 0x180c00c4c818622 0x33a639e882699cf 0x1e8e38987a3061d 0x205c675c6130031))) (q (q (w 0x33be05e84ce99db 0x105a3b2c56f0ec9 0x19145d64417871a 0x9c01282f899e3) (w 0x33ce28d8a3085f3 0x1ba17cc2cb05f1 0x1aac4104cf58b92 0x1c005800919ef)) (q (w 0x33ee27586b299f3 0x2c004800719d5 0xcc407282e899fb 0x33fe2b386d50a52) (w 0x9b2680c5df04d9 0x2a8c3c584b50bd2 0x12b22f4c7430d46 0x4b436a4d038616)))) (q (q (q (w 0x1802682c34b04fe 0x87c2fd4d0788e2 0x342e02686c09a13 0xbde28e82f905ed) (w 0x225c17b8c8f10f1 0x24003800b19fa 0x1e411182ee85f3 0x1b942c9859701f6)) (q (w 0x1eb444f86eb0dc6 0x1c1988333067a 0x21b402b800b0012 0x2afa686c2f910ea) (w 0x182c00c4abd957a 0xac01384c09a1f 0x1d042ef82689a23 0xc1458b883f0f0e))) (q (q (w 0x1c06580de9a27 0x344a68ac027004a 0x21d4436824d052a 0x14fc04384a105f2) (w 0x144467c881b1a22 0x2c00480070956 0x1c67e8816810f 0x32a288c00b0012)) (q (w 0x34462618cf9800e 0x762689c6630da5 0x1e611180790d02 0x2cce14a83331665) (w 0x132a68bc13101b5 0xdc21e2c57f078a 0x335a567c6b3159e 0x5f401280290352))))) (q (q (q (q (w 0xc0c63641a9845a 0xcec05e827e98db 0x206a68cc24d052a 0xc141b74d1b8d4a) (w 0x347e2bb87909a3b 0x1e243d98d1d1a35 0xce4117818104fa 0x93417c8875052a)) (q (w 0x345416687e910da 0x1c28884c30a36 0x1442117c00b0012 0x1d2458b4d218d4a) (w 0x69c68e47498aee 0x1e2438f826904fa 0xa5442688530f0e 0x3476182833d049a))) (q (q (w 0x321455d8a450ced 0x4c41b887b30f62 0x344405d80db0e12 0x9c012801b04fe) (w 0x1b4c182824d052a 0x2e6c0368811146a 0x21d419e8d1d159a 0x5fc42f885905f2)) (q (w 0xb343f4886d0306 0x2400384c31a2a 0xb7c3f1406d8016 0xc1400d878f15ae) (w 0x9f216fc85f10b2 0x2b345cd82df00da 0xcf4690881b1a3a 0x93417c8875052a)))) (q (q (q (w 0x21c43e849910da 0x146c68a82cd0fd2 0x2400385110986 0x1c62036c22f0016) (w 0x2dc5b24087860a 0xdc409880db045f 0xa540138025010e 0xb343f4886d049a)) (q (w 0x1c261851b1a2a 0xc14288800b0012 0x3ea16fc2f910ea 0x1eb437282e90b12) (w 0x2400383310666 0x21d443680570016 0x206c19782df05f2 0x15c0058009000e))) (q (w 0x1bc412e82f900b2 0x1b6288806d113e 0xb7e0e9836105dd 0x1b628886a500d9) (w 0x288c22906d1 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(6,113261375807632),(7,113261375938704),(8,113262785314960),(12,106663500726384),(14,1144037462735388731),(22,17717067785),(26,106663500726409),(27,873787398286360708),(28,873790147803627652),(29,896322989347455108),(30,12886352043),(31,12396644407632502292552),(36,1252047977422446613),(37,1531273906991308868),(38,14056689230934203318292),(39,15089778950057228369924),(41,71939757241209307021353092),(42,463922444504834121),(54,1013409980642680885),(55,29622150964808873643917362),(56,2810167),(57,873794545850138756),(58,932351786366419076),(60,9408915932472289804421),(61,12080996517),(67,97020909002857184319914025),(68,123159329751240),(72,34897276695309809632111743123459251721102380023812),(75,130869245464505973024653331),(83,1243022086335799314),(84,1243039678521843730),(90,954862087519248530),(95,1252030385236402194),(96,1252047977422446610),(101,117659959222418),(105,136903761797253),(107,1724175665335251888982071854546948),(117,169882935582773),(126,17047027838),(127,9371756729744878952501),(151,970574310756137012088499470342),(155,1297071879269629980),(156,1297089471455674396),(161,123158188531868),(164,1558297154224300058),(171,837765199746654375),(177,76773431130070048378888233),(179,1720444883556851791),(185,98967523492005),(186,94569275629730),(187,98967322140834),(188,98967590576290),(189,98967590600869),(196,10847144907794660253730),(207,819750800968704162),(208,1035923583082487970),(209,1035927981531652258),(212,8925880359),(213,37782510954694208806887456),(222,12618469214426132832341),(224,4683302148164747874172463977097869418901323780),(226,12618117933655130808342),(263,11437233557518980341782),(266,128452426897000134244384806),(279,5571479695951995002933),(281,1711436585461309493),(284,11216124826914795126824),(285,208915598319661),(290,97318457409704),(291,105564995961004),(292,105564995961000),(293,105564995944616),(340,34897589212001704645165698500570675879250696912900),(341,130857723322411),(342,77378373745326066475860128),(361,1053965466630742112),(367,1148547110146531482),(379,136902688120965),(380,1581189),(382,1711436585461309485),(402,9334971341736573534340),(404,1135012671898730676),(405,14228742341),(410,96717644530287048760139807),(418,1720444884227678255),(423,1270064574820999191),(458,12027736557651680100423),(460,128451984265228652957433923),(462,13624737989),(467,1531272257522475075),(472,11953868503918762827842),(477,112163609419970),(478,116561655931074),(479,116561924366530),(480,116561924391109),(482,103367843446410118131474505),(483,7969961814929762943112),(487,12027664488512367419458),(488,12027736546106405347394),(489,12027736550504854511682),(500,963883583378350274),(501,1035941177416278210),(502,1035945575462789314),(503,1035945575865450695),(504,1035945575865442498),(507,12986944728737325310021),(519,98967321714740),(523,12175256455500821782597),(541,11437553315291949621270),(555,126455917715508),(557,14094897809208430493775),(558,23690453100),(562,113261778681908),(581,1148549312122773648),(582,12396716465226540220488),(586,123159329751244),(587,121510263562434),(590,103367843486943064869216278),(594,1531332181711577173),(598,1711436585461317677),(648,1144045709878091958),(657,2535573579910046760885642171220018),(681,9335065932720770252932),(701,7600842267726424703108),(705,1947346557762028715567063146561542),(717,1769969080590188548),(718,1144037465621479623),(721,1040455223880638665),(727,1585320401457315857),(747,16643915817),(748,69958594530104525375331509517569540100),(756,242662847204281874212022796308),(786,1071983718196240559),(789,1116998264529788969),(803,193137990638882247014594248710),(806,1878059874593202226),(809,9335119983611806351492),(810,16644833376),(811,16913375466),(812,71939757092571824331554948),(825,12433447803443052937220),(841,8053252101),(849,237501088940082),(898,14351864145614343290884),(899,136903761469553),(900,14499438098204019703812),(901,1040453574143320214),(902,14647012050793696116740),(903,14794586003383372529668),(904,14942159955973048942596),(905,14794631044877875544068),(906,15089787958356128956422),(907,229256563531829),(909,1030031402612367521627907743794),(910,90551810737488264529198161018793809208190305908604932),(911,3547457),(912,3449191),(913,12617996333166656446483),(914,38387564133289736123572297),(915,3285257),(916,14315015698961427202052),(917,14499483139698522718212),(918,14610163604140780027908),(919,14794640053176776130566),(920,14942204997467551956996),(921,124824616366432827151122451),(922,14351918195407746891782),(923,1878059875398467634),(924,14610172612439680614406),(925,233103042428978),(926,227055728476210),(927,140754200232129),(928,231453774987314),(929,235302065684530),(931,3219733),(932,38388006868658302893932597),(934,27505423845216315590795287),(936,3456766605433942619774236396823993001365864454),(938,3350807),(939,3186971),(940,3219739),(945,1540279456911474695),(946,12986944725439729885215),(947,3350817),(948,3514711),(950,3252519),(952,15973802023),(953,208915598417979),(954,3219755),(956,130857387352239),(957,9187518980837935972488),(958,3514715),(959,2031784),(962,96718161039122761894977568),(963,3449141),(964,3449143),(965,3547445),(966,11474167581912007639088),(968,38386863053415099488682022),(970,3547447),(971,12617996333166656397331),(972,138549740404857),(973,3383611),(974,3416379),(976,3121467),(977,1541621604640814286542195166150660),(979,3187007),(980,1582186424452580546205703156662278),(981,130857387614403),(982,873800593164091450),(986,14093884482799194873915),(987,3383643),(988,3416411),(990,3187015),(991,3252551),(992,3285319),(994,3481929),(995,3219787),(996,130857386434599),(1002,2892117),(1003,3449173),(1004,12987016787982040096841),(1006,12987016787982040080457),(1008,3449175),(1009,229254751731762),(1012,873790697559441448),(1013,1035934577795940454),(1015,1720444884227702831),(1016,900826588974825544),(1017,186922882998277),(1021,3514721),(1022,1053948976305422442),(1024,3416421),(1025,3449189),(1026,11363464596172743024676),(1027,3481959),(1028,9335047917222749143172),(1029,3416427),(1030,3481963),(1031,1144020968852832382),(1034,3481969),(1035,1116999371088609400),(1036,1008919579249197152),(1037,1135013769598091388),(1038,873798394140835894),(1039,873803891698974784),(1040,954869784503271508),(1041,963876983758012502),(1042,37782916796574081288208404),(1045,25301065836),(1046,34155954726159423440871465),(1050,130857655943341),(1051,1058466322244468931),(1053,27985420396),(1054,96718234826097957422948393),(1059,14093884482798926389303),(1060,1387144423317872681),(1067,11437733460926311882802),(1069,628941248031083332740756684932),(1070,3137917),(1072,231454378967090),(1073,1148544913002586302),(1077,12765570287405265018909),(1080,1715924790651060256),(1087,228706942304350),(1089,1148549309102055482),(1090,1135037963753324746),(1095,8781690617263169880196),(1097,4612194957624632320041),(1101,810717759365013556),(1104,9150593984536293089332),(1105,217903139613430014108099821588),(1106,1071985915810136232),(1108,1720444882952609847),(1110,15704498285),(1112,109411956125732189210689610),(1114,1144042956669296749),(1116,14094177263506634293307),(1118,864791192536604731),(1120,123160269299912),(1122,7969961820425911681156),(1124,8781708647607618191522),(1126,62266837830572705741668392),(1128,1035926878865449012),(1130,1071983718196175011),(1132,131403384914083),(1134,4685968444563615531058),(1136,41210814433558416948310777629386670140),(1138,11275477105),(1140,136350717116529),(1144,1121514516997472392),(1146,3121505),(1148,4612122919274195419168),(1150,116561185939540),(1152,209465488818270),(1155,11363640238757300838436),(1157,572025879535648862),(1162,1117002666804650025),(1164,1531272257522278419),(1166,25703718972),(1213,12080971828),(1287,1117015867253227609),(1288,1884281),(1289,16644882552),(1290,2031846),(1291,864790092622274615),(1292,1008923977697927257),(1293,126458065264724),(1294,6715371514092491055158),(1295,7084369471803746623542),(1296,7084369445960928378933),(1297,1035927977974439990),(1298,16711123056),(1299,15033376864),(1300,118761685827767),(1301,127006881947811),(1302,13872816301085404364855),(1303,1148557009912447166),(1304,136904298922177),(1305,2031761),(1306,14462598659850004201478),(1307,1582191371073917402547305542893572),(1308,2089281327771555914135819929124868),(1309,986402131136774339),(1310,986402131338100931),(1311,1008922878186094661),(1312,1040453574210543817),(1313,1711436585125814325),(1314,1711436585461358645),(1315,1720444884026351671),(1316,869299194237984922),(1317,1148538865957069002),(1318,1148547112361484495),(1319,140204377497775),(1320,1148557009912447198),(1321,3383607),(1322,1541626553982344917482255098626052),(1323,1541626551262151142884897198227460),(1324,1062978719374139562),(1325,1582216129875072045039775274549252),(1326,860283747505045667),(1327,71939757088058877915824260),(1328,15436677288),(1329,3137877),(1330,15436873824),(1331,1121520016770474167),(1332,153522700824964436900500914196),(1333,76775497467204113597546670),(1334,4611956265194912890921),(1335,123158725009504),(1336,999920078253678739),(1337,3456755716564354659121853792878012350811127812),(1338,15033229408),(1339,136901949841574),(1340,1067474072664383642),(1341,131404995747984),(1342,3121515),(1343,1630371791967707210),(1344,1630365194897940522),(1345,1071985917487964323),(1346,13872496532316647596085),(1347,1342104578082299938),(1348,11363757331797856657444),(1349,17614096474918247351157474233877225490),(1350,1040449725718405270),(1351,123875410563966681466545386598760192196612),(1352,127008023060646),(1353,170982581846078),(1354,14130629347210840129606),(1355,229256563482677),(1356,1148538315932745878),(1357,3383679),(1358,210564597612600),(1359,3416405),(1360,229253677752355),(1361,3514709),(1362,207266330976309),(1363,1013431976647631002),(1364,1058467972921188506),(1365,209465488818238),(1366,1148524020133961878),(1367,479136349937748309373463309090275488563204),(1368,70730351788226115544826010),(1369,1148524020402397338),(1370,1400655222199984169),(1371,25703719020),(1372,828762948092846230),(1373,3416445),(1374,1715937984387751991),(1375,1693419986250899511),(1376,1058466323385409690),(1377,169881123831858),(1378,1531272257656758277),(1379,1035951068121260128),(1380,1720444884227965007),(1381,115465033918149040544563279),(1382,210015244378174),(1383,36573252963067570082480160),(1384,3449209),(1385,8523395679932774949014),(1386,1013430327178879126),(1387,3416373),(1388,9335065933273479258269),(1389,74961001748459372187615352),(1390,2629941),(1391,130857387548873),(1392,113262516822160),(1393,8302007716803024961672),(1394,194072326029406),(1395,130857387614409),(1396,1153061707843354831),(1397,1153061707843297487),(1398,1720444883154165822),(1399,1148521271623344282),(1400,130857387352233),(1401,869297544769233046),(1402,2292152470062705267505270049783812),(1403,1153061707239137463),(1404,3121493),(1405,20737663036),(1406,1638568),(1407,14093884482798926438455),(1408,231452701007907),(1409,986392784549527699),(1410,25502392433),(1411,5050800361011907991226912827572357),(1412,1035941177416278213),(1413,94905288805022433649508378),(1414,1720480069539602519),(1415,954855485818429480),(1416,3383639),(1417,314466089897996495040727793726),(1418,1720444882952658999),(1419,208915598417973),(1420,126458199416918),(1421,109962437992520),(1422,4685954936513512489010),(1423,1153061707239186576),(1424,1121506819476553878),(1425,869299193969451174),(1426,130857387286691),(1427,8523224525002375504008),(1428,2271904730338006148787891343589382),(1429,208915598368821),(1430,11363739320698083385380),(1431,25502392427),(1432,103366958029716727928602697),(1433,11806208973589176557600),(1434,11437260579666835972118),(1435,10883876259756947587076),(1436,38387453335714659312222246),(1437,71939757092571823861792900),(1438,93694149362606511313272854),(1439,14056914439506498437162),(1440,12886278208),(1441,1720444884026662999),(1442,70730351788226115544768659),(1443,1071983718196240547),(1444,210022760964190),(1445,1531272257656758292),(1446,1121496923871953046),(1447,1720444884228071518),(1448,12986944727089064632400),(1449,1531272257656758340),(1450,1531277205727518793),(1451,208915598811243),(1452,3088727),(1453,1148557008100139191),(1454,67103463513791101888757892),(1455,1720444884026400827),(1456,187473309876274),(1457,70730351788226115544473747),(1458,4611978786491718869014),(1459,122060287959223),(1460,1040453574143418569),(1461,16711745721),(1462,1153061708111864030),(1463,9408961003107206832350),(1464,4612172455571360464964),(1465,4612194973569497317449),(1466,230905831325756),(1467,1148520721598955670),(1468,11363464597822077575204),(1469,193134968324319695793813585926),(1470,77078319276469324007325883),(1471,128656686538949),(1472,15705358435),(1473,117661166788694),(1474,1117005968963666040),(1475,102266795630643),(1476,10441199443482421362692),(1477,1153061708312830127),(1478,93694149362606511313272870),(1479,11437274092114985426982),(1480,8633941019887496151101),(1481,1531277205459083332),(1482,871613154393549479224541831200),(1483,1715923141182242890),(1484,1720444882482872351),(1485,1720444882482815007),(1486,15495828025202067570717),(1487,1040435979809480854),(1488,1004421478052601992),(1489,14094177263506634424379),(1490,1040437629546848425),(1491,1040435979876753577),(1492,981901272838471763),(1493,116556622045268),(1494,4612231013361833705528),(1495,64639999035156959577150164286625153030),(1496,14227923028),(1497,15436775508),(1498,1148548761561784510),(1499,1058450378654703779),(1500,1720444883825385566),(1501,1153058408234557624),(1502,140202632265839),(1503,972891882211819689),(1504,972891882211803305),(1505,140754200109225),(1506,855787295844130979),(1507,7416419872882147115156),(1508,9408843898519362584720),(1509,116560313409685),(1510,140754200109240),(1511,1058450378654703791),(1512,140754200223928),(1513,210564866252907),(1514,572025879736967262),(1515,3121495),(1516,1711436585461702716),(1517,229256563925052),(1518,12617996334815991488582),(1519,12618144953603694714950),(1520,1720444883153936415),(1521,1720444883153903647),(1522,11437481256048577101871),(1523,208915598319645),(1524,1153061707440644286),(1525,1062978720179642575),(1526,9445602263833815416989),(1527,905324691983769766),(1528,14228070484),(1529,9445602264933595480233),(1530,16644735060),(1531,15532428756830967447588),(1532,14228717652),(1533,7969898764534040232084),(1534,210570704822356),(1535,140754200305848),(1536,1071983719337287846),(1537,7969898764534040232086),(1538,9298082356639026282652),(1539,76170591772478738653487284),(1540,11437260581316170539046),(1541,1144037465285902431),(1542,819754099503210553),(1543,864790095776915513),(1544,1582156708752669828941468838002694),(1545,139653412798577),(1546,11275280424),(1547,1376377),(1548,16711024724),(1549,15973802055),(1550,104466155413658),(1551,1720444882952659003),(1552,231454110531634),(1553,1008922878186037335),(1554,8043744285420178628660),(1555,1589819052678332484),(1556,126458199302230),(1557,126455112474726),(1558,229255087276082),(1559,1121523315708190921),(1560,126458065084500),(1561,1531272257522516045),(1562,3137851),(1563,93089501971846011145265193),(1564,139653413142654),(1565,56494197997313430300903147992374484996),(1566,252562438029986288850331385860),(1567,14228455508),(1568,138553901154417),(1569,188186230407953749620159545348),(1570,136904230830164),(1571,210563054059570),(1572,38387010757986372278476850),(1573,118210252177591),(1574,138555176222804),(1575,17046683751),(1576,12617996333166656921670),(1577,170980635459634),(1578,12618253041644019048533),(1579,29923681371371338769514500),(1580,15435956265),(1581,1693419986250801193),(1582,1878054926186668085),(1583,38387195198408261932539974),(1584,12986944728738331992137),(1585,1585381974309847128),(1586,37782510954694210216222773),(1587,29621708125840470060711958),(1588,4665206772184756009858194104090628),(1589,17115575191167699038926681480905146372),(1590,93090424349583742737989661),(1591,119989245278008415965200388),(1592,1035934577795940425),(1593,1004423677881213082),(1594,943375599862390902384969048114),(1595,209463542431794),(1596,12617996333166656798787),(1597,14630576218),(1598,58639101086981692949274673),(1599,7600842276523591467140),(1600,869299194237984938),(1601,12617996333166656921622),(1603,8486367034861421453376),(1604,102761941677051505933721619),(1605,1148554809076883643),(1606,1693419986855043128),(1607,106663500726345),(1608,136904097587383),(1609,103367253177621907281428559),(1610,122060556427291),(1611,136355146301539),(1612,67707815756651370304929928),(1613,1035934577795940465),(1614,106663500726313),(1615,571993285255278369058466168964),(1616,873790697559441521),(1617,127008023060663),(1618,126456857641106),(1619,17046683689),(1620,9371810780636921716795),(1621,1144031961552691283),(1622,105565465682053),(1623,210564865810485),(1624,1751954682080706564),(1625,1008925076673200261),(1626,828743704423702551),(1627,13422862457),(1628,15385147555811403907122),(1629,873790697559441529),(1630,1116999371088609321),(1631,93696436785893249061896230),(1632,73123496206359),(1633,4612231002365173891125),(1634,1071986469458370735),(1635,115463853326510728799469615),(1636,11363487114170745634861),(1637,7121271975400382472342),(1638,37783396461460141648576565),(1639,1148549312122830981),(1640,12987016787981838770249),(1641,1153061707440677054),(1642,71938207566063035659657382),(1643,6494001601652987043880),(1644,864764249669754919),(1645,6896811573466288735350374797869085),(1646,12544182334724164427853),(1647,1148557009174143198),(1648,11806208975238511067165),(1649,1531290399598616596),(1650,12987079838376420630560),(1651,106663500726375),(1652,207264519176242),(1653,106663500726393),(1654,136352462291090),(1655,103366625961301253300871199),(1656,4612231012812077891640),(1657,16711950529),(1658,31133308239327160112300082),(1659,1139517369225461844),(1660,117659959222405),(1661,1693419986183954488),(1662,1089657),(1663,945890769034245210117151350866),(1664,11363640236558076231700),(1665,1711436585461260333),(1666,115463853326510728799469599),(1667,1071983718800384166),(1668,130857387286699),(1669,37782916629923850497703956),(1670,9335174015813963259967),(1671,873787397950611559),(1672,100065692655703),(1673,1720444884228071486),(1674,972895179605721221),(1675,972859992817336353),(1676,11437373174605322559519),(1677,1121502970715979900),(1678,115759333264081156944863273),(1679,314464276250909056229360156710),(1680,2072709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476082,get4 s2476082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3a38cc76d0311 0x22c3a848118e2e 0x9ac3698acd1a0a 0x1ecc3d787871536) (w 0x2dc06d813106e2 0x9419e881104fe 0xa5442f8859004e 0x208c283886d049a)) (q (w 0x348440d830500da 0x21d400380090016 0x1c5c3d84c8585f2 0x36c09883711a47) (w 0xc142838027004a 0x206c0368823045e 0x1c004800b1a42 0x21b417c8875052a))) (q (q (w 0xb9c03c86e89a4b 0x1c19883330f5a 0x21b402c800b0012 0x333a03cc2f910ea) (w 0x1e46924ccf8d0a 0x2403688230b1a 0x321444f80070016 0x97417c8d21065e)) (q (w 0x1b1a036c05900ae 0x2aec56b82690bce 0x36c05b827f0f1e 0x93414a8027004a) (w 0xbe443a830510da 0x2a965528abe8bcf 0x179c272850d102e 0x1c40d832f00f2)))) (q (q (q (w 0x97402c800b0012 0x15c0a1886d10ea 0x9f22f3c2f900da 0x1acc4138a530352) (w 0x36c2868817190b 0x2400380b71982 0x93401380250016 0x21b414a837106de)) (q (w 0x31f2660c2f910ea 0x14346598019059a 0x21d40058009000e 0x1acc27a8cf698fb) (w 0x20cc1b78c7d102e 0x1c3c487950f66 0x222443a800b0012 0x20cc38f8cc098fb))) (q (q (w 0x139428688170d66 0x31f413f80b701b6 0x940058009000e 0xbe443a8295004e) (w 0x31f6036886d049a 0x1c63e8d0d19d9 0x15c0a1800b0012 0x31f62f382f900da)) (q (w 0xfec0c2846307a5 0xeac1d3802d0e12 0x1c9c3e0848518c2 0x3043a787530e56) (w 0xb642f88590036 0x694016849f1911 0x36428582cf10f2 0xdd405b813301b6))))) (q (q (q (q (w 0x1fec38f827f04fa 0x20cc54f87c514a6 0x20a441788271062 0x9c01284f50d66) (w 0xbe443a829504ba 0x1b4444886d049a 0x13d464286b10986 0x2224436824d052a)) (q (w 0xc04355887d00da 0xb617c88750606 0xb41d3c6a5112d 0x50c63e82f100f2) (w 0x179c17c806d00ae 0x36c26c8402805b 0xac01380250a16 0xf4e1998c6680f3))) (q (q (w 0x169c23f8079196d 0x13d435988310ff6 0x158402b8143052a 0x1b4444886d005a) (w 0x130203cc2f910ea 0x16c28086ab0ab6 0x16e02b802b004e 0xb341828a6d0fd1)) (q (w 0x14343528cb31036 0x16c43e8079112e 0x21b41268875052a 0x1c00580090b26) (w 0xb617c806d005a 0x206c05b881104fd 0x1c28686a501b6 0x9c012800b0012)))) (q (q (q (w 0x15c0a1824d052a 0xb444f833d00da 0x16e17c887510da 0x2dc06d850b196d) (w 0x1acc4138a5304fe 0x1c02d881709ea 0x9c012800b0012 0x15c0a1824d052a)) (q (w 0x227c19e806d1112 0xbe443a886d005a 0x36c117881a80b7 0x16c41085010d56) (w 0x50c016889f067a 0x940058009000e 0x21d44368057004e 0x335a016c06d05f2))) (q (q (w 0xa41b7822d034e 0x5f4419871f004a 0xccc4138a531812 0xbcc4148ad716f2) (w 0xbe443a886d052a 0xe940f18a5680b7 0x2de40a882db0756 0x1e6c38f8cdb16a6)) (q (w 0x21143eb87870e82 0x6c595883f1072 0x1264179885f10b2 0x18743f4407989ce) (w 0x2ec03c8d1a834f 0x240038c0904fe 0xccc12682950016 0x225c28e887910da)))))) (q (q (q (q (q (w 0x1b4444805b150a 0xb444082f910ea 0x2aec5958d1a80f3 0x2a1444b80790f1e) (w 0x2c004800700b6 0xb444082f910ea 0x36a02dc06d1112 0x9456781311a22)) (q (w 0xb44408295004e 0x21d4179886d0666 0x139c1d3807985f2 0x16c03688891102) (w 0x345c59941e3805a 0x206c5b28087016e 0x225c16687e903c6 0x139c02d8d1500f2))) (q (q (w 0x940058009000e 0x22241268295004e 0xccc016888100da 0x16e43682f910ea) (w 0x1a9c40b84ef00f1 0xb4440806d1112 0x2c004805b1042 0x6a41b74079800e)) (q (w 0x20cc529871f1812 0x145440b86b3104e 0x16c410807909ca 0x24003833305e6) (w 0xbe443a82950016 0x144c65b405b90da 0x2c0048007102e 0x21e051809680f3)))) (q (q (q (w 0x2d4c1c58a3907a1 0x1ce407887bf010e 0x158c097856b0eb2 0x6c1408c8309a2) (w 0x2c4454f885f10b2 0x209c5298d191066 0x20a456b8c6d0932 0x1b444484ef0d66)) (q (w 0xa54126802d1102 0x25e17c887510da 0x1c220d4cbbd0be9 0x6c0d485d5071e) (w 0x333c37441a990b2 0x4bc5a981a9111a 0x217c42c85610992 0x20bc4038829153e))) (q (q (w 0x4be19884ef0d66 0x10120d4c1930bfd 0xac01281e398c6 0x4bc26583c31112) (w 0x16c04b80bb04f6 0x209c41887fb1622 0x13bc359887d0932 0x2c0048007102e)) (q (w 0x21b414a88811112 0x147c1f982f910ea 0xae016806d00f2 0xc0413481e706dd) (w 0xf2459b8188812f 0x1c742b584cb18d6 0x2c4442f88590036 0x126427786b3104e))))) (q (q (q (q (w 0x91c1b082e683cf 0x9a417881b3007a 0x5f404b81e7028e 0xac13f827d0176) (w 0x1eb402c80250052 0x3464419871f00b6 0x21f4636882714a6 0x1acc4148ad700f2)) (q (w 0x24003881709de 0x220403688890016 0x21b414a824d005a 0xae43282f910ea) (w 0xac19c8cd904f9 0x1acc4138a53049a 0x13bc17c8875052a 0x2c0048007102e))) (q (q (w 0x1b443688811112 0xc0461b402b805a 0x2e5465a81c480b3 0x13bc01380250ad6) (w 0x4bc2d3405b8932 0x5fc66e827d0502 0x28d438e872b0002 0x2a7c42f88590036)) (q (w 0x294c68c88310ff6 0x2b5c02c8c6d104e 0x222427786b31052 0x934016888100da) (w 0xbe443a886d052a 0xce40c0827c8003 0x694167805b0002 0x97403c887d0056)))) (q (q (q (w 0x209c5888a53049a 0xa5435988310ff6 0x205c27782f910ea 0x22240058009000e) (w 0x21b4016888100da 0xae0a180da8003 0x9c012827f016e 0xbe443a829500ae)) (q (w 0x166436806d049a 0xac02dc02d19f1 0x15c01380250002 0x50a000c06d05f2) (w 0x16c583402b80ae 0x40158027004a 0x1b4003800b0012 0x2a6c57f400185f2))) (q (q (w 0xae40b86b3104e 0x16e3c4884d15fd 0x2400380d30055 0x21d443682950016) (w 0x2224000889f05f2 0x1394016888100da 0x2dc0a180d88057 0x209c529807984fe)) (q (w 0xa5402b8027004a 0x227c19e806d049a 0xbe443a886d0002 0x9c012807881a7) (w 0x227c19e829500ae 0xbe443a802b0002 0x15e436824d00da 0x36451a81310f09))))))) (q (q (q (q (q (q (w 0x1b5c05b80bd0e56 0x320c1e28c61012e 0x1fec3d9884d19b6 0x1e2454f8ad70ed2) (w 0x126402b878f0f26 0x145428e887d10f2 0xac0698a85112e 0x9c012801b09ca)) (q (w 0x93414a885f10b2 0xbe443a886d067a 0x2224000889f0ada 0x6e016888100da) (w 0xbe443a805b10d9 0x1b44448001113e 0x6c02c802d1102 0x21b4000889f067a))) (q (q (w 0x12ca000c2f910ea 0x1aa444b401b8936 0x6000886919fa 0x9a2013ccbb102d) (w 0x1ec2015c14f028e 0x8940d0402d9576 0x1662838ad480af 0x1b5202dc21b048d)) (q (w 0x1ba2036c1210246 0x18d203cc6810b2a 0x1dea069c53708f6 0x36600080250052) (w 0x48e2508563099d 0x3282097c5770da9 0x1c0058019195a 0x197c31b417f8012)))) (q (q (q (w 0x6862bb84ce8303 0x2400380d918e1 0x32dc44b81a70016 0x21e40058009000e) (w 0x68625081a081b3 0x6d400c81951935 0x2c00480070052 0x32f2012c001004a)) (q (w 0x2c004800705ee 0x1c3f480d902fe 0x96012800b0012 0x2d3a014c3eb09c5) (w 0x19ec37140d98aee 0x69e33f8cc482ff 0x9415e82b9004d 0x40058009000e))) (q (q (w 0x1e0758a888003 0x2e9a004c2b3051d 0x133a005c2b306a2 0x2952012c4d108c6) (w 0x169a013c3af0752 0x7b40eb40eb8ada 0x36e28980da83cf 0x1fc2117c5770da1)) (q (w 0xa3e3f5827b8c0e 0xb3e08c810f05d5 0x297a17bc0010ca5 0x403142f98002) (w 0xe3e000880880c7 0x1962192c0010649 0x42a943a58002 0xeae000888e874f))))) (q (q (q (q (w 0x231201dc0010075 0x401c43c98002 0x1d600080748073 0x14a01bc001006d) (w 0x442d40538002 0x1ce000807287f7 0x31fa242c0011675 0x464f44c98002)) (q (w 0x147e000857a8a03 0x17e2000c00116b9 0xe2c63c45538cf6 0x156e11a8a5a8717) (w 0x25444a0882d127d 0x15ee48f894d127a 0x9f22eac1350b55 0x33d22f3c24d052a))) (q (q (w 0x31cc29c4653849a 0x178e2f189068cb3 0x1c761ec819b0075 0x17e2393c3d90075) (w 0x207238ec5fb0e3a 0x23b4007800d0022 0x1a1c1ad86e28ef7 0x296a3c9c6ef0f0b)) (q (w 0x169c2d58481020e 0x1e9c394448198c2 0xd3617d830b069a 0x1f8a3d3c1930bf5) (w 0x1c342cd80ed04b6 0x1cbc39c8a350eba 0x49c04681010426 0x149c0a486d508c2)))) (q (q (q (w 0x129c63747c18f72 0x114408c80628f8b 0x20263018966900f 0x1ca240ec77d10a1) (w 0x1afc361864b05fe 0x7ec52e83a485ff 0x1c54409464b8c62 0x20be0ea863a905b)) (q (w 0x15e14680570515 0xbda42cc6410c59 0x2640654327864e 0x1b5a42dc0e301c2) (w 0x14ea42fc3490cda 0xb41b8486581ee 0x21b63218b7090d3 0xbb2339c6730919))) (q (q (w 0x10a429b487581ee 0x21f617a86c090f3 0x22065888a9b1595 0x156a233c4671925) (w 0x26405a455b8462 0x20c02880e301c2 0x160451a4051810a 0x1b5409584ce8107)) (q (w 0x26607d82e8810b 0xfaa444c24d04d5 0x159c58a488d873e 0x6dc0ac8178911f) (w 0x139c24e48978372 0x132c5eb86be893b 0x1b4a44fc56d0932 0xd6459148c5923a)))))) (q (q (q (q (q (w 0x19e6416867891db 0x1b8a140c24d0501 0x81411c482d86aa 0xa22102c37106ee) (w 0x75431b4239831a 0x5d60ad8174923b 0x20f252ac4ef0245 0xb344724a57805a)) (q (w 0x1c1e3838a3291cb 0x244438388e500a1 0x1a9c51986a91466 0xcf42f340519466) (w 0x239617d86c08e0f 0x342a488c2f51079 0xd7c1444a3385f6 0x29762b68b4e94b7))) (q (q (w 0xc14402c2951009 0x2a261a18c0894bf 0x2b82264c00f0991 0x6544fa4acb80a2) (w 0x1a944b64acf926e 0x3c1d54ae192de 0x2c1e028800d0022 0x1a142458acb0bf9)) (q (w 0x2b7c5834b3780a2 0x34008881e95bf 0x224a40fc051001e 0x2dcc4ae4b3b8542) (w 0x3400887ea96bb 0x102a3f5c051001e 0x79a5b2c40708d6 0x11c444641e782b6)))) (q (q (q (w 0x55e10f8156911b 0x18025b8c2b31995 0x11ec4644b958cf6 0x2ef61cb8c569193) (w 0x31821c8c3911879 0x172c42c4bd789e6 0x30de4458c6890b3 0x3fa323c07d0c8d)) (q (w 0xcc63540ff84ba 0x860108026987b 0xd32013c6cd02c5 0x16bc5574163861a) (w 0x155402f8558869b 0x1a2403b868a8aab 0x3fe36680fe8ab3 0x58a013c1a5004d))) (q (q (w 0x126461d4163860a 0x1a2e30b89308d13 0x1dec01c80370521 0x1445e4800f001a) (w 0x132602884c8955f 0x1040dc4c3b844e 0x318e304892a98af 0xa32633c3a3080d)) (q (w 0x341e4851f0d72 0xd8c565800f0022 0x1bc43704c6980a2 0x1b8453d84da98d7) (w 0x31be02885050b1a 0x31c64d4861513e5 0x31ce31f86351159 0x31be3788c6f17d1))))) (q (q (q (q (w 0x101c2048447077d 0x31f6304893898f3 0x3c008800d1035 0x180c502481b80a2) (w 0x1a94642c9f718ff 0x324e56188489913 0x165c64dc3db09b5 0x3286114868c993f)) (q (w 0x1b82656c6830dc5 0x32d62cb8cb38d02 0x18d265bc3631959 0x11cc2008885089e) (w 0xe92236c47708da 0x37a65ec05103a6 0x33060a181110082 0x157a662c1910511))) (q (q (w 0x14f429b810f089a 0x10fc24a4ccb8656 0x11242af443f88d2 0x10fc29e8537021e) (w 0x333e0e782e688d3 0x6c266bc03506c2 0x18544d44cd9845a 0x181c4d64cdb8c06)) (q (w 0x336c67bc9f319eb 0xf5c66b851e99f3 0x3e467c840b07b6 0x14dc04e810f180e) (w 0x1aa466584690a7a 0x137437986a70d4a 0xef42294cd780a2 0x33f664f846b07c2)))) (q (q (q (w 0x2c260448b0908a5 0xffe1fe83ff08a5 0x343606280b501c5 0x344630486031269) (w 0x344468ac68b13e5 0x1adc0a18d0c9a2f 0x1aa437986a709ba 0x33f458483ff00be)) (q (w 0x1a9c66b86a50aaa 0xc140b488048aab 0x25344ca89671262 0x1e1c5b380411a22) (w 0x1aa464486f319f2 0xf5c24a83bf0816 0x1afc41f8cf907b6 0x15562aa8c890d4e))) (q (q (w 0x1ba4584c2210c79 0x3428f4cfd8d06 0x115c4a84d1180a2 0x253430689429a37) (w 0x180c4d64d2192a2 0x327c67c4d258c0e 0x155432b8cfd1a22 0x34422aac4dd0d4a)) (q (w 0x137464488ad19fa 0x254458b8998993f 0x344267ec6bf0c92 0x349e37486370442) (w 0x111469386831a21 0x11c41cf842f0856 0x327a217c4dd09b6 0x10bc2aa8c7308f2)))))))) (q (q (q (q (q (q (q (w 0x2c7a217cc8909b6 0x27407c455580a2 0xcbc29c82e718e7 0x10b402f80610886) (w 0x327e68886830446 0x327a694c6491305 0x11c437986a90db6 0x15542178cd7073e)) (q (w 0x327e35284db09ba 0x24fc17a80410af5 0x1742af4d2b9282 0x7ec693842c9a5b) (w 0xf240af817b00c2 0x344411080c50082 0x102c64f86e91596 0x335c238888d073e))) (q (q (w 0x15542178ccb08d2 0x1a9435484db09ba 0xe7c1f8442f8d4e 0x327e195843f0802) (w 0x14dc66bc10f01f1 0xbd42bd4d278a7a 0x24822bdc941127e 0x25fa697c2950542)) (q (w 0x1afa698c9830c06 0x34d624c8d3398ee 0x10ba69bc2951679 0x251c4a485090b26) (w 0x1aa44a284990936 0x1aa468d4d398d4e 0x17ec1ee8aca9a77 0x34fe35484569a7b)))) (q (q (q (w 0x10ba5a8c4e716a1 0x23d45a84d419482 0x11fc23489490d7e 0x1a9c4a285a10c92) (w 0x1aa4352895512a2 0x3516020840e9a87 0x12cc050851d01be 0x2e4c1d689430932)) (q (w 0x1aa4353894509ce 0x110c2164d47816e 0x351c35b8b1e9a93 0x1da424c856109a2) (w 0x192444f89571546 0x139c1e186a512aa 0x14435486a7128a 0x1da41e184cb12a2))) (q (q (w 0x25144a384e70932 0x24f235bc6a90d4e 0x34ca58fc93f04aa 0x11926a3c93f04aa) (w 0x1b841148d3b0d0a 0x253a6a5c6a90dca 0x181c436894d0aa6 0x1ad42008943075a)) (q (w 0x12644a88d431a96 0x251427386a512aa 0x332c2a9c6a70d52 0x15b42b189571292) (w 0x1aa435286a70b42 0x180c4a84d438ac2 0x353634384649a97 0x19244a84d4f88f6))))) (q (q (q (q (w 0x212c55d86bf1aa3 0x34ec6a789570da2 0x1aa435289550cbe 0x2adc5a74d3b8ac2) (w 0x1a944aa86490ac2 0x6640af4d4f8d52 0x2b2c0a083829aa7 0x21f44a085fb0dfa)) (q (w 0xbb432e893f03ee 0x18f431b85350842 0x192436082f11a12 0x1194352895512a2) (w 0xa221c1c6a90b0e 0x250449e819d056e 0x32f449f8c1f1152 0x20e454d86d50662))) (q (q (w 0x15842c384650706 0x40405343838d52 0x106400183a9096e 0x28d4218874b0f8e) (w 0x103409388850e5e 0x149c29482130cd6 0x2a6c3db86d50da2 0x1afc41f88390fae)) (q (w 0x353c4a783831292 0x239c45389510c92 0x158435389450932 0x1aa435289551a76) (w 0x84c2308b288707 0x1edc36a86d10a4e 0x217460f44619536 0x346a684c87d0e5f)))) (q (q (q (w 0x18f21c1c6a90706 0x172c293894f081a 0x20fc41c87410f6e 0x24f44a0877304aa) (w 0x8841b1835b127e 0x1b8c232894906c2 0x255c378858f0b12 0x25542b08d3b0706)) (q (w 0x1aa44a284990d4a 0x44c17c43838d4e 0x87c10c837f070a 0x24f44a082b70512) (w 0x32f449f88a9183e 0x1ca69dc0510d52 0x3d407b80630c96 0x353e02884290842))) (q (q (w 0x1b4c0a982d90385 0x226c4ab4d558c5e 0x226e35483830dc2 0x160436a812b09a5) (w 0x77e0ef80629aaf 0x1dd42a285411aaa 0x82c4a48a350a6e 0x15fc2bb8581081a)) (q (w 0x1b443698a7f0c5e 0x34cc420880d1136 0x126447388a7165e 0x1b844ab86a7128a) (w 0x255432285cb0706 0x2adc02886a90d4a 0x1aa435289550c8a 0x56466a817a8417)))))) (q (q (q (q (q (w 0xcf4578893c9137 0x252a66ac617123e 0x335435b89410dfa 0x17e435486630da6) (w 0x1adc105894a99ab 0x2b9c2fc894719aa 0x210c54d86151286 0x1a944aa8b2f1072)) (q (w 0x34f44a1420b8d52 0x1ba466ac5f90c2a 0x3556354820b12ae 0x250c4218ae70d6d) (w 0x252c2fc8615165e 0x1aa435289550de2 0x17e423b8aca9ab3 0x35643718d5b8bf6))) (q (q (w 0x139c44f4d559aaa 0x82c6aa8956913f 0xe0c4a3420b8d52 0x115a6aac6a918de) (w 0x3502105c6a90416 0x12942a94d418a12 0x250c6a089470d6e 0x210c41f87d70c2a)) (q (w 0x252c3538945165e 0x129635486a512aa 0x156452e8c2f128d 0x20e454d84a512ae) (w 0x252c30a8b2f1286 0x1aa435289550c4e 0x351420444a58416 0x17f4113868f08de)))) (q (q (q (w 0x82c2ac84a50a2e 0x70a2a9c6a90c4e 0x1dd4086854103be 0x28d417382ef0a6e) (w 0x15dc2bf893f1292 0x355c206815305b2 0x29fc54086d30da2 0x20e43f0880d1536)) (q (w 0x2cbc699883f1082 0x19142e588e7114e 0x2554252820b0cbe 0x1aa44a284990d4a) (w 0x88c11480510d4e 0xf0c23c868f0402 0x145c52089470aa6 0x189c1058559094a))) (q (q (w 0x250a0e1c6a912ae 0x1aa40e181df8c2a 0x8a435484648387 0x154c34284568aa7) (w 0x12940e186f10dca 0x34fa0e1c20b0d52 0x70c23d86a91a9a 0xe0c2cf44a58416)) (q (w 0x17f44a183df128e 0x156434782270c2a 0x82c0e1847b094a 0x2cba0e1c6270d52) (w 0x162c232420b9202 0x12963548383128e 0x70e35481c312a1 0x6d22a9c50509b5))))) (q (q (q (q (w 0x217443e4775831e 0x14244464c2f96be 0x353628e84009a8b 0x132c3ef8abb19f9) (w 0x251c1e1849909ce 0x1a9c4a28ae70bf2 0x35544a5856112aa 0x1a9435486e30de6)) (q (w 0x33f6354895108ae 0x119449e83611a8d 0x1a944aa859718d2 0x1ae40db4c698d52) (w 0x18f4695857b193e 0x86c1b0836306b6 0x1a9c56584650442 0x70c4a786a512aa))) (q (q (w 0x1474236457b8d52 0x31a40e1894f0af6 0x33f469c894d0b92 0x1a944aa89510c92) (w 0x33f46ad86a91aaa 0x11b6354895103be 0x4ac10981051821 0x2d0c57685ab0f2e)) (q (w 0x22043fd8b4b093a 0x210c3eb87e11536 0x1afc273883f1072 0x229c24c83831296) (w 0x158447386a7128a 0x1a944aa846d12ae 0x115c24643838d52 0x1cd44a187cd15ce)))) (q (q (q (w 0x12c421c806d075a 0x229c2d3845b0b56 0x84c47386a7128a 0x255c2b086d10daa) (w 0x23422bdc6a908da 0x15ec279894315ce 0xe0c4a386a7128a 0x210c3fd883f0fae)) (q (w 0x1afc41c8a9b0da2 0x255c2b086a512aa 0x2c8a2bdc6a908da 0x744a0893d0322) (w 0x32f449f83371152 0x126c4a4859108ca 0x1a9c4a285a10af6 0xe0c4a381c3129e))) (q (q (w 0x20e454d86d50662 0x11b44ab85610d7e 0xe0e35486a512aa 0x24fc37e83371281) (w 0x252c2528cbd1a76 0x2a6c36a83310706 0x70c4a786bf1072 0x255423689570ac2)) (q (w 0x25546a886a90d4a 0x346a1c1c6a90d4a 0x19ec22b446d8cfe 0x242c2bdc957094b) (w 0xe0c32f89510c92 0x253c35289550ac2 0x2e9a1c1c6a90386 0x192448546b98576))))))) (q (q (q (q (q (q (w 0x1aa435289550cbe 0x1aa40e1894f0af6 0x15ec3548cd48af7 0x7bc19647cd9a7e) (w 0xe141bf813f05f2 0x740ce86fd114a 0x250415b8ba50512 0x34fc0e1894f1a12)) (q (w 0x2a6c49f88a9127a 0x255c32486bf1072 0x15ec1c187cd0dd2 0x14435486a512aa) (w 0x34fc57381de827f 0x2dca0f7c57b0d52 0x119217cc49909d2 0x250c196c5f907ba))) (q (q (w 0x32f40f7894705f2 0x15ec69f87cd027e 0x70c4a786a7128a 0x4fe35486a512aa) (w 0x1aa4301832d1299 0xd0c12a828483df 0xe9449e893f065b 0x7bc10f8225033a)) (q (w 0x70c4a785fb02fa 0x192435f883f0f12 0x1a944aa8603129a 0x11922bdc0510d52) (w 0x15ec23687cd8cfa 0x70c4a78603129a 0x15ee354813f098a 0x15ec4ab8b6f08ad)))) (q (q (q (w 0x1a9c4a284e71296 0x1aa41c181c3129e 0x70c252894e8af7 0x1adc6a144a58d52) (w 0x129463546b78986 0x210c35b894b0706 0x1a944aa86490d7e 0x1f32252c6a9027e)) (q (w 0x253c2fe85f9044e 0x1aa4301894d0386 0x253c23684648f9b 0x34ca236c6a90386) (w 0x1c242cd893f04b6 0x7bc51a8225197a 0x229c19e86d30cda 0x70c4a788e710ce))) (q (q (w 0x11b42fd808b0752 0x250441c8a9b07ba 0x1f341e184d11462 0x1f84258857f0b02) (w 0x12944ab8603129a 0x1f5c24c857b0966 0x145c3538945107e 0x1afc42186b71296)) (q (w 0x4fc35289550c92 0x674006413f8d52 0x17ec09f893d0e3a 0x25343e683dd08da) (w 0x250c02886a90c06 0x2554353894505f2 0x77a09fc6a90d4a 0x1aa409f89470a12))))) (q (q (q (q (w 0x70c52081de8387 0x1aa409f89470706 0x2fea09fc6a908ae 0x194433941c3859a) (w 0x3ac1d78109079a 0x2d2c26586bf0d86 0x1f8455d87fb16a6 0x213442588510fae)) (q (w 0x15b402a84e70932 0x7be57c86be83bf 0x4fe354813f12a1 0x20a41c1cabb0ee5) (w 0x1296309895088db 0x194609f857b92a6 0x8d6183823506dd 0xbb2339c4991625))) (q (q (w 0x11c42fc46b781ea 0x1c7634386e88e13 0x10aa3e6c0c90521 0x24b2433c471073e) (w 0x8840eb48a58c2e 0x239e3a3874e91a3 0x3c00680110f59 0x185c49147ad80a2)) (q (w 0x25260878c72927b 0x28c629e8a990a6e 0x29ec2fd4b1388ea 0x23325b7c0510bfa) (w 0x18da466c0510022 0x2afa608c05105ee 0x7ec13a4c6988da 0xcf44cc4c6b83fa)))) (q (q (q (w 0x16545c24c9f940e 0x4456d4b8580a2 0x7e40bc4adb80a2 0x152c2a3806299ab) (w 0xae41e34cfd80a2 0x34261ee85fe878f 0xba40e680f500c5 0x33ea695c05105ce)) (q (w 0x1e8a674c49919d2 0x14417b47a383d2 0x18e028806285ef 0x122a53dc05114f5) (w 0x1441c7448b80a2 0xc960288324871f 0xe9a1d2c0510749 0x1445e443a780a2))) (q (q (w 0x4602880109793 0x3a006c0510019 0x144242400f80a2 0x14060288500890b) (w 0x228fc0510a3d 0x144403400180a2 0x192e028864a900f 0x30aa028c051064d)) (q (w 0xb9446843278c0a 0x1b4c5668b2891a3 0x30ae1a882889653 0x18a69cc613139d) (w 0x18a18dc31d0636 0x179a18ac3150626 0x1a1c3714d3b8666 0x7460e8800e9a87)))))) (q (q (q (q (q (w 0x18ba6a3c60b1395 0x212c405874105aa 0x185c49542d5909a 0x21242e48ac29aa3) (w 0x35561b1871c9587 0x2d426abc19511d9 0x9a2613c3ad184e 0x29ca56ec36f15ba)) (q (w 0x174e3c487410ba6 0x18a539c83f162d 0x14e429b80f50842 0xc8418f80629ab3) (w 0xc860ca828c863f 0xe04121811500c5 0x9126aec2c906fe 0x2b942d64d5f8432))) (q (q (w 0x35861af86e895cb 0x1b825e4cbc909c5 0x1a1c6884d638e06 0xd8c1444d658d0a) (w 0x7cc1224d67833a 0x35a634086e8848b 0x6dc0da81f3048d 0x11f422383a09ad7)) (q (w 0x3c4114d6d8836 0x3002411c011001a 0x35be0cd800f0d0a 0xf941f3800d0075) (w 0x35ce1578ba69ae3 0x203a6bac0c909c5 0x2e92407c00d0022 0x18026bbc19516de)))) (q (q (q (w 0x30ec2fe4d7987ca 0x29ec1ae8b069af7 0xc141b84d7d87ce 0x35946bc80369aff) (w 0xea6bcc2910f9a 0x11dc3744d8187ca 0x34263428d089b07 0x2f2600883e11791)) (q (w 0x337a6c2c241035d 0xd8c0084d878b1e 0x13fe27f8c9a9b13 0xb723abc75701d9) (w 0xbec47287a18f42 0x35bc0068cba9b17 0x2bac3728d8906c6 0xa1e143860095d7))) (q (q (w 0x35c458380751792 0x2f261b186db1ade 0x35945cf8d8109c5 0x1f325cfcbc90dd2) (w 0x2f266ba86e90bee 0x35d45e483631ae1 0x2e7c5754bc98026 0x1b7c5574aeb9792)) (q (w 0x2e7e57585970d0e 0x2e7c3718363160d 0x23525cfcaeb0b2e 0x6741488d7909b2) (w 0x1b7436c8aaf1793 0x2abe5758597173e 0x2da454685971a21 0x2e7e195840495d7))))) (q (q (q (q (w 0x2a3a65dc225033d 0xf9c68840e781ce 0x9d2547c4db09ba 0x2840714d6f82e2) (w 0x363633d86e89af3 0x38e020851901c5 0x12842b184ef0995 0x1dd60b787749b1f)) (q (w 0x2d4c258849b138d 0x19645bf853a9b23 0x203e007880e8cb3 0xda26c9c09d0195) (w 0x28e413e4d95844a 0x36663098a049b2f 0x28226cdcd3913a1 0x24d26ceca050c26))) (q (q (w 0x15b44f54d9f8bae 0x2e4c4e24da193a2 0x27526d1c9d513de 0x36964f789c509ce) (w 0x26cc503860d13f1 0x36a630689f69b4f 0x281c4e7856d13d1 0x27942b689ca9b57)) (q (w 0x274c2b689ec9b5b 0x31f44fb4daf941a 0x26c46d48a0498fb 0x25e424c89769b53) (w 0x358e1ac8d629b63 0x36ce4df8499139d 0x37c07081110169 0x3861278b0a816b)))) (q (q (q (w 0x26bc4e884ed13d5 0x42c07c41119432 0x286630189828217 0x3a585c01d1a61) (w 0x9c4a94db586c6 0x8a411086369b6f 0x36ee3098a069b73 0x22b44ff86411409)) (q (w 0x36fe1b0800e9b7b 0x8946e0c1cf02bd 0x370e0b681fe844b 0x42a6e2c8ad0d81) (w 0x36ec505409b8136 0x26cc30a8a068217 0x285e50b8a209b8f 0x285c4b682951335))) (q (q (w 0x288627989c8942f 0x7fa6e4c00d0031 0x184c4c14dcb82ee 0xfa26e7c9851b9b) (w 0xf8401d4dd18736 0x4400683c89ba7 0xa644ab4dd58b22 0x1dc1b24dd792e2)) (q (w 0x93c17982dc9bb3 0x265430689989bb7 0x93c16e4ddd9316 0x25526efc98512a6) (w 0x261c5068939004e 0x93c3218d8a9bc3 0x26144fe8a0312a6 0x282c6db89369bc7))))))))) (q (q (q (q (q (q (q (q (w 0x1a3c5834db7930a 0x379e28684da9bcb 0x21926c5c24f1b15 0x18d26f4c00d08e6) (w 0x304c5034deb8452 0x266468e89509bdb 0x14f268ec96b126a 0xbd44a04cd799ae)) (q (w 0x15b44854def85f6 0x37ce0af80729be3 0x26026fac2290dc1 0x2d5c4a74df796ae) (w 0x37ee5958df992a2 0x25dc4e280ff1289 0x270c24c89d29bfb 0x38062a280629bff))) (q (q (w 0x335e00a842919ad 0x14bc31a847b0d21 0x18ec21386908a5f 0x380e6dc81cd0c6e) (w 0x18ea702c59309b5 0x190c4cc4e07839a 0x382e2c3847c9c13 0x19be4f9866f13f5)) (q (w 0x19bc334866313e1 0x1b0c5978b908cdf 0x383e29f84969c1b 0x14da708c00d01f1) (w 0xe761ce83bb089a 0x8aa1ddc4fd15a9 0xd0c4b741db83b6 0x13241484e13930e)))) (q (q (q (w 0x2c7a28fc00d0a3e 0x30c01b4b1f970e 0x385e0e886369c2b 0x38664b9833d12b1) (w 0x252a70dc47516fd 0x285c2bd4e1d91ca 0x387e30189988af7 0x180c4b54e21932a)) (q (w 0x38962c284da9c47 0xa22713c4bd092d 0x147c714c1910572 0x38ae30289f68a3f) (w 0x38b64c18b2b12a1 0x36c06f82c70285 0x5b60b6815e81b7 0x1ca717c6050fd5))) (q (q (w 0x62c0af4e319c2e 0x339a0e4c1c900e6 0x339e00687eb001e 0x38ce4bf88a912cd) (w 0x19a44b588a91305 0x88c31d4e359c66 0x184c4b54e378c6a 0x263271dc96d1c73)) (q (w 0x23541d54e3d8666 0x9544b64e3f960e 0x38f671e895e9c83 0x390e4cc833312d5) (w 0x1ba722c5af1209 0xc144b94e4784aa 0x30ec6f986909c93 0x161c29b4df38c6e))))) (q (q (q (q (w 0x17c43684e4b884e 0x321e64389988be3 0x34a11fc23f03fd 0x38d436840d3884e) (w 0x32ae65589c49c6b 0x25ca6d0cda11415 0xcdc4ca4e4d867a 0x32a44c44e4f92fe)) (q (w 0x394604e80369953 0x394e4c180ff12a1 0x33614480cd0521 0x321e60f8c870da1) (w 0x39266f78e49127d 0x37bc49f8b1712e5 0x60c5c7493f8d86 0x1cbe3978772971f))) (q (q (w 0x334a72aca9f16a5 0x28844da4cd38de2 0x2532510cc231346 0x395e49889951092) (w 0x29ae71b80d314d5 0xa2272cc09b0cb1 0x38dc3484e5b833a 0x20bc03a8e5d8c6a)) (q (w 0x37066e0800e9cbf 0xbba730c00f032e 0xc145ec4e6383aa 0x265419e89669ccb) (w 0x327e64f896a9ccf 0x39a603980751bc9 0x2cfe3218b3f17b1 0x25ac735c6171241)))) (q (q (q (w 0x39be0e5815e9cdb 0x39c66e08199001d 0x39ce4b4833d132d 0x37a273ac66f0da1) (w 0x398a73bc0f705be 0xfea731c82f0a6a 0x38dc00843fb8792 0x2c544b440d381a6)) (q (w 0xa7c4924e79932e 0x287e50f8e7b853a 0x39f64d7860713e9 0x269a598c4991661) (w 0xcf44cd4e7f89ee 0x71c11f4e8192da 0x39e45a78c9e847f 0xc4c11f4e838daa))) (q (q (w 0x25140b48928847f 0x268427c89b89d0b 0x3a262e589fe9d0f 0x26c2745c603193d) (w 0x187449c4e8d8c2a 0x161c008461d9362 0x3a462c880109d1f 0x24e2746ce8d1409)) (q (w 0x87c3004e938c2e 0xc541754e958446 0xec01b84e09d2f 0x6430f87f089c3) (w 0x253c58b89969d33 0x26e424489a09d37 0x22f645e8ca89d3b 0x3a7e4cd830512a5)))))) (q (q (q (q (q (w 0x42750c50709b5 0x72c0e3803b07c2 0xcba0e5c53d01ee 0x13d473f43e183f2) (w 0x1846964e7f9d0e 0x3a1e21180109a5b 0x33f2751c42300e9 0x34440144ea5983a)) (q (w 0x150470040298022 0x2f3e6dc8bce9c03 0x1d256dc00d15b5 0x41744a3d947a) (w 0xc4c5e28e6e8003 0x3a9e55d8bd89cdf 0x157a000cc1d0001 0x33f470081190886))) (q (q (w 0x29c460e82e90a7a 0x107c0314ea981ee 0x3aae29c853701ea 0x1b4a756c3d70741) (w 0x89c3484eaf956e 0x7540af84270c6e 0x11e472e415f905e 0x397621483a10c6a)) (q (w 0x3a758c22b001d 0x3a8c5254eb386ba 0x3ad607a832e9d47 0xe1a740ce811415) (w 0x7c41734eb78dfe 0x19bc3694eb98626 0x327c3348e669d77 0xd3a75ec6d50da2)))) (q (q (q (w 0x6ec0c04ebf8eb2 0x1e7c42682db0da6 0x251414c895e8303 0x250c14c895c9d83) (w 0x3241eb803a9d87 0x212c16a8ea69d8b 0x131c1c983ce85ab 0x7b40ba439388c6)) (q (w 0x2aec18486c282eb 0x3446643099052 0x118e2148eac879f 0xc52263ccfd1ab1) (w 0x23364178bb70842 0x2b0417781d30019 0x4a42c14ea781ee 0xb1c0a083868b07))) (q (q (w 0x3b1e03a842c9d5b 0x34aa764c64f0d7d 0x1f42d84ecb862a 0x4440c45b18102) (w 0x3b3624c895e9033 0xba2767c24f0e79 0x1adc07a8ed18442 0xc5c1a98bf28d6f)) (q (w 0x3b4e30189ce97e7 0x3b562a084930b7d 0x6ba76bc5111109 0x62c6c241af80f6) (w 0x131e41a84c69b0b 0xb0c058813d17f5 0x93c0c0413d8a32 0x25320c0c33705e6))))) (q (q (q (q (w 0x21fa76cc9950546 0x5740d1487f98ba 0x73443a4edb843e 0x25440c089829dbb) (w 0x126443f41819332 0x3b8608f81389dbf 0x320a771c0a30041 0x234429e434d869a)) (q (w 0x1dcc4bc48d18dba 0x1b82772c9d3131e 0x10a40694ee78b26 0x3ba66f786c081a7) (w 0x3bae1b0848500e5 0xb72776c3630dc5 0x445584eef84aa 0x14c47524ab19c22))) (q (q (w 0x3bc612a87e29d4b 0x21f416d863f0555 0xaae17a8abb0f3a 0x2532263c427098d) (w 0x14f2779c91f0306 0x10740314ef58886 0x3bba77bc0f3001a 0x26544bf896705ea)) (q (w 0x3be622885369ddf 0x25aa77dc09b0981 0x27ca778cdb31de2 0xbd44cc4efd960a) (w 0x1afc3618d290c92 0x3c0621388849dff 0x95424c85c90e79 0x208c006877b1042)))) (q (q (q (w 0x1eb43f58011001e 0x109c41a4f038452 0x37ec6fb8e2c9e0b 0x22c62e888b09bef) (w 0x2d8c29e84430a71 0x11e45894b63813a 0x37ee37a8af69627 0x11e423a83a100e9)) (q (w 0x80c08e8a8a9e0f 0x25a2101c36f06e2 0x2662545c997053a 0x32843724f098c26) (w 0x150c376853708ea 0x2e3c49a4f0b99be 0x10b25c7c99912d6 0xccc3d04f0d88ea))) (q (q (w 0x1e8612a82f510fa 0xb72787c35b15b5 0x28c5344f118f3e 0x2947714a698176) (w 0x14dc4a4853c9dc7 0x2c4e5898ca09293 0x1b92650c29712a5 0x26fa589c6e11626)) (q (w 0x4413d4f1389d6 0x9ee3f5800f001a 0x137426d888d1291 0x2c3e587892a9e2b) (w 0x15278bc7690e85 0x2ec430189ad1b56 0x2bda78cc6cd1da6 0x1a043d64af78de6))))))) (q (q (q (q (q (q (w 0x1bcc37286e106b6 0x3c6e77c8f008f5b 0x280278ec00f1b91 0x197278fc66f0cc2) (w 0x180c6d94f2188a2 0x3c967298a069e47 0x379a793c2971125 0x324a794c537111a)) (q (w 0x24d44a88999049e 0x324e2e489831b66 0x179a795c1650405 0xbe44fb478d8f1a) (w 0x2d842584f2d9376 0x3cbe30b892e96c3 0x2492798c01d12fd 0x2ad45c74f338c2e))) (q (q (w 0x260c4f989511332 0xeb45b04ab5926a 0x30f42654b8f8b92 0x3cd662e884a987b) (w 0x3ce624c8f37983e 0x34da79dc2950e35 0x102a79eca730f12 0x10479fcccb08d2)) (q (w 0x3c6678c8f418a3a 0x19242e4824f1a69 0x271450389d512ae 0x3c5278cca191e32) (w 0x3c647a1c50d1e82 0x3b7a78cc6a91616 0x3b7e50689d31b5e 0x1a2278ccf1918fd)))) (q (q (q (w 0x126469a84cb08b6 0x222c4e58dad09ce 0x3d0c7984dad93f2 0x25344bf824f1b5a) (w 0x2a6c42187fb0d52 0x20fc3eb87e11072 0x26ec4f986491dfa 0x3c665328f1913ee)) (q (w 0x17c22180f90a71 0x340088d271e1a 0x3d0e28480289e1b 0x12646318f411705) (w 0x2e0e49f883f0e82 0x2e0c50c824f1a95 0x395a5c1c5c91762 0x3cb43c389a91e82))) (q (q (w 0x27cc77e89cb107e 0x29125c1cb8312fe 0x143478a4c6398ee 0x1aa478c8b831a82) (w 0x3d0c7814b83990a 0x384072853d08ea 0xcc43708af70f36 0x4fc35d86e506b6)) (q (w 0x20e43614d4b8de6 0x2e0c09f82fb1a96 0x34d44bc4d4b9e32 0x34a43d688831626) (w 0x2c7c3708bb31a96 0x2e0c57b86f30d52 0x32145c182cb1e32 0x181e303895c8f5b))))) (q (q (q (q (w 0x102c204839b1c1d 0xf0c23f84008737 0x2bde58c89ce9107 0x1aa415d86031925) (w 0x6045034b138d76 0x3714774863f0c92 0x37bc1278741107e 0x60679186a9027e)) (q (w 0x1aec35482bb1cad 0xb143018ab49707 0x1eb428b86bb059a 0xe6e2dc839a956b) (w 0x2ad40c0c6f10301 0x2c4a55ac5c90f5a 0x145c2e48ab50302 0xe6c29c41818f5a))) (q (q (w 0x24c416680410d76 0x259c3d0891101ca 0x21f4422871f0a2e 0xe6c64a4ab58c92) (w 0x93c727804105ba 0x1aa409f89f91cae 0x1e6c55a8b830de2 0x21f441f88390f0e)) (q (w 0x27cc4ca864905ea 0x6063d685170302 0x34921cdcb6b0d75 0x34c40c08c710302) (w 0x1bf428b873e8303 0x34943d681810e7f 0x60439f8c70956b 0x24d20c0cab50f5a)))) (q (q (q (w 0x95479e473f8c12 0x180c4cc896b027e 0x141426e80b71922 0x34da55ac1810f5a) (w 0x1aa409f8967163e 0x2c4e4ca85051706 0x3bbc1a28acd0b05 0x27cc48488cb1d7a)) (q (w 0x1bc464889f91c9e 0x1e2454d879b1626 0x21f441f88390f0e 0x2ad44f989950c92) (w 0x2dc26185a10a42 0x6043d6850509ba 0x154c37885548303 0x33cc0c08d308aab))) (q (q (w 0x1ba20c0cc850f5a 0x79c31d45839bb2 0xb3435d41e79c6e 0x70a55ac51b0f5b) (w 0x1a940c041c38a3a 0x9ac76787828303 0x2dae30a89749627 0x262a5c1c4991631)) (q (w 0x2dac4c14c718c2a 0x137476284da9927 0x35142714d258a12 0x30d46ed4d3789ba) (w 0x24fa61ac33716be 0x19d436b493f98ee 0x60450a4675867e 0x352e09985aa9a8b)))))) (q (q (q (q (q (w 0x169461e4def8ade 0x1fc1bb4c3d8266 0x120c2d3407f80fa 0x315e1638c569c1f) (w 0x393e1278c771655 0x105a403c1fd100d 0x97450b4417886a 0x285e2c48cde886b)) (q (w 0x22f22aac5850aa9 0x67428048bd85a2 0x335e66b88788a03 0x389266fcde914e1) (w 0x39dc5384de989fa 0x3b162f68f1e9cef 0x2cc2775c6831dd5 0x127c0434b3189d2))) (q (q (w 0x28ce1278a32810f 0x3502518c5931461 0x12fc72c4d4198de 0x9e12e8026897f) (w 0x10ba325c1d50c95 0x18cc6a7442f98de 0x2f263438bc89a9f 0x3a82673c01119cd)) (q (w 0xf3462f4e5987ca 0x226e03d889a98bf 0x1e325f9c24117e5 0x1264613478d852a) (w 0x36e28980da984f 0x1202741c6cd1d05 0x1f461e44818b5e 0xd36273834c987b)))) (q (q (q (w 0xaa23e0c01f0f81 0x2ec6cb42a98b5e 0x219a2d7c27f017a 0x88431e8db9088a) (w 0x1b8c5658601160e 0x1bc437085890b1e 0x94c0434d978cf6 0x3bbe24d852a810f)) (q (w 0x5e25e4c3631791 0x139c613489b9136 0x36e02080da984f 0xb5217fc2fd05fd) (w 0x126c3e042d58c86 0x3c0e05284b28f83 0x2ec47278b831b65 0x3ce45064b839432))) (q (q (w 0x20825d8c99d13a6 0x3c3f84821801e 0x32223f8c00d0022 0x3cd46434b839706) (w 0x1045d0859e9e2b 0x444104f198a3a 0xd6c6564821801a 0x18545e189a8995b)) (q (w 0x1bac78fc6171262 0x25fc24c8e4f13ee 0x3c8e4e589bb13e6 0x26547918f3713f1) (w 0x26ec24c897f0ac2 0x3c7c4f94f239396 0x3c8e79186f31e3f 0x3c0c35282a913ed))))) (q (q (q (q (w 0x1fdc425883f1546 0x27e462e87410e86 0x139c24c824f1e46 0x26ec44589cb12fe) (w 0x15845c188cb13ca 0x1a0c5c042a99a8a 0x1a225c1c35b0dc6 0x1f5c3f084cb08b2)) (q (w 0x265458b883f18ca 0x139c4bf888b0d3a 0x1faa791c9f713ca 0x2e0e2ca86f31706) (w 0x1f845c983f50995 0x3c6441f89a90fae 0x2e0c7988c651656 0x158412e89f71e46))) (q (q (w 0x2794273897f0d3a 0x1a942e489cb1376 0x270a154cd450552 0x2e0e4c689c50e5e) (w 0x3ba478a8649140d 0x9745d8873d1072 0x274a5d8c499049e 0x2ec44ea898f0e5e)) (q (w 0x16242b08cf31706 0x28643528d450552 0x33cc60f89949707 0x27e424c8c5d1096) (w 0x2e0c4dd89cb12fe 0x351415485890ac2 0x265439789f69707 0x16242b085c913f2)))) (q (q (q (w 0xb2435d472f8d4a 0x1cbe679872e9763 0x2e0c39785c912fd 0x2854154cd450552) (w 0x12725c1c13f0e5f 0x3c564268d458fc2 0x2852791c7d70965 0x8640d14b839706)) (q (w 0x16a2798c1b9036a 0x16a6202813108fe 0x1724624c2551891 0x50c08986b69e6f) (w 0x50e1268d328227 0x32ac5068971116a 0x169c61e85aa8d6f 0x1fec3f989190cea))) (q (q (w 0x1f5c3f08b011536 0x2c5c41f88391086 0x19d62b684e70932 0x126427385ef0ca5) (w 0x197c2424c3d8ada 0x3ce636a86d10662 0x2d0c1098c3d0f51 0x22cc47981df15da)) (q (w 0x139c33a8c5f10e6 0x35143fc4c5f8932 0x77c57687650256 0x19d462f887311e6) (w 0x1a0c65e467589ce 0x34b47904c5f86c2 0x1d041268e229a8b 0x172424c8b17107e)))))))) (q (q (q (q (q (q (q (w 0x3d0e1268c769e7b 0x296c14581911a21 0x180c30482bd126a 0x2e0c70f8f3d06be) (w 0x941e84e1f9766 0x1f0c3a980bf09a2 0x3b8c002870f100a 0x1fec5c98def0752)) (q (w 0x1f5c3c387e11602 0x209441f88430146 0xc1458b82f90c92 0x27944ca89f309ce) (w 0x387c44588cb1212 0x209657b8bb30932 0x197c4fd88ad0c59 0x180c1af8d611ad2))) (q (q (w 0x2fa6b4c5c91e7a 0xf4477184d1100a 0x1d4c20b8d691212 0x1438787c30f96) (w 0x1d8c6f783a9075a 0x2e4c3f984b31232 0x1f84580880d0ff6 0x210442187d70f0e)) (q (w 0x11542738b17107e 0x2bdc53283050932 0x2e0c2ca85211c42 0x3b4a002cbb3104a) (w 0x1a2a20bc6030cea 0x27cc79689a91786 0x37b45d984171396 0xb440028a650e02)))) (q (q (q (w 0x18e2002cc851706 0x14f46968f2105ca 0x1e421386811496 0x10a431e44178b2a) (w 0x18e634181d31dd6 0xb7a33ac361103d 0x346a16fc63901ee 0x1d02002c6a5000a)) (q (w 0x3d41774639849a 0xce411883748ea7 0x209660e81d88f97 0x1dea468c8d10c79) (w 0x1dee2648d1116ee 0x81c10982110f19 0xb7c03c87ea840f 0x84629982ea80f3))) (q (q (w 0x397471b852f1995 0x29e2297c42914d6 0x12535c65d1e42 0xb7c00740058d52) (w 0x2dde33786d694f3 0x1afc60ece931409 0x35a6368884b1576 0x27ca70fc2590e19)) (q (w 0x1a2e34586030e7e 0x27c44fb8bd314b9 0x2f4e4f289f313f2 0x39d271bc2b714b5) (w 0x84c0b14ed38ada 0x2d0c57687a300da 0x1afc3618e450b56 0x1fe44268b9d158a))))) (q (q (q (q (w 0x1f7c3f08a9f1576 0x37b4273856d093a 0x2bcc76580b70862 0xb4413b8351056e) (w 0x2d0a15bca6506d6 0x243c44881df187a 0x77e711860312a2 0x212c41f87d71b59)) (q (w 0x32e435f87df0fee 0x27cc4b3824d0c92 0x126427381df129a 0x32145c182b71bda) (w 0x143528a651766 0xb2c28e80b483bf 0x3402a80350fe2 0x29e400888211a22))) (q (q (w 0x105c16f80790ac2 0x77c37983550dca 0x1e60028b830d4a 0x20e454d8ed3189d) (w 0x2f4c5328c850d7e 0x77e03c86a51b7a 0x27dc4b3824d1a69 0xf3432342b7929a)) (q (w 0x320c26585ab023e 0x1f843fd8f030ec6 0x1b1c41f88430fae 0xb9c17884e70932) (w 0xdac15b813f1912 0xd5437285611702 0x2ecc5328dbd0de6 0x38dc10082230d4a)))) (q (q (q (w 0x1b8c2ca8c3b0d1a 0x77c37983550dca 0x1aa40028b8300f2 0x1e602686c2800b) (w 0x381a002c00515ed 0x2b041f541df8422 0x31606280f709be 0x15a108cacb0519)) (q (w 0xaf462585911d66 0x3a9a02bcc91018e 0x32946928dd506ba 0x7e45e742b78a12) (w 0x18dc0bd84270d22 0xadc0ea815f105e 0x329215bc0050a5e 0x113c1e040c5818a))) (q (q (w 0x44c06e84d9106e 0x21e429d8e911796 0x44e214852f1a8a 0x136a20bc0c71571) (w 0x223434882291cc6 0x7544178637084e 0x20e454d8ebc8d1b 0x15846d386c78d7e)) (q (w 0x18fc6a287a39e52 0x44c06284170d1a 0x1af4002850d059a 0x7f453540c59912) (w 0x74c6dc88750227 0xfac26f8d11082f 0x329475380f71582 0xcbe0fe832e929b)))))) (q (q (q (q (q (w 0x3255cc21d036d 0x3a9c07b8ac1082e 0x2f4e6dc8e62882f 0x1af43808bc30189) (w 0x158436340c59912 0xaf443c8c3d9bda 0x1af4297863f1a8a 0x223429b4c859912)) (q (w 0x7ec0bd4dad89b6 0x36b471bc5911cc2 0x1a3431f8d450f46 0x1435d8c85129a) (w 0x31464486bd0e02 0x109c6a780288d1b 0x1e8e6a285390a6e 0x1a36002850d0d19))) (q (q (w 0x18fc26d80571879 0x322435e852f07ae 0x143468509018a 0x14e46a78d1080af) (w 0x38dc26e8c9b0a6e 0x1428482b71a8a 0x14be0fc817a856f 0x14e24a6c15f179e)) (q (w 0x25346a285371a9e 0x30f626e8c9b1a22 0x1b1c007863f17a5 0x37b461e85610b22) (w 0x105c02b8ca5056e 0x1af4002868d0a12 0x339a02bc0c51912 0x1aa402b40c586ba)))) (q (q (q (w 0x2ddc5dc8e7280af 0x2cd215bcb771cce 0x31c44cc4417852a 0x2cd630a895c8d1b) (w 0x19bc5494b7792d6 0x105c77982829527 0xcf426e80b71526 0xb1407e8e6d1682)) (q (w 0xa6c48f42838526 0xd746624a93852a 0x16440078dd49773 0x92e0fa824a97a7) (w 0x164426b84c91699 0x30f62848cf889af 0x8aa642c2bb1775 0x73c0cb82e70496))) (q (q (w 0x34941ed8eb3001e 0x19bc6b4419789b6 0x92e2b080fd1b7a 0x1467c8c85032e) (w 0x15c35287010ab2 0x33e43808bc2832f 0xa0c35d4c858d4a 0x14f46a485388507)) (q (w 0x15843638c38998b 0x36f46428c7d0506 0x1c0402b8005032e 0x15e0028c3d0d4a) (w 0x1aea0cbc4c91ad5 0x17542ad4283857a 0x1fe419a836f17ae 0xcd617984f30f66))))) (q (q (q (q (w 0x1b1e4c684171289 0x27da537ca6f13d1 0x1a943804bd79dfa 0x10ec7264c3d9786) (w 0x1aa45854d4984fe 0x125202bcc8500ae 0x2c2e2048407088e 0x2f4c15d8bb909ad)) (q (w 0x374a26bc2bb1772 0x63429e8acb01ee 0x2d342718d370516 0x1b0a5e9c4d70576) (w 0xcf414a871b1576 0x31d2642c24d060a 0x34de19e824d052a 0xade41c8a9b056d))) (q (q (w 0x2f4c5dc8c9b1a21 0x135e28482bb09ae 0x312a5e9ced105d9 0x84606382bd0422) (w 0x3dc1a98ac10051 0x351472e8ca51d4e 0x1466580571e52 0x3a344858dc69ad3)) (q (w 0x18f46e9c63f0cbe 0x3a9c652842914b2 0x2966673835303a6 0x18dc21383530d21) (w 0x1e8c0ea882f119a 0x1a4602b80051ad2 0x1e8e67c86a51e81 0xd4c65e8dd31cc5)))) (q (q (q (w 0x16442b08ce714b2 0x296666a82e6919b 0x315c0db807b02b2 0x339c1a982410082) (w 0xb243d1859119f2 0x1e8e354800500ae 0x1446686a50d21 0x32348c6a500ae)) (q (w 0x1644466cea706a6 0x138646684e09ad3 0x32f475c817b11b1 0x1aa46738353129a) (w 0x136c1ed83d709c2 0x118c1fd44e18a12 0x5ec31d8dc1089e 0x3b2c61d80610842))) (q (q (w 0x339c1a981d3197a 0x13842c88d690d52 0x1a4428487a300ae 0xdc27143fb800a) (w 0x17d468a44638076 0x1b04337883f0e42 0x37040be8c7d1bda 0xbc4188831302f6)) (q (w 0x32941a981cf05ce 0x2d8c6888b811b7a 0x13741e183db07ae 0xfec3d1805709b6) (w 0x1467c85090d4a 0x1e8c35283fb0496 0x31fc5828e2c80af 0x313c71a884b1576))))))) (q (q (q (q (q (w 0x2f5c42e8e328497 0x1584108824b13f2 0x6042c886a90d4a 0x379a02bc00500ae) (w 0x1ad477386e514f6 0x1b92125c593085e 0x92c02b43db86aa 0xa5403c4005800a)) (q (w 0x388c4b34057849a 0x36a45218d208497 0x1b4c4258abb1bba 0x290c71043fb8cde) (w 0x212c55d8d21085f 0x20dc78383ee89c3 0x21e42a083c1110a 0x399a348cca50852))) (q (q (w 0x201c70346b59d16 0x1e8e21488791c02 0x57a466ce011ab1 0x3c3258bcf03f2) (w 0x14dc7258d590d22 0x2edc34841f994e2 0x369a325ce011dba 0x3c0431f865f1d5e)) (q (w 0x25824a6c3311c06 0x138473a4b639d9a 0x2d34565828a89c3 0x29144f94b4d8576) (w 0x9343a085c9132a 0x212c24c8abb1a42 0x2ecc75e8af7109a 0x3aac0394bd78496)))) (q (q (q (w 0x313e53881cf038e 0x5e2303c60712cd 0x21743604c7f83f6 0x1d4c1f0485d8daa) (w 0x370467cc1730ea7 0x1dc3d180731a2b 0x3a1c7054d219d52 0x311a1eac49107aa)) (q (w 0xc144bd4d69849a 0x212c55d86c11c42 0x370661c897b8da6 0x36f4337897b18f9) (w 0x2c5c704497b9bda 0x2aec74d86bf1bf2 0xda26e9cebb1096 0x34c72f4db99b72))) (q (q (w 0x2c241b440d390ca 0x339a584c4210a22 0x39bc11f8ca507aa 0x374a6eac07b00c6) (w 0x374e6d48da70d6a 0xb9c17781f51d69 0xcbc31d41f59d62 0x15044a684270c96)) (q (w 0x253670081cd0a8a 0xcbc1f087a31be5 0x2534062864b1d52 0x7e42a28e01039a) (w 0x143528da90d52 0x253461d816c8c97 0x7e40ea84851c02 0x7226f9cea90d22))))) (q (q (q (q (w 0x7ec0fe883710ea 0x36e41e081d30cba 0x7266f98b0906d2 0x12144a68c3b1a29) (w 0x3aa434881f9176e 0x89443a828e83f3 0x19740fd81fd106e 0xda46dc83c103a6)) (q (w 0x7260e481f91612 0xfb41f7894d10f1 0x36a4354864b0392 0xe820e4c0050d4a) (w 0x32942118d6d0782 0x7e615d851f0472 0x13442fa84e91351 0xa241e180b702fa))) (q (q (w 0x298415d81f90516 0x92c41f87e10e42 0xcc419e8a431d52 0x19bc1fd84991bba) (w 0x369c5c08dbd15ee 0x1aa409f81c90ab2 0x7263528bb31b52 0xd7465e8c3b14ed)) (q (w 0x7e46de84e083f3 0x161c6d38ce717ae 0x146d481c90ac2 0x70a0e4c6a50d52) (w 0x147c35d8e4b0b76 0x3482112c5170576 0x74c65e82e71876 0xcbc703428f99ce)))) (w 0x109c2a08e011a56 0x2f2c112828f1c96 0x724354800101ea 0x112c0050d4a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,999919526551707802),(2,1121522766086627540),(3,562982392772861988),(4,7121298996997744017558),(5,1040437629345521833),(6,13825851539),(7,13825851555),(8,13826023598),(12,106663500726384),(13,1531273906991308820),(14,1144037462735388731),(16,210470662604424519479910858758),(18,12617969311018801291286),(19,69822948220969),(20,8486502191234996043950),(21,11363464596172608692259),(22,3121473),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(30,12886352043),(31,12396644407632502292552),(36,1252047977422446613),(37,1531273906991308868),(38,14056689230934203318292),(39,15089778950057228369924),(40,1139541013624791229),(41,8781708647608557986005),(42,463922444504834121),(43,4611978785392207241236),(44,123709756727446),(45,105565935509676),(49,13691617436),(54,210015244001311),(55,29622150964808873643917362),(56,2810167),(57,106664373272722),(58,113812473921682),(60,4611956265194912890900),(61,12080996517),(63,1441187618913452049),(65,970583377699784130053646974982),(66,945889557857503962288917987359),(67,15975263202939601338387),(68,123159329751240),(72,34897276695309809632111743123459251721102380023812),(75,792374714829109685930913316909),(76,8043636203433208545426),(77,12483518613),(83,1243022086335799314),(84,1243039678521843730),(90,65289816507438525834215560),(95,1252030385236402194),(96,1252047977422446610),(98,1035941176812200119),(101,117659959222418),(102,104465886920853),(105,628944875251336106288824795323),(107,1724175665335251888982071854546948),(108,14093884491596361850967),(109,67707705116711078356762772),(112,11585118262331840045082),(113,8301940157860812161172),(115,15121510078609214046209153087049875460),(117,12987079838376420630608),(126,17047027838),(127,92367500042293),(133,17047683198),(136,1117015867253129305),(137,1135037412923646106),(145,12618009845614873600022),(151,1720444882751512638),(155,1297071879269629980),(156,1297089471455674396),(158,1013420429225042077),(159,2039860),(161,4612172461068717056053),(164,1558297154224300058),(171,102266125508775),(175,628944875251336105736921186467),(177,20770729053268071102268319071845089284),(179,1720444883556851791),(182,779216205366214819),(185,98967523492005),(186,11476992165),(187,98967322140834),(188,98967590576290),(189,98967590600869),(191,1153061708111863998),(192,9187514498682141180090),(196,10847144907794660253730),(203,7600923350663538483336),(207,819750800968704162),(208,12618144953603694714902),(209,1035927981531652258),(211,1062978720179380399),(212,1071983718196175017),(213,37782510954694208806887456),(215,55617229322867031479206024),(222,12618469214426132832341),(224,4683302148164747874172463977097869418901323780),(225,1121506819476553876),(226,12618117933655130808342),(228,5152348602988403672691845832900795),(229,549711574064342531236320092331),(232,129206442090659),(237,4827792899038322532088157576675490),(239,4787230565081490412180596422189226),(241,871570543485136782134260514904),(243,1062978718233215141),(247,22885146732),(250,343044174831538364949651838591279958376611),(252,9187537007882037289135),(257,29231214808626033813761762493379106538569716686866),(258,6491123774564741343056225133461536),(259,4095469951328339796015),(261,572025879535640670),(263,11437233557518980341782),(264,136903627751607),(266,128452426897000134244384806),(274,2832533600501580273786963419976259453014466743),(279,1720444884026613847),(281,1711436585461309493),(282,96718677764131257546375213),(284,855785096552456355),(285,208915598319661),(287,8707732500335073534116),(290,97318457376933),(291,105564995961004),(292,105564995961000),(293,15436529718),(317,126457663258798),(320,11437233557519181594646),(321,140754200232119),(323,8781690619464139595927),(340,75264118759690552886116405),(341,1032513932520806920036964327474),(342,77378373745326066475860128),(347,115158818430453404587253854),(359,995399983804268701),(361,1053965466630742112),(362,948299853193923863182257569851),(367,1148547112294113455),(379,139104127639708),(380,563012081667448905),(382,1711436585461309485),(383,117279824591127128993562628),(388,207266330976285),(394,112163139592379),(397,139101912670395),(399,112163139592373),(400,1040432681274646678),(402,139101912703165),(403,15436415097),(404,1135012671898730676),(405,14228742341),(406,11437553315291882373142),(407,9298226471827102138524),(410,2574677074154824625813154685754525058365538306248885190660),(418,1720444884227678255),(422,479174399413653635703225083948893171056644),(423,1270064574820999191),(449,229256563531835),(453,12617996333166656790595),(455,139103053766828),(456,30830375736082308503060484),(457,1468225710895726663),(458,12027736557651680100423),(460,128451984265228652957433923),(461,140754200232136),(462,999919527222878402),(466,1071985916682657962),(467,139103322218668),(469,1071983717927633042),(472,11953868503918762827842),(477,1013430327111753878),(478,116561655931074),(479,116561924366530),(480,116561924391109),(482,103367843446410118131474505),(483,7969961814379067605128),(484,972895730032459922),(487,113261375979560),(488,12027736546106405347394),(489,242661033077579106528583368726),(490,71939388288305736531337390),(493,1153061707239137467),(496,9298023808193998921884),(500,963883583378350274),(501,1035941177416278210),(504,1035945575865442498),(507,12986944728737325310021),(511,71334740848004541286244489),(519,98967321714740),(523,11437274093764252966934),(535,14020561429495060201525),(538,1116998272918429749),(541,11437553315291949621270),(543,15034097867),(555,126455917715508),(557,14094897809208430493775),(558,23690453100),(560,562167573919715776909369585446283225726982),(561,999917327796682898),(562,113261778681908),(563,12618072894360322195535),(564,9298167941526634266833),(566,207266330976315),(576,479133691420894650916708570637708539510788),(578,1071985916682657955),(581,140203773452487),(582,12396716465226540220488),(586,123159329751244),(587,121510263562434),(590,12618144956902162472982),(594,12080586804),(598,1711436585461317677),(607,8634062631925674623125),(611,71939757236704607479652539),(612,13825851559),(619,616563660879389506795447181481),(639,999917329072120009),(640,1040449724778733735),(648,1144045709878091958),(655,113262449844393),(657,2535573579910046760885642171220018),(663,103915929796773),(681,1121520017173307590),(682,1148554809278423255),(684,139654017663206),(685,18776927656597554358921924727409786884),(701,1116998272919437369),(705,77077802650524625250238646),(717,1769969080590188548),(718,1144037465621479623),(721,1040455223880638665),(724,7139905892230240631855293500473432),(727,421967250557172199599835668075929242042372),(728,193520556769297),(745,4694447075082885402826061706540818800977166340),(746,12986944728738331893789),(747,16643915817),(748,69958594530104525375331509517569540100),(753,11363685296194319745077),(755,11437274093764252966950),(756,242662847204281874212022796308),(760,14093884486098266865735),(771,126457260458038),(782,138551888248956),(786,1071983718196240559),(789,1116998264529788969),(796,1896069324696117301),(803,23576414872910430543773702),(806,1878059874593202226),(808,1474612),(809,255044061096568095639962312757),(810,16644833376),(811,16913375466),(812,1053963273782206618),(823,128658296529007),(825,314466089897996495040929120318),(826,9408767324681045237824),(828,2555858464789129534723152861593606),(836,6896264403968924597276016814497796),(837,15436415089),(838,13423345728),(841,8053252101),(849,237501088940082),(858,9371981922924078555199),(859,5152356031837380728123690410852405),(860,1121523313560445097),(867,767586904509735764204760522774),(898,14351864145614343290884),(899,11437553318590417379366),(900,130857387548875),(901,1040453574143320214),(902,14647012050793696116740),(903,14794586003383372529668),(904,14942159955973048942596),(905,14794631044877875544068),(906,15089787958356128956422),(907,229256563531829),(908,14647174186978827886626),(909,1030031402612367521627907743794),(910,1148544913472209071),(911,3547457),(912,3449191),(913,12617996333166656446483),(914,38387564133289736123572297),(915,1040442028197167250),(916,14315015698961427202052),(917,14499483139698522718212),(918,14610163604140780027908),(919,8486488679886760656949),(920,14942204997467551956996),(921,124824616366432827151122451),(922,14351918195407746891782),(923,1878059875398467634),(924,14610172612439680614406),(925,233103042428978),(926,227055728476210),(927,11275206759),(928,231453774987314),(929,235302065684530),(931,3219733),(932,38388006868658302893932597),(934,27505423845216315590795287),(936,3456766605433942619774236396823993001365864454),(937,5111709495892877898928469147205797),(938,3350807),(939,14351828114618972332050),(940,3219739),(945,1540279456911474695),(946,12986944725439729885215),(947,3350817),(948,3514711),(950,3252519),(952,15973802023),(953,208915598417979),(954,8523224523902394065032),(956,130857387352239),(957,1148531167227920438),(958,3514715),(959,2031784),(962,1153061707843117231),(963,3449141),(964,3449143),(965,3547445),(966,19647332235249081842532390),(968,38386863053415099488682022),(969,1148557008704118959),(970,3547447),(971,12617996333166656397331),(972,138549740404857),(973,3383611),(974,3416379),(976,4612172442925231693850),(977,71032693937112160199483579),(979,130857387286697),(980,1582186424452580546205703156662278),(981,130857387614403),(982,140754200232105),(986,14093884482799194873915),(987,3383643),(988,3416411),(990,3187015),(991,3252551),(992,567654461237064957555437951453100645679110),(994,14647124667723489001476),(995,3219787),(996,130857386434599),(997,96718234826095758131191840),(998,968378385771577491),(1002,2892117),(1003,3449173),(1004,12987016787982040096841),(1006,12987016787982040080457),(1008,3449175),(1009,229254751731762),(1012,873790697559441448),(1013,126457663045734),(1015,1720444884227702831),(1016,113263120859208),(1017,186922882998277),(1021,3514721),(1022,1053948976305422442),(1024,3416421),(1025,3449189),(1026,11363487116369903132708),(1027,15906611389),(1028,126456051933238),(1029,3416427),(1030,3481963),(1031,139651802579070),(1032,170982447259701),(1034,3481969),(1035,1116999371088609400),(1036,123159128162400),(1037,138552290951292),(1038,3137883),(1039,113262583988288),(1040,116562058395732),(1041,117661570023510),(1042,70729171052472615656767642),(1045,25301065836),(1046,1153061708312879291),(1047,1062978718233223331),(1050,130857655943341),(1053,27985420396),(1054,96718234826097957422948393),(1059,14093884482798926389303),(1060,1387144423317872681),(1067,11437733460926311882802),(1068,1630365194897940554),(1069,7969957311330068463752),(1070,4686036004055584063548),(1071,14093884491595489140783),(1072,231454378967090),(1073,1148544913002586302),(1074,990912328102273171),(1075,119860459299015),(1076,14056711752231344865312),(1077,12765570287405265018909),(1078,37783101309051364413423684),(1080,1715924790651060256),(1082,986391685037899923),(1084,1058467972988494019),(1086,1711436585125814331),(1087,38387453497865138430500917),(1088,15237582610421116452943),(1089,972888033584619591),(1090,1135037963753324746),(1092,11363464596172743024660),(1094,126457461932231),(1095,14093884482799194873911),(1097,4612194957624632320041),(1099,6789212563826609037448),(1101,71938207566065784774295717),(1103,38388006945224995593953350),(1104,9150593984536293089332),(1105,217903139613430014108099821588),(1106,119858042642522),(1108,1720444882952609847),(1110,15704498285),(1112,13355951675504417628234),(1114,1144042956669296749),(1116,14094177263506634293307),(1118,1144019870682701883),(1120,123160269299912),(1122,572025879535271996),(1124,1058468521871622306),(1126,8670983146620136677548),(1128,5213210689498272066079103405883554),(1130,1071983718196175011),(1132,131403384914083),(1134,4685968444563615531058),(1136,41210814433558416948310777629386670140),(1138,1711436585125765173),(1139,2285845),(1140,136350717116529),(1142,1148524020133863590),(1144,1121514516997472392),(1146,3121505),(1148,4612122919274195419168),(1150,116561185939540),(1152,209465488818270),(1155,11363640238757300838436),(1157,572025879535648862),(1160,96718677764131257345040425),(1162,1117002666804650025),(1164,1531272257522278419),(1166,1071986469458370723),(1182,102265856598074),(1183,58035302341014279319863346),(1188,999919527357005975),(1213,628949710917721061262324203582),(1287,1117015867253227609),(1288,1884281),(1289,16644882552),(1290,2031846),(1291,1148557009174143195),(1292,12483092538),(1293,126458065264724),(1294,6715371514092491055158),(1295,864791195288543289),(1296,1008923978503880793),(1297,1035927977974439990),(1298,16711123056),(1299,15033376864),(1300,118761685827767),(1301,127006881947811),(1302,13872816301085404364855),(1303,1148557009912447166),(1304,9408825884121323061434),(1305,4612172439626495467540),(1306,14462598659850004201478),(1307,1582191371073917402547305542893572),(1308,2089281327771555914135819929124868),(1309,986402131136774339),(1310,8080606259921722556562),(1311,1008922878186094661),(1312,1040453574210543817),(1313,1711436585125814325),(1314,1711436585461358645),(1315,1720444884026351671),(1316,869299194237984922),(1317,1148538865957069002),(1318,1148547112361484495),(1319,140204377497775),(1320,1148557009912447198),(1321,3383607),(1322,12618117935304666701846),(1323,115154353575221052337217577),(1324,7010605020107404255394),(1325,1148520721666203814),(1326,14093884491596361900119),(1327,11363757335096324431908),(1329,3137877),(1330,15436873824),(1331,1121520016770474167),(1332,1764780104064937907077560326832147),(1333,1135037412923506842),(1334,4611956265194912890921),(1335,15034024032),(1336,999920078253678739),(1337,230905830973493),(1338,15033229408),(1339,136901949841574),(1340,9408897943914652590243),(1341,16040648895),(1342,3121515),(1343,1630371791967707210),(1344,1630365194897940522),(1345,1071985917487964323),(1346,13872496532316647596085),(1347,1342104578082299938),(1348,11437553315291949621286),(1349,8633941017688204460089),(1350,1040449725718405270),(1351,1040453574210543790),(1352,127008023060646),(1353,810740296265965623),(1354,14130629347210840129606),(1355,229256563482677),(1356,1148538315932745878),(1357,3383679),(1358,210564597612600),(1359,3416405),(1360,229253677752355),(1361,3514709),(1362,4612231002365173882933),(1363,1013431976647631002),(1364,1058467972921188506),(1365,209465488818238),(1366,1148524020133961878),(1367,77077544364569200174243894),(1368,579423041849148338542677967004),(1369,1148524020402397338),(1370,140754200305833),(1371,25703719020),(1372,8818372425783212032136),(1373,3416445),(1374,1715937984387751991),(1375,1693419986250899511),(1376,1058466323385409690),(1377,31132865413871204544430121),(1378,1531272257656758277),(1379,1035951068121260128),(1380,1720444884227965007),(1381,13825990823),(1382,210015244378174),(1383,9150409311109021220904),(1384,3449209),(1385,8523395679932774949014),(1386,1013430327178879126),(1387,3416373),(1388,9335065933273479258269),(1389,136353267695736),(1390,160950945671164982053787009060),(1391,130857387499694),(1392,100063880609846),(1393,8302007716803024961672),(1394,4685968444013859700768),(1395,130857387614409),(1396,1153061707843354831),(1397,9408879927317589729454),(1398,1720444883154165822),(1399,1148521271623344282),(1400,130857387352233),(1401,869297544769233046),(1402,2292152470062705267505270049783812),(1403,15436791894),(1404,3121493),(1405,20737663036),(1406,1638568),(1407,14093884482798926438455),(1408,231452701007907),(1409,986392784549527699),(1410,25502392433),(1411,130857387540654),(1412,76775460501644627305554102),(1413,8265114235804579315848),(1414,1720480069539602519),(1415,963886879764799528),(1416,3383639),(1417,242661032893111665791353634836),(1418,1720444882952658999),(1419,208915598417973),(1420,126458199416918),(1421,109962437992520),(1422,4685954936513512489010),(1423,102266796671027),(1424,1121506819476553878),(1425,869299193969451174),(1426,130857387286691),(1427,8523224525002375504008),(1428,63473212942080005790860637184259653638),(1429,208915598368821),(1430,11363739320698083385380),(1431,25502392427),(1432,12618036868861838139465),(1433,11806208973589176557600),(1434,109963377516598),(1435,140203773452479),(1436,38387453335714659312222246),(1437,4612194960923368529961),(1438,93694149362606511313272854),(1439,37783101322572609528234026),(1440,12886278208),(1441,1720444884026662999),(1442,70730351788226115544768659),(1443,1071983718196240547),(1444,210022760964190),(1445,1531272257656758292),(1446,1121509569195221142),(1447,1720444884228071518),(1448,12986944727088997507152),(1449,1531272257656758340),(1450,1531277205727518793),(1451,208915598811243),(1452,3088727),(1453,1148557008100139191),(1454,495231026451139549156596138038),(1455,1720444884026400827),(1456,3615958201949028384818),(1457,963886880704323638),(1458,972891332455989384),(1459,122060287959223),(1460,1040453574143418569),(1461,109963645952058),(1462,1153061708111864030),(1463,15503712422),(1464,869295345141883030),(1465,4612194973569497317449),(1466,230905831325756),(1467,13423263798),(1468,11363464597822077575204),(1469,193134968324319695793813585926),(1470,77078319276469324007325883),(1471,128656686538949),(1472,15705358435),(1473,1035948325181489338),(1474,9408956492909703970936),(1475,102266795630643),(1476,10441199443482421362692),(1477,1153061708312830127),(1478,93694149362606511313272870),(1479,3800425642686123941938),(1480,8633941019887496151101),(1481,1531277205459083332),(1482,1148547113099509926),(1483,1715923141182242890),(1484,1720444882482872351),(1485,1720444882482815007),(1486,15495828025202067570717),(1487,7822356347589263671432),(1488,1004421478052601992),(1489,14094177263506634424379),(1490,1040437629546848425),(1491,1040435979876753577),(1492,981901272838471763),(1493,116556622045268),(1494,4612231013361833705528),(1495,64639999035156959577150164286625153030),(1496,1153058408301600937),(1497,15436775508),(1498,1148548761561784510),(1499,1058450378654703779),(1500,842274297670394025),(1501,1153058408234557624),(1502,3652793136153727483908),(1503,972891882211819689),(1504,972891882211803305),(1505,140754200109225),(1506,855787295844130979),(1507,7416419872882147115156),(1508,9408879931715770310831),(1510,140754200109240),(1511,1062978717293699247),(1512,140754200223928),(1513,103366643802266),(1514,572025879736967262),(1516,1711436585461702716),(1517,229256563925052),(1518,12617996334815991488582),(1519,12618144953603694714950),(1520,1720444883153936415),(1521,1720444883153903647),(1522,11437481256048577101871),(1523,208915598319645),(1524,1153061707440644286),(1525,1062978720179642575),(1526,9445602263833815416989),(1527,905324691983769766),(1528,14228070484),(1529,9445872482560438034601),(1530,16644735060),(1531,15532428756830967447588),(1532,14228717652),(1533,7969898764534040232084),(1534,210570704822356),(1535,140754200305848),(1536,1071983719337287846),(1537,7969898764534040232086),(1538,9298082356639026282652),(1539,76170591772478738653487284),(1540,11437260581316170539046),(1541,1144037465285902431),(1542,819754099503210553),(1543,864790095776915513),(1544,1139541563380416668),(1545,139653412798577),(1546,11275280424),(1547,1376377),(1548,16711024724),(1549,15973802055),(1550,16912810108),(1551,1720444882952659003),(1552,231454110531634),(1553,1008922878186037335),(1554,8043744285420178628660),(1555,3579078225700204445769),(1556,126458199302230),(1557,869297544769233062),(1558,229255087276082),(1559,4686036005156035239995),(1560,126458065084500),(1561,1531272257522516045),(1562,4685968426419324624922),(1563,569483248557709473859642834972),(1564,139653413142654),(1565,16040706215),(1566,9372067508910460240041),(1567,14228455508),(1568,138553901154417),(1569,188186230407953749620159545348),(1570,136904230830164),(1571,210563054059570),(1572,4685914399168258334775),(1573,118210252177591),(1574,138555176222804),(1575,8191345281054136459435),(1576,12617996333166656921670),(1577,170980635459634),(1578,12618253041644019048533),(1579,905329639786094756),(1580,15435956265),(1581,1693419986250801193),(1582,1878054926186668085),(1583,140203504656559),(1584,12986944728738331992137),(1585,37783101268515667889791026),(1586,37782510954694210216222773),(1587,972888033719287877),(1588,4612231002365173915703),(1589,1067454278904684692),(1590,93090424349583742737989661),(1591,140204444491991),(1592,109964048605248),(1593,102265051635863),(1594,943375599862390902384969048114),(1595,209463542431794),(1596,7969948313477736579208),(1597,14630576218),(1598,138553901514876),(1599,130304208838818),(1600,869299194237984938),(1601,12617996333166656921622),(1602,65289926931167547056644149),(1603,14094348405790032511035),(1604,16711991420),(1605,1148554809076883643),(1606,1693419986855043128),(1607,106663500726345),(1608,136904097587383),(1609,13423296570),(1610,122060556427291),(1611,136355146301539),(1612,67707815756651370304929928),(1613,999917878962151625),(1614,106663500726313),(1615,1144019870683103295),(1616,9150395774467387613225),(1617,127008023060663),(1618,126456857641106),(1619,17046683689),(1620,9371810782839703584831),(1621,1144031967324389459),(1622,1153061708111552687),(1623,210564865810485),(1624,1751954682080706564),(1625,1153061708111790287),(1626,1153061708111732943),(1627,1153061708111470767),(1628,15385147555811403907122),(1629,860287595661549730),(1630,1071985916682657967),(1631,93696436785893249061896230),(1632,554662427010565463056349143190),(1633,4612231002365173891125),(1634,8634076146023695663258),(1635,115463853326510728799469615),(1636,11363487114170745634861),(1637,9298167941526634266821),(1638,37783396461460141648576565),(1639,855787295844196515),(1640,12987016787981838770249),(1641,1148554809278423230),(1642,103915929772194),(1643,1058467972921188538),(1644,828755251310133297),(1645,15436677233),(1646,12544182334724164427853),(1647,990912327095533715),(1648,11806208975238511067165),(1649,1531290399598616596),(1650,12987079838376420630560),(1651,15436726446),(1652,4464553466435654320178),(1653,106663500726393),(1654,136352462291090),(1655,103366625961301253300871199),(1656,4612231012812077891640),(1657,16711950529),(1658,13422690407),(1659,15436677232),(1660,5111709495892877898928469147189413),(1661,1693419986183954488),(1662,121510733455532),(1663,945890769034245210117151350866),(1664,11363640236558076231700),(1665,1711436585461260333),(1666,115463853326510728799469599),(1667,1071983718800384166),(1668,1148544912465666214),(1669,37782916629923850497703956),(1670,4381532852685511177221188602749064),(1671,873787397950611559),(1672,13825851543),(1673,1720444884228071486),(1675,1884328),(1676,11437373174605322559519),(1677,15436513332),(1678,948320105247368375903819112560),(1679,314464276250909056229360156710),(1681,176480005398581),(1682,9187478466035623321762),(1683,999919527357005970),(1684,102262970884154),(1685,8670956115124821655739),(1686,1135030266232471725),(1687,819747495520706613),(1688,15436562490),(1689,563009333626552370),(1690,4612172461069052846130),(1691,115158154280077014652608565),(1692,14362288214),(1693,11437274092114985525286),(1694,1071983718397698239),(1695,136904633622580),(1696,1148554809077063881),(1697,1153061707843092655),(1698,1135037413259452628),(1699,1035945570160484438),(1700,767580859659038056000489144342),(1701,12986944728738331893791),(1702,1121510669915046084),(1703,71637525768281353465749659),(1704,117659019386966),(1705,1040427732599865507),(1706,1148544913472151727),(1707,1148544911525994665),(1708,8670969634721742938284),(1709,130857387679935),(1710,633900563900765432433706762409),(1711,97318323159207),(1712,1148548761762881719),(1713,631425591512836702268013666487),(1714,140203773452439),(1715,1148544910922014895),(1716,1724932538856038453),(1717,7084378482304758366344),(1719,6936804533563641110676),(1720,1040449724778660002),(1721,1040435979809628329),(1722,999917328065290387),(1723,127006546518185),(1724,972878685320314901),(1725,131407143354566),(1726,8523364145387923792055),(1727,96718677547956825762471968),(1728,1040449724778561682),(1729,1148548760756347070),(1730,58337459986447837324140680),(1731,1148557009174143183),(1732,1148531167764930743),(1733,4612172441275964235802),(1734,1148547113099706558),(1735,12618117935304666701894),(1736,12544767872494912315460),(1737,117659959255191),(1738,1144019871287656615),(1739,1148554809949610209),(1740,16912449657),(1741,16644751446),(1742,16913465468),(1743,16644374640),(1744,9372063005311704694879),(1745,102768066622156902805520452),(1746,9371954913422955495513),(1749,1144037465016631391),(1750,69521425973122233628549320),(1751,9372081019710214209631),(1752,963886880972759098),(1753,117661972168787),(1754,1148531167496429731),(1755,9372062984418702459000),(1756,9372008968162014388406),(1757,17046683769),(1758,16913350765),(1759,1148531167496462499),(1760,5152301549780676488651255506108478),(1761,71333560125763489681973411),(1762,208922913775676),(1763,17047289982),(1764,927848187544486000),(1765,584364524697841972512619298978),(1766,12483239994),(1767,16644522042),(1768,963883583378350277),(1769,628949710917721065661176135860),(1770,178114303232637125171676723101933022951483394575532178),(1771,9371765743541136859193),(1772,932350688801276086),(1773,11584848046354197815322),(1774,126457260539968),(1775,777501304935034428973220593690),(1776,9372080998817211940988),(1777,614088988508995584237096124442),(1778,1144042963716391086),(1779,136904097587398),(1780,1013430327111753926),(1781,1062978718233256111),(1782,17047535742),(1783,12986944725439729901599),(1784,4686036005156035502167),(1786,1153061707239121071),(1787,1711496513744961661),(1789,1148541614937350327),(1790,9371900854832117121108),(1791,1135024768069632083),(1792,123709890977964),(1793,628944875251336105737189810349),(1794,1148538315999994054),(1795,1062978718233223341),(1797,71939388288306286689861830),(1798,1711496514147663997),(1799,12987016787982040105039),(1800,927843789497925787),(1801,9297996782744386895935),(1802,106664910143639),(1803,1071986469458526371),(1804,7084387493899240202298),(1805,131407344656581),(1806,114856217815451453128179771),(1807,119988322814695694584037380),(1808,15436611648),(1810,1013430327178879174),(1811,14832672962),(1812,104465886994601),(1813,138553901154425),(1814,1711470125062791280),(1815,126457663045753),(1816,71939794188732401953661074),(1818,14094348402495188885598),(1820,12214804534),(1821,16644489270),(1822,7822284278442500808763),(1823,8781690623862655959186),(1824,1116992771199557683),(1825,864791191529971771),(1827,242664660703714292890971103287),(1828,864793395117137981),(1829,1058469622255935695),(1831,563003834994483253),(1832,106663500800151),(1833,837768498012741744),(1834,1878049428964286532),(1835,93095774477390448622878779),(1836,1040455223880638659),(1837,1040435979876753583),(1840,927844339857784995),(1842,14020088508102268690485),(1844,9371999958763870371986),(1845,100066833342518),(1848,1040444776170946723),(1850,1720503715952058462),(1851,9408897944465280819347),(1852,115461049714214774791553118),(1853,864783495552507959),(1854,136354878521464),(1855,1008922878186299481),(1856,9372062987717371166783),(1857,14094366420192233250910),(1858,954862088324022309),(1859,120410147938478),(1860,138554169589859),(1862,16913072252),(1863,1013432526403297454),(1865,138549740404849),(1866,127006881996971),(1867,7527140881267734954138),(1868,900826588974825593),(1870,8265096218101628436561),(1871,9150449850652828827709),(1872,123709958054086),(1873,9408830389920308936850),(1874,8228243272802927886523),(1875,8670956121172135600275),(1876,9298158932676165722259),(1877,8191345281054673428652),(1878,9445746381770938777769),(1879,572025879535648830),(1881,927846539149631651),(1883,5152356036068989946091276221153440),(1884,1067459227311104173),(1885,1720503715952058430),(1886,115461787755120010262995038),(1887,1769964133459124247),(1888,7822239241349198676025),(1889,7379517383580169338937),(1890,1144042955796766823),(1891,8633995072433504403602),(1892,25502392397),(1893,8670956115125022998715),(1895,1860040527677186101),(1898,77379554490088964776108233),(1899,628949710954497461317795307702),(1900,8486367063999016386617),(1901,126456052408487),(1903,42208100588053018892130434807633502261),(1904,1297089471455658007),(1905,25692219556204164505796614),(1906,14020660520785987190870),(1908,14020390286112150356027),(1910,1153061708312797359),(1911,1558295504554115098),(1912,126038412856151823228878907),(1914,999920628009640090),(1915,8080588230678195429523),(1916,1067475172176011466),(1917,8117540287062857957531),(1919,208920095703165),(1920,9298230999068242993356),(1921,12544182333624451244061),(1922,1071985918628978861),(1923,1076474123549687954),(1924,12885893184),(1925,77078356106902678663839963),(1926,72241951798120116884291758),(1927,9408956483562110443640),(1928,15495544278082228994074),(1929,954829648972947543),(1930,14130777970946345705494),(1931,188572821504050),(1932,76775977033006586390978729),(1933,623993719630913887896302379210),(1934,113262718206064),(1935,140754200346726),(1936,138554371711148),(1937,1896063827339526164),(1938,1144016572014461040),(1939,4612194957624565211177),(1941,239462111712264469002336358348481760792121526676840466),(1943,123156577525856),(1944,69520023849408354581758088),(1945,105564391481408),(1946,1724932538856071221),(1947,4685936917166395187255),(1948,14094370921041806483550),(1949,8438017250200514750689917654179890),(1951,623989487837070853589861736584),(1952,623997043697243933765191409833),(1953,1715925339601297461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ec31f8bbf1b81 0x38044428e030cbe 0x124472584270a82 0x32241128331018a) (w 0x72428b86a50d52 0xb3405a4225800a 0x15046ac428f8082 0x57c65243ed80c2)) (q (w 0x34ac3d1832f07c2 0xfb40008ea901ea 0xfbe6a78bd282bf 0x8a432e81fd110a) (w 0x57c1b483fb9b72 0x1a94002822507da 0xf5465242258d52 0xaec28f8e290472))) (q (q (w 0x382c19584008473 0x345a211c4910a2e 0x15640e48ea90472 0x8e600286a5044a) (w 0x14f471384710801 0x5b470044e18a72 0x3294238818d0a6e 0x138407b82e50846)) (q (w 0x1406284910a2e 0xd7406283d512f6 0x1aa400282390662 0x8942ac81c90d4a) (w 0x1ad44268eba818b 0x2e0457b84990e82 0x267c6318a0c82db 0x9340b68cab140e)))) (q (q (q (w 0x8945c080c50496 0x3163528bb3027e 0x14c429a832f01a5 0x34e17382ef01ea) (w 0x74c0698b0907f5 0x161c67386a903f2 0xaec5dc40d38d4a 0x212c55d842e8393)) (q (w 0x36f463e80fd1cea 0x9340b68dec83f3 0x34c0fc81c90496 0x3142b0858719ce) (w 0x4fc35280051766 0x7246888b4c818b 0x1467980c481a7 0x5b61f68eca818b))) (q (q (w 0x3d42ac86571ba9 0x4754816d05ce 0x1614648416d862a 0x57a0fcc005018a) (w 0x15040fc8dd31dae 0x1aa43528dad111a 0x142c285530a0a 0x33e417341f9818a)) (q (w 0x135c7598e6102e6 0x5ce35486a51a4a 0x31f461c8c851c41 0x15640e781f50316) (w 0x3444754815f08c6 0x57e125858509ba 0x221402e832f07dd 0x62e1f688cd1c06))))) (q (q (q (q (w 0x25ec0fac2cd17dd 0x3654288821b0316 0x4fc352815f0662 0x5cc2a983d70d52) (w 0x7e464d84dd1a22 0x31400285050b0a 0x50423585c482bf 0x72c17383530052)) (q (w 0x22342a08e01062a 0x5b2014c5851b5a 0x326c76a8d1106a6 0x13740af86fd0052) (w 0x3142c285050aa6 0xa635486a5000a 0xa415485850301 0x1e32014c005027e))) (q (q (w 0x6418282370306 0x343f5881b079e 0x36fc33a877b0022 0x3161b0833108ca) (w 0x370a0afc36104f5 0x35fc1b98d2f045a 0x3c1c52188450e3e 0xb8c09883050782)) (q (w 0x150470080f705ca 0x14dc29e85c51bba 0x11bc28d8dbd0cae 0x322c0af868108ea) (w 0x604669835f0662 0x142c486f10dc2 0xa4644813f0d4a 0x3414780c482bf)))) (q (q (q (w 0x1002062c3611a22 0x7fc0bb8017077e 0x364c171828f0492 0x14f470080f705ca) (w 0x1a0423a85bf0cae 0x145c76a80c50922 0xd84645855502be 0x1bc43708a7b06be)) (q (w 0x142c4818119a6 0xa601486a90d4a 0x3161f480390bf9 0x57e2fd84790bf9) (w 0x3120b6c4750e11 0x17e2062c3e91456 0x26aa0b9c5fd1876 0x7340ef41818c2a))) (q (q (w 0xc6c1c7854f05ee 0x66458341838a9a 0xb4c4f7418b8bf6 0x77e33189bc8397) (w 0x206c00c849916e5 0x3c41087f11046 0x28841f48e3f0cfe 0x8966bd8e3e83f3)) (q (w 0x8e6242867f001d 0xa443c82250076 0x89c347427b9d52 0x7e2154c5fd0bf2) (w 0x3aa401481a70022 0x3c01d822483f3 0xb4e75481a70022 0x39c4734839f0551)))))) (q (q (q (q (q (w 0x379462782e707c2 0x3aa4014827b0a6e 0x1a94354800101ea 0x87c11185fa84f7) (w 0x7e41738de5065f 0xa413d8d45180e 0x1c9a0fcc6a50d52 0xb9c6f282a9039e)) (q (w 0x9ec6a28c0705a6 0x1a943548ea903f2 0x63c57e41f98052 0x7e4538807502be) (w 0x3a1c29b427b8052 0x9ee0fc827b00ee 0x60e5f581831a89 0xb9c0ec815d02bd))) (q (q (w 0x9ec0c18d2d180e 0x1dc01486a50d52 0x5b429b427b83f2 0xe3e0fc802906e7) (w 0x35321dfcccb1479 0x3aa41df8017092e 0x2b7c237838f0d4a 0x1dc014827b07ba)) (q (w 0xf8473841f983f2 0x10842318d2b04f7 0x3d429b8a7110f2 0x3604154438f8a72) (w 0xb9c1f08e71077f 0x3d41c78de5189e 0x29c429c86a90d4a 0xf3e1f38de6871f)))) (q (q (q (w 0x3c231438f871e 0x3aa40d383d58022 0xb3c74a81d887af 0x36041d084430abe) (w 0x3792167cd2d1cd2 0xb3c3548c07199e 0x332c1c78d4507ae 0xa40fc86a51d52)) (q (w 0x7e601481f9079e 0xe601c803b0bf9 0x21e46ac8313176e 0xb3e0fc8a710052) (w 0x313c755831305cd 0x5ec7a080c4871f 0x10b43548e7100c2 0xb3c6f2838f1cd2))) (q (q (w 0x1a9453880290a6e 0x37c44ff42cf83f2 0xb3a1c7c9e7139a 0xb4a167c02906e6) (w 0xb3c01486a51a8a 0x64c12081b087df 0xf640bc8afd0592 0x39a400886a90552)) (q (w 0x1a9475482cf1a5a 0xfee1f7802903f2 0xb9c18881f502f5 0x1a3c10e88d90446) (w 0xaa40c583e90bee 0x5c01486a51a5a 0xb3c0fc83ef07f6 0xfbe1f18a3a83eb))))) (q (q (q (q (w 0xfee0148e691996 0x2bf4211c3dd1a99 0x63c18a8449085f 0x57c00b8497178a) (w 0xb3c0fa818307f6 0xa40fc86a51d52 0x18c424284628307 0xf5c6a2853710f2)) (q (w 0xefc0facea90052 0xa435281831d52 0x6060c089fa859f 0x2f8c48585710e71) (w 0x22dc47b895d0e1a 0x8c1d683a9134e 0x21c0c085cb0bd6 0x211405b88031536))) (q (q (w 0x1b0c26e883f1072 0x197c6e38e8d0a1a 0x226c47e8ba51522 0xb9c178831302f6) (w 0x8040e7819902c2 0x40728de51ce2 0x36f41678145027e 0x1a940c186a903ea)) (q (w 0x60c1e7802903f2 0xe7c01d40018052 0x1a3a0a2c53702e6 0x29ec2fd417b8452) (w 0xa40c0c1731596 0x3bd45a240018002 0x109c6a285368307 0x7e601481f597d6)))) (q (q (q (w 0xfea167c3e30741 0x1a940fc853d01ee 0x4014816d0002 0x11d42388b4683f3) (w 0xefe33e8a828627 0xa40af818f085d 0x7e40008ccb08d2 0x109c1df40018d4a)) (q (w 0x36cc24c8d5083f3 0x76408c8874877f 0x1ada08ccd2d0abe 0xf5e4ab8a010b96) (w 0xfee4f684e713a5 0x270a217c05f1809 0x60c538444387f6 0x19fc442418381ee))) (q (q (w 0x3aa401c84290022 0x1a9401483ed0302 0x7ec73843ed8002 0xa4466818105a6) (w 0xb4e1f680010d4a 0x1b4c4258bdb1a39 0xbe458d43ed81fa 0x30741f68c9f1aa2)) (q (w 0x198c4d543ed987e 0x64c57e4449935a 0x11ae16681b088c7 0x29dc1f64479843a) (w 0x1aa417883e108f2 0xb9c01485fb0cbe 0x1a9470081c70a8a 0x35740bb41c78002))))))) (q (q (q (q (q (q (w 0x71c37e823f062a 0x440c084630cae 0x5141ec85411c02 0x1aa40c18d810076) (w 0x435280290552 0x36042a9414585a6 0x14dc2a2827a838f 0x33cc00b842f085a)) (q (w 0x1aa4352818105ce 0xb4c014800f039e 0xb9a0a2c1450002 0x5640ad85fb02f6) (w 0x3c14700853682b3 0x1d020adc4270cfa 0x5ee40185eb04c2 0x172c467890d146d))) (q (q (w 0xcfc00f8b0102f6 0x1f5c1df84b70682 0x21c07e88c51682 0x20fc42280b7010f) (w 0x307415e86c30516 0x1024020819f187e 0x4fc6de83c10a2e 0xe8c07282f105c6)) (q (w 0xa3a11fc5f90cbe 0x65406583c10a2e 0x2dc182808684c3 0xb9415e828b1682) (w 0x1afc0ff883f108a 0x36f432b8177187e 0x9240cf813f183a 0x197c237823f04c2)))) (q (q (q (w 0xf8c1d085f90746 0x3dc03a81c70712 0x14f42a08e0101ca 0x1dc0af816d0a6e) (w 0x514354815b08aa 0x33cc00086a50052 0x124421140878002 0x63c29b8e2715fa)) (q (w 0x21c00b815f02da 0x60148001028a 0x17e2043c1df137d 0xa40a2c47708f6) (w 0x296423c415b8002 0x1aa40c985fb0446 0xa40ad8de50302 0x2a6c7418dc682ef))) (q (q (w 0x8642fd41c79072 0xbc417341df843a 0x15840e38c1d1b8a 0xaf472d41c78002) (w 0xec1ec8177038e 0x5cc6f2832f1606 0x5de014815b0302 0x3a3c0e3c00d0071)) (q (w 0x2c0c214803a83ff 0x8fe33f81d30c7a 0x5cc0c081ff02ee 0x986014815b0002) (w 0x360213dc82505dd 0x167c0b981811d4e 0x56c000802902ee 0x36040b9417784c2))))) (q (q (q (q (w 0x44c5e942618b3e 0x19fc0e9863d0a6a 0x1d4c0ac4113834e 0x3c73881cf0226) (w 0xa435481770302 0x132a0acc15b0002 0x5620adc9cf1b66 0x2d8c26541598d4a)) (q (w 0x33cc0ac417792c2 0x37941978b0304c2 0xa400081450302 0x1614044845284c3) (w 0x6dc1ff80c5077a 0xc5432b852f0592 0xbbc17385310a6a 0x98400b8e710332))) (q (q (w 0x77c0b981590d52 0x6046f2832f1606 0x2260148001028a 0x31629a841f1d2d) (w 0x7fa044c6a50111 0x5cc11c8587047e 0x56601485870302 0x3a9c1e48113001d)) (q (w 0x5cc2cf83e509aa 0x1a940ac81450302 0x601480010112 0x105a044c21f1605) (w 0x440e341138f12 0x1bc457483611b7e 0x466980290b12 0x1a141f185f882b3)))) (q (q (q (w 0x60438e8010838f 0x40148039038e 0x63c56f8afc83bf 0xa4000868502be) (w 0x1c720efc1df001e 0x294408c41ff86c2 0x14f43428427083a 0x4c07b8a71001a)) (q (w 0x77c014800103fe 0x564000802903fe 0xe600880388233 0x1a1c03983d90bf1) (w 0x1654014803902b3 0x1fc201cc0010232 0x8e600881df991e 0x1a1c11fc4630bf5))) (q (q (w 0x1654014823904c3 0xe600081190072 0x62e00786870315 0xd8411cc32f1605) (w 0xa40c58039001a 0xe600081190b2a 0x4664c18c0912d5 0x5ca147c67f0c79)) (q (w 0x26aa164c16d073e 0xb4e33189cd05f2 0xaec171cb6f174d 0xfa40b942bb832a) (w 0xf0633e8f00877f 0x14f21e4c67f0f4d 0x7d21f0c14502da 0x2ba20fac029028a)))))) (q (q (q (q (q (w 0x395c4bf43e38b2a 0x65c61d8ab887db 0x340088018832f 0x34008803487ff) (w 0x93414a804c8847 0x15a026c3051486 0x16540084455860a 0x11e61b186e888c7)) (q (w 0x349c74383131d8d 0x7760ee8dca8627 0x160a24bc3631a85 0xe7c2fc44d58d0a) (w 0x147e5c58b0689af 0x421b8c13506e1 0x16541df452f838e 0x331402f8c72877f))) (q (q (w 0x10022a0c949085a 0x187c4d5454587b2 0xc14470455393fa 0x207c006881b08ca) (w 0x1c0c28f868708c6 0x1abc2ca818b0b12 0x1aac35385890222 0x147e1aa8ea488cb)) (q (w 0xcbc229831505cd 0x195c1df84630592 0x147c1aa85891182 0x1a1c3bc42c98d56) (w 0xb2423282770ef6 0x3a6456d42c98b2a 0x60c0ff818b0022 0xb243538b7d0d0a)))) (q (q (q (w 0x1fc430c8ada88cb 0x119635584648a3f 0x14fc29b816d0a3d 0xb2423281ff0d4e) (w 0x16546e881728593 0x14bc1ce44658592 0xb24232851f83fe 0x11961b08ea48593)) (q (w 0x2c1a1f7c3ef0021 0x131c583452f8b2a 0x19ec16f852f098f 0x376c4ce42c98592) (w 0x362c4b94555930e 0x2aec3ce85551486 0x15666f18a088aab 0x8fa2c1ce1d12f9))) (q (q (w 0xefc0b984630916 0x20f449343bf8b2a 0x254a318c98b12ba 0x24dc4c2896d1e4e) (w 0x1a1c3d3464b9412 0x6546838b068ceb 0x281442c89fe8d1f 0x371453f8b908d23)) (q (w 0x1a4655d880b0d22 0x1c74370835b0e05 0x5b458346b58d0e 0x186476146b78a6e) (w 0x1c9e3428f0c8e13 0x1a9c35586b50d6e 0x60235bc2c9077e 0x1aca3a9c53702da))))) (q (q (q (q (w 0x37dc41f8ad10e12 0x39435785591b32 0x358c583816d0a7a 0x1ba419886a70d6a) (w 0x1c2633a83648ab3 0x1ba438483630d1d 0x1ba426a81808d1f 0xefc16485588e13)) (q (w 0x1adc2a486a70222 0x1a143438ab08ab3 0x151c2a583bf0ab2 0x1ba22a5c6b70592) (w 0x14fc3a9871d0e4e 0xb261df82c90a96 0x152478286b5160d 0x1d4c33d86a719fa))) (q (q (w 0xb241df854b9b1a 0xfa45658b94877f 0x162452688791b1a 0xb2616483bf0a7e) (w 0xec2a08dbf1769 0x2741f383e50916 0x164c1dd8aa71bd2 0x2c1c2a483728777)) (q (w 0x164c0ff86a716fa 0xfbc245822486e7 0x187c4ae42258d0a 0x1a140c18224877f) (w 0x164c0ff851f06e6 0x2ed20c1c2c90776 0xf9c2fc43738302 0x3c321b9c2c906e6)))) (q (q (q (w 0x1a140c182c90b26 0xc4a0c1c3730d0e 0x1dc1f384d51aea 0x7fc26343138b26) (w 0x3bea1b9c67b0b26 0x152c29f8aa709fa 0x164c1b98cd7073a 0x28520c1c1830592)) (q (w 0x31a44fb42c98d4e 0x36fc1734373932a 0x26a20e7c00f039e 0x39f40c186050c32) (w 0x2eb20c1c1830d4e 0xb411a439d9b7a 0x1e844b3402d85fa 0x8d64ca89f712fe))) (q (q (w 0xbf64bf837312cd 0xdce1ad86830dcd 0x73e43281cf00e5 0x18041d0821f0189) (w 0x1ca062c3b507b2 0x18444d8e710472 0xc540e742398e06 0x1c0c0628239085a)) (q (w 0x16540c186a70dc6 0x1302062c6ab06c2 0x28520e7c0af0a26 0x31635786a7018a) (w 0x3411cc00f19d5 0x165406283bb88c6 0x131e6668dce818b 0x13560398b251429)))))))) (q (q (q (q (q (q (q (w 0x17c07c853b083e 0xe861ec83a0883f 0xe8427ecb2500e5 0x147c26b842c8a3f) (w 0x107c50a85950306 0x135220fc6a7018a 0x1a9c20f84d5876a 0x73c0c1441f8306)) (q (w 0x184c6cf44d7883e 0x3cc04e80db0ab3 0x107c26b84bf0cb2 0x31606281830d4e) (w 0xeea06dc4390b4d 0x1e62062c595018a 0x1acc4148abb0d7e 0x2f042ac441f981a))) (q (q (w 0x1a9c26a84d78a26 0x16542a384950306 0x118c11c44d5818a 0x131a26ac59509aa) (w 0x6dc6cc84a50526 0x8f40c985ff07fa 0x27a1fecdbd083e 0x36621fec3fd0186)) (q (w 0xa4c0b08dcf000e 0x64c02081b70366 0xff44508559047a 0x119426b84bf142a) (w 0x60c35384d5001a 0x12542988cfd0b26 0x3142a485950a8e 0xeec3538a4f0d5e)))) (q (q (q (w 0x1e9c5c240c58b2a 0x24dc50a86870d4e 0x3145018b850c2e 0x7b462b40c58d4e) (w 0x8f4371822b0e06 0x100a0d9c6870326 0x7fc245800f0846 0x18b453e8dc483db)) (q (w 0x28540ff8224847b 0x29c43558b7d1c36 0x89606286a70a6e 0x7b21ddc61313f5) (w 0x2df450a8685092a 0x151c25d84bd0a92 0x1a9c0c180c5044a 0xff602f80f8844b))) (q (q (w 0x28f41fe80111d8d 0x108e1638c02883f 0x89406283fd0a71 0x11940b6842c88cb) (w 0x14dc112841f002e 0x1a9c29c86ab0d6a 0x14dc77b8183018a 0x31429c86ab0d6a)) (q (w 0x5b4708441f8d4e 0x1a9c35a841f00ba 0x14e43558537044a 0x107e3538a15018a) (w 0x349a232c24318ad 0x107c2998225018a 0x343428ade844b 0x107c2a486b5044a))))) (q (q (q (q (w 0x8960c180c50d4e 0x60c2a385451d8d 0x314112853d087e 0x10b224ac41f0976) (w 0x125400b84bf89c2 0x14f421f81830a8e 0x107c25d80c5044a 0x125400a84be892b)) (q (w 0x89429e843f0976 0x107c2a380c50306 0x11c41cf8cc4844b 0x1a9c1128a14883f) (w 0x11c470d85f8844b 0x31429b822516fe 0x89425e86a7142a 0x124c0f68b06818b))) (q (q (w 0x7b62c481ff083a 0xf742e080d50805 0xfbc0f6842d0922 0x14fc260853703fe) (w 0x28542c481830a1e 0x130404d80c50d4e 0x14fc0c18aa70a1e 0x285206ac0c50b12)) (q (w 0x14dc06a8b7f02da 0x1a9c062853f0b12 0x35630587ea818b 0x74470b81fb1aa5) (w 0x10a421083ab00c6 0x73c260851f0166 0x19ec29785950a26 0x73e1648183018a)))) (q (q (q (w 0x221432e84291c61 0x14a0e8c05f00ba 0xb22029c0c50d06 0x3c006803b172a) (w 0x73c02984630992 0x2852029c0c50b2a 0x1a9c0e7c0c50a96 0xb7c07c405380a6)) (q (w 0x7b63258a0281f3 0x7ee007801119d5 0x13f4297422595b6 0x14c1da8a150cf6) (w 0x73c3538183018a 0xcbc31b42c98d4e 0x100e30d89348757 0x64c0ce8c1703d9))) (q (q (w 0x19740fb81f10456 0x1aac50a81810756 0x165400682df0d06 0x14c1dc80c50d4e) (w 0x1a9c0e782c90306 0x74407c40538d5e 0x8e456d40f98d06 0x293443c80f90d4e)) (q (w 0x162455386ab0a7e 0x285207cc0c500a6 0x384434186e90302 0x293407c80f31cee) (w 0x162429f86a7154e 0x8aa029c0c500a6 0x1aca062c1b100f6 0x107c29e40f9981e)))))) (q (q (q (q (q (w 0x6c60ca8d088307 0x36320e7c6051db1 0x27220e8c0770302 0x28520f6c9b91696) (w 0x3a744df41f184c2 0x8e630c89ac8457 0xb264d683f702b5 0x26640ad8b591509)) (q (w 0xf0c30989e9139e 0x564581821f0bfe 0x16542b084a50316 0x7c40298593141e) (w 0x24da0f8c3610d0e 0x280c30b86870f4e 0x172c76741f183e2 0x172c76788268757))) (q (q (w 0x27ec4cc8983150a 0x184c4f48db3139e 0x7c40298593094a 0x24dc1e181a887ef) (w 0x1a1c2e5861700de 0x270412789d10932 0x27f45018953130a 0x283c2b081f107ee)) (q (w 0x7c650a80530b26 0xd8437186ad0e05 0x14c5f843f78d0e 0x12561b18d72883f) (w 0xf0c62887df1de2 0x172c30d89350352 0x184c4fd89830d0e 0x107c2c9856100a6)))) (q (q (q (w 0x164c5078d39083f 0x12ee0f883f700a6 0x12544e88e4712d9 0x185c49b81a90786) (w 0x27444e084990b96 0x12ec4c289fd1406 0x283c2b0868707ee 0x28540f880530b26)) (q (w 0x185c3d3892883e3 0xac46b343f78d0e 0x1e5442b85fe8563 0x2a4c03786a30786) (w 0x12642e584958666 0x2c7c7998e6b1aa2 0x12f624c84cc8977 0x12fe4be84e712f1))) (q (q (w 0x13066a884e71e5d 0x1f8413e87c918a1 0x1bac6a144c78f12 0x224c56e89ff0662) (w 0x93c17981690542 0x1e9c49944d5846e 0x265c343894f09aa 0xf0c03744d59302)) (q (w 0x273c34385610352 0x138633a893c89af 0x130434387790975 0xfdc27085610cea) (w 0xa401c86a909aa 0xfde2c981f100a6 0x20fc3758e0d1409 0x21244b58787092e))))) (q (q (q (q (w 0x93c26b8935092a 0x36cc343856112a2 0x27a44e784e71332 0x27ec2e589bf1306) (w 0xa401c83f70d52 0x7c62c9805303e2 0x27044de8cf11385 0x12561518cc287ef)) (q (w 0x37bc39a83070e51 0x47c32344978baa 0x23f431089288977 0x14c0f889c1137e) (w 0x2e4c5ab82c88983 0x2aec54f8a6f1d1a 0x1fec4138b111052 0x154c4fd44d59062))) (q (q (w 0x17fa26aca0f09aa 0x235426a81590112 0x209c5888c510786 0x164c507835b0ac2) (w 0x14c0f887930d0e 0x31460640898982 0x87c10b8d671492 0x9840ac8b0301ee)) (q (w 0x22467d82930316 0x7c41ad86870b2a 0x315404f40898982 0x26bc0c5815901ee) (w 0x1fec5a587d90142 0x20fc42187d70fc2 0x27ac50486430d7e 0x130404489fd1406)))) (q (q (q (w 0x164c50785950ac2 0x22602981f10f26 0x5ca0c5c05317e9 0x209c5888c510786) (w 0x31210bc5950ac2 0x107c2ac82410326 0xd6c10b8cfb0526 0x7c43438593141e)) (q (w 0x3160c5808900a6 0x5663438b2502b1 0x9040c981b303b5 0x23a43c9868706b6) (w 0x1f644d781590026 0x190c35f88430ff6 0x27f450189eb1412 0x1e4c2b08089018a))) (q (q (w 0x28542c98d9b03e2 0x31630589f08113 0x22401486f30f09 0x24a2044c05303e2) (w 0x24aa0acc6210792 0xf2458783c30996 0x16542b0862102e6 0x2240298593141e)) (q (w 0x4620c5c8271622 0x5f4721896b053a 0x56c1e18b950c4a 0x2c440c589991306) (w 0xb7c2b0882714a6 0x14c2c98a0f0d06 0x1ab407c41198112 0x164c50781190792))))))) (q (q (q (q (q (q (w 0x23a207cc08900a6 0x22407c8a030792 0x1c0c0c0817e81f3 0x2854044859501f2) (w 0x2bd424b84ac81f3 0x2e4c6f785a701b6 0x25f44c189870baa 0x2af44b04119958a)) (q (w 0x32b20c5c98f1dca 0x5644df41b38dde 0x85a0acc08900a6 0x5640298593141e) (w 0x2b46358a6a82b3 0x66421485350076 0x17ec60686370c7a 0xa4c0b983c9065e))) (q (q (w 0x1a0c2ca81590d66 0x14c0d98593141e 0x1a0c3bc808901f2 0x5662c98d390112) (w 0x27044e884991971 0x25b412a859300a6 0x3c8a0ccc2df130a 0x120c3238b9d020a)) (q (w 0x320c2d385ab017a 0x25b40cc87df0fee 0x126446b82010ac2 0x14c4e0859313a2) (w 0x47c2418b7a8333 0x12f42d385ab0116 0x1f5c3f087fb1696 0xf0c582883f1086)))) (q (q (q (w 0x28240cc82770c4a 0x27ac4e889c11406 0x15840ac88d71226 0x164c50786830402) (w 0x22407c81b306d6 0x164c5c140f980a6 0x14c04482df01f2 0x56630589f681f3)) (q (w 0x12ea0ccc60b12fd 0x1d8c2d385ab08b2 0x1fec5ce8c51038a 0x209c4188ad11622) (w 0x16540c041b38932 0x1ec20e2c0530052 0x95441e81db8556 0xbd4341895f1c7a))) (q (q (w 0xb7c4bb86eb1386 0x26344df83c91252 0x2240e2817f0de6 0x7c602980f90052) (w 0x7c41588b3b1289 0x26fc4c689c31252 0x1bac37982df12ee 0xa41e481c502fe)) (q (w 0x7c604480f900a6 0x14c014859502e5 0x1e543b8827c842f 0x85c1e18c510fca) (w 0x24e412a83330536 0x274c4ce898712de 0x1a0c16f85930ac2 0x7140bf86eb0de6))))) (q (q (q (q (w 0x3e402980290792 0x46210bc1f10112 0x2a7c55d87f91c1e 0xf0c62887df0fc2) (w 0x260c4b9897902e6 0x4664be88af11de 0x95419981db1221 0x2dea0edc965125e)) (q (w 0x6f46a642b1805e 0x169c1d1863108fe 0x1fec38f8b930fb2 0x210c42287d70fc2) (w 0x1a0c0ed8773107e 0xbd402980290792 0xa6c263883e837b 0x24d4721877304aa))) (q (q (w 0xf2434181bd12d6 0x1f7a0dec0530052 0x5cc1e18c511972 0x12640de895b04aa) (w 0x1bcc37581f10232 0x3e401481c502fe 0x1654100808905be 0x85c02985610b26)) (q (w 0x24ac17a8a56837b 0x263c7728961139e 0x158410b8119037a 0xb7c10085950b26) (w 0x7140bf86eb0de6 0x3e402980290792 0x1de208cc1f10112 0x6f602980290d06)))) (q (q (q (w 0x76e4c981db13d1 0x25844e789111255 0x1c7c0ed84e7131e 0x1aa431f8ee9108a) (w 0x12fc221832f0c6e 0xf240f881bd0232 0x7140bf86f30dd6 0xb7c34180f90052)) (q (w 0x2262c980530112 0x340078ceb1709 0x3e6044859508c6 0x1fec0f141198d4a) (w 0x21b442187f10746 0x46440d8b5705f2 0xa45ca80190ffa 0x126401d84e701f2))) (q (q (w 0x3440c800f006a 0x208423188230992 0x15842c985950112 0x1dc0c0401980a6) (w 0x3e600c871d0113 0x2e7a08cc5cb00dd 0x3e450a41bd887e 0xfdc155882881f3)) (q (w 0xbd414e8abf04aa 0x270c4bb898d12be 0x76e14e8a1c838b 0x78e1ad83630e11) (w 0x28520f8c56f19dd 0x184c11c420183fe 0xfde30a89ae842f 0x1c7220fc71d1429)))))) (q (q (q (q (q (w 0x6401c868703c6 0x3e602980f90052 0x77e008800f03bd 0x280a0f1c61307ed) (w 0x118e0f1843f8472 0x24da112c6850449 0x57a24bc6170c26 0x3e456f44ad831e)) (q (w 0x36fc1ff44bb88c6 0x1a14006822487ff 0x3142112c0f90976 0x2ec01244bb8ad6) (w 0xfda012c7350e0a 0x36246e443f78362 0x93467444bd9b6a 0x8961128a148983))) (q (q (w 0x27ca1e6c3cd0975 0x12b475144bb8c0a 0x13563478a4a898f 0x1c3401280bb041d) (w 0x1302012c72d0e52 0xa644a8420f8532 0x3c1446844c192d6 0x1b84583842703f2)) (q (w 0x1faa0fccd8d0cf6 0x19ec58344d79a1e 0x13f60ae819e89c3 0x2faa287c0a1178d) (w 0x147e21386811e36 0x257a1eac00d07a9 0x1074518452f8d8e 0x892189c3e70626)))) (q (q (q (w 0x13242fe45318d4a 0x1ba4245c6850916 0x14c01480f90032 0x2dcc4ba44c9844a) (w 0x14d66d88983130e 0xc8409f8d8b0c39 0x14c411280530052 0x11c44a482bd01ca)) (q (w 0xd9419883e90306 0xfbc6de84c90de6 0xa407c80191996 0xe42988a210a6a) (w 0x10b2238c053044a 0x7721fec00d07fa 0x135401441dd8492 0x772124c0530072))) (q (q (w 0x18c12486a90652 0xff403a841d01e6 0x14c01c85390a6e 0xff469340f38cae) (w 0x27a0eec00d198a 0x14cc2af8117050e 0x77423e8075083a 0x1b6c2388b4701e6)) (q (w 0xe426486f306ca 0x6466583ef08d2 0x89401480f90a62 0x2b7c0298bf900a6) (w 0x14c01480f90db6 0x772079c4c9044a 0x6457481dd8022 0x14c01c802901f2))))) (q (q (q (q (w 0xc4c5834249844a 0x92437986db01e6 0xe401480f90992 0x34ca079c053044a) (w 0x3be41e042498b96 0xc4e270842717d6 0x6401480f30a62 0x66029822501f2)) (q (w 0x3ce6e682f51e11 0x2eb441f88611515 0x3732079c0f31b8a 0x36f46cc80f304aa) (w 0x7140c584991c72 0x2fc42758d3881f3 0x31da07cc0f90317 0x126412a887d0b96))) (q (q (w 0x25b44c28a091336 0x3e44e089fd13a2 0x1c7423c83311b7a 0x1bd42c481ff0d0e) (w 0x285402980190dda 0x642c48ea081f3 0x642c48200838b 0x168c30f89b083ff)) (q (w 0x28140ac80190b12 0x260c3b989988403 0x39642a08058844b 0x16603b80190b12) (w 0x139407281831c09 0x642c482fd046a 0x89211ac6430c16 0x139456a42259576)))) (q (q (q (w 0x20a459e8abf016e 0x95414e82250f1e 0x644c1899912d6 0x89411a80c4844b) (w 0x1bd40ff820100b2 0x16607c80190dda 0x1642c48363083d 0x16dc26d40598032)) (q (w 0x642c485390306 0x22c42068d26818b 0x1c7411389f50f9a 0x25b4406836308f2) (w 0x261443e87a11082 0x190c06280e503fe 0x27f45048a031336 0x1bd437680f900b2))) (q (q (w 0x1b9202cc0190b12 0x16400c858906c2 0x285c3438f0a818b 0x1b8207cc0190b12) (w 0x38ac50441838d0e 0x162402c818301f2 0x60c50840f98032 0x7fe00c858900b2)) (q (w 0x1b92100cdf517d1 0xd6c1bf423586c6 0xbc44cd8241057e 0x183c5ec887d126e) (w 0x1cf441c8a030c86 0x12642e8895304aa 0x27d4397896d130a 0x7fc4e089fd13a2))))))))) (q (q (q (q (q (q (q (q (w 0x80402980f9018a 0x162402c82350306 0x8a437240598032 0x31600c8589142e) (w 0x3e600c86ed1b31 0x1b9402c861307fd 0x3c3400c858907c6 0x285c02c858907c6)) (q (w 0x11d429b41ff8032 0x642c48543142e 0x36640ff80591c5e 0x340fd40f981f2) (w 0x7fe30b893283f7 0x2fc211ac05903f5 0x36f435f42bf89d6 0x20a455d82fd8d7a))) (q (q (w 0xdfe07c83298d66 0x287c02c8cdf098d 0x1a146b086f506fe 0xdfe00c8589046a) (w 0x76c4b58041077d 0x1044c543bf853a 0x26644ad861f1cf6 0xca4149885b077e)) (q (w 0x1bd41bf85bb0b6e 0x642c486851ac2 0xafa11ac0f9046a 0x284411a8d3900a6) (w 0xafe3058994846b 0x260c17a86bd0739 0xca602989bf09d6 0x65425e8d090471)))) (q (q (q (w 0x25ac49a8a151ae6 0xa8c14e82a712a2 0x8d402c86130652 0x95407942a781f2) (w 0x2664321897312b6 0x2492079c0190dea 0x207c342862115e2 0x13ac24c899901e6)) (q (w 0xa9c00c86f5131a 0x16407c8053046a 0x1bd41538999057e 0x3ce1dd8d390032) (w 0xf5450a83e70389 0x3cc00c858900b2 0x3e630f898a81e7 0x351a0e2c3e303f5))) (q (q (w 0xd7c372423599f6 0x3cc0e28a14854f 0x37ec40f40f380b2 0x7720e2c0190b12) (w 0x28520eec0190b12 0x16456d432987c6 0x3dc1f0437f81e6 0x1ba46ec80f3102e)) (q (w 0x6437a85890d0a 0x24da1cec37f038e 0xe742568adf122a 0x1a140798a0300b2) (w 0xfdc474405986fe 0x3cc501837f00b2 0x1661bf8329142a 0x29e4008800d09ad))))) (q (q (q (q (w 0x642c482df03f2 0x273c4148cfa81e7 0x95414e82250556 0x28144df896b1332) (w 0x19ec19886131306 0x14c07985891b1a 0x16400c86f50dda 0x534049820283f3)) (q (w 0x2cf418482db05ba 0xbd4199802d171a 0x294c414879d0332 0x8d4419871f104e) (w 0x662016ca1b053a 0x288c15f802d04aa 0xfaa016c62702b2 0x2a6428185b710f2))) (q (q (w 0x8d600c858915aa 0x1e3a0ccc0f30331 0x66412a8b3d0706 0x8d405b829d02b2) (w 0x1bd437680f3005a 0xafc29080530032 0x56651180190dea 0x8944e7846d19f5)) (q (w 0x26fc4b58999053a 0x7e40ac8983140a 0x1bb437a805901e6 0x13820acc0530032) (w 0x3c720cccd8d06c6 0x66450a41f98022 0x6402c858902b2 0x642c4831282b3)))) (q (q (q (w 0x1bb40ac8a1500ee 0x3520acc0590032 0x6450b80c50cf6 0x352062c0c503f2) (w 0x14c290802d196e 0xdac00c858916da 0xf520ccc0c501e6 0x89600c85890402)) (q (w 0x3520e2ccb70389 0x6640e2802d195a 0x2db407980c5044a 0x148402980190b12) (w 0x38aa016c05902b2 0x1640ac8b6d018a 0x28b2062c0190b12 0x260c4b584eb08da))) (q (q (w 0x26fc4cc89cf13e6 0x2db4079822500a6 0x7e206ac0190b12 0x35406240f3996e) (w 0x1640ac802d01e6 0x16241b981f8818b 0x56401680c50032 0x16240ac8cb300b2)) (q (w 0x742016c0590032 0x285400c80590b12 0x147a016c02d15b6 0x643408a170b12) (w 0xb650a8059005a 0x60c6cb803903b9 0x1bc4029802907c6 0x6601680190b12)))))) (q (q (q (q (q (w 0xb6090811f04fd 0xc1411b8d2306dd 0x16445208dc680a7 0xf7c6e340598052) (w 0x166014805902e6 0xf5c1e481f5101d 0x1a9415d86a900b2 0x70c4d940598052)) (q (w 0x1c7c59981310c2a 0x192451988450142 0x267c5038295148a 0x28344b880590dfa) (w 0x2624352813f0576 0xb3435d80290002 0x31624d89e280b3 0x356237847b0b89))) (q (q (w 0x3ce12e813f0215 0x111c18f8d6f00c5 0x2fec20484070276 0xdf2090c2c70082) (w 0x1dc12081b71596 0x66628e8a1482b3 0x2b7a0e2cd091a21 0x6b41c3837d0db6)) (q (w 0x1040688159038a 0x273a0e2c199058e 0x7464ee89e90246 0x277c4e8812313d5) (w 0x20fc3f081d10c26 0x2dc0eecd9d0d86 0x71417883230032 0x1474285851909ca)))) (q (q (q (w 0xbc419181dc838b 0xb1c00c81c504ea 0x146428e84e5016e 0x7720e2c50b019e) (w 0x139417880b70a76 0x6b475b41dd8656 0x9d40ac8d1102be 0xdc04e86ad03ba)) (q (w 0x146428e83b3089a 0x1dd4068850b0a26 0x6640e282c70082 0x123c2024037819e) (w 0x6b42fe409d87ba 0x64c12081b682b3 0x10401b809c835b 0x1ab475b40378332))) (q (q (w 0x56413a41dd863e 0xf7401b831f03ba 0x34428c851d1a22 0x6640d681c5019e) (w 0x32a01bc041058e 0x2b42378af115ce 0x34441ee81210812 0xdc1638041035a)) (q (w 0x33e3548a14806f 0x12644e34037806e 0x48625980d18936 0x2c40acc13b17f5) (w 0x5c423241c5858e 0x167a0fac06303bb 0x3a112c5990032 0x7d20b7c16f1b0a))))) (q (q (q (q (w 0x1041ee8409091e 0x3cc2067c0cf038a 0xf640088b7104e6 0x2b4067816f0076) (w 0xdc02082c701be 0x10457180cf1616 0x5be0cc80cf806e 0xb1c058813b178d)) (q (w 0x21c435f4199806e 0x28244e886490ac6 0x71632a8a0313be 0x144c28c81bd0741) (w 0x33b4067804102de 0x1043ba80cf0a3a 0x33b20fac16f058e 0xf6467642358766))) (q (q (w 0x33c28e823503ea 0x5bc16380410eea 0x7d60cc81dd00c6 0x302c6de890b1b31) (w 0x1a1433e81c501e6 0x5142fc85370cbe 0x1474356850b09ca 0x144c28c83dd037a)) (q (w 0xdc5e38131019e 0x2b4006809d089a 0x5bc16381ad03ea 0x6640ee80630082) (w 0x6d41218178806f 0xc1e840cf836e 0x126464184cb16f6 0x3642001c7150f86)))) (q (q (q (w 0x14544d689bf075a 0x3ce29084e50a3a 0x1f8c00d825f0d85 0x320c3ef8a9f1576) (w 0x33020b7c4a10b92 0x2f0c28e8b2106f2 0x1540b789ad016e 0x1a9450282bb13e6)) (q (w 0x254415e85630b42 0x5ba0bcc4e70d52 0x1a941458a05016e 0xb34354817912a2) (w 0x319a0b7c56309ce 0x9343298b610786 0x26b42e484a1027e 0x1040b7896b00aa))) (q (q (w 0x27cc02a89ad0a3a 0x2b2a02ac4e70ac6 0x2d9c146828b0b16 0x23c41bc8c4a82df) (w 0x254420b896a82f3 0x1b4a0cccc9f1332 0x21320e2cba31c32 0x44e58a833d0226)) (q (w 0x26420eec0d11751 0x26c20fac963067a 0x22f470c4235875a 0x3444da42379952) (w 0x32ac00c80d183ba 0x9ce57c877283bb 0x258a155c56d0ce5 0x15b42b189710032))))))) (q (q (q (q (q (q (w 0xb7e0478cb8857f 0x29c12f8cb10fc5 0x1ca4389874b05be 0x12c40f48109087a) (w 0x2a7c24d86c30d7e 0x145c5d840a79576 0x19c431641098dfa 0x1f04368425f8826)) (q (w 0xc260a2817285bf 0xc7e1ef831389b6 0x13640b943238a12 0x8d402589e08653) (w 0xcae14e8c8c8097 0x30421bcc50315a5 0x77a1bfc05d039a 0x3464e41df801a))) (q (q (w 0x323a1c1c011001e 0xe1e007800d0022 0xec01a851d1615 0x16840078011001a) (w 0x77a01dc3870fe2 0x93c56141df8a2e 0xb3435380b4870f 0x3401a8d1104ba)) (q (w 0x1fa409f8011001e 0x44007800d0706 0x3601d881903be 0x2b6a007c6470b55) (w 0x91a008c00d03f6 0x36c258403583ee 0x2d62c682008077 0x2c2a06dc7d516a9)))) (q (q (q (w 0x36c3ee41df9742 0x7de30a89a481b7 0x1b920fdc07706d1 0x8066ec86e308f6) (w 0xe0e4c888491259 0x24d21cec60313b1 0x16aa1d9c9ad1786 0x84c36a43bb89de)) (q (w 0xa0445543bf8da2 0xf1a140c02f0062 0xf0602080c71982 0x421e3c1570c79) (w 0x26420d8c3630362 0x4ba1eac99f0032 0x34ca1f1c577152a 0x2a7445443eb8936))) (q (q (w 0xf7c0d4801087df 0x1bd43c243f78b2e 0x10dc0f280e687fb 0x149c3628155072e) (w 0x1fb441f82dd05b6 0xbdc79040e78f3e 0x43c33e8beb106a 0x2b0421385910a6e)) (q (w 0x7962bb89e082ab 0xffe0a085190845 0x1ce03a80730021 0xf8a03ac61313b9) (w 0x198c50143e38942 0x17e478382a8880f 0x1aa423142a99b02 0xf24008441d806e))))) (q (q (q (q (w 0x19f433f8010883f 0x8ae11585a6885b 0x2e5221ec5671371 0x136a1e3c67b078e) (w 0x162c194c4df0652 0x11961f2844789b6 0x11a64b288a912f9 0xbb2236cb970d7d)) (q (w 0x10bc04c42ed83aa 0x1cc212888500be 0xa2c65e80c30022 0x1b4479c83310cbe) (w 0x1a9c35480290daa 0xc14710405f9cea 0x3ae408780628133 0x159c48540c385d2))) (q (q (w 0x10961b08010821f 0xb9a02ac055139d 0x2d544d6436986d2 0x27cc06d89a888e3) (w 0x8ae11589b888f3 0x10aa23ecd691629 0x10ae31b863d088a 0x18ea222c67d1801)) (q (w 0x302223ac63708ea 0x622256c25518a6 0x131e2e484bd8b9e 0x42264c8f519a1) (w 0x11ec11244d588ee 0x135e2c7801088f7 0x255a26ccf1514b9 0x251c612856d0032)))) (q (q (q (w 0x50428c85c689c3 0x163c10e80108a2b 0x8761ac8b5b0dc6 0xb9a28fcd5f0511) (w 0x7ae1be851f03d6 0x30a1bec47b0dc5 0xbaa061c451100e 0x1b0c29482f101ca)) (q (w 0x14a2175cabb0f72 0x1edc09184518e9a 0x2cac41f88390fc2 0x6ae25085630356) (w 0x20b228fc35b0709 0x30841f645318de6 0x27621f6cb1f0f0e 0x271229ac9cb0aee))) (q (q (w 0x27c03940c5818a 0x24ac1c389ca813f 0xe1e4bc8947131e 0x15164ec849b1375) (w 0x12b221ec43d136d 0x154419245478666 0x152e12787428a93 0x8044648477168d)) (q (w 0x154633d8b6d044a 0x422a9c18f1521 0x1b822acc6810d06 0x13cc5c7455f8b1a) (w 0x2ba40c180108ad7 0x2ddc12a8c928307 0x268c30a89ce8adf 0x261c76f89548b13)))))) (q (q (q (q (q (w 0x379a2c9ce891386 0x4c0088d71028a 0xf3e1e780288b2b 0x15bc5fc8d350b11) (w 0x26f4169838e8adf 0x36f42b785cb13f6 0xaec2b7cdc71d1a 0xa400c86a50002)) (q (w 0x3c6479f458999e6 0x642c480410a3a 0xaa22c4ccf30d4a 0xef40c781930b2a) (w 0xc8c00c87ab0bf6 0x1502154c0290b12 0x136c26e83cf07ca 0xaa432f890b0ac2))) (q (q (w 0x1646de83231d1a 0x435285890a1a 0x15ba154c0290032 0x4352870117a2) (w 0x16cc29d43bd8032 0x155420680e50a7a 0x4fc0e2884b0d22 0x6411b86a51b7a)) (q (w 0x146c55a8059079f 0xb3400c8001077a 0xf9601482bb0552 0x212c55d8e0d0b25) (w 0xf921ebc3d7038a 0x16ec06e43e58cbe 0xf8429b89490136 0x146c55a858702da)))) (q (q (q (w 0x400883bd059a 0xaa416680290032 0xa41f287a715e2 0x1a941e783d68137) (w 0x1aa45e182a90002 0x6428e80590576 0x166014809b0646 0x37632f87a715bd)) (q (w 0x166014809b00b2 0xafc4b0409b8d4e 0x93412542a992ca 0x18ec43381bc857f) (w 0x864123803500c2 0x6f60dc81b5007a 0x86615d83c100a9 0x6f40b0880512d6))) (q (q (w 0x26fc4cc83050082 0xb3435d86a70de6 0x20fc28e87870b42 0x644ee89ad0d7e) (w 0x26fc2d08218877b 0x18e44b542198d4e 0x172c24d8219079f 0x1aec35386f3137e)) (q (w 0x26b435f883f0a3a 0xef44fd801913ba 0x55420f43bd859a 0x11820aac0290136) (w 0x25ac5028be3165e 0x234c2f682bb0d4a 0x2a6c24d8567121e 0xf962ce8b6687af))))) (q (q (q (q (w 0x1cf4126896b1452 0x20fc1eb89f30b92 0x168423887d30fae 0x277424d8a070a1a) (w 0x3cc21ebc9bf02aa 0x1df479c8cff19aa 0x1d0c4fd884b1306 0x172458e87e31892)) (q (w 0xc8c4b589f3049a 0x30f45dd804102f2 0x27742b3849b07ae 0x281c2d082cd02aa) (w 0x8420aac25d137e 0x5e62868a2907ce 0x846539830517ed 0x28121ebc169144a))) (q (q (w 0x14344cc86a5190a 0x5e44b58951140e 0x55467989e8883f 0x2bec13444db8d4e) (w 0x107c26d8afc89bb 0x26fa20fc6a912a2 0x20fc3eb86a708e2 0x1bc44cc89e9162e)) (q (w 0x107c00c89dd0de6 0x1aa44a88a050646 0x1a94191850d0736 0xef42f0893e8737) (w 0x1a9c4df8b551726 0x273c2508849126a 0x1f5c127825d0736 0x4fc58b883f0f0e)))) (q (q (q (w 0x266437889e91306 0x27743758a050de6 0x360c2fc43bd8032 0x6741458d651a22) (w 0x4820ceca5b06be 0x234c4488a9f014e 0x26fc4ee8a05121e 0x3b41838b88814f)) (q (w 0x149c29486c30866 0x1f4c3eb87b7107e 0xe8c6a682c88243 0xf0c23f812116a6) (w 0x7c42ea85a70176 0x1f7c3fb812302b6 0x22444df84e7014e 0x273c2b184a1121e))) (q (q (w 0xe6c4ee8a0513d2 0x934536412192d6 0x482164c951060a 0x672183c2d10d4e) (w 0x26641de8307057a 0x6437986eb0de2 0x2542183c283033b 0x1aa43eb83bd94e6)) (q (w 0x26fc183851d08e2 0xc1e00c89dd0d4e 0x12ac23882730241 0x2f344ee89e90d7a) (w 0x67400c86a7137e 0x24d2090c9e9060e 0xa4c16682c50592 0x27a4183896b0242)))))))) (q (q (q (q (q (q (w 0xbc41aa83808243 0x5a400384dd1306 0x27ea003c24d052e 0x2d842fc85cb0cf6) (w 0x93400383b3075a 0x16ac1e18131027e 0x29c3ef87f702b6 0x158c35e84a112d6)) (q (w 0x674165801913ba 0x266435389bf09ce 0x27a41cd89cf0242 0x1f5c07986ba800f) (w 0x5fc4fd8b2f107e 0x2664165800706b2 0x644ee839b0242 0xa0c1e74007833a))) (q (q (w 0x33cc4cc8a43107e 0x27ec6de89510b96 0x1c28d8d970d52 0x6741cd89cf0942) (w 0x289400c89dd0d7a 0x2e6c1df800e800f 0x2a6c44087f7173a 0x15b43e98a9f0fae)) (q (w 0x234c4f48b9301e7 0xeb46798a05137e 0x1a945e689ad09d2 0xb2c35389bf1b66) (w 0x281c1cd89cf06d6 0x298c5c94121800e 0x1aec28d89e915fe 0x26640038a07139e)))) (q (q (q (w 0x26fc5e689ad075a 0xe6c4b581210d4e 0x254412683d6833b 0xa4c16682c5126a) (w 0x25ac0908999033a 0x1b0c3b281628243 0x20fc36a83bf18c2 0x2a7c3eb8a9b0fee)) (q (w 0x13a42b68b930fa6 0x58c5ff89e882c7 0x1a9450286a912a2 0xaf45e689ad075a) (w 0x281c13b86a7137e 0x243c1cd89cf000e 0x273a090c1211122 0xa0b1c39b16a6))) (q (q (w 0x20fc41c87e11102 0x1b0c19e8341067e 0xc1424c85770e92 0x16f46bc8454833b) (w 0xaec5e0804112d6 0x27740008e53059a 0x1a945028701033a 0xe8c1d689ad0a3a)) (q (w 0x243c46984ab02c6 0x281c1cd89cf0bda 0x266412e8121000e 0x11bc0b941639832) (w 0x31441e185f90802 0x29c0008e2c82e7 0x14740b987df1576 0x2e4c1d183ad135a))))) (q (q (q (q (w 0x27a412e89cf137e 0xe6c00386fd1b56 0x4840b186f9140a 0x26620b1c13f0d4e) (w 0x28143548173877a 0x1f5c09086fd0dee 0x4ac323419d82c6 0xefc4408b170b56)) (q (w 0x20fc54d8b9d15da 0x25445128b11093a 0x234c4df8db30d52 0x1f4c3eb8a07139e) (w 0x27a40b18a9f0fee 0xe6c003819d1b56 0x139c60c41638d4e 0x273c37e819d93d2))) (q (q (w 0x9ce0b181210736 0x19141a084611071 0x5ec2bb87490d86 0x9c448389dd095e) (w 0x3c9415081690002 0x281c48788d3126a 0x1e1c182825d137e 0x178c262885c8003)) (q (w 0x327c1e78199052a 0x1e2400082bb12d6 0x97418281730f0e 0x17b43538db3027e) (w 0x1c503839b139e 0x6139899902c6 0x450286f70339 0xe6c4e7812102c6)))) (q (q (q (w 0x1b8c2c78c3a800f 0x296c1af86f10dca 0x24d40038c588243 0x5a640885e682c7) (w 0x27740b9c6a70051 0x5ce0038172833b 0x1f1409887810409 0x5943a0871f0386)) (q (w 0x20fc42280a102d6 0xa5458b805709ba 0x234c4488305049a 0x27740b181a51332) (w 0x27cc2e48a2502e6 0x273a02bc13f000e 0x17c2b0857716ce 0x2a6c503824f1432))) (q (q (w 0x20fc41c86f10e82 0x86424d86c313d2 0xa418285c913ba 0x25ac353813f137e) (w 0x58c1668bc300ae 0x27cc4cc8a250d7a 0x15202bc51d000e 0x1bcc4f489bf02aa)) (q (w 0x1c5e181090d4e 0x1c4f9873f00ae 0x156003819d027e 0x33d202bc1ab1305) (w 0x1e00389f300aa 0x5ba02ac01913b9 0x1c21f405f818e 0x41e08383ba82ab)))))) (q (q (q (w 0xefa0b1c1e91885 0x13bc41381b31536 0x24d401b895082cb 0x1c501829f0532) (w 0x4ac2f7800282df 0x1b541df8c51093a 0x2a6c58888811686 0xdc10d82448257)) (q (w 0x254415682750702 0x28413282f10262 0x1fd425986c30776 0x25ac09587d31072) (w 0x594359829302de 0x234c5038dab0dfe 0x280c277836b121e 0x36cc4df83f3000e))) (q (q (w 0x5542898a050986 0x15c4a8412b8b42 0x5bc4b58aad15e6 0x320c35980b70526) (w 0x29c2b187df1052 0x2814095801913ba 0x280c27784c306d6 0x55428989bf000e)) (q (w 0x6b40af81f880af 0x25ac1498a15032a 0x24d402086b302de 0x1c50184ef18b6) (w 0x53c95102aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136904700829808),(1,31240734963913968173390586858857147265287748452358),(2,1121522766086627540),(3,2039920),(4,7121298996997744017558),(5,1040437629345521833),(6,16711794862),(7,58487999441027179251461978224211492870),(8,1687726),(12,2089179),(13,1531273906991308820),(14,1144037462735388731),(16,210470662604424519479910858758),(18,140706207402770414577313733230421839910680591713272024777334243332),(19,69822948220969),(20,136904634491092),(21,11363464596172608692259),(22,11437233557518980227103),(26,130305014243502),(27,110513872085161),(28,136903896236219),(29,871612549930666694057675866189),(30,12886352043),(31,12396644407632502292552),(36,1252047977422446613),(37,102767992808151307715805269),(38,4612172442924963242004),(39,15089778950057228369924),(40,1139541013624791229),(41,37783101119885884466307113),(42,17113677914),(43,9298136400379142479959),(44,1121524964774281385),(45,105565935509676),(47,1013428677844074679),(49,13691617436),(54,210015244001311),(55,29622150964808873643917362),(56,2810167),(57,13020446866),(58,14630723674),(60,4611956265194912890900),(61,12080996517),(63,1441187618913452049),(65,970583377699784130053646974982),(66,945889557857503962288917987359),(67,1053958869560975444),(68,15503712431),(72,34897276695309809632111743123459251721102380023812),(75,792374714829109685930913316909),(76,1035933475800588341),(77,136904902926505),(78,8523328119890110873736),(79,873787398487720084),(83,13872820837121228808279),(84,1243039678521843730),(90,1153061707440644271),(95,1252030385236402194),(96,1252047977422446610),(97,1067474620675244219),(98,1144034166347645011),(101,117659959222418),(102,104465886920853),(103,58337460008965835595202696),(104,119861130461267),(105,1121509569463771305),(106,9445809449759787311264),(107,1724175665335251888982071854546948),(108,14093884491596361850967),(109,4169401061505367711817),(110,127007083274351),(112,11585118262331840045082),(113,8301940157860812161172),(115,38365811911278547342337491973506324064248415698948),(117,12987079838376420630608),(121,56660919495866032364158155952365166598),(124,900825486711464000),(126,17047027838),(127,92367500042293),(131,106389936675054051826049053),(132,1121520015763841193),(133,17047683198),(135,4686036005156035502171),(136,1117015867253129305),(137,4685896368825018261526),(140,32342234058941789287006258),(144,9408960997606695567543),(145,12618009845614873600022),(151,1720444882751512638),(155,1297071879269629980),(156,1297089471455674396),(158,1013420429225042077),(159,2039860),(161,4612172461068717056053),(162,15503974607),(164,1558297154224300058),(170,1638512),(171,102266125508775),(172,65289410719603501168828564),(173,103371053738339042088124486),(177,2210970833029067219258376674476036),(179,1720444883556851791),(180,4611978786491718869030),(182,15503843531),(183,905329635490209847),(186,11476992165),(187,846815672224788684759831724086),(188,136904701567159),(189,127243427452557489923858453),(191,1153061708111863998),(192,15503835327),(193,140754603008222),(196,10847144907794660253730),(197,117661972242521),(203,8818471514321869676680),(204,93701122830914401585725462),(207,819750800968704162),(208,12618144953603694714902),(209,1035927981531652258),(211,1062978720179380399),(212,1071983718196175017),(214,8523265057948710543496),(215,55617229322867031479206024),(216,9408879919619531792553),(222,39050616175739059354045581708408160392),(224,4683302148164747874172463977097869418901323780),(226,14094177265709348806766),(227,140203236384963),(228,1121499123834806441),(229,1144042963245850720),(231,1035933479492067385),(232,103371422700298190344355862),(237,819747499278868537),(238,117661972283475),(239,8265145766499529048200),(241,16644636785),(242,9298140867695691423831),(243,1062978718233215141),(245,477902286077406527009322238112),(246,102766959772475376662151188),(247,22885146732),(248,103366736641765695558180895),(250,8043645207329901330495),(251,119860190126170),(253,1144028117692047542),(255,128654135664746),(256,9445881497456609804470),(257,29231214808626033813761762493379106538569716686866),(259,4095469951328339796015),(261,572025879535640670),(263,4464553466435654311989),(264,4611978783193049743396),(266,128452426897000134244384806),(267,1638521),(270,77380661434348272788889777),(274,123160269340878),(277,106393737222305467727544404),(279,1720444884026613847),(281,1711436585461309493),(282,1135017065582338117),(283,1144019870952112191),(284,13422764144),(285,208915598319661),(286,579393721376191069620806434876),(287,130857387491503),(291,105564995961004),(292,563009334230532146),(293,15436529718),(303,109411771653785653128945743),(304,140203236327599),(317,8633932013241286017178),(320,1396215943801511943),(323,8781690619464139595927),(327,1058472919582498986),(339,1153061707239088311),(340,1008923976489754678),(341,38386973837479377619173438),(344,23576045938027306615455760),(347,115158818430453404587253854),(349,136904701305001),(351,126456051441715),(359,1040445326933655747),(361,579420623296177006677194563669),(362,948299853193923863182257569851),(367,69293757475222517906150688145845387270),(369,1040432681274646694),(373,1032499423640286808381479149650),(374,1058449279075770522),(379,139104127639708),(380,563012081667448905),(382,25503285373),(383,117279824591127128993562628),(388,15503974598),(393,127008090284230),(394,112163139592379),(397,139101912670395),(399,127008090284233),(400,1040432681274646678),(401,136904701567177),(402,139101912703165),(403,15436415097),(404,1040450275608477894),(405,13872496532316513378359),(406,11437553315291882373142),(407,15503581355),(410,2574677074154824625813154685754525058365538306248885190660),(418,1720444884227678255),(422,479174399413653635703225083948893171056644),(423,1270064574820999191),(436,76773873942032803559751850),(440,96717644530288698296041501),(441,9445881512851785916591),(444,8523409194030191943830),(446,9445881506804539244734),(447,1139541563380555949),(449,93095331755526077289029685),(451,569517102687011801916924149842),(453,12617996333166656790595),(455,623992510225384299524386553962),(456,30830375736082308503060484),(457,1468225710895726663),(458,12027736557651680100423),(460,128451984265228652957433923),(462,126458467852378),(464,1040442578087477443),(466,1071985916682657962),(467,139103322218668),(469,1860045475479511093),(472,11953868503918762827842),(477,12987052816779059060768),(479,210015244501039),(480,554662427527114833915916247209),(482,103367843446410118131474505),(483,77077692010589831262847148),(484,129208119845033),(486,103366958043227526810738767),(487,15532978226774852386869),(488,12027736546106405347394),(489,242661033077579106528583368726),(490,105561572720704),(493,1153061707239137467),(496,127008291545242),(497,4685882870672667492414),(498,76775054668777454925570231),(500,963883583378350274),(501,4612172461069321281586),(502,1042415033397305526545406034002),(503,38387859308217061452742711),(504,1035945575865442498),(507,77077802691065819533222057),(509,9298167937122211405909),(510,1148544913673560239),(511,1013420430030348438),(513,11275280496),(515,1116962534630219883),(519,98967321714740),(523,11437274093764252966934),(526,12953493673),(529,7969898769481842557078),(530,140201558532283),(533,8781708644858772078762),(534,16040943847),(535,1135019818925662388),(538,1116998272918429749),(541,11437553315291949621270),(542,8265123246297402040404),(545,9298167937128117272665),(546,1058472920455176358),(547,1040455223477985478),(548,1053952272491208776),(552,7017946483096951568701147440226327),(554,562985691240636436),(555,126455917715508),(557,14094897809208430493775),(558,23690453100),(560,562167573919715776909369585446283225726982),(561,2031816),(562,1040455223477985475),(563,12618072894360322195535),(564,115460680752311702836215902),(565,1121493075581255844),(566,4612172458870298001482),(568,12544686751627130658901),(570,129758144356522),(572,69520613784891155980968021),(573,131406673731798),(574,38387010757986372681130037),(576,479133691420894650916708570637708539510788),(578,1071985916682657955),(581,140203773452462),(582,12396716465226540220488),(586,563016479780905013),(587,16644374641),(590,12618144956902162472982),(594,12080586804),(598,29621708125842119395303462),(605,15436030064),(606,10847144936932121051175),(607,8265105217602691178554),(608,819754096349020217),(611,1324112719359836199),(612,14056927944256992763977),(618,14966907054),(619,140202833862830),(620,38387564218863626937344022),(622,4611956265194912890916),(624,963869282814124084),(638,819750801170038951),(639,999917329072120009),(640,1040449724778733735),(647,7416419872882147115029),(648,1144045709878091958),(650,9445746396615688134849),(655,77380661164109754017374368),(657,2535573579910046760885642171220018),(663,767586904509744824182049849366),(664,1148554810150625467),(666,8486484176281428344927),(674,1035947775290556499),(675,29621708139352918277414950),(676,1139534415615500477),(677,1927594522087743541),(680,633902377806125302675316146362),(681,1040449724912836771),(684,17114718443),(685,18776927656597554358921924727409786884),(687,1153061708313141463),(693,3800466175082770276402),(701,1116998272919437369),(705,114856217842503288603115616),(717,1769969080590188548),(721,1040455223880638665),(724,7139905892230240631855293500473432),(727,421967250557172199599835668075929242042372),(728,193520556769297),(745,4694447075082885402826061706540818800977166340),(747,16643915817),(748,69958594530104525375331509517569540100),(755,11437274093764252966950),(756,242662847204281874212022796308),(760,14093884486098266865735),(771,126457260458038),(789,1116998264529788969),(796,1896069324696117301),(803,23576414872910430543773702),(806,1878059874593202226),(808,1474612),(811,16913375466),(823,128658296529007),(828,2555858464789129534723152861593606),(836,6896264403968924597276016814497796),(837,15436415089),(838,13423345728),(841,8053252101),(860,1121523313560445097),(898,14351864145614343290884),(899,11437553318590417379366),(901,1040453574143320214),(902,14647012050793696116740),(903,14794586003383372529668),(904,14942159955973048942596),(906,15089787958356128956422),(907,229256563531829),(908,14647174186978827886626),(909,1030031402612367521627907743794),(910,1148544913472209071),(911,3547457),(912,3449191),(913,12617996333166656446483),(914,38387564133289736123572297),(916,14315015698961427202052),(917,14499483139698522718212),(920,14942204997467551956996),(921,124824616366432827151122451),(922,14351918195407746891782),(923,1878059875398467634),(924,14610172612439680614406),(925,233103042428978),(926,227055728476210),(928,231453774987314),(929,235302065684530),(931,3219733),(936,3456766605433942619774236396823993001365864454),(938,3350807),(939,14351828114618972332050),(940,3219739),(947,3350817),(948,3514711),(950,3252519),(956,130857387352239),(958,3514715),(959,2031784),(963,3449141),(964,3449143),(965,3547445),(966,19647332235249081842532390),(968,38386863053415099488682022),(969,1148557008704118959),(971,12617996333166656397331),(973,3383611),(974,3416379),(976,4612172442925231693850),(980,1582186424452580546205703156662278),(982,140754200232105),(986,14093884482799194873915),(987,3383643),(988,3416411),(990,3187015),(991,3252551),(995,3219787),(997,96718234826095758131191840),(1003,3449173),(1004,12987016787982040096841),(1006,12987016787982040080457),(1008,3449175),(1009,229254751731762),(1015,1720444884227702831),(1017,186922882998277),(1021,3514721),(1024,3416421),(1025,3449189),(1026,11363487116369903132708),(1028,126456051933238),(1029,3416427),(1030,3481963),(1034,3481969),(1038,3137883),(1045,25301065836),(1047,1062978718233223331),(1050,130857655943341),(1053,27985420396),(1059,14093884482798926389303),(1060,1387144423317872681),(1068,1630365194897940554),(1069,7969957311330068463752),(1070,4686036004055584063548),(1071,14093884491595489140783),(1073,1148544913002586302),(1076,14056711752231344865312),(1077,12765570287405265018909),(1078,37783101309051364413423684),(1084,1058467972988494019),(1086,1711436585125814331),(1087,38387453497865138430500917),(1088,15237582610421116452943),(1089,972888033584619591),(1090,1135037963753324746),(1092,11363464596172743024660),(1095,14093884482799194873911),(1099,6789212563826609037448),(1103,38388006945224995593953350),(1105,217903139613430014108099821588),(1106,119858042642522),(1108,1720444882952609847),(1110,15704498285),(1114,1144042956669296749),(1116,14094177263506634293307),(1134,4685968444563615531058),(1138,1711436585125765173),(1139,2285845),(1142,1148524020133863590),(1148,4612122919274195419168),(1150,116561185939540),(1152,209465488818270),(1155,11363640238757300838436),(1157,572025879535648862),(1164,1531272257522278419),(1166,1071986469458370723),(1287,1117015867253227609),(1289,16644882552),(1290,2031846),(1292,12483092538),(1296,1008923978503880793),(1299,15033376864),(1303,1148557009912447166),(1306,14462598659850004201478),(1307,1582191371073917402547305542893572),(1308,2089281327771555914135819929124868),(1311,1008922878186094661),(1313,1711436585125814325),(1314,1711436585461358645),(1315,1720444884026351671),(1320,1148557009912447198),(1321,3383607),(1322,12618117935304666701846),(1325,1148520721666203814),(1326,14093884491596361900119),(1327,11363757335096324431908),(1329,3137877),(1330,15436873824),(1331,1121520016770474167),(1332,1764780104064937907077560326832147),(1335,15034024032),(1337,230905830973493),(1338,15033229408),(1341,16040648895),(1344,1630365194897940522),(1347,1342104578082299938),(1348,11437553315291949621286),(1350,1040449725718405270),(1351,1040453574210543790),(1355,229256563482677),(1357,3383679),(1358,210564597612600),(1359,3416405),(1360,229253677752355),(1361,3514709),(1362,4612231002365173882933),(1364,1058467972921188506),(1365,209465488818238),(1367,77077544364569200174243894),(1369,1148524020402397338),(1371,25703719020),(1373,3416445),(1378,1531272257656758277),(1379,1035951068121260128),(1380,1720444884227965007),(1381,13825990823),(1382,210015244378174),(1383,9150409311109021220904),(1384,3449209),(1387,3416373),(1388,9335065933273479258269),(1391,130857387499694),(1392,100063880609846),(1394,4685968444013859700768),(1395,130857387614409),(1396,1153061707843354831),(1397,9408879927317589729454),(1398,1720444883154165822),(1399,1148521271623344282),(1400,130857387352233),(1401,869297544769233046),(1403,15436791894),(1406,1638568),(1408,231452701007907),(1410,25502392433),(1413,8265114235804579315848),(1414,1720480069539602519),(1416,3383639),(1417,242661032893111665791353634836),(1418,1720444882952658999),(1419,208915598417973),(1420,126458199416918),(1423,102266796671027),(1425,869299193969451174),(1427,8523224525002375504008),(1428,63473212942080005790860637184259653638),(1429,208915598368821),(1430,11363739320698083385380),(1431,25502392427),(1432,12618036868861838139465),(1434,109963377516598),(1435,140203773452479),(1436,38387453335714659312222246),(1439,37783101322572609528234026),(1441,1720444884026662999),(1444,210022760964190),(1447,1720444884228071518),(1448,12986944727088997507152),(1449,1531272257656758340),(1450,1531277205727518793),(1451,208915598811243),(1453,1148557008100139191),(1454,495231026451139549156596138038),(1455,1720444884026400827),(1456,3615958201949028384818),(1458,972891332455989384),(1459,122060287959223),(1460,1040453574143418569),(1461,109963645952058),(1462,1153061708111864030),(1465,4612194973569497317449),(1466,230905831325756),(1468,11363464597822077575204),(1472,15705358435),(1475,102266795630643),(1481,1531277205459083332),(1482,1148547113099509926),(1484,1720444882482872351),(1485,1720444882482815007),(1486,15495828025202067570717),(1488,1004421478052601992),(1490,1040437629546848425),(1491,1040435979876753577),(1493,116556622045268),(1494,4612231013361833705528),(1495,64639999035156959577150164286625153030),(1497,15436775508),(1502,3652793136153727483908),(1505,140754200109225),(1506,855787295844130979),(1507,7416419872882147115156),(1508,9408879931715770310831),(1510,140754200109240),(1511,1062978717293699247),(1513,103366643802266),(1514,572025879736967262),(1518,12617996334815991488582),(1519,12618144953603694714950),(1520,1720444883153936415),(1521,1720444883153903647),(1522,11437481256048577101871),(1523,208915598319645),(1526,9445602263833815416989),(1528,14228070484),(1529,9445872482560438034601),(1533,7969898764534040232084),(1534,210570704822356),(1540,11437260581316170539046),(1541,1144037465285902431),(1542,819754099503210553),(1543,864790095776915513),(1545,139653412798577),(1546,11275280424),(1547,1376377),(1549,15973802055),(1550,16912810108),(1551,1720444882952659003),(1552,231454110531634),(1553,1008922878186037335),(1555,3579078225700204445769),(1556,126458199302230),(1557,869297544769233062),(1558,229255087276082),(1559,4686036005156035239995),(1560,126458065084500),(1561,1531272257522516045),(1562,4685968426419324624922),(1563,569483248557709473859642834972),(1565,16040706215),(1567,14228455508),(1568,138553901154417),(1570,136904230830164),(1571,210563054059570),(1572,4685914399168258334775),(1573,118210252177591),(1574,138555176222804),(1576,12617996333166656921670),(1582,1878054926186668085),(1583,140203504656559),(1586,37782510954694210216222773),(1590,93090424349583742737989661),(1591,140204444491991),(1592,109964048605248),(1594,943375599862390902384969048114),(1595,209463542431794),(1596,7969948313477736579208),(1597,14630576218),(1599,130304208838818),(1600,869299194237984938),(1601,12617996333166656921622),(1603,14094348405790032511035),(1604,16711991420),(1610,122060556427291),(1611,136355146301539),(1612,67707815756651370304929928),(1613,999917878962151625),(1615,1144019870683103295),(1616,9150395774467387613225),(1617,127008023060663),(1619,17046683689),(1622,1153061708111552687),(1623,210564865810485),(1624,1751954682080706564),(1626,1153061708111732943),(1628,15385147555811403907122),(1629,860287595661549730),(1630,1071985916682657967),(1631,93696436785893249061896230),(1635,115463853326510728799469615),(1636,11363487114170745634861),(1640,12987016787981838770249),(1642,103915929772194),(1644,828755251310133297),(1645,15436677233),(1646,12544182334724164427853),(1648,11806208975238511067165),(1649,1531290399598616596),(1650,12987079838376420630560),(1652,4464553466435654320178),(1657,16711950529),(1659,15436677232),(1661,1693419986183954488),(1663,945890769034245210117151350866),(1664,11363640236558076231700),(1665,1711436585461260333),(1666,115463853326510728799469599),(1669,37782916629923850497703956),(1670,4381532852685511177221188602749064),(1672,13825851543),(1673,1720444884228071486),(1675,1884328),(1676,11437373174605322559519),(1677,15436513332),(1679,314464276250909056229360156710),(1684,102262970884154),(1686,1135030266232471725),(1688,15436562490),(1689,563009333626552370),(1690,4612172461069052846130),(1691,115158154280077014652608565),(1692,14362288214),(1693,11437274092114985525286),(1694,1071983718397698239),(1695,136904633622580),(1696,1148554809077063881),(1697,1153061707843092655),(1698,1135037413259452628),(1700,767580859659038056000489144342),(1701,12986944728738331893791),(1704,117659019386966),(1706,1148544913472151727),(1707,1148544911525994665),(1709,130857387679935),(1712,1148548761762881719),(1714,140203773452439),(1717,7084378482304758366344),(1720,1040449724778660002),(1721,1040435979809628329),(1723,127006546518185),(1726,8523364145387923792055),(1727,96718677547956825762471968),(1731,1148557009174143183),(1733,4612172441275964235802),(1734,1148547113099706558),(1735,12618117935304666701894),(1736,12544767872494912315460),(1737,117659959255191),(1740,16912449657),(1742,16913465468),(1744,9372063005311704694879),(1745,102768066622156902805520452),(1746,9371954913422955495513),(1749,1144037465016631391),(1751,9372081019710214209631),(1752,963886880972759098),(1753,117661972168787),(1755,9372062984418702459000),(1757,17046683769),(1758,16913350765),(1762,208922913775676),(1763,17047289982),(1766,12483239994),(1767,16644522042),(1771,9371765743541136859193),(1772,932350688801276086),(1773,11584848046354197815322),(1775,777501304935034428973220593690),(1776,9372080998817211940988),(1781,1062978718233256111),(1786,1153061707239121071),(1790,9371900854832117121108),(1791,1135024768069632083),(1795,1062978718233223341),(1801,9297996782744386895935),(1802,106664910143639),(1807,119988322814695694584037380),(1808,15436611648),(1810,1013430327178879174),(1818,14094348402495188885598),(1821,16644489270),(1822,7822284278442500808763),(1824,1116992771199557683),(1828,864793395117137981),(1831,563003834994483253),(1832,106663500800151),(1833,837768498012741744),(1834,1878049428964286532),(1837,1040435979876753583),(1842,14020088508102268690485),(1850,1720503715952058462),(1852,115461049714214774791553118),(1855,1008922878186299481),(1856,9372062987717371166783),(1857,14094366420192233250910),(1858,954862088324022309),(1860,138554169589859),(1862,16913072252),(1865,138549740404849),(1867,7527140881267734954138),(1871,9150449850652828827709),(1878,9445746381770938777769),(1879,572025879535648830),(1886,115461787755120010262995038),(1887,1769964133459124247),(1888,7822239241349198676025),(1890,1144042955796766823),(1892,25502392397),(1895,1860040527677186101),(1901,126456052408487),(1904,1297089471455658007),(1905,25692219556204164505796614),(1910,1153061708312797359),(1911,1558295504554115098),(1919,208920095703165),(1921,12544182333624451244061),(1924,12885893184),(1927,9408956483562110443640),(1928,15495544278082228994074),(1929,954829648972947543),(1931,188572821504050),(1935,140754200346726),(1941,239462111712264469002336358348481760792121526676840466),(1943,123156577525856),(1944,69520023849408354581758088),(1945,105564391481408),(1946,1724932538856071221),(1947,4685936917166395187255),(1948,14094370921041806483550),(1949,8438017250200514750689917654179890),(1953,1715925339601297461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c095c0370805 0x29e0aa80071406 0x57e49a80070bad 0x12740e88019140d) (w 0xeea0b2c5a10986 0x2bcc2b0898308a2 0x280c00c8b5b13ba 0x130c6d9836b000e)) (q (w 0x5ce15a8277016e 0x260a0cec5f118b9 0x6544f9819d15e6 0x36ac5868c510012) (w 0xdc4a88173140e 0x36cc2d082b502be 0x20a43dc80570986 0x2dc41887fb1536))) (q (q (w 0x29c4138b1102ca 0x13bc0aa8513137e 0x3a004c0071406 0x93478185af0692) (w 0x281c48788d31122 0x3e26185a11b56 0x254401b86111269 0xdac1e683cb001e)) (q (w 0x1fec5298829153e 0x36cc0f8816f1062 0x280c2778b1118a2 0x55428989bf000e) (w 0x244b580a7104e 0x3e26185a11b56 0x15e003812b1405 0x11643af87bd07a1)))) (q (q (q (w 0xeec2d3838b026e 0x3c0c2778c511726 0x36ac007805712a2 0x2a7c1f985a106d6) (w 0x7c441887fb1052 0x244b584c31b66 0x26fc05388271622 0x280c27781550a26)) (q (w 0x1d9c3e8400f800e 0x11642468105026e 0x363c67183bb19ba 0x644ee856316a2) (w 0x244b581f1001e 0x20c454f8b110ff6 0xdac0538829104e 0xfcc0038a0309de))) (q (q (w 0x5542898db3137e 0x20d41e340098986 0x158c02a8daa801f 0x2b7a02ac4c30b42) (w 0xf2402bc0110cfa 0x258419e898e814f 0x7bc0f641058aee 0x1a04006412b93da)) (q (w 0x363798cad0dc2 0x27844f6856313a5 0x32e00980ca82cb 0x3ea009c01301f5) (w 0x3dc0394015802a 0x2b6056807281ef 0x1ca057c0af00e5 0x32403940ab8156))))) (q (q (q (q (w 0x32633d863480e7 0x3a07dc5d104bd 0x9dc557400f8cf6 0x5ce1268a6882df) (w 0xaaa029c2a100a5 0x2b14344419d89ce 0x6ce313823c8357 0x70e4f684891409)) (q (w 0x7461fa83f90961 0x1b920f6c76f0311 0x28c13641ef89ae 0x142c1e041f984a6) (w 0x1b42d542058572 0xf9426f406d8ae6 0x5e428680c70052 0xaec49142198d4e))) (q (q (w 0x260c50c861712fe 0xcfc369423d92b2 0xd045cc42458cda 0x38e16380e284a7) (w 0xe1212fca9b1735 0x373a136c141056a 0xf7c71242718d4a 0xa0e2bf8ac884e7)) (q (w 0x1bcc09b8ce51311 0x25d46588bcd0ebe 0x34d40f88f031232 0x25e46d884bf05f2) (w 0x9344bb886f115e 0x1f843eb82cb06d6 0x1afc42187fb107e 0x4de353898312fa)))) (q (q (q (w 0x4dc0f8c32316d5 0x34a44c18d3119e6 0x260c0f88d30826f 0x36c42ef817a83e3) (w 0x137441f8ee303e2 0x392414a8a45009a 0x22bc694813712e6 0x260c353897711de)) (q (w 0x261a09bc24d04ba 0x8f409f81370d4a 0x15f41a086d4826f 0xa641268d0482f7) (w 0x4c00a8e5083e3 0xa7e1ab8010847b 0xc82042c5810109 0x42155c2b9018e))) (q (q (w 0x135c37042ad8b16 0x1ca416b8756858b 0x1f8c294811f012a 0x133c08383bb0b62) (w 0x41e3dc84ef0942 0x41a164c5970021 0x2c443fd86c303d2 0x20a441388311576)) (q (w 0x2bc06f41078ac6 0x37e43486c2815f 0xb5e16484ff0021 0x128423686291a65) (w 0x4dc07f840e85f3 0x1b3400e43079ca6 0xd5e1c884d28643 0x4820f7cd4303dd)))))) (q (q (q (q (q (w 0x1bc43714121857a 0xe6e6ad86e0870b 0x1b8a1c2c3850de2 0x3bb4008439b8736) (w 0x3bb426b43b39b0e 0x93c09f43bb8dc2 0x135a1dec121026e 0xf0637186e106c2)) (q (w 0x1bc41e083bd163d 0xeee37883ba877b 0x2d845a987d701cd 0x26ec4e583ad09d2) (w 0x222c48489d91352 0x29144df43c79196 0x152c3b48b31131a 0x1a1e5c1370b92))) (q (q (w 0xf5e4c583cd948a 0xf5c1e587ad070d 0xf1c2e48741107e 0x1b340ee851b0de2) (w 0xe1e00c813705f6 0x22b21e3c6f11785 0x1b14206863f1bd6 0x1e0c1e383830a4e)) (q (w 0x1d0439e87ed107e 0x4dc17d86cd03ba 0xfb21c1c35b0032 0x24244ec80e71786) (w 0xe0c2e488cb1116 0x158426b835b070e 0x1b840ee82fb0662 0x4fc6378c890dc6)))) (q (q (q (w 0xe141de83bb0d4e 0xf0409b80190d9a 0x3442073c6a90de2 0x1bc437243838452) (w 0x15742268400870b 0x124406a85bf022a 0x1a9c3528a7b0022 0x1bc400c83850452)) (q (w 0x4da06ac0e70a36 0x45617882fb05ce 0x258c4af80e50291 0x93409b812105de) (w 0x20e43a087b7049e 0x36f408a86c1107e 0x1a9409f8c8903ba 0x31bc00c86cd0d4e))) (q (q (w 0x2e0411186df0ac2 0x35426b86830d0e 0xd7c40440d581ce 0x34cc127824d026e) (w 0x1a045c088ad19ee 0x1bc437282290022 0x322409f80d501ce 0x1b3463786a703ba)) (q (w 0x48459a83ce8453 0x1d04127824d026e 0x1b3463781dd01aa 0x2e04456811516ea) (w 0x135c36f86830446 0x1a9c09f8c890452 0x1a1c24540d581ce 0x290a06ac0e701aa))))) (q (q (q (q (w 0x1924126833d18ea 0xe409b40e7852a 0xd841644121803a 0xe2114c6e10dc6) (w 0x6ac26543858d4e 0x20fc3ef84830fae 0xbec3618cb918ca 0x139c2b186eb133a)) (q (w 0x266c06a89930aa2 0xb4426189991e12 0x26544c6869f0d3a 0x26442e589970b92) (w 0x15e439c43878032 0x15b41ea43bb8aea 0x2aec58243bd8ac6 0x26aa1e5c7f7078f))) (q (q (w 0x27e21e7c9a90cc2 0x198c4ed43d59d8a 0x185422443d793ba 0x279c0848e7887cb) (w 0x15dc44f8a9b05a6 0x1afc1eb83c31072 0xaec6de809b0bf2 0x27fc337865f139a)) (q (w 0xf92169c6630d4a 0x19bc32f82d315ce 0x21a0ffc66303fe 0x21e00381ff0d4e) (w 0xf7c008865f047d 0x7fe32f85f907ce 0x1a11fc615000d 0xf5e49882d38c2e)))) (q (q (q (w 0x7246b084d503bd 0x34cc4bf824d12ce 0x14740208b811c9e 0x1a9c2a2823f079e) (w 0x6432f813f07ae 0x190c04383d501aa 0x1a1e7c00713e2 0x32241e783d58c06)) (q (w 0x371a0ffc1ff079f 0x60437443d7810e 0x29421f2c5f907ce 0x1bcc1cd43ed88ee) (w 0x1fec34a8b5087eb 0x26944d88b571086 0xfe64d589a11346 0x24b449c84c916ad))) (q (q (w 0x27fa200c6231256 0xfe420089bd16e6 0x28fc43643f99442 0x27b44f384019372) (w 0xf5c00c800707f2 0xaec510808703ba 0x1a941e781ff0d4e 0x21c35381dc87f3)) (q (w 0xf2c668440383fe 0x1a9c5b989b68797 0x6420184ed0796 0x132a1e5c00707ae) (w 0x96412b87e10722 0x1afc17c846d107e 0x1a9c510440f8ac6 0x2694321840f083f))))))) (q (q (q (q (q (q (w 0xf2c4d5887712ba 0xf5c1fc80190bda 0x100c00383cf03fe 0xfe60ff841e8797) (w 0x279c1fc86a70801 0xf2e00384030796 0x27840e18c271899 0x641e589ed1362)) (q (w 0x26d21e5c3d70d4a 0x1a9c51083d796e6 0x100c1e589a313a6 0xf2e00381ff0d4a) (w 0xf5e4d183d713a5 0xf0c00c816500dd 0x110c5068e89049a 0x4fc57085f903ba))) (q (q (w 0xfe635886a70d4a 0x1f7a200c181145d 0xfe2201cc511caa 0x197c04383cf03fe) (w 0x107e3528a0c87f3 0x3a4a219c1b11ae5 0x1c1fc86a50576 0x1de456f43f9879e)) (q (w 0x110e273840e887f 0x1aa448f824d05f1 0x248217cc5630c86 0x6449682f9087e) (w 0xb4c499893b125e 0xf3c00380870cbe 0x263217cc3f90796 0x10fe25088730886)))) (q (q (q (w 0x110e4f183f51321 0x2c5c4b285cb1e85 0x12844f3813f0576 0x197c1fa899313ae) (w 0x6c435c44498032 0xf3c22481ca8363 0x102a0e5c2f907f2 0x112602083a308fe)) (q (w 0x139c5a98b510a3a 0x2d42228c96312be 0x276c4de86790906 0x1d0403f85cb040e) (w 0x93414a8d190502 0x1e243fd871f08a2 0x20fc42188450fae 0x6c42f68b17060a))) (q (q (w 0x1fe00c86a703ba 0x110c4cb843f12b5 0xfcc2f68087115a 0xfd400c83f90396) (w 0xf2c17c81b10cbe 0x1fc09f4207879e 0x1c04386a7040e 0xbe40e583f903fe)) (q (w 0x278a03fc3cf0796 0x7746d2840f0136 0xfcc0ff85ed0d4e 0x22d444e8a010396) (w 0xfe417c82bb12e2 0x1fc04383cf0796 0xf2c06e83ce80ff 0x374169892a81bb))))) (q (q (q (q (w 0x107a03fc1ff00fe 0x376043807f01aa 0x3544b882bb01f9 0x72e03f8087079e) (w 0x3546e3810901f9 0x1d02103c08700fe 0x237c0ee89c50bb2 0x346451a86a7113a)) (q (w 0xa5441f8d0b0f12 0x237c7328305049a 0x3544ea86431236 0xa0435489568503) (w 0x3740e58207133e 0x7fc50086670cca 0x1fc06a8087000e 0x28045ab8a0680ff))) (q (q (w 0x18e44b840dd883e 0x2d420ffc2190397 0x7fc4ea8da30892 0x172c4f180c50a3a) (w 0x1f5c50089c50136 0x37442187fb107e 0x24ec4f786a912ae 0x7fe6e386a7194e)) (q (w 0x141401482731b8d 0x17c0a18970840f 0x172c30b893b059a 0x14145068a070c86) (w 0x1aa44ab8207018a 0x31635381ff1402 0x172c0e582bb1825 0x3140ee8a01140e)))) (q (q (q (w 0x37441f86a912ae 0x31635280fd0d4e 0x37619e8aab1cc9 0x420a1c68b000d) (w 0x31420e5c2e706ba 0x139c1d185a71106 0x4140fa41ff9726 0x27742b389e8820b)) (q (w 0x7d42b3839c83eb 0x15dc63d41f594ca 0x41436942078a6a 0x82c1c741058da2) (w 0x7fa105c0871b7a 0x344414542738a3a 0x96c39e42819cb6 0x15a46a5425b8b9e))) (q (q (w 0xbe61c6841885a7 0xd7624185650b4d 0xf321c7c0191185 0x8cc00343cb9576) (w 0x5140c043cd9576 0x1b8c1ad82c48303 0x235c44a8a36858b 0x1bd465a801086b7)) (q (w 0xdce2c686f506e6 0x371c07e80a70189 0x42c062ca071826 0x27845ef89d281fb) (w 0xf3e30b890e8217 0xfe6273845d0b61 0x30da207ccf31209 0x184c487441f8c06)))))) (q (q (q (q (q (w 0x110e0a0885a887f 0x244a224c041058e 0x243a228c43f0d4e 0x19241fc445d8c2a) (w 0x117447b832311fe 0x354482845111f6 0x243c21f89131236 0xfe4352891687f3)) (q (w 0x23da1fcc43f1226 0x1a9448944518c2a 0xc7c228445d887e 0x10fc489850d121e) (w 0x35fc1e587b088a3 0x244c03e833d052a 0xfe422e8917087e 0x1f8460d8bde8797))) (q (q (w 0x2d4457287f90cbe 0x15dc679890509ce 0x10fc489807d0102 0x23fc1e588f307f2) (w 0x211c207407d88a2 0xe447783cd1096 0x244c47d807d1206 0x117448b83f9087e)) (q (w 0xf2c479845111fe 0x1f621f89130d4e 0x238c03e82bb11d5 0x4fc21f8913079e) (w 0x11c20f843f1226 0x19c02280690086 0x6f2021c90f00ca 0xb2454740458082)))) (q (q (q (w 0x19ec16483e4808f 0x17e41f6840080cb 0x2aec522868c80cf 0x4aa034c4cb0fbe) (w 0xa12026c04d077a 0x27c05b84d100e2 0x18f4172804d0142 0xcc4008816d038e)) (q (w 0xaa46c6824d0c92 0x17e41e180690ac2 0x77433d85fb02fa 0x1b340ee83d70d9a) (w 0x70c613404d9442 0x274c4f689e11386 0x4fc02b804d1362 0x63c03280d50032))) (q (q (w 0xf241fa8af10bf6 0x19ec00386a700ce 0x270c11a8402809b 0x1c651089d302ca) (w 0x1f626583c70fbd 0x1a41548d3b070d 0xf5c41f878f0e82 0x28840388eff079a)) (q (w 0x1b340ee801901aa 0x18da034cb87026e 0x114040c07b18fe 0x13409f86a900d2) (w 0x19c35382cd000e 0xf0c0be818f00ca 0xfd457885f90bf6 0xf2400c80d50cf6))))) (q (q (q (q (w 0x41401c81c4808b 0x19633e8010809b 0x274c12682951a3d 0x2c144f0899d12de) (w 0x166c118808280cf 0x1e340b987910e4a 0xbcc14a84e90a8e 0x270c4d889d31bfe)) (q (w 0x226446d899d12de 0x8dc5c382330086 0x4fc0338039026e 0x31c2034c6a50d4e) (w 0x20fc3c48b350e0e 0x3140038d7100d2 0x17ec0be818f027e 0x1141e480a700ca))) (q (q (w 0x16d443c40838576 0x102463c87010b72 0x19c28e8bc30082 0x1344258abb00d2) (w 0x1a9c003813f018a 0x5f415d80450d4a 0x20c2fc865f0bfa 0x19c286832880cf)) (q (w 0x19e04185f90cfa 0x42034cb5d12dd 0xf24286831307ce 0xc2c1a683d68107) (w 0x8c51f80a50d86 0x3644259804b000e 0x1f8455d87fb0456 0x213442588510fae)))) (q (q (q (w 0x28840688c0b0da2 0x291c15486d08097 0x212c1e68e8c813f 0x12c01c8137013e) (w 0x12e35286a7027e 0x270c4e9819d13d9 0x1c204fc3cd0686 0xe1447e80d11972)) (q (w 0x5dc126809f026e 0x314426884b0fc2 0xaec03386a5027e 0x1a9c0418a21008a) (w 0x1f603e83d6813f 0xe1406880710002 0xf3470940019442 0x1b5409f8001026e))) (q (q (w 0x197c2fc83c3013e 0x20c033836b0096 0x11406286a70576 0x31441eb40018d4a) (w 0x4dc1c288fd01a2 0x1f7c0ad81771152 0x1a9c510809f0002 0x197c2fc83c30d4a)) (q (w 0x19c1b580830096 0x602280c50576 0x39455483e107d1 0x192401c81371b16) (w 0x36bc3678c0b1b56 0x197c2fc80010ac2 0x1a9402280c50096 0xdac15d86a7027e)))))))) (q (q (q (q (q (q (q (w 0x274a000c08300ce 0x33cc000404b83ca 0x61e4805700ce 0x387a038c4e11295) (w 0x180c469408384ae 0x31406a88c6813f 0x22da082c5770ac6 0x27c4658615063e)) (q (w 0x234a095c50d11a6 0x1fdc2d3415b8c2a 0x4141c788de82db 0x234a082c4cd093a) (w 0x236c4538a430c92 0x5de41c86a50d52 0x58a0c7c6a9114d 0x3ac36185ab0872))) (q (q (w 0xcc46d8b93113e 0x1fd441c806b10aa 0x3c0c46f856d02ee 0x4ac45f849909ce) (w 0x1a9402188bb0fa6 0x1ae0c788c70d4e 0x3ae37982cb1799 0x22cc0ad88b700d6)) (q (w 0x5dc4598cf302ee 0x22ac15d80fe80d7 0x229c45988af0e0e 0x230c3548cf30072) (w 0x22ec24c84d30aee 0x294c018802f0066 0x27c465806b1622 0x4ac45f80d511be)))) (q (q (q (w 0x139c08240318d4e 0x231c35388bb0932 0x22fc0358b110062 0xbe01780330256) (w 0xc61ef850b0625 0xbc46b861311a5 0xce01b8c14805f 0x1ae0d08279025d)) (q (w 0x27e37a858d0b85 0xd3a019c61b0065 0x41616d82e10206 0x25b2095cf13139d) (w 0x282c4c289f51e6e 0x58e720898482b7 0x5de4c983bd131d 0x1ca20c7c0431471))) (q (q (w 0x10c39541bd8086 0x13e021804e8387 0x1c520e3c0430e61 0x1cd20f2c02f0086) (w 0x1ce2115c043005e 0x28d2119c02f0086 0x1c1211ac02f0086 0xbc3864285805e)) (q (w 0x10c01781c08597 0xb86017870e8383 0x1d42172c02f0e21 0x191a185c02f0086) (w 0x10c0484313805e 0xbc2cd4091805e 0x10c0178bae8653 0xbc0218020869f))))) (q (q (q (q (w 0xe1e01784808043 0xe3e017804308c1 0xef601780430ba5 0xf26021802f1651) (w 0xf2e01780430ab5 0xcd2158c0430561 0xbfa19ac02f0086 0x10c01242ff8086)) (q (w 0x10c06b4025805e 0x10c00140d7805e 0x10c16f4003805e 0xbc07942df805e) (w 0xbc02187a881e7 0xbc02183ba879f 0x10e021835a8777 0x2bda017c02f0105))) (q (q (w 0x2f3c1b44083840e 0xd6e11581bc840f 0xdc2142c2850379 0xb843ae43698606) (w 0x6aa1b8c39705c3 0x1fec0ff41ab8fae 0x24dc650896c87c3 0x644ef43e5981a)) (q (w 0x27ac4e88da10ac6 0xfb620389fc87d3 0x27f44a7829912d1 0xfb603f83ec87eb) (w 0x421fcc65f0c6e 0x1f1c11a436386c6 0x446fa86e48803 0x1544e74403844a)))) (q (q (q (w 0x1006200841880ab 0xd9e1b3868106c5 0x53e0a781530429 0x3c3c2398477001d) (w 0x3e5b6817f06aa 0x6065b6818102fd 0x92210ac3490fdd 0x44b189db049a)) (q (w 0x192424c82bb027e 0x7da124c6a513c2 0xe7412489c70062 0x1a9c4db41f793ba) (w 0x22944ee41f783ee 0x1f5c3f083e08493 0xf8641f8843073b 0x8d20fbc1f70491))) (q (q (w 0x2e8411242498cd6 0xee4247840a880f 0x6d40f981b68773 0x63470a80ae83e7) (w 0x18c5b283b503e6 0x2be02082b90772 0x90410d80cd1931 0x2bc0088191036e)) (q (w 0x289a066c0410572 0x5620c6cd3909de 0xf7c1844159858e 0x2cc0ac419196d2) (w 0x266414e896a8167 0x31400c81f682b3 0x15210dc56d0ac6 0x19244f4429d8c92)))))) (q (q (q (q (q (w 0x86c4e6429d853a 0x86c58c430993ce 0x1aa44a543b980aa 0x1744204cd33049a) (w 0xee44e489e50942 0xaa420186810612 0x7dc0c186e1054e 0xa741c285611816)) (q (w 0x386070813e8307 0x3514696815707f1 0x158464a80e0854f 0x1ac415386cd1816) (w 0x21f441c879b066e 0x197c56385fb0d4e 0x5dc09b86bd185e 0x20fa070c183053a))) (q (q (w 0x252c2c18295077a 0x15d415482550d52 0x1a0c1b389e50942 0x1b845b681f70662) (w 0x38406280190dca 0xa742b088871392 0xee40bb8183026e 0x418340e18612)) (q (w 0x60c00c80c50d52 0x302a153c0e10612 0xc2407082a716da 0x14940d940e18ac2) (w 0x6ce17a85cb0f42 0xaa20f6c2e503d9 0x1b9457483630366 0x4dc14e81770ac2)))) (q (q (q (w 0x384313807f0306 0x35420d9c01903ee 0x5da153cf2f0436 0x60c09b829d185e) (w 0x314070862700fe 0x279410d89ca81c3 0x3840d983d50307 0x1af400c870081c3)) (q (w 0x29414240e181c2 0x172c29141b38146 0xc24070807f03ee 0x1c43218305049a) (w 0x1141848177000e 0x38460582bb0552 0x180c0c1429d8d52 0x29d2154c9cf053a))) (q (q (w 0x3840fb82a90ac6 0x8f2070c29d0306 0x1544f44183821a 0xa7407082a6853b) (w 0x302c04d82a681c3 0x4da153c29d0d9a 0x1400082a98642 0x31460580390d52)) (q (w 0x1a9c0708561001a 0x1c2006c2a7000b 0x2d5c41c81dd1d9e 0xc2414e85cb0d4e) (w 0x1bcc1ed8137000a 0x3842b0800d018a 0x87c27e400d8d52 0xf741ec842b00e3))))) (q (q (q (q (w 0x6433d85fb0bf2 0x1f7c55181fe81c3 0x1d043f187430ff2 0x640b289d30942) (w 0x3a24126831f13da 0x30740d8804512de 0x14744aa86a71386 0x640fb80d50d52)) (q (w 0x14a20b2cc891d1a 0xaec014421f811a 0x14a404982b0854f 0x1edc0bd83bf0342) (w 0x2d4c3e98a9b1622 0x40429441a18936 0x1ee442687d70966 0xebc5a942e59096))) (q (q (w 0xc8632f85f88613 0x19c4b78e8908f9 0x1aa44aa8c1d0576 0x12c4ce86a71bfe) (w 0x28146208165141a 0x21341ce885080cf 0x12cc1d482de86cf 0x1f8454f884d16a6)) (q (w 0xd9c36842df8fbe 0x42c1e183210a3a 0xfec30189f705be 0x19c60e810913da) (w 0x3a344e181f70096 0x274c3538dff140a 0xc1a025c165141a 0x19e01c82a70d52)))) (q (q (q (w 0x166014800100b1 0x1aa46f0410b8d4e 0x12c01c81650216 0x162c64d404b8d4e) (w 0x142418f8c408217 0x12e7468a050096 0x105420881bf0509 0x6fe352804a82cb)) (q (w 0x212c55d86a90b05 0x1924006806708d2 0x314255803913d2 0x19e53783230032) (w 0x382183c03114dd 0x172c20440e1808a 0x29bc4b280e113ce 0x7dc24d89e90c92))) (q (q (w 0x6c4797432180ce 0x6c64f48a6f0642 0x2a6c06c800113cd 0x1afc30b8839125e) (w 0xc1c4e481b1018a 0x19c0fb89e90c92 0x9cc4b0406794ca 0x1fdc3ef800d1152)) (q (w 0x20fc3eb83cd1096 0x19c09f80c51656 0x31418f8e3481b3 0xc8c01441b18a12) (w 0x3640d8856703ee 0x12ac09b83cd1096 0x36609f8067018a 0xb3402080811e61))))))) (q (q (q (q (q (q (w 0x39d4368865f04ba 0x39d479c80c50ace 0xe40fb8567027e 0x19c06284ab01b2) (w 0x2f3c0d141b18062 0x38841668041019e 0x18fc178840d105e 0x1afc17e86c30a4e)) (q (w 0x212c55d87b9162e 0x4fc12e80310362 0xe40fb85670936 0x19c06284ab01b2) (w 0x31fc03d8206819f 0xbaa03dcf3119aa 0x31e442583f103f6 0x1ec00b8f3903aa))) (q (q (w 0xbf200bc49b0956 0xb340208017056e 0x159c09f825d0a3a 0x12ac06c803903ee) (w 0x5e0678067018a 0xb7c65c87f703fd 0x93427380f30a3a 0x5c1b5824b15ee)) (q (w 0x7dc2b3849b027e 0x31425580d90072 0x82a00bc0cf00ce 0x159c000807b8d7a) (w 0x12ac06c803903ee 0x5c0678067018a 0x17f433e8c3a802f 0x2c1400340cf8bf2)))) (q (q (q (w 0x3ce4258abb01b3 0x17ec21581d3033d 0x3cc3688f390cbe 0xe406783dd07b2) (w 0x3403d86a90552 0xc8c00b80c50956 0x26b200bc0170286 0x21343eb8b55160a)) (q (w 0x3bfa03dc84b1576 0x7da067c4ab0072 0x212c55d80cf00f6 0x2574447898a833f) (w 0xdb443983868347 0x4740f486d5077e 0x14a42d586bf0d86 0x1f5c3db87f7107e))) (q (q (w 0x13cc5aa87d3153e 0x31424d85670346 0x1d6411a411d833e 0x40410680ef81de) (w 0x266417a82dd05b6 0x12c425c86a1093e 0xeb422d81c517c2 0x4dc0cf861509e6)) (q (w 0x1f5c2558039046e 0x1fec41c879b107e 0x4740fb80cf1086 0x68e03380c5002e) (w 0xa540d8c6a91285 0x268c12a850d0e36 0x4dc062895d1316 0x2bb40d18039046e))))) (q (q (q (q (w 0xe406782371576 0x12ac0cf811d03ee 0x33e00b8067018a 0x48208ec649000d) (w 0x404d41218956 0x1aa425580290242 0x1fc48082fc8137 0x185c00089268243)) (q (w 0x1f5c3fd84710fba 0x159c090883f1086 0x2f8c1c7419f818a 0x2c14238896b0fa6) (w 0x1ec0908627033e 0x17b406285670936 0x67e5aa895c80f7 0x26c0fb801700f5))) (q (q (w 0x19a4238407b80ce 0x18d20d1c56708f2 0x1b420e2c40d0c7e 0x31403385670346) (w 0x1afc0e282fc8347 0x1f5c3db883f0a4e 0x1b4432f81a30fa6 0x19c06285670936)) (q (w 0x3124126830e8347 0x71c2e487a50e82 0x7a45aa88771352 0x149c29484370206) (w 0x2aec3dc86bf0d86 0x68c426884b0fae 0x3142b3849b06d6 0x7dc03d860700ce)))) (q (q (q (w 0x5e00b80cf0136 0x1ee046810101d9 0x31401c8cff03ed 0xf3c1b5842e8137) (w 0x49c32f866b110a 0x48436a86d1077e 0x149c294840d0136 0x7dc003849b0ace)) (q (w 0x3cc13b82d10072 0x31435e84ab0d52 0x5c06c88390f6e 0x139c47c409b80ce) (w 0x864335831315ee 0x7dc3688c1f10d6 0x2f8415d82a703ea 0x1aa40798345003a))) (q (q (w 0x20e43db80c50956 0x1c04d813705f6 0x19c09f801701b2 0x7415381f6819f) (w 0x26c09b80cf0936 0x5e00b84ab0d52 0x312c14685971595 0xaf428680c716ce)) (q (w 0xdf4372409b802e 0x3661ac86f3019f 0x20fc3f081231631 0x139c58c40f38d86) (w 0x3ce14580b701e6 0x314456287231779 0x3ca093cc2909ce 0x393c09b835f057a)))))) (q (q (q (q (q (w 0x1f5c00387dd024e 0x210c3fd883f0fc2 0x20e43db85290a4e 0x3424d80670d86) (w 0x5c00c81f70136 0x2c12079c0071a7e 0x5243db80071072 0x1aa47248aef01ca)) (q (w 0x3400c81f705e2 0x3cc00b809b01b2 0xf9c14384e28137 0x3ce5e482c881b3) (w 0x6c2093c6e9002d 0x2b7c4c5892700a6 0x343ee83590662 0x1c033809b02f2))) (q (q (w 0x3bfc42187fb002e 0x358404d8d550576 0x14e00b812706b2 0x14c34283630501) (w 0x14e04d82bd002e 0x5e436c86df019d 0x26c0a28280824f 0xe6a0a2c053057a)) (q (w 0x14c09381450dba 0x1f2029c0170136 0x1f62558a210d7a 0x17e204dc5f90786) (w 0x3542093c6db1a7a 0x1fec0938bc303fe 0x20fc42187d70fc2 0x3445680070d7e)))) (q (q (q (w 0x19c28e832301c2 0xe6a093c053002e 0x1a0a2c017166e 0x340a286db0136) (w 0x5c00c81f70936 0x224023409b824e 0x22600b809b0a1a 0x5c2868261008d)) (q (w 0x20fc22f81aa808f 0x22b417e846d1a6a 0xf0c12685f90cf6 0x1af403e83d700d2) (w 0x1c2558a210936 0x7dc09f8047001a 0x11e02980170032 0x3846a883e105f9))) (q (q (w 0x11c28e800700a6 0x1a60068067002e 0x1a146b585f71615 0x10420386e90e3a) (w 0x14740448069059a 0xc7c00b804701d6 0xd32023c0470a3a 0x1a641f8b9d1a06)) (q (w 0x139c62889191779 0x1ec12882e080fb 0x1f408f87411c9e 0x14a43ec85ab0716) (w 0x2e4c48c81230a4e 0x1edc3fd87f30966 0x20e442187d70fc2 0x139c24d8b05107e))))) (q (q (q (q (w 0x340038af708ae 0x5c00c81f700ce 0x11c68d400d808e 0x26e0238f1e8113) (w 0x20e407287b70291 0xd8411182fd05de 0x393c09b822918be 0x35042b082c90b92)) (q (w 0x5c00c81f70936 0x3604d800d0112 0x1f5c3a0824d033d 0x9342b540e18936) (w 0x20fc582896b135a 0x3424d85c901c2 0x640fb80670136 0x360448053002e))) (q (q (w 0x7dc24d811d1a65 0xafc033c0170032 0x14c02380890b92 0x19c2ef84dc8137) (w 0x26541268099052a 0x34379809b12ce 0x5c02980470112 0xc7c68b400d8d52)) (q (w 0x3cea00bc00d0a2e 0x92a023c24d067a 0x2aec085804701a6 0xc468d8e21162e) (w 0x35406280170212 0x5e00686a90a2e 0xcc432f8cbd00ad 0x15dc097822f0242)))) (q (q (q (w 0xe40fb80d5018a 0x2a6c6a884ab001a 0x5c0038b051072 0x1fc02640538286) (w 0x13606282bb0002 0x20431a80350371 0x149c0e4840d1692 0x20c75e81211e72)) (q (w 0x1edc1668041009a 0x1c58288391536 0x7dc24d80c500a6 0x35400b86a90072) (w 0x3467984ab001a 0xd628b8a66802f 0x14e09b80ff0189 0x35400b8109027e))) (q (q (w 0x20c6434057801a 0x14c425804d0052 0x15c0628137079a 0x12ac00680d5002e) (w 0x17c1254053827e 0xc47108047059a 0x392406286c31576 0x14c06a85170d52)) (q (w 0x3fc00b813f001a 0x5c09b80c5027e 0x4fa023c00d01aa 0x314023810901fe) (w 0x5c09b800d01aa 0x257406e898a802f 0x21c67986151356 0x4fc00b80010576))))))))) (q (q (q (q (q (q (q (q (w 0x3406a80c5000e 0x2bf400b800719b6 0x22c13f4001802e 0x5e0008bb2801b) (w 0x5a023c33d02d1 0x2a6c03640538d4e 0x15e41887fb104e 0x322202fc2c717d9)) (q (w 0x6fa033c9bb0002 0x50404f405380a6 0xce413e406d8a0e 0x126c39b407f830e) (w 0x1d040e040839382 0x257c0008ae0810f 0x38ec044c6a70d62 0x266000804a8117))) (q (q (w 0x1d60fb807513bd 0x4a4046810101dd 0x9ac16d8ddb041a 0x1ecc3d887870f3a) (w 0xb9a04dc2f3049e 0x1c64119409f8306 0x37626b870281a7 0x332070c33b0469)) (q (w 0xbfa066c5130166 0x122a077c3450456 0x3fe37a82c507fa 0x331a080c3530021) (w 0xad4140410b849a 0x47e0c182ee823b 0x43400941218396 0x1e4c5748010821b)))) (q (q (q (w 0x1e4c16441278dde 0x36047800c8287 0x138c6be85010521 0xc0c135408f818e) (w 0x5161518cc8818f 0x60e20a84110509 0x26120c3c0c51415 0x1d04788419f826e)) (q (w 0x6fa074c24f01d2 0x6ae5d981a38002 0x461f41b18576 0x1a9c0d886a50096) (w 0x57408f8bc48363 0x128478b84ce823f 0x7061e183e282bb 0x1d6c03d80c701d9))) (q (q (w 0x24c09283970596 0x1e1c3dc85290a4e 0x2134425869302a2 0x2c54089847d0f22) (w 0xdba063c24d052a 0x2c5c09f40ed99b2 0x10f458a884b1576 0xe40d88089018a)) (q (w 0x12c00086a7131a 0xdc403d41c58d4a 0x52c2948527011a 0x1e243a087b71a32) (w 0x115441f883909ba 0x93458b8305052a 0x144da86a9128a 0x6c404482d101a2))))) (q (q (q (q (w 0x263443d803900ea 0x1a9402580010d4e 0x1160228e84800b 0xb6016833b01bd) (w 0x3405488e70181 0x251414a852f06d2 0x183427d408d931a 0x1d1c11587e706ba)) (q (w 0x1a641bb40c18e8a 0x2a206fc1350b5a 0x2a614a80df0182 0x2a605484a9043d) (w 0x30612684a91841 0x14ac0a583970595 0x18341c940df8e82 0x1a74253818f0bea))) (q (q (w 0x1d6403d80c101be 0x8cc11a865f0f7e 0x2a42b085650dd2 0x1fc016808d0662) (w 0x1fec38f80451376 0x13743c487210f6e 0x20fc41c8843108a 0x2c5c182829508aa)) (q (w 0xb443588945049a 0xe403a81b10112 0x130c4c689b910f6 0x40e28005137e) (w 0x1aa435386a50096 0x26d451081c0800b 0x19f456f84450c02 0xd540808cbb018a)))) (q (q (q (w 0x1d40d8833106a6 0x1a9c00288fd0072 0x116352804b0002 0x2a632f8bab021d) (w 0x17ea060c67b0a61 0x1374022811500e2 0x23f449482971d0a 0x2a43548945049a)) (q (w 0x26ec00280c1018a 0x1a9402580011372 0x224353803900ea 0x18fc55b40458362) (w 0x2a4022891d1e72 0x31421e89b900ea 0x400289bb0182 0x1a9c01c86a50096))) (q (q (w 0x1447e89290c12 0x1a9c352804b0002 0x43538c3e800b 0x2ff43694045837e) (w 0x5a40be85fb0cbe 0x263419e86a9128a 0x4353804511fa 0x1406a80c5037e)) (q (w 0x1a9c00b81b10112 0x23f461f4005837e 0xc8c068873c802f 0xe42e586151342) (w 0x399441c8005137a 0x263400289bd137e 0x1aa44a2824d002e 0x68c0df81b10112)))))) (q (q (q (q (q (w 0x1a9c0d18bb30d4e 0xa847428210800b 0x24a43548945049e 0x6fc00086a7131a) (w 0xe60028017826e 0xaec04480e70099 0xf3442589bf0a36 0x4dc06a80c500a6)) (q (w 0x4353898d000a 0x11609f8039037e 0x11402580011889 0x6403a404d8d4a) (w 0x1415d801680a7 0x1a94522804a802f 0x26346188741107e 0xa406880070346))) (q (q (w 0x1a9c09f824f002e 0x2eca003c005026e 0x26ea00bc5ed0d4e 0x1c00b86a702f2) (w 0x1b8477682c8800f 0x1e0d18006802f 0xa54135802d0119 0x1a9c71e8945131a)) (q (w 0x21143c387890e3e 0x472486c3107e 0x22402686a50096 0x130c3548007163e) (w 0xe2014c005026e 0x32fc0be816108d6 0x2de43c486a9163e 0x1c7c1b7822d0f0e)))) (q (q (q (w 0x134179884710a6 0xa5400281370666 0xb60038089027e 0x214c166871f01d9) (w 0x58419980391152 0x4dc179878716f2 0x2c7c3c48cbf02fa 0x4fc14a86a9000a)) (q (w 0x3afa038c0070112 0x26d461a874f18da 0x10ec353830b0092 0xbcc3c3826b001a) (w 0x4fc14a86a9163e 0x1409b83330f12 0x159c01680070112 0x1c402685730ae2))) (q (q (w 0x16403a400d8052 0x3442687b50d4e 0x1409b8039009a 0x20fc36181be801b) (w 0x1409f813705e6 0x10461184ca805b 0x5842fe81b50786 0x11416686a716f2)) (q (w 0x1f843c382f30072 0x1d4250804d0436 0x1ac400681870032 0xb43c48c0902fa) (w 0x224199813f052a 0x1260028137000e 0x139c3a086a71861 0x1aa40028b1f0996))))) (q (q (q (q (w 0x1c026821b0fc2 0x17cc353806680b3 0x1aa458f80590e82 0x61c00c80750942) (w 0x1e2460486b1001a 0xccc09f8295005a 0x1409b80070112 0x1a9c4da400d8092)) (q (w 0x34352804b0002 0x3194025400d8052 0x1aa44a08005026e 0x2664244804502ee) (w 0xa4006898f09da 0x2632016c6a5009a 0x2f0c35386eb0132 0xe4006802d1316))) (q (q (w 0x212c54b81be805b 0x31442386a91282 0x263c0028137005a 0x2240268029001a) (w 0xc8c0d54007800e 0x212c54b813e801b 0x1409b89b9108e 0x1a9c00089b5018a)) (q (w 0x4243548dfc8053 0x1a9402580010052 0x3400380050112 0xd400340298d4e) (w 0x212c5868b22805b 0x251400e8a97032a 0x26d40628005026e 0x401689b9001a)))) (q (q (q (w 0x1aa400386a50096 0x635380290356 0x600080eb000d 0x5c14482270591) (w 0x2682002c0cf0dca 0x8fc35380010346 0x1e0a181268003 0x3672006c25507a5)) (q (w 0x79440940178002 0x1b8c06e86e8803b 0x43417740298002 0x17411e402d85ce) (w 0x1dfa01ac27b03b2 0xae414540398002 0x27a022c03906be 0xe201ac27b006a))) (q (q (w 0x450a40498572 0x13647680388097 0x1dc090832f0095 0x16600c804506be) (w 0x47c52d82af0efd 0xd7c0228059006a 0x2cfa033c0010032 0x280c0148e9f0cbe)) (q (w 0x23b43bf40718002 0x47c4fe8c9700e2 0x16401a802d0376 0x19c00c835f008a) (w 0x3594193402d8002 0x47c52d80290572 0xd7c0228059006a 0x47c026802d0032))))))) (q (q (q (q (q (q (w 0xd7c0228059006a 0xa60008d9d0032 0x274425083e90a4d 0xb6000801900ea) (w 0x2e54147839f0855 0x2db426b8acb0442 0x173c01240198032 0x177c48340258b9a)) (q (w 0x1162508d32806b 0xac2026c2051cfd 0x133c3cb8b15077e 0x1f8454d88810966) (w 0x20fc41c81330fae 0x16624c86c311f2 0x254a033c00113e9 0x44e040718002))) (q (q (w 0x2260008a0e80ef 0x26ba046c00113a1 0x450440998002 0x2a60008a02813f) (w 0x27f2060c00112d9 0x44cd40c58002 0x3460008894819f 0x24da06ac00113d5)) (q (w 0x431540dd8002 0x39e0008ace81bf 0x36da075c0010221 0x46ef40ed8002) (w 0x4360008a128213 0x3a7a087c0010869 0x474041118002 0x47e0008496822b)))) (q (q (q (w 0x118a090c00103c5 0x464b41358002 0x4fe000815a826f 0x58a021c0010085) (w 0x400741438002 0x52e00083e8801f 0x15ea0adc00107c9 0x41fa41638002)) (q (w 0x6000808282d3 0x19a041ccaf1151 0x53410141778c06 0xda41b7809303c2) (w 0x1e7438f810905b6 0x44c3c8884b10a6 0x33c06088b905e6 0x58c0cf80d500e2))) (q (q (w 0x16c5d34093963e 0x16e0ca8b2703e6 0x18644a18041039e 0x42660781630526) (w 0x3e402dc04100b5 0xa8c30289951332 0x303c0b182930212 0x42660a80dc81f3)) (q (w 0x1da089cdd7030d 0x2fc403b414d9d82 0x63e37683b282f3 0x8720acc1590151) (w 0x144c05941a38dda 0x47614f811c8167 0x6ca011c02301ad 0x134044401f803e))))) (q (q (q (q (w 0x2be28980ae809b 0x7aa06bc49b05c9 0x144c22441ab856a 0x42e14c810a8363) (w 0x6820d9c4a105bd 0x1a7c01241a18aee 0x6ee2108074804b 0x1d20dfc42900e9)) (q (w 0x109c03a41c18b22 0x71e29f8074838b 0x1d20e4c54300e9 0x161c03a41cb8b0a) (w 0x74e2a68074839f 0x1d207ac0f500e9 0x153c03a41d58a66 0x3de07b807483b3))) (q (q (w 0x1d20f0c53900e9 0x14ec03a41e38a6e 0x56290801480eb 0x155a009c5210025) (w 0xd440d541e58a42 0x6ce2bb81b28357 0x2392012c69d0049 0x93c58941e99072)) (q (w 0x4dc25084ac83d7 0x7ce04680c1033e 0x76c060829b01b9 0x149c3e382f883b7) (w 0x10e409985a5046a 0x2fc39185288267 0x12841e887c30eaa 0x640bf40bf88b2)))) (q (q (q (w 0x6633d86ed1b0e 0x3cc431871d0021 0x7be37681ee82ff 0x7d606286410151) (w 0xd8c34280f301b1 0x3040b1888881b3 0xc404c40f380e2 0x212415580dc83ef)) (q (w 0x70400841fb819e 0x5400980ac8383 0x67c01480c08027 0x3dc03a4015849a) (w 0x36606c817e815b 0x78a07bc0f703c1 0x52c5ea417f8392 0x7fe06280a9013e))) (q (q (w 0x1302101c2a50211 0x3d403a42058c26 0x1bec1d385c6840f 0x83610280c08417) (w 0x18d2108c1bb03c5 0x7f47564219838a 0x142c21141fd8486 0x2ac0df80748437)) (q (w 0x1d607a82ed0236 0x7f432d844b0415 0x146442d40ab8df6 0x46e01880410282) (w 0x134a0fec44f0815 0x8cc13c87bf072a 0xa0c5f18aed10be 0x20ec34e87df1096)))))) (q (q (q (q (q (w 0x23430180d507e6 0xec42f5420b8296 0x128c02782630f76 0x8ec3608ec917ce) (w 0x34d44008abb0fc6 0x197422581fc809f 0x121404081b90486 0x2bb432f819f0662)) (q (w 0x13c42586d1108e 0x82c69a80770a26 0x434018808d0296 0x18fc149809f0cae) (w 0x1c412680a901a2 0x20606a804107e6 0xbdc24e80b300ed 0x2d3c57680c504f2))) (q (q (w 0x1da0fec7df1096 0x87624c820b8d56 0x2245a9421f811a 0x177417b80b3029a) (w 0x7f454f87e3026e 0x834038824d02c6 0x52c04680d50226 0x7f60ad804b0062)) (q (w 0x7f203ac1d900e9 0x2a40258031043e 0x83410281130102 0x2372040c16302b6) (w 0x195a0fec5c90cd2 0x216a055c1410156 0x17c56c8241055a 0x50437d82f700a2)))) (q (q (q (w 0x20408d810c80a3 0x56c10281630526 0x2ac1b9885a8103 0x46e02081410a32) (w 0x1dc0468cad05ad 0x1724699849b0942 0x87e029800f00ce 0x2a40bbc03102ed)) (q (w 0x89e020885b0443 0xb42068835112d 0xdec2ac81770f6e 0x87c58288390082) (w 0x87e038824d013e 0xb40a5807d1a69 0x142c0a6807d811a 0x1edc10f82270a26))) (q (q (w 0x20fc41c87d70fc2 0x34431f809f160a 0x834038824d0152 0x20408d80d507e6) (w 0x814149816302b6 0x1bbc007804a843f 0x8140b18081043e 0x12cc05b850e801f)) (q (w 0x87e25084e71906 0x16aa105c0530416 0x82c09886ab0112 0x1f8c3fc87d30fbe) (w 0x52c25087410e7a 0x834038824d011a 0x58c0ad811b01aa 0x81409b86570526))))) (q (q (q (q (w 0x46e0408053001e 0x195c08d80070095 0x3e0b18081001e 0x3ac244883b02d9) (w 0x26405480d50296 0x10c42004081813e 0x103454d88851736 0x197c336866b0b9a)) (q (w 0x242c699846d1072 0x189c04f80a90d7e 0x10a075c5770942 0x4d205ec0bd0176) (w 0x114046400f801e 0x46e13385ea808b 0x2461a4834b0121 0xe9a0b6c1bb00c5))) (q (q (w 0x1bec75686cb0486 0x5b60b686348417 0xc4a10cc67d0431 0x8545f186d10cd6) (w 0x2f8c12486d0844f 0x7140084229842a 0x8de0d38635045b 0x19611b81a700c9)) (q (w 0x381c08081d51d2d 0x124c1924101839a 0x1bec10585490a2a 0x18ec0ab81b4834f) (w 0x6b400841d583ce 0x56c09a80410526 0x123c102810d02c6 0x81408641e7826a)))) (q (q (q (w 0x93408c81688417 0x466106820500e2 0x1ee408c85270375 0xf0c24c8c510fbe) (w 0x1014046814b0112 0x114c206820b0062 0x56c09a81a70082 0x79c1028163001e)) (q (w 0x46c25a4119829a 0x152c39e8aa30ffe 0x12640ea81f5026e 0xa4c018808d0112) (w 0x1041068071049a 0x58c0ad800f034e 0x12c0a68205033e 0x4d408c83a30882))) (q (q (w 0x3c365831700c2 0x4208cc6ab02c6 0x113410581ad013a 0x4d402082930232) (w 0x86a04ec16302b6 0x46628580411a1a 0x75208dcedb035d 0x19603080650376)) (q (w 0x5a409b8c47169d 0x8341028071049a 0x87c531806a82d3 0x1940a680890366) (w 0x225c1bd81690d56 0x104054820d0526 0x1bbc089806101aa 0x3c0d3814b013a)))))))) (q (q (q (q (q (q (w 0xc4046821d02c6 0x81409a815b0416 0x2340d9812280c3 0x2f1c01884e5016e) (w 0x4ec08b806717f6 0x159c24d81e503fa 0x864008406581aa 0x402035c041035a)) (q (w 0x4fc08d809d88ea 0x52c24c816900d6 0x8140548293011a 0x3c09a81a70082) (w 0x76403182430d9a 0x1ae0b1815b00c2 0x4d403580310415 0x1c4126829300ca))) (q (q (w 0x4d40d380a9041a 0x184102815b001e 0x572032c14d02c6 0x2340a58475026e) (w 0x142c05b80cb03ae 0x2f1c008835509ca 0x45c120838117f6 0x79402f805d0276)) (q (w 0xc940d380530dde 0x17c032811280bf 0x814038824d0526 0x56c0078135041a) (w 0x12a02fc06102c6 0x1aac02f40658062 0x1264032808c80bf 0x5a4032814a80d7)))) (q (q (q (w 0x69c10280a900d6 0x1bbc089815b026a 0x184192805f0d96 0x1aac0a68163001e) (w 0x180c053806680bf 0x4d410280a900be 0x22a40cf405f82b6 0x20e432f8a9b046e)) (q (w 0x192435f80eb1216 0x1c4126800f021a 0x17c04f80a9041a 0x4d41108205011a) (w 0x40c0784061840a 0x1794399832d04de 0x34cc25b8329098e 0x1f5c41c824d0932))) (q (q (w 0x1afc41f87890f0e 0x71c0f040cb8eb2 0x8cc3b680cb00ee 0x364c10a80a1046a) (w 0xffc54d8bfb016e 0x15fc2c081410a32 0x2340a588390aee 0x43432480310d7e)) (q (w 0x56c0d281630526 0x4d403880d1041a 0x81402f809f0152 0x462030c0610ac2) (w 0x1ac69940cb822e 0x27c1068071049a 0x17c030813703ea 0x110a035c205026a))))) (q (q (q (q (w 0x3c628980310082 0x3545a1804f1095 0x234035807701e2 0xfb408681370062) (w 0x58c149806103ea 0x1c412680d102b6 0x27c09a83f3041a 0x19a027c20500be)) (q (w 0x4dc2e4840d0192 0x14c04f8045005a 0x2c1441c87b700ca 0x1c4126800f0c92) (w 0x27c09a80a9041a 0x814027818700be 0xb5c120851e801f 0x3c0a086f50362))) (q (q (w 0x4d40ad81630526 0x3e102804f030e 0x5045fd80cb00d9 0x50428c885b0a32) (w 0x1fdc034402d8082 0x1f4c54f87d71622 0x4c43ef821e80c3 0x99436188f91576)) (q (w 0x52c04480610036 0x1c4068836b011a 0x14c04f814d0152 0x61c007802d01aa) (w 0x56c09a8205009e 0x5dc02f829302c6 0x3e10280a9026a 0xfb4334823700cd)))) (q (q (q (w 0x78a00dc65f0152 0xed41d0402d838a 0x37400580c0809f 0x67c3a08617049a) (w 0xfb452e887f109a 0x17e31380a9030e 0x34431681650c5d 0xfda030c62703ea)) (q (w 0x1a65b48aeb0d0e 0x12a035c33901c1 0x185c06e406d8866 0x158c2b389d48193) (w 0x3862f6804a8197 0x2722065c0cb0b4d 0x2a7411786d10ace 0x281c09789ce8203))) (q (q (w 0x281c19b89828207 0x1b603680388227 0x16a08bc0190095 0x46e02581198572) (w 0x13a091c0f505d1 0x464060404f837e 0x4fe126808a8277 0x234060824d00dd)) (q (w 0x260c1d589fa829b 0x57601889ac82b7 0x4d20b1c5cd03d9 0x2bc406e4165951a) (w 0x5de08c813482d3 0xf02080c18d0201 0x19da0d2c4250d0a 0x3d4176401d803a)))))) (q (q (q (q (w 0x6fc18d806301ee 0x3de0e4817f0376 0x30ca0b6c2f702d9 0xdfc07b417f8936) (w 0x3d45e940f7885a 0xdfc0b68011063a 0x3de07b842d039e 0x9140bd80d30e0d)) (q (w 0x34e54d8a53159a 0x172c107811912d5 0x27ec4df815f12a2 0x4520afcd390c26) (w 0x61c0548d130232 0x93409d41af81ba 0x6ba09dc4990e82 0x185c06e813b109a))) (q (q (w 0x1dc09b808d00e2 0x12c0af80c50152 0x6be35686ab026a 0x1cc111851105dd) (w 0x119426f81a91ca2 0x140c2d18553055a 0x6bc025803907be 0x16c0ac4073826a)) (q (w 0x46404541a98526 0x57e0af804a8363 0x67c5af84991e69 0xfb409b808d00e2) (w 0x3f40af80cf00ee 0x1cc09a86ab0d5a 0x40a039c13500ca 0x17b407b801d067e)))) (q (q (q (w 0x6a467d41038c4e 0x3dc0bd810282bf 0x2c4454d84670096 0x273c27586b3104e) (w 0x8bc07b804a8207 0x1acc4138a9b0206 0x36cc27586ad01f2 0x1cc35589bf139e)) (q (w 0xe2081cf090c26 0x46406e417b95e2 0x43c06f81688377 0x43c06f81ba82d3) (w 0x11f405d8162821f 0x30420b85e70c2e 0x126406780d1022a 0x46406380c082c7))) (q (q (w 0x4d407b85770072 0x126406782d100e6 0x1ab403886ab00ee 0x31e0258103011a) (w 0x209c12a8a53198d 0x44c359896b0792 0x13ac0d48af11306 0x94c0bc80390c26)) (w 0x197c31381350d56 0x7bc0730bda 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126038338654803130382508082),(1,465523227511554482182720107717173505802270),(2,9445881506802324406455),(3,1148557008704299201),(4,977387229528465495),(5,1040437629345521833),(6,29621708139352918277414934),(7,12215287865),(8,1687726),(9,815237304864120923),(10,77078319213354046896644147),(11,2064508),(12,1148557008972865761),(13,8707705445748268982362),(14,33854018603831621241389086),(15,25692477869176789232009237),(16,3136257270044453732370),(17,3136257265096450080786),(18,3813849395534700036205296175829909152198787076),(19,69822948220969),(20,1148556459149582519),(21,11363464596172608692259),(22,1058467972988395610),(23,1787965339641208836),(24,15503909065),(25,110513872085113),(26,1387163115082678325),(27,110513872085161),(28,168),(29,871612549930666694057675866189),(30,12886352043),(31,12396644407632502292552),(33,36270652577777240387076114),(34,64682143575892423724458034),(35,4686035980413466746918),(36,1515703),(37,230),(38,67707668182698231744897113),(39,8671010163268890681434),(40,42041642879673858437818161611480047752),(41,2089050),(42,117655261159519),(43,1697926885017321503),(44,2576175533993502998815242245906492),(45,8523301091144380113065),(47,345765270164853959781201255097961621897269),(48,60150000970799032473778193407108415506),(49,13691617436),(50,1761481),(51,15436021862),(52,9408879927317589729449),(53,1765453939245310007),(54,140201222922421),(55,29622150964808873643917362),(56,12080578612),(57,1144053409278337216),(58,76473228907119483810979930),(59,14228062292),(60,4611956265194912890900),(61,1270046982769172501),(62,2121229774400846813615601235530272834698285759245379321860),(63,93695551342177711003418671),(64,9298167937127311933548),(65,4686035996356653801525),(66,115465033918149040544563231),(67,17780412352524641137382975011207659524),(68,123159665344601),(69,1490998),(70,14362280022),(71,1040453574143205559),(72,520009945263114715100999895659087248195588),(73,304924906006038552103991813045833863741502),(75,792374714829109685930913316909),(76,13422755912),(77,53337524913571565908830741389195542581),(78,4787230565080937023368633322389594),(79,16912449656),(83,129208120058025),(84,983152),(85,8744810656960687382697),(86,8117477226222110130266),(87,7859245331036335579292),(89,959377234501902493),(90,1153061707440644271),(94,297131906443057227474093228055),(95,258939178791408028232273351853827782237508906327982103),(96,12214796342),(97,1067474620675244219),(98,15704457322),(99,76776124611457826415927423),(100,11275272305),(101,106394844035900464505225296),(102,8265100722256381141161),(103,12885884992),(104,983045),(105,562167573939988279667090927112294842564642),(106,15033368672),(107,14130629348860174704669),(108,140203236450487),(109,4169401061505367711817),(110,11275272232),(111,105556941905961),(112,103),(113,8301940162808614486164),(115,824250549083619368),(116,242663753787876050948525039647),(117,5111749090326507553344869875769394),(118,1144016572014461048),(119,7748821341412801958689319816511492),(120,571996308086417314935064674473),(121,93094372479804847201681428),(122,102814874558554),(123,4259788101845661853959661975651262826082394177),(124,105565196853305),(125,13355929156956256428111),(126,2080894),(127,140203236532417),(128,67707741676906461983891512),(130,777511577262194832877031866391),(131,62642404902179053321040163937266008068),(132,1376296),(133,115463853326546462927396911),(134,1884280),(135,8523301091140084113461),(136,864790092891226173),(138,1144019870683168831),(139,140204713009377),(140,1040442027727577257),(141,110513804992681),(142,127007419015351),(143,1376369),(144,1638513),(145,855787295844048986),(147,1148557008704356545),(149,963886876610920537),(151,1720444882751512638),(153,470968410057142044995956428420578411921441),(154,200),(155,15704457315),(156,1297089471455674396),(157,69955309012509571815035133823155871797),(158,1013420429225042077),(159,12214247475),(161,102266796179507),(162,11363739320697680707629),(164,1558297154224300058),(165,123159664590943),(166,4340886301627147922808846357676085),(167,128452426897001783578976291),(170,1638512),(171,102266125508775),(172,105565330997305),(173,15238064549458992578613),(174,127008022331464),(175,7626758000026784671625455371739221),(177,231992743356772824987102206977535740835851364022468642),(178,127008023158934),(179,1720444883556851791),(180,8781690616160838950965),(182,9335124487212507562074),(183,9408879927315576193145),(185,215427258796989490610053750803),(186,11476992165),(187,127006479409321),(188,1736788),(189,15973802167),(191,1531273906991308877),(192,140754603040999),(193,264946674236677399775751061508),(195,17046683768),(196,10847144907794660253730),(197,117661972242521),(198,123159664599129),(199,1148557009174143159),(200,127008023158985),(203,8818471514321869676680),(204,93701122830914401585725462),(206,4685909891720541683774),(207,12483231802),(208,2576091351350490230890853703360566),(209,9408979012005607694513),(210,9445881510652963971259),(211,9335115474517641142441),(213,7121289991998452072608),(214,8523265057948710543496),(215,1144053409278247104),(216,1040442027727462454),(217,12655038441751113818197),(222,1747438439814627332),(224,122609976328282),(225,1769956437951479812),(226,129206509461594),(229,123710025162842),(232,12544168821176234745927),(233,139103053652058),(236,139103053258842),(237,100066832949305),(238,117661972283475),(239,8265145766499529048200),(240,122060555894874),(244,1855551773201621045),(245,29621708116834920140546068),(246,252559716987521837669936152580),(247,1148557008704381118),(248,115463853326546462927396895),(249,4746613741813070789366387751452710),(250,15704457325),(251,127008022397000),(252,11363577186163292930067),(253,762640887598841737609629622325),(255,9298212978622083358840),(256,9445881497456609804470),(257,92367097372725),(259,990902981246558298),(263,4464553466435654311989),(264,1058467972988379226),(266,1720444884227645487),(267,1638521),(271,465562774214884620293956923643797911035989),(274,123160269340878),(275,7748194939520650084374801243447324),(276,118488824206725254811992119),(277,213860246470686),(278,129206240788570),(279,1720444884026613847),(281,217708537167902),(282,215509513912350),(284,13422764144),(285,208915598319661),(290,1720444884227727407),(291,105564995961004),(297,1720444882482896927),(301,227054654545955),(303,1860056470931300383),(310,9445746381771073052848),(312,16980066362),(321,1720444884227907663),(334,123159664525407),(341,127008022913193),(357,1787965338231652356),(359,1040445326933655747),(361,12986944727089064452127),(362,948299853193923863182257569851),(369,1040432681274646694),(379,139104127639708),(382,25503285373),(388,1531272257656758349),(394,112163139592379),(403,15436415097),(404,216060678782980),(405,13872496532316513378359),(410,38365678104085097101526777233995870625459228549124),(423,963211045193030827897044484118),(427,465523227511552004791115300514372415275012),(429,23576857594774246886965252),(430,12987016787981838778447),(436,96717644530288698027581469),(444,8523409194030191943830),(447,1139541563380555949),(449,131405465510039),(453,12617996333166656790595),(455,8376949636931952490052127621267486),(456,30830375736082308503060484),(460,128451984265228652957433923),(466,1071985916682657962),(477,1783477685348655150),(479,210015244501039),(482,103367843446410118131474505),(483,27985420401),(485,279798025736176287515788148740),(501,4612172461069321281586),(502,128651384258671),(503,38387859308217061452742711),(512,32039412254177979615526942),(523,11437274093764252966934),(526,12953493673),(534,16040943847),(547,1040455223477985478),(557,14094897809208430493775),(563,12618072894360322195535),(570,129758144356522),(573,131406673731798),(574,38387010757986372681130037),(586,563016479780905013),(590,12618144956902162472982),(594,12080586804),(598,29621708125842119395303462),(605,15436030064),(606,10847144936932121051175),(620,38387564218863626937344022),(687,1153061708313141463),(721,1040455223880638665),(724,7139905892230240631855293500473432),(756,242662847204281874212022796308),(806,1878059874593202226),(808,1474612),(899,11437553318590417379366),(901,1040453574143320214),(907,229256563531829),(911,3547457),(913,12617996333166656446483),(925,233103042428978),(926,227055728476210),(928,231453774987314),(929,235302065684530),(940,3219739),(950,3252519),(958,3514715),(963,3449141),(964,3449143),(965,3547445),(974,3416379),(987,3383643),(988,3416411),(997,96718234826095758131191840),(1003,3449173),(1008,3449175),(1009,229254751731762),(1021,3514721),(1025,3449189),(1026,11363487116369903132708),(1029,3416427),(1030,3481963),(1034,3481969),(1038,3137883),(1045,25301065836),(1059,14093884482798926389303),(1068,1630365194897940554),(1070,4686036004055584063548),(1088,15237582610421116452943),(1105,217903139613430014108099821588),(1110,15704498285),(1164,1531272257522278419),(1299,15033376864),(1313,1711436585125814325),(1314,1711436585461358645),(1321,3383607),(1322,12618117935304666701846),(1326,14093884491596361900119),(1327,11363757335096324431908),(1337,230905830973493),(1344,1630365194897940522),(1347,1342104578082299938),(1348,11437553315291949621286),(1355,229256563482677),(1357,3383679),(1359,3416405),(1360,229253677752355),(1361,3514709),(1362,4612231002365173882933),(1369,1148524020402397338),(1371,25703719020),(1373,3416445),(1384,3449209),(1387,3416373),(1395,130857387614409),(1400,130857387352233),(1401,869297544769233046),(1408,231452701007907),(1410,25502392433),(1416,3383639),(1418,1720444882952658999),(1419,208915598417973),(1423,102266796671027),(1430,11363739320698083385380),(1431,25502392427),(1435,140203773452479),(1436,38387453335714659312222246),(1448,12986944727088997507152),(1450,1531277205727518793),(1455,1720444884026400827),(1456,3615958201949028384818),(1460,1040453574143418569),(1468,11363464597822077575204),(1481,1531277205459083332),(1486,15495828025202067570717),(1490,1040437629546848425),(1494,4612231013361833705528),(1502,3652793136153727483908),(1511,1062978717293699247),(1513,103366643802266),(1518,12617996334815991488582),(1519,12618144953603694714950),(1521,1720444883153903647),(1522,11437481256048577101871),(1523,208915598319645),(1528,14228070484),(1529,9445872482560438034601),(1547,1376377),(1557,869297544769233062),(1558,229255087276082),(1561,1531272257522516045),(1572,4685914399168258334775),(1592,109964048605248),(1595,209463542431794),(1596,7969948313477736579208),(1600,869299194237984938),(1615,1144019870683103295),(1617,127008023060663),(1640,12987016787981838770249),(1648,11806208975238511067165),(1652,4464553466435654320178),(1663,945890769034245210117151350866),(1664,11363640236558076231700),(1666,115463853326510728799469599),(1673,1720444884228071486),(1691,115158154280077014652608565),(1692,14362288214),(1700,767580859659038056000489144342),(1707,1148544911525994665),(1723,127006546518185),(1735,12618117935304666701894),(1740,16912449657),(1753,117661972168787),(1757,17046683769),(1758,16913350765),(1762,208922913775676),(1766,12483239994),(1772,932350688801276086),(1773,11584848046354197815322),(1802,106664910143639),(1855,1008922878186299481),(1857,14094366420192233250910),(1879,572025879535648830),(1892,25502392397),(1904,1297089471455658007),(1911,1558295504554115098),(1921,12544182333624451244061),(1924,12885893184),(1941,239462111712264469002336358348481760792121526676840466),(1945,105564391481408),(1948,14094370921041806483550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2476082 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5e401c861302bd 0x3dc081c84d15a2 0x31c69c81350d56 0x373207bcf090096) (w 0x12c69c810316be 0x4d407b8f090d56 0x173405e40f7818e 0x96c39e8d490207)) (q (w 0x3040a1819f14a6 0x2bc435680ec8227 0x338409c415f80ce 0x44c3d7869706ea) (w 0x1dc24c85a102be 0xcdc334865f0d56 0x94c115875f033e 0x2a4336866b019e))) (q (q (w 0x4e609e81da8227 0x4f60b486ad00e1 0x19a4033865f0226 0x173c08141138152) (w 0x50c06087411a92 0x1dc24c817b0f12 0x213409e808d0d56 0x19ac33680670226)) (q (w 0x2a4063865f0cd2 0x3b82081c0f7011a 0x44e11887cb19c2 0x1d84089861703d9) (w 0x17242e680bb0652 0x2ce43a08d4902a2 0xcdc06881430182 0x214c38f884d0f12)))) (q (q (q (w 0x44e067819f16be 0x1684089811b0071 0x1aac03b8499026a 0x2a40638103011a) (w 0x5c40ab410381ee 0xf601e81b70372 0xf431b8475032d 0x76c09c804105ee)) (q (w 0xf614980cf001e 0xe4025819505c5 0x3dc0818293007a 0x3f40398135018e) (w 0x1ce573804a807b 0x140c02583df088d 0x3de1ef8600818f 0xf2081c1f90651))) (q (q (w 0x3c0a01ec135018e 0xc40aa41138936 0x4f60d781398c26 0x1acc10b8ca302b1) (w 0x4f609e804a82a3 0x2620abc1150da5 0x55c30a815f9946 0x31452e808d07da)) (q (w 0xf406a80a901fa 0x54c1c84157827a 0x136426587e3012a 0x224046814b0932) (w 0xc403b80d501a2 0x1f84405862d0c5e 0x2640ab884d1096 0x1aac05481370c2a))))) (q (q (q (q (w 0x4f406283ed03ea 0x12c2f6803d01fa 0x4f601e8a26812b 0xa740bd8c9f0da9) (w 0x54e32f803d01fa 0x3f438386ad12a1 0x3dc11c415792d6 0x294c32f815702fa)) (q (w 0x26fc27a8151104e 0x54c0bd86ab027a 0xa7436840f78cbe 0x1c2c4d6415381fa) (w 0x1b5c05b86190ac2 0x4d20abcc9f0332 0x294c0ab81699946 0x54c0a886ad104e))) (q (q (w 0x13d401e80fd01ee 0x3de09e86ab137e 0xcac10b81b10071 0x26fc07b884d15a2) (w 0x3de309813d0d56 0x3d40f08bd30381 0xdfc0b681d9063a 0x54611385aa827b)) (q (w 0x3de02580f71e11 0xbcc04d869706dd 0x159c367813d033e 0x19ac32f80d50296) (w 0x26204dc0710152 0x7ec3c38ca3066a 0x34404a813d033e 0x2a401e80d5019e)))) (q (q (q (w 0x54e35580f700ee 0x48a0abc6d501f9 0x48e1bf816d063a 0x6cc00183ad0341) (w 0xe03b8089011a 0xc65180db0131 0xcdc1a0819f0246 0x2c5406081570662)) (q (w 0x1aac03b80d5019e 0x19c336866b0cbe 0x2a401e80fd0cd2 0x33c04d809501ee) (w 0xf407e809501ee 0x19c0bd800e81b7 0x180430b80e682af 0x67458083c302c6))) (q (q (w 0x1e24033808d0932 0x54c09e809281cf 0x254313803d01fa 0x2620a9c0f700e2) (w 0x39c0a98b5515ce 0x1aac03b80a901aa 0x3f407b806700e2 0x57a0a9c7d7007a)) (q (w 0x67c091800316aa 0x45419b8341067a 0x21343eb81530662 0x1ab40ab809b01b6) (w 0x19a4335866d00ce 0x33c04a80fd0cbe 0x1dc054803d01aa 0x53a001c0f70d56)))))) (q (q (q (q (q (w 0x4cc1c88741067e 0xd7439183cb177a 0x32c5ef85ab0962 0x23406b817f05a6) (w 0x1f8442780d10112 0x1f5c5aa88510ff6 0x1ee42938149109a 0x126c06a85671096)) (q (w 0x2d5404c803100ee 0x32e15580ec8137 0x45419b808f033d 0x3f40a58561019e) (w 0x1b4c047c03d01ee 0x3f4368800301fa 0x28c79540d78006 0x3cc04b826905b6))) (q (q (w 0x32c12782f31bb6 0x55c09e8369033e 0x1dc06780950c4e 0x1ab403885ed0d56) (w 0x212c3ce884d0f0e 0x23c06b88530e3e 0x35407e85670296 0x254216803d01ee)) (q (w 0xdfc03a816c811f 0xbc41798131033e 0x39c118836f06ea 0x2a406a80cf01fa) (w 0x214c38f884d00e2 0x17b40ab808f01ae 0x3dc35580770d5a 0x67a03ac03d012a)))) (q (q (q (w 0x1d419883370246 0x25407b80cf01fa 0x24a03ac095085a 0x3f40cf833703f6) (w 0x4f2049c071019e 0x189c03a8093085a 0x3dc356803d012a 0x23c06b884d0f0e)) (q (w 0x25431380fd0136 0x2a401e80d5019e 0x17b400186ab00ee 0x35c42687d701ee) (w 0xf60e982108007 0x522001c0030095 0x2a7c3dc84b300f6 0x76403140758936))) (q (q (w 0x100201ec03d03c2 0x149c1df8167071a 0xe3c3fd803b0962 0x15c54f87b91536) (w 0x126c41488271062 0x184c0ac403b8ace 0x63c59b81ee80af 0xe2c0e880be80f7)) (q (w 0x158c6c78a5516a2 0x1aac0c5408f8962 0x25627a8a268127 0x4d203dc07b0095) (w 0x6940f7409786f2 0x13cc0fb409b8dda 0x2fe3558bf08147 0xe241cc83c318f1))))) (q (q (q (q (w 0x146402080210306 0x2cb40a2802b003e 0x55449a81130612 0x5cc2f484ad0e76) (w 0x172c30d87d30f06 0x27ec4b5815b139e 0x184c179849b1122 0x3e43288053163e)) (q (w 0x7bc19886ab1e12 0x6404d82710d5a 0x25a00cc003017e 0x862c6855f0706) (w 0x7bc6ec86ed0032 0x6604980030136 0x64049c0b506c9 0xc37681ef0136))) (q (q (w 0x66001807b0096 0x5ac5f2846706b5 0x5fc5bc802b00c2 0x1f4c3c1880d014a) (w 0x3a40f5878f0fbe 0x5cc3f1873d0e76 0x126c068808d03e6 0x31409b80c1049a)) (q (w 0x67c1798021033e 0x7bc04d82010662 0x1dc06786ed0ca2 0x3c00180530d56) (w 0x2012010c0190d5a 0x60a015c16b0602 0x4b413e852d030a 0x8ac03581250172)))) (q (q (q (w 0xac0de81c3069e 0x1fc089817f01f6 0x1f4c3c1877d101a 0x1cf43a1873b0f1e) (w 0x34401080670002 0x1aac03b849b019e 0x1944060824d001e 0x31409b81f50d5a)) (q (w 0x600180530032 0x23400684c5010d 0x304126849b01a2 0xcc40cf809305e6) (w 0x194402981ef0136 0x1dc06780030dda 0x434356800f0d56 0x6406281370002))) (q (q (w 0xc03d8003022e 0x3600f8d008003 0x5fc0a28aa10b9a 0x1acc4148ad7153e) (w 0x4fc3f140198d3e 0x3c2435988290032 0x1944029817901f2 0x6424d81788033)) (q (w 0x2540bc401980a6 0x400186ab0032 0x3640ee40198d5a 0x23c4e7401f8d9a) (w 0x14c4f482d301b2 0x184c58885ed04ee 0x20c43fd88270f72 0x863598829153e))))))) (q (q (q (q (q (q (w 0x266463881191e65 0x5ea00fc01f0042 0x3e400f40218cf6 0xc00c86ad0002) (w 0x7e02580bf0d56 0x224026816f064d 0xc3558019003e 0x2a8401140198002)) (q (w 0x14c24d80c10056 0x46401c401f95ae 0x12c404c801f0047 0x2a7c0898b551232) (w 0x14c06a849b019e 0x29418188a2803f 0xac0128b60809b 0xe8c5c987db0f16))) (q (q (w 0x121c1e18041080a 0x52c5a884cb08fe 0x13416980d1011a 0x126c06a80c1049a) (w 0x48401c8031004b 0x2a40298077019e 0x334401180988057 0x1fdc01580d9011a)) (q (w 0x2a400f878f0fbe 0x194402980d500ee 0x400c86ab0d5a 0x5dc08440038006) (w 0x1944001800f01be 0x12a001c04b0d5a 0x35403b80890146 0x1aac00080190006)))) (q (q (q (w 0xe6bb80388003 0x6609a80330001 0x17a4050814101c5 0x7e30d85cb126a) (w 0x7c4fd80a70071 0x25ac6d98951049a 0x3c3558001137e 0x6630981350032)) (q (w 0x640008d77182d 0x107449a40198096 0x31c09a401f8c36 0x9c25e8a888047) (w 0x27cc1268c2c804f 0x62015c96b12a2 0x13dc0ae40198046 0x1aac095804d937e))) (q (q (w 0x6602580190c26 0x1040d380510155 0x260a028c001058e 0x1864b5829d07de) (w 0xbdc03181cd0139 0x18e00081d903a6 0xbdc5f9822d040d 0x19e03180010d92)) (q (w 0x81c01e81c50449 0x4201ec05d01ea 0xdfc0b6402d805a 0xb40e0847b007a) (w 0xb60318067179e 0x2f8c114875900e9 0x418b802c807b 0xce0198216805b))))) (q (q (q (q (w 0x22042f6810b0039 0xac54d8a5304be 0x1acc2508829104e 0x25ac0c689cf0202) (w 0x1aca015c951001e 0x1aac4df84f50076 0x3c313801913d2 0xec01680388077)) (q (w 0x401986130032 0x17601881348077 0x33a44e780638976 0x254412686ab137e) (w 0x27ec2e5896b001e 0x184c00f86130076 0x634030401f8002 0x7c00c800f00c6))) (q (q (w 0x6600080330c26 0x12c00c8d770001 0x60200ccdbb0072 0x77a00fc0010dde) (w 0xf0c09a80410012 0x27ec25085cb00de 0x27a40c68055139e 0x3fc0038127003e)) (q (w 0x25ac126800100a6 0x12c00c86510c26 0xacc1ac8004800f 0x9b2002c0010dde) (w 0x1c1ac80050346 0xe400080190dde 0x17402540058d5a 0x18540328098800f)))) (q (q (q (w 0x6600280098152 0x35dc09a851900a1 0xf401640338002 0x1f844268847033e) (w 0x35404680a90fbe 0x22400280770296 0x2074114403b8032 0xf65de83290a4e)) (q (w 0x21340cf831719fd 0xf43a08c490fda 0x1406880a90002 0x9c1048104807b) (w 0xb2c3b58a890eb6 0x173419487890f3a 0x3124426884b0b9e 0xb40cf88470686))) (q (q (w 0x1c4007824d007a 0x127426580bb006e 0x1dc04484990076 0x17b404680d10002) (w 0x30400c814b01aa 0x140c3813507e6 0x7e3558033003e 0x1b3402f803700e1)) (q (w 0x9e03b849901aa 0xb1c02085a9043d 0x1f7c3fb8aa30746 0x1f8c3a18b610786) (w 0x1074328824d029a 0x1264013818700a6 0x23400080770112 0x30400c814b01aa)))))) (q (q (q (q (q (w 0x31409b86ab000a 0x140198135003e 0xe402580011aee 0x160e585a28003) (w 0x6618680a500f1 0x56000824f0029 0x173c2e68c330019 0x232006c69f0d3a)) (q (w 0x35404f814b00b2 0x366200fc001030e 0x2c4c140278002 0x9c54b80390c26) (w 0x273a016c6b31052 0x22c309800d041e 0x2a7c01680270476 0x1acc4148ad71576))) (q (q (w 0x5e0008016801b 0x9e32880c70019 0x184c026402d8316 0x80a013c027005a) (w 0x9c016c00f1aee 0x9e02581350ca2 0xc44b5812b1549 0x4d430989990232)) (q (w 0x9c32880170072 0x39fa013c1790096 0x32019c0890062 0x129401981350062) (w 0x1c5c4cc400d804e 0xcc35986131052 0x5c01384a5001a 0x3401680f8801b)))) (q (q (q (w 0x360258179094a 0x9e00083c7013d 0xce0008b05013d 0x4dc01180eb0119) (w 0x35dc060824d07d6 0xe404f80a90c92 0x177c081403b8002 0x341410a8741046a)) (q (w 0xa0c6bb80c1049a 0xec002808d0932 0x20fc3c3878f01a2 0x4d4013884b0066) (w 0x34a013c0a90072 0x2c0408c80c1022a 0x61c2f680a90936 0xd409d403b819e))) (q (q (w 0x44401d8005011a 0x20fc41c8787004e 0x1dc038809f0066 0x185c09a8039030e) (w 0x9e000800d0152 0x5609b80150e79 0x23452f85df0275 0x33c08c80310182)) (q (w 0x1e1c01c813501fe 0x1c401386bf107e 0x27c054864900ee 0x43a013c001001a) (w 0x1c401c81351aee 0x9e013800f001a 0x3540a5808902a1 0x30412680190062))))) (q (q (q (q (w 0x1c41b580391aee 0x20e454d86150132 0x1dc35f88430ff6 0x27c0548649004e) (w 0x66000800d030e 0x4440188089003d 0x185404c8019019e 0x1dc04f80a9004e)) (q (w 0xe200cc001001a 0x1f200fc0191aae 0x7c060824d0062 0x1f8430a809901a2) (w 0x1c400c88390f6e 0x192435f883f0fae 0x35403b809f0152 0x7e000800d004e))) (q (q (w 0xc408c80890049 0x7c067861701ba 0x264038801900a6 0x20fc3f087890c2a) (w 0x1dc35f88430ff6 0x27c0548649004e 0x3a00cc001001a 0x1c400c810f0006)) (q (w 0x3405486150132 0x72001c00d021a 0x8bc04283c50426 0x2a6c27884a1025e) (w 0x41c359400d9622 0x760008a048033 0x344d682c701e1 0x19342f68003139e)))) (q (q (q (w 0x31c4138829139e 0x4d4005808b049a 0x364148a971306 0x8d44d684f908b5) (w 0xefc0e181f10322 0x2cbc764896b0056 0x260c4f4800b0ace 0xe4001800d1122)) (q (w 0x209c5298a9b152e 0x8ec5f388310ff6 0x7425288291576 0x345398998801b) (w 0x3600e84a515a2 0x3c40d680af0021 0xc16380b30082 0x1740c64011826a))) (q (q (w 0x3435980390022 0x21742ed847c803f 0x15dc08c8c9f12d6 0x266418289cf0942) (w 0xe425281350046 0x2572011c01f003a 0x262c1558b171a6e 0x8c0c6803109ca)) (q (w 0x343598619003e 0x281c01c84a5003a 0x2c048896a801b 0x8ec76489830daa) (w 0x2a5c54d87fb173a 0x209c4188ad11576 0xa740c686b31052 0x7402e89e91122)))))))) (q (q (q (q (q (q (w 0x7e01c84a50022 0x46474184c50331 0x20fc41c87891536 0xe46de8dc5175a) (w 0x129400f8999060a 0x29c00089cf140a 0x4d40068039000a 0x6440c68494800b)) (q (w 0x4d40008a051332 0x7c00184a5000a 0x22b2002c613140e 0x16345b4400d814e) (w 0x260c0ad81e8803f 0x93463b8a428047 0xa407f896b1332 0x44fd85cb0046))) (q (q (w 0x7c4e784a1014e 0x14c0018135001a 0xe400e80050ca2 0x273c0c68018801b) (w 0x193c2ed867b00e6 0x27a44488053115a 0xc40c64019826a 0x1afc41f8ad10d66)) (q (w 0x7400681350032 0x160258613000a 0x36f2006c001013d 0x401440198002) (w 0x7e0008080803b 0x7fa011c00101d5 0x1400440018002 0x3041988ba48013)))) (q (q (q (w 0x3417d808310ba 0x18cc06180ac804b 0x197c1d2801b009e 0x2a432480228037) (w 0xcc400d4023801a 0x2adc36a86d11e72 0x2340a581870046 0x30400680a90c92)) (q (w 0x934000810d0016 0x940cf800b0182 0x43401c81350c92 0xc004814b0152) (w 0x140c38071001a 0x30432f8af08003 0x6440a58b150da2 0x4340c38003026a))) (q (q (w 0x20e454d861701ba 0x1c400680a9148a 0x60028001019e 0x128400a80a701b9) (w 0x185c0258069011a 0x2c1441c8039026a 0x1c400680030152 0x260008053000a)) (q (w 0x14a200dc1290a4d 0x8e35f88390f6e 0x962c083470da9 0x1944002802d0095) (w 0xa60a38188804f 0x44015c0270219 0x9c054811f0002 0x12c07f80088003))))) (q (q (q (q (w 0x33406440018002 0xc000800f0152 0x3a004c135004e 0x4601580011aee) (w 0x38541db841b059d 0x30ac57983150336 0x4407681ab023a 0x2414980270282)) (q (w 0xc000800f0056 0x6004802b01fe 0x1600080f90009 0xa004c1690095) (w 0x105c05b804b02ca 0x30408a8a730f12 0x33c038800d0012 0x3e3668001000a))) (q (q (w 0x297a008c0010235 0x4406080470052 0xa0c12282330eda 0x20e43c38a9b04a6) (w 0x185c5228039107e 0x3402585ed026a 0x2a400080cf00e2 0x3e002800f011a)) (q (w 0x23425080210029 0x3c0c380530012 0x3452288390096 0x1406780a900e2) (w 0x1a402240118002 0x14c02581350bbe 0xc126800f030e 0x297c30b80dd0c92)))) (q (q (q (w 0x2a4522883f0f0e 0x30400080cf00e2 0x6002800d0022 0x1b400040038d5e) (w 0x360c586b2800b 0x3e01c841d0001 0x5d413a80b10025 0x14c55983551902)) (q (w 0x4600082c10622 0x2009c2c30001 0x9d400040158632 0x9e01b80008043) (w 0x12a000cab30001 0x16c09a40298272 0x12c00780490072 0x4d405380188057))) (q (q (w 0x3200cc04b0072 0xa400780571056 0x5c01580190006 0x2a2014c0d1001b) (w 0x440a1402b801a 0x343248053008a 0x7c013802b002e 0x6c7774011801a)) (q (w 0x29c025401b8936 0x31200fc039026a 0x18ba013c01f001a 0x21043a0880d05b2) (w 0x9468980ef107e 0x23424c82d50506 0x9c00c818707da 0x3401580170052)))))) (q (q (q (q (w 0xc03b8009003e 0x7c006819f026e 0x2400580c88013 0x26015800d0096) (w 0x2430a81190131 0xe4015804b001a 0x3c08a8eae8013 0x64004818707da)) (q (w 0x26006801f002e 0x1584011400b80a6 0x41aa80e50dd2 0x2c00c80170936) (w 0xd5c00d40018012 0x64c123400f8776 0x840da81b9002a 0x58405080130082))) (q (q (w 0x126c09b85eb096e 0x12c03b86150132 0xac00680190016 0x3c0214013803e) (w 0x4c1d480bd005e 0x50c12b82590002 0x304039808d008a 0x185404c8039000a)) (q (w 0x200c3eb87e10f6e 0x126c17e883f1072 0x1994333800300ee 0xa407081370cbe) (w 0x6400b800d0016 0x7c01580270012 0x4dc07f80108003 0x64004804b003a)))) (q (q (q (w 0x2f72007c00d003e 0x1a6c01f856309ce 0xbc3bb87cf150e 0xea41d784130722) (w 0x20340098a8110b2 0x200c3eb87e1102a 0x96441f8841001e 0xbf40a1825504ae)) (q (w 0x304001807707d6 0x4dc1f98039000a 0x2c003808d0002 0x384014802b0032) (w 0x7c00b800d004e 0x1350012 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h46 h50 h52 h58 h59 h61 h64 h76 h79 h114 h120 h122 h123 h125
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476082 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1110,Z4161,Z1110,Z1110⟩,(R Z1846 u116 116),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3920,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1346 u59 59),Z2016,Z2846⟩,⟨⟨(R u6 Z638 6),Z3996,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1492,(R u76 Z2253 76),(R Z3314 u120 120)⟩,⟨⟨Z903,Z4085,Z903,Z903⟩,Z1636,Z2401,Z3547⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3840,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1150 71),Z1886,(R u52 Z2665 52)⟩,⟨⟨Z421,Z3942,Z421,Z421⟩,Z1386,(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z694 7),Z4033,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1519,Z2276,Z3341⟩,⟨⟨Z947,Z4102,Z947,Z947⟩,(R (R Z1687 u105 105) u113 113),Z2435,Z3596⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3877,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1194,(R u70 Z1938 70),(R u50 Z2754 50)⟩,⟨⟨(R Z496 u12 12),Z3960,(R Z496 u12 12),(R Z496 u12 12)⟩,(R u76 Z1413 76),(R Z2165 u105 105),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u76 Z784 76),Z4050,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1544,Z2357,Z3401⟩,⟨⟨Z1022,Z4120,Z1022,Z1022⟩,(R Z1745 u114 114),Z2483,Z3647⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3902,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1277,(R u7 Z1974 7),Z2807⟩,⟨⟨(R u76 Z578 76),Z3978,(R u76 Z578 76),(R u76 Z578 76)⟩,(R Z1454 u61 61),(R Z2221 u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z845,Z4067,Z845,Z845⟩,Z1575,Z2382,Z3470⟩,⟨⟨(R u6 Z1060 6),Z4138,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1783,(R u50 Z2547 50),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1122 7),Z4165,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1850 u116 116),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3924,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1370 u89 89) u123 123),Z2028,(R Z2853 u120 120)⟩,⟨⟨(R u6 Z650 6),Z4003,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1497,Z2257,Z3319⟩,⟨⟨Z921,Z4089,Z921,Z921⟩,Z1640,Z2411,Z3569⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3859,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1156 71),Z1895,Z2712⟩,⟨⟨(R Z443 u12 12),Z3948,(R Z443 u12 12),(R Z443 u12 12)⟩,(R Z1398 u12 12),(R u57 Z2083 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u7 Z701 7),Z4037,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1529,(R (R Z2299 u46 46) u61 61),Z3372⟩,⟨⟨(R u52 Z958 52),Z4107,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u50 Z1701 50),(R Z2457 u46 46),Z3610⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3881,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1214 u120 120),(R u70 Z1946 70),(R u50 Z2764 50)⟩,⟨⟨Z516,Z3964,Z516,Z516⟩,Z1419,Z2188,(R u122 Z3195 122)⟩,⟨⟨(R u1 Z798 1),Z4054,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1552,Z2361,Z3415⟩,⟨⟨Z1034,Z4124,Z1034,Z1034⟩,Z1757,(R u57 (R u50 Z2490 50) 57),Z3666⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3908,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1291 u58 58),(R u71 Z1988 71),Z2811⟩,⟨⟨Z596,Z3984,Z596,Z596⟩,(R (R Z1477 u89 89) u125 125),Z2225,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u50 Z860 50),Z4072,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1585 u79 79),Z2386,Z3477⟩,⟨⟨(R u6 Z1077 6),(R Z4143 u120 120),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1794,(R u52 (R u50 Z2557 50) 52),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1129 7),Z1860,(R u52 Z2656 52)⟩,⟨⟨(R u1 Z377 1),(R Z3931 u120 120),(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1374 u89 89) u123 123),Z2042,(R Z2857 u120 120)⟩,⟨⟨(R u70 Z670 70),(R Z4008 u120 120),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1508,(R u76 Z2262 76),Z3325⟩,⟨⟨Z929,Z4093,Z929,Z929⟩,(R u1 Z1653 1),Z2419,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1172,Z1905,Z2729⟩,⟨⟨(R u76 Z459 76),Z3952,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1405,(R (R Z2138 u46 46) u58 58),Z3052⟩,⟨⟨Z739,Z4042,Z739,Z739⟩,Z1534,Z2306,Z3378⟩,⟨⟨(R Z999 u116 116),Z4111,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1715,(R (R Z2461 u46 46) u64 64),Z3615⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3885,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1225 57),(R u70 Z1951 70),(R u50 Z2771 50)⟩,⟨⟨(R u76 Z560 76),Z3970,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1428,(R Z2194 u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z808 1),(R Z4059 u120 120),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1561,Z2369,Z3425⟩,⟨⟨Z1043,Z4129,Z1043,Z1043⟩,Z1769,(R u57 Z2499 57),Z3696⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3912,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1295 u58 58),(R u71 Z1997 71),Z2818⟩,⟨⟨(R Z604 u5 5),Z3988,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1481,Z2231,Z3296⟩,⟨⟨Z882,Z4076,Z882,Z882⟩,(R Z1610 u64 64),Z2390,Z3509⟩,⟨⟨(R u70 Z1093 70),Z4153,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1798,Z2606,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1142 71),(R Z1875 u5 5),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨(R u65 Z396 65),Z3935,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1379,(R u57 Z2067 57),(R u52 Z2878 52)⟩,⟨⟨(R u70 Z679 70),Z4012,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1512,(R u76 Z2267 76),Z3333⟩,⟨⟨Z937,(R Z4098 u120 120),Z937,Z937⟩,Z1661,(R Z2430 u79 79),Z3582⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1186,(R u6 Z1918 6),(R Z2750 u125 125)⟩,⟨⟨Z486,Z3956,Z486,Z486⟩,(R u76 Z1409 76),(R (R Z2143 u46 46) u58 58),(R u122 Z3094 122)⟩,⟨⟨(R Z761 u12 12),Z4046,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1539,(R (R Z2325 u105 105) u125 125),Z3385⟩,⟨⟨(R Z1003 u116 116),Z4115,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1730,Z2475,Z3627⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3897,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1232 57),(R u7 Z1965 7),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u76 Z574 76),Z3974,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1439,Z2214,Z3245⟩,⟨⟨(R u65 Z821 65),Z4063,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1567,Z2378,Z3443⟩,⟨⟨(R Z1053 u69 69),Z4134,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1775,(R u57 Z2506 57),Z3713⟩⟩,⟨⟨⟨(R (R u71 (R Z314 u69 69) 71) u79 79),Z3916,(R (R u71 (R Z314 u69 69) 71) u79 79),(R (R u71 (R Z314 u69 69) 71) u79 79)⟩,Z1328,(R u71 Z2003 71),Z2832⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z3992,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,Z1487,Z2240,Z3303⟩,⟨⟨(R Z896 u114 114),Z4080,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1623,Z2395,Z3522⟩,⟨⟨(R u70 Z1100 70),Z4157,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1804,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1113 7),(R Z4162 u120 120),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1847,(R u52 (R u50 Z2648 50) 52)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3921,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1347 u59 59),Z2019,Z2847⟩,⟨⟨(R u6 Z641 6),Z3997,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1493,Z2254,(R Z3316 u120 120)⟩,⟨⟨Z907,(R Z4086 u120 120),Z907,Z907⟩,Z1637,Z2404,Z3563⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3841,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1152 71),Z1889,(R u52 Z2666 52)⟩,⟨⟨Z431,Z3945,Z431,Z431⟩,Z1388,(R u57 Z2078 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z695 7),Z4034,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1520,Z2287,Z3351⟩,⟨⟨Z950,Z4103,Z950,Z950⟩,Z1693,Z2440,Z3602⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3878,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1200,(R u70 Z1940 70),Z2755⟩,⟨⟨(R u76 Z503 76),Z3961,(R u76 Z503 76),(R u76 Z503 76)⟩,(R u76 Z1415 76),Z2170,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z789 u79 79),Z4051,(R Z789 u79 79),(R Z789 u79 79)⟩,Z1547,Z2358,Z3410⟩,⟨⟨(R Z1025 u5 5),Z4121,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,Z2484,Z3651⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3905,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1280,(R u7 Z1976 7),Z2808⟩,⟨⟨(R u76 Z579 76),Z3981,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1457,(R (R Z2222 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z847,Z4068,Z847,Z847⟩,Z1578,Z2383,Z3472⟩,⟨⟨(R u6 Z1063 6),Z4139,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,(R u50 Z2548 50),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1124 7),Z4166,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1851 u116 116),(R u52 Z2652 52)⟩,⟨⟨(R u1 Z370 1),Z3927,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1371 u89 89) u123 123),Z2033,(R Z2854 u120 120)⟩,⟨⟨(R u70 Z664 70),Z4004,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1499,(R u76 Z2258 76),Z3320⟩,⟨⟨Z925,Z4090,Z925,Z925⟩,(R u1 Z1644 1),Z2413,Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3860,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1158,(R Z1900 u69 69),Z2713⟩,⟨⟨(R u76 Z448 76),Z3949,(R u76 Z448 76),(R u76 Z448 76)⟩,(R Z1400 u12 12),Z2117,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u7 Z703 7),Z4038,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1530,(R (R Z2301 u46 46) u61 61),Z3373⟩,⟨⟨Z972,Z4108,Z972,Z972⟩,Z1704,(R (R Z2458 u46 46) u64 64),Z3611⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3882,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1215 u120 120),(R u70 Z1947 70),Z2767⟩,⟨⟨(R Z526 u79 79),Z3967,(R Z526 u79 79),(R Z526 u79 79)⟩,(R u76 Z1420 76),(R Z2191 u59 59),(R Z3208 u125 125)⟩,⟨⟨(R u1 Z802 1),Z4055,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1553,Z2362,Z3417⟩,⟨⟨Z1035,Z4126,Z1035,Z1035⟩,Z1760,(R u57 (R u50 Z2493 50) 57),Z3670⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3909,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1292 u58 58),(R u71 Z1991 71),Z2814⟩,⟨⟨Z599,Z3985,Z599,Z599⟩,(R Z1478 u125 125),Z2226,Z3291⟩,⟨⟨(R u50 Z863 50),(R Z4073 u120 120),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1587,Z2387,Z3500⟩,⟨⟨(R u70 Z1086 70),Z4144,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1795,(R (R u50 Z2566 50) u58 58),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1130 7),Z1866,(R u52 (R u50 Z2658 50) 52)⟩,⟨⟨(R u1 Z379 1),(R Z3932 u120 120),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1375,Z2048,Z2863⟩,⟨⟨(R u70 Z673 70),Z4009,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1509,(R u76 Z2264 76),Z3327⟩,⟨⟨Z931,Z4094,Z931,Z931⟩,(R u1 Z1655 1),Z2420,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1176,(R u6 Z1909 6),Z2736⟩,⟨⟨(R u76 Z460 76),Z3953,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1406,(R (R Z2140 u46 46) u58 58),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z749,Z4043,Z749,Z749⟩,Z1535,Z2311,Z3380⟩,⟨⟨(R Z1000 u116 116),Z4112,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1720,Z2464,Z3616⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3886,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1226 57),Z1952,Z2787⟩,⟨⟨(R u76 Z563 76),(R Z3971 u120 120),(R u76 Z563 76),(R u76 Z563 76)⟩,Z1430,(R Z2196 u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z809 1),Z4060,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1562,Z2371,Z3427⟩,⟨⟨Z1045,Z4130,Z1045,Z1045⟩,Z1772,(R u57 Z2502 57),Z3707⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3913,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u122 Z1315 122),(R u71 Z1999 71),Z2823⟩,⟨⟨Z613,Z3989,Z613,Z613⟩,Z1482,Z2234,Z3297⟩,⟨⟨Z892,Z4077,Z892,Z892⟩,(R Z1611 u64 64),Z2392,Z3512⟩,⟨⟨(R u70 Z1095 70),(R Z4154 u120 120),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1799,Z2610,Z3757⟩⟩⟩,⟨⟨⟨⟨Z35,Z3835,Z35,Z35⟩,(R u71 Z1144 71),Z1879,(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨(R u65 Z399 65),Z3936,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1380,(R u57 Z2070 57),(R Z2883 u64 64)⟩,⟨⟨Z682,Z4013,Z682,Z682⟩,Z1516,(R u76 Z2268 76),Z3335⟩,⟨⟨Z939,Z4099,Z939,Z939⟩,(R u65 Z1670 65),(R Z2431 u79 79),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1187,(R u6 Z1921 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z490,Z3957,Z490,Z490⟩,Z1410,(R u122 Z2155 122),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u76 Z777 76),Z4047,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1540,(R (R Z2327 u105 105) u125 125),Z3386⟩,⟨⟨Z1004,Z4117,Z1004,Z1004⟩,(R Z1742 u114 114),Z2477,Z3641⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3898,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 Z1234 57),(R u7 Z1967 7),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u76 Z575 76),Z3975,(R u76 Z575 76),(R u76 Z575 76)⟩,(R Z1450 u61 61),(R (R Z2217 u105 105) u123 123),Z3246⟩,⟨⟨(R u65 Z824 65),Z4064,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1569,Z2379,Z3445⟩,⟨⟨(R Z1055 u69 69),Z4135,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1777,(R u52 (R u50 Z2542 50) 52),Z3715⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3917,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1339,(R u71 Z2004 71),Z2843⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z3993,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,Z1488,(R Z2247 u12 12),Z3306⟩,⟨⟨(R Z897 u114 114),Z4081,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1633,Z2396,Z3524⟩,⟨⟨(R u70 Z1102 70),(R Z4158 u120 120),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1821,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u7 Z1118 7),(R Z4163 u120 120),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1848 u116 116),(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3922,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1348 u59 59),Z2022,Z2849⟩,⟨⟨(R u6 Z644 6),Z3999,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1494,Z2255,Z3317⟩,⟨⟨Z913,Z4087,Z913,Z913⟩,Z1638,Z2409,Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3854,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1153 71),Z1890,(R u52 Z2667 52)⟩,⟨⟨Z440,Z3946,Z440,Z440⟩,Z1390,(R u57 Z2080 57),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u7 Z697 7),Z4035,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1522,Z2291,Z3353⟩,⟨⟨Z951,Z4104,Z951,Z951⟩,Z1695,Z2444,Z3603⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3879,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1212 u120 120),(R u70 Z1941 70),(R u50 Z2758 50)⟩,⟨⟨(R u76 Z504 76),Z3962,(R u76 Z504 76),(R u76 Z504 76)⟩,(R u76 Z1417 76),Z2177,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z792,Z4052,Z792,Z792⟩,Z1549,Z2359,Z3412⟩,⟨⟨(R Z1027 u5 5),Z4122,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1751,Z2486,Z3656⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3906,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1281,(R u7 Z1977 7),Z2809⟩,⟨⟨Z580,Z3982,Z580,Z580⟩,Z1468,Z2223,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u50 Z854 50),Z4069,(R u50 Z854 50),(R u50 Z854 50)⟩,(R Z1581 u79 79),Z2384,Z3473⟩,⟨⟨(R u6 Z1067 6),Z4141,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1786,(R u50 Z2551 50),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1126 7),Z4167,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1852,(R u52 Z2653 52)⟩,⟨⟨(R u1 Z373 1),Z3928,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1372 u89 89) u123 123),Z2034,(R Z2855 u120 120)⟩,⟨⟨(R u70 Z667 70),Z4005,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1500,(R u76 Z2259 76),Z3321⟩,⟨⟨Z926,Z4091,Z926,Z926⟩,(R u1 Z1647 1),Z2414,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1163,(R Z1901 u69 69),(R Z2721 u61 61)⟩,⟨⟨(R u76 Z450 76),Z3950,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1402,Z2121,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u7 Z704 7),Z4039,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1532,(R Z2302 u61 61),Z3375⟩,⟨⟨Z978,(R Z4109 u120 120),Z978,Z978⟩,(R u50 Z1707 50),(R (R Z2459 u46 46) u64 64),Z3613⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3883,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1220 57),(R u70 Z1949 70),Z2768⟩,⟨⟨(R u76 Z556 76),Z3968,(R u76 Z556 76),(R u76 Z556 76)⟩,(R u76 Z1421 76),Z2192,Z3211⟩,⟨⟨(R u1 Z804 1),Z4057,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1555,Z2363,Z3422⟩,⟨⟨Z1039,Z4127,Z1039,Z1039⟩,Z1763,(R u57 (R u50 Z2496 50) 57),Z3689⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3910,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1293 u58 58),(R u71 Z1993 71),Z2815⟩,⟨⟨(R Z601 u5 5),Z3986,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1479 u89 89) u125 125),Z2228,Z3293⟩,⟨⟨Z872,Z4074,Z872,Z872⟩,Z1590,Z2388,Z3501⟩,⟨⟨(R u70 Z1089 70),Z4145,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1796,Z2594,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1132,Z1869,(R u52 (R u50 Z2659 50) 52)⟩,⟨⟨(R u1 Z382 1),Z3933,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1376,(R Z2061 u120 120),(R u52 Z2865 52)⟩,⟨⟨(R u70 Z674 70),Z4010,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1510,(R u76 Z2265 76),Z3328⟩,⟨⟨Z933,Z4096,Z933,Z933⟩,(R u1 Z1656 1),Z2422,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1178,(R u6 Z1912 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z472,Z3954,Z472,Z472⟩,(R u76 Z1407 76),(R Z2141 u58 58),(R u122 Z3090 122)⟩,⟨⟨Z755,(R Z4044 u120 120),Z755,Z755⟩,Z1537,Z2317,Z3382⟩,⟨⟨(R Z1001 u116 116),Z4113,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1721,Z2469,Z3619⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3895,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1229 57),Z1958,Z2788⟩,⟨⟨(R u76 Z564 76),(R Z3972 u120 120),(R u76 Z564 76),(R u76 Z564 76)⟩,Z1433,Z2201,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4061,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1564,Z2376,Z3430⟩,⟨⟨Z1048,Z4131,Z1048,Z1048⟩,Z1773,(R u57 Z2503 57),Z3708⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3914,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1316 u89 89),(R u71 Z2000 71),Z2824⟩,⟨⟨Z616,Z3990,Z616,Z616⟩,Z1485,Z2235,Z3300⟩,⟨⟨(R Z894 u114 114),Z4078,(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1612 u64 64),Z2393,Z3519⟩,⟨⟨(R u70 Z1097 70),Z4155,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1800,(R Z2620 u59 59),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3837,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1146 71),Z1880,(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R u65 Z405 65),Z3937,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1382,(R u57 Z2072 57),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z688 7),Z4014,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1517,(R u76 Z2269 76),Z3337⟩,⟨⟨Z942,Z4100,Z942,Z942⟩,(R u65 Z1673 65),(R Z2432 u79 79),Z3591⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3875,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1190,(R u6 Z1924 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z493,Z3958,Z493,Z493⟩,(R u76 Z1411 76),(R u122 Z2160 122),Z3158⟩,⟨⟨(R u76 Z778 76),Z4048,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1541,(R (R Z2328 u105 105) u125 125),Z3388⟩,⟨⟨Z1009,Z4118,Z1009,Z1009⟩,(R Z1743 u114 114),Z2481,Z3642⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3900,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1269,(R u7 Z1968 7),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u76 Z576 76),Z3976,(R u76 Z576 76),(R u76 Z576 76)⟩,(R Z1451 u61 61),(R (R Z2219 u105 105) u123 123),Z3247⟩,⟨⟨(R u65 Z830 65),Z4065,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1571,Z2380,Z3446⟩,⟨⟨(R Z1056 u69 69),(R Z4136 u120 120),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1778,(R u52 (R u50 Z2544 50) 52),Z3716⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3918,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1344 u59 59),Z2005,Z2844⟩,⟨⟨Z633,Z3994,Z633,Z633⟩,Z1490,Z2250,Z3309⟩,⟨⟨Z898,Z4082,Z898,Z898⟩,Z1634,Z2398,Z3540⟩,⟨⟨(R u70 Z1103 70),Z4159,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1829,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1120 7),(R Z4164 u120 120),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1849 u116 116),(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3923,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1365,Z2025,Z2850⟩,⟨⟨(R u6 Z647 6),Z4000,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1496,(R u76 Z2256 76),Z3318⟩,⟨⟨Z916,Z4088,Z916,Z916⟩,Z1639,Z2410,Z3566⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3858,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1155 71),Z1892,Z2700⟩,⟨⟨(R Z442 u12 12),Z3947,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1393,(R u57 Z2081 57),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u7 Z700 7),Z4036,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1523,(R (R Z2297 u46 46) u61 61),Z3355⟩,⟨⟨Z952,Z4105,Z952,Z952⟩,Z1698,(R (R Z2456 u46 46) u64 64),Z3606⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3880,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1213 u120 120),(R u70 Z1944 70),Z2761⟩,⟨⟨(R u76 Z510 76),Z3963,(R u76 Z510 76),(R u76 Z510 76)⟩,(R u76 Z1418 76),Z2181,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4053,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2360,Z3413⟩,⟨⟨Z1032,Z4123,Z1032,Z1032⟩,Z1754,Z2487,Z3663⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3907,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1283,(R u7 Z1978 7),Z2810⟩,⟨⟨Z590,Z3983,Z590,Z590⟩,(R (R Z1476 u89 89) u125 125),Z2224,(R Z3262 u123 123)⟩,⟨⟨Z856,Z4071,Z856,Z856⟩,(R Z1584 u79 79),Z2385,Z3475⟩,⟨⟨(R u6 Z1069 6),Z4142,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1789,(R u52 (R u50 Z2554 50) 52),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1127 7),Z1858,(R u52 Z2654 52)⟩,⟨⟨(R u1 Z376 1),Z3930,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1373 u123 123),Z2038,(R Z2856 u120 120)⟩,⟨⟨(R u70 Z668 70),(R Z4007 u120 120),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1502,Z2260,Z3323⟩,⟨⟨Z928,Z4092,Z928,Z928⟩,(R u1 Z1650 1),Z2416,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1168,(R Z1904 u69 69),(R Z2722 u61 61)⟩,⟨⟨(R u76 Z451 76),Z3951,(R u76 Z451 76),(R u76 Z451 76)⟩,Z1403,Z2132,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u7 Z706 7),Z4040,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1533,Z2304,Z3376⟩,⟨⟨Z998,Z4110,Z998,Z998⟩,(R u50 Z1710 50),(R Z2460 u64 64),Z3614⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3884,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1223 57),(R u70 Z1950 70),(R u50 Z2770 50)⟩,⟨⟨(R u76 Z557 76),Z3969,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1423,(R Z2193 u59 59),Z3231⟩,⟨⟨(R u1 Z806 1),Z4058,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1559,Z2365,Z3424⟩,⟨⟨Z1041,(R Z4128 u120 120),Z1041,Z1041⟩,Z1768,(R u57 (R u50 Z2497 50) 57),Z3691⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3911,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1294 u58 58),(R u71 Z1994 71),Z2817⟩,⟨⟨(R Z602 u5 5),Z3987,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1480 u89 89) u125 125),Z2229,Z3294⟩,⟨⟨Z873,Z4075,Z873,Z873⟩,(R Z1609 u64 64),Z2389,Z3505⟩,⟨⟨(R u70 Z1091 70),Z4146,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1797,(R u52 Z2600 52),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),(R Z1874 u5 5),(R u52 (R u50 Z2660 50) 52)⟩,⟨⟨Z391,Z3934,Z391,Z391⟩,Z1377,(R Z2062 u120 120),(R u52 Z2866 52)⟩,⟨⟨(R u70 Z677 70),Z4011,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1511,Z2266,Z3331⟩,⟨⟨Z935,Z4097,Z935,Z935⟩,(R u1 Z1659 1),Z2425,Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1181,(R u6 Z1915 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z474,Z3955,Z474,Z474⟩,Z1408,(R (R Z2142 u46 46) u58 58),(R u122 Z3091 122)⟩,⟨⟨(R Z760 u12 12),Z4045,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1538,(R (R Z2323 u105 105) u125 125),Z3384⟩,⟨⟨(R Z1002 u116 116),Z4114,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1724,Z2473,Z3620⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3896,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 Z1231 57),(R u7 Z1962 7),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u76 Z572 76),Z3973,(R u76 Z572 76),(R u76 Z572 76)⟩,Z1434,Z2203,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z814,Z4062,Z814,Z814⟩,Z1565,Z2377,Z3441⟩,⟨⟨(R Z1051 u69 69),Z4132,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1774,(R u57 Z2505 57),Z3710⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3915,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1322,(R u71 Z2002 71),Z2829⟩,⟨⟨Z625,Z3991,Z625,Z625⟩,Z1486,Z2237,Z3302⟩,⟨⟨(R Z895 u114 114),Z4079,(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1613 u64 64),Z2394,Z3521⟩,⟨⟨(R u70 Z1099 70),Z4156,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1801,Z2639,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3839,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1148 71),Z1883,(R u52 Z2664 52)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3938,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1384,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z691 7),Z4032,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1518,Z2270,Z3339⟩,⟨⟨Z945,Z4101,Z945,Z945⟩,(R u65 Z1679 65),(R Z2433 u79 79),Z3593⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3876,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1191,(R u70 Z1935 70),Z2753⟩,⟨⟨(R Z495 u12 12),Z3959,(R Z495 u12 12),(R Z495 u12 12)⟩,Z1412,Z2161,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z781,Z4049,Z781,Z781⟩,Z1543,Z2356,Z3390⟩,⟨⟨Z1013,(R Z4119 u120 120),Z1013,Z1013⟩,(R Z1744 u114 114),Z2482,Z3645⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3901,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1275,(R u7 Z1971 7),Z2806⟩,⟨⟨(R u76 Z577 76),Z3977,(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1453 u61 61),(R (R Z2220 u105 105) u123 123),Z3257⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4066,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1573,Z2381,Z3469⟩,⟨⟨Z1057,Z4137,Z1057,Z1057⟩,Z1780,(R u52 (R u50 Z2545 50) 52),Z3718⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3919,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1345 u59 59),Z2011,Z2845⟩,⟨⟨(R u6 Z635 6),Z3995,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1491,Z2251,(R Z3311 u120 120)⟩,⟨⟨Z900,Z4084,Z900,Z900⟩,Z1635,Z2399,Z3545⟩,⟨⟨Z1105,Z4160,Z1105,Z1105⟩,Z1832,(R (R Z2645 u116 116) u123 123),Z3775⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
