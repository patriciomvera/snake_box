import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2476082 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 15704563818) (lf 548883) (lf 548883)) (lf 15906218155) (lf 7315529805) (lf 131407411962027)) (node (node (lf 139273) (lf 16912621692) (lf 139273) (lf 139273)) (lf 1499191) (lf 119311307415701) (lf 8523849851)) (node (node (lf 120407194837147) (lf 14362935382) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665309) (lf 990912328639266970) (lf 3260685)) (node (lf 15235080355) (lf 15235342531) (lf 140202699612375) (lf 3391835))) (node (node (node (lf 1122437) (lf 12214919222) (lf 1122437) (lf 1122437)) (lf 12819226795) (lf 5302214727) (lf 8389500973)) (node (node (lf 10403111059) (lf 17046683672) (lf 10403111059) (lf 10403111059)) (lf 101717107974313) (lf 122610110881991) (lf 141304224522429)) (node (node (lf 10537361557) (lf 119861129461846) (lf 10537361557) (lf 10537361557)) (lf 69823216705583) (lf 123709890978005) (lf 3277089)) (node (lf 1324083581831888902) (lf 1468216364241534982) (lf 12986944728738332016672) (lf 3285391))) (node (node (node (lf 237585) (lf 2031623) (lf 237585) (lf 237585)) (lf 3557187619) (lf 1712209) (lf 69826438324271)) (node (node (lf 117110136348821) (lf 13423247412) (lf 117110136348821) (lf 117110136348821)) (lf 94905178124558541550665754) (lf 123709622509769) (lf 140754603065534)) (node (node (lf 4228112407) (lf 138553498501216) (lf 4228112407) (lf 4228112407)) (lf 140200551866551) (lf 9298167940976811344076) (lf 3506487)) (node (lf 828759099802173604) (lf 119310502125765) (lf 876643) (lf 3441021))) (node (node (node (lf 647185) (lf 1638545) (lf 647185) (lf 647185)) (lf 1482805) (lf 14430150867) (lf 1657385143260282928)) (node (node (lf 963857191810515078) (lf 15436529718) (lf 963857191810515078) (lf 963857191810515078)) (lf 855786745484361882) (lf 104576584825608357357961290) (lf 3187075)) (node (lf 53328528777241) (lf 855787295642878112) (lf 52232909938719) (lf 3211591)) (node (lf 129204361715875) (lf 120410416455883) (lf 131407143297191) (lf 1376261)))) (node (node (node (node (lf 1597573) (lf 16912523388) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 15906480331) (lf 1071986469458690218)) (node (node (lf 1187977) (lf 12080021528) (lf 1187977) (lf 1187977)) (lf 11437260579116744491030) (lf 972894631594852500) (lf 8523833451)) (node (node (lf 102815008776339) (lf 15705112682) (lf 102815008776339) (lf 102815008776339)) (lf 12685058221) (lf 68725987057755) (lf 3211535)) (node (lf 1351717) (lf 46734412128323) (lf 140202699579599) (lf 3318163))) (node (node (node (lf 73735) (lf 14227767303) (lf 73735) (lf 73735)) (lf 16040583343) (lf 7449862223) (lf 139104127639725)) (node (node (lf 14161240211) (lf 1638568) (lf 14161240211) (lf 14161240211)) (lf 136901614297257) (lf 999917878962176150) (lf 140754468700348)) (node (node (lf 12684894365) (lf 16644751446) (lf 12684894365) (lf 12684894365)) (lf 11732412989545260630046) (lf 121510733455565) (lf 3195179)) (node (lf 127005338443943) (lf 127007486189767) (lf 141302345490653) (lf 3391859))) (node (node (node (lf 1286289) (lf 17046683655) (lf 1286289) (lf 1286289)) (lf 3691405331) (lf 123709085573321) (lf 140203773485263)) (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (lf 105016045559963) (lf 136904298930389) (lf 141304359002361)) (node (node (lf 10805829783) (lf 16913318012) (lf 10805829783) (lf 10805829783)) (lf 140200551833759) (lf 9298154428528259072156) (lf 3391803)) (node (lf 828759099802157192) (lf 119310502109321) (lf 15772475619) (lf 3359103))) (node (node (node (lf 9961593105864873607174) (lf 14362484822) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11363446580124630417428) (lf 14698602707) (lf 679987)) (node (node (lf 31338296188951) (lf 139650191573046) (lf 31338296188951) (lf 31338296188951)) (lf 68723570860085) (lf 104576584825607806998102042) (lf 3293443)) (node (lf 15100813471) (lf 1153025970560958624) (lf 69825364418591) (lf 3195211)) (node (lf 1053937981860438178) (lf 129207314784459) (lf 130857387475110) (lf 12482723845)))) (node (node (node (node (lf 1335443) (lf 1187975) (lf 1335443) (lf 1335443)) (lf 4228243499) (lf 14832738501) (lf 1941613)) (node (node (lf 1204243) (lf 14227767320) (lf 1204243) (lf 1204243)) (lf 855785096552530070) (lf 52232775721043) (lf 8255266875)) (node (node (lf 837756402579759250) (lf 117661971955796) (lf 837756402579759250) (lf 837756402579759250)) (lf 16980091037) (lf 53332555767885) (lf 3277079)) (node (lf 99517145063587) (lf 117111478853827) (lf 9371954918371161194654) (lf 3440993))) (node (node (node (lf 1122439) (lf 14630469639) (lf 1122439) (lf 1122439)) (lf 97318524526761) (lf 16040730831) (lf 138554371571884)) (node (node (lf 46730922074131) (lf 15033761888) (lf 46730922074131) (lf 46730922074131)) (lf 16711622825) (lf 1777753) (lf 1720444884832075838)) (node (node (lf 14832607389) (lf 15436824666) (lf 14832607389) (lf 14832607389)) (lf 17114325179) (lf 139103053766813) (lf 3375413)) (node (lf 127005875298467) (lf 127008023044291) (lf 141302345474265) (lf 3539315))) (node (node (node (lf 1417349) (lf 1376401) (lf 1417349) (lf 1417349)) (lf 12148170915) (lf 1728595) (lf 1144045712696983758)) (node (node (lf 47832446984211) (lf 138550545711156) (lf 47832446984211) (lf 47832446984211)) (lf 105015911276715) (lf 1117015867454570708) (lf 17249067257)) (node (node (lf 12819095707) (lf 139653681234026) (lf 12819095707) (lf 12819095707)) (lf 17248542909) (lf 69825498701915) (lf 3162431)) (node (lf 58827831861283) (lf 972888033719779464) (lf 15772442787) (lf 3473791))) (node (node (node (lf 1302663) (lf 15033573472) (lf 1302663) (lf 1302663)) (lf 103915996995733) (lf 14698569875) (lf 1728691)) (node (node (lf 84628054252200188107210760) (lf 119859250413626) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 68723570810909) (lf 121510733439131) (lf 3449251)) (node (lf 2885984291) (lf 5570617411) (lf 140202833862875) (lf 3490133)) (node (lf 3020251173) (lf 129207314768067) (lf 109412288176133265261609034) (lf 14227767301)))) (node (node (node (node (lf 1089541) (lf 1376391) (lf 1089541) (lf 1089541)) (lf 11879702699) (lf 1695823) (lf 68726792478797)) (node (node (lf 10134659219) (lf 1884184) (lf 10134659219) (lf 10134659219)) (lf 1515577) (lf 12617969311018801217558) (lf 1711436586065690684)) (node (node (lf 1946378261) (lf 128657088397396) (lf 1946378261) (lf 1946378261)) (lf 1564735) (lf 68725987057693) (lf 3195163)) (node (lf 810740302977712260) (lf 954873085387358340) (lf 1843297) (lf 3359083))) (node (node (node (lf 1122313) (lf 1884167) (lf 1122313) (lf 1122313)) (lf 797232803100295312) (lf 14966972615) (lf 7449960495)) (node (node (lf 46732801187861) (lf 16912810108) (lf 46732801187861) (lf 46732801187861)) (lf 33539064487979) (lf 53332287332377) (lf 141304358887647)) (node (node (lf 6375612447) (lf 139652607492186) (lf 6375612447) (lf 6375612447)) (lf 17114325167) (lf 139103322218701) (lf 3522869)) (node (lf 97318121824421) (lf 8486466154191170060422) (lf 9445746397716005126304) (lf 3219847))) (node (node (node (lf 1679533) (lf 12215001142) (lf 1679533) (lf 1679533)) (lf 12282388627) (lf 5704933395) (lf 1144045712428351662)) (node (node (lf 118208171532435) (lf 116560447045686) (lf 118208171532435) (lf 118208171532435)) (lf 855787295844221098) (lf 52233044189259) (lf 17249050849)) (node (lf 14966841503) (lf 12685090977) (lf 69825498701903) (lf 3178821)) (node (lf 102815948431523) (lf 58829979623499) (lf 7315677221) (lf 1106053))) (node (node (node (lf 1695903) (lf 15704662122) (lf 1695903) (lf 1695903)) (lf 846777897163571348) (lf 12544182333624451366932) (lf 17181909176)) (node (node (lf 50031738707987) (lf 16644522042) (lf 50031738707987) (lf 50031738707987)) (lf 12685107373) (lf 120410684874907) (lf 3178761)) (node (lf 11476967587) (lf 13624713411) (lf 123710025162911) (lf 3424599)) (node (lf 90673421238059478307651620) (lf 1679437) (lf 131407546245323) (lf 15033475168))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2031621) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 14027432139) (lf 131407411765419)) (node (node (lf 270353) (lf 17046683665) (lf 270353) (lf 270353)) (lf 11437260579666835947558) (lf 121510330671253) (lf 8389615723)) (node (node (lf 102814874558611) (lf 14631370842) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021045) (lf 999919527894007962) (lf 3293453)) (node (lf 12013887651) (lf 15235375299) (lf 122610245099679) (lf 3440987))) (node (node (node (lf 1220741) (lf 12482723847) (lf 1220741) (lf 1220741)) (lf 16040452267) (lf 7449731147) (lf 8389501005)) (node (node (lf 12013723795) (lf 12080971828) (lf 12013723795) (lf 12013723795)) (lf 136901614297269) (lf 122610110881943) (lf 139104127525053)) (node (node (lf 12684861595) (lf 123159664394326) (lf 12684861595) (lf 12684861595)) (lf 69823216705567) (lf 123709890977997) (lf 3211559)) (node (lf 100616656707747) (lf 118210990497987) (lf 12986944727638820388896) (lf 3457393))) (node (node (node (lf 368657) (lf 2031751) (lf 368657) (lf 368657)) (lf 3557187603) (lf 6510223439) (lf 140203773485287)) (node (node (lf 810733704834072708) (lf 116560312827956) (lf 810733704834072708) (lf 810733704834072708)) (lf 94905178115550791936065562) (lf 136904298930391) (lf 140754602934462)) (node (node (lf 6375596055) (lf 139653010145376) (lf 6375596055) (lf 6375596055)) (lf 140200551866543) (lf 8265136760400524181660) (lf 3522871)) (node (lf 792726454291169416) (lf 110514274869385) (lf 811075) (lf 3473789))) (node (node (node (lf 253959) (lf 14227767313) (lf 253959) (lf 253959)) (lf 33538661834789) (lf 14698586323) (lf 1007715)) (node (node (lf 963870385950048390) (lf 128655075131446) (lf 963870385950048390) (lf 963870385950048390)) (lf 1548349) (lf 104576584825608357357961242) (lf 3195139)) (node (lf 10625473221738958618640) (lf 1153025970829459632) (lf 69825364451407) (lf 3227975)) (node (lf 129205167055019) (lf 129206509478091) (lf 130857387704518) (lf 1376389)))) (node (node (node (node (lf 1204359) (lf 17046683653) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 1319057) (lf 12214255640) (lf 1319057) (lf 1319057)) (lf 105015777091751) (lf 990909030104334484) (lf 8523833435)) (node (node (lf 120407194820755) (lf 2031816) (lf 120407194820755) (lf 120407194820755)) (lf 12685058205) (lf 68725718605909) (lf 3244303)) (node (lf 3557072931) (lf 5704818755) (lf 140202699579551) (lf 3342687))) (node (node (node (lf 188423) (lf 14228185172) (lf 188423) (lf 188423)) (lf 8781505959783715651750) (lf 14027448523) (lf 138554371817676)) (node (node (lf 7748434236364146507923) (lf 14228455508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622761) (lf 972895731106496662) (lf 139104060407996)) (node (node (lf 14832378013) (lf 138552827412566) (lf 14832378013) (lf 14832378013)) (lf 12819325111) (lf 139103053766869) (lf 3309867)) (node (lf 127005875314855) (lf 127008023060679) (lf 123710025179345) (lf 3424627))) (node (node (node (lf 1417361) (lf 196625) (lf 1417361) (lf 1417361)) (lf 3959840803) (lf 941365585509941392) (lf 140203773485231)) (node (node (lf 30238650343447) (lf 15436513332) (lf 30238650343447) (lf 30238650343447)) (lf 103916399648939) (lf 136903762026697) (lf 141304359002337)) (node (node (lf 12819112095) (lf 17047535742) (lf 12819112095) (lf 12819112095)) (lf 9371806279240076607646) (lf 9298167940976408625308) (lf 3440955)) (node (lf 1400875) (lf 119311039013001) (lf 15504007363) (lf 3383707))) (node (node (node (lf 1302673) (lf 14630469649) (lf 1302673) (lf 1302673)) (lf 11363464594523139899412) (lf 14430134467) (lf 1666398938913718322)) (node (node (lf 31338296188949) (lf 13423296570) (lf 31338296188949) (lf 31338296188949)) (lf 68723570860077) (lf 122610379350219) (lf 3326211)) (node (lf 1008894837821505680) (lf 1153024871049330848) (lf 105784551419033653416149022) (lf 3375445)) (node (lf 1053944579064430763) (lf 120410416439491) (lf 1071983720075411622) (lf 12483338298)))) (node (node (node (node (lf 1597587) (lf 196615) (lf 1597587) (lf 1597587)) (lf 7449468971) (lf 15906480325) (lf 893035)) (node (node (lf 1543675923) (lf 14362001432) (lf 1543675923) (lf 1543675923)) (lf 828762948696850582) (lf 12617996333166656897094) (lf 8255135803)) (node (node (lf 981871590655615122) (lf 119860995244116) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971885) (lf 68725987057749) (lf 3424537)) (node (lf 99517413499043) (lf 117111747289283) (lf 9371954918371161129118) (lf 3490145))) (node (node (node (lf 1237127) (lf 14630838362) (lf 1237127) (lf 1237127)) (lf 11879702701) (lf 13893198023) (lf 1957999)) (node (node (lf 46732801122323) (lf 1884328) (lf 46732801122323) (lf 46732801122323)) (lf 1116994424628740264) (lf 53332287348821) (lf 1720444884831944766)) (node (node (lf 8117414157133615939732) (lf 128657491050586) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819292335) (lf 123709890928845) (lf 3391797)) (node (lf 127005875364007) (lf 127008023109831) (lf 9445746397716005191888) (lf 3252619))) (node (node (node (lf 1679493) (lf 12080021521) (lf 1679493) (lf 1679493)) (lf 12148170899) (lf 5839167571) (lf 1144045712696983726)) (node (node (lf 47832447049751) (lf 139650057355316) (lf 47832447049751) (lf 47832447049751)) (lf 105015911276699) (lf 1117015867454570696) (lf 17249067233)) (node (node (lf 14966579355) (lf 16913465468) (lf 14966579355) (lf 14966579355)) (lf 12819308705) (lf 53332690001999) (lf 3277119)) (node (lf 10994520702001000833058) (lf 972891882211819656) (lf 1053968771877191842) (lf 3506559))) (node (node (node (lf 1433735) (lf 1884177) (lf 1433735) (lf 1433735)) (lf 99517816152213) (lf 1744981) (lf 15168323762)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 11658617006051033448476) (lf 121510733373595) (lf 3514795)) (node (lf 6644080675) (lf 6644359235) (lf 123710025195679) (lf 3539285)) (node (lf 4094009387) (lf 981897982156300482) (lf 109412288176133265261609002) (lf 14228168788)))) (node (node (node (node (lf 73733) (lf 12080021511) (lf 73733) (lf 73733)) (lf 11879702695) (lf 5436465223) (lf 68726792478765)) (node (node (lf 10403094675) (lf 15704342552) (lf 10403094675) (lf 10403094675)) (lf 31339772813337) (lf 12617996333166656798742) (lf 1711436586065559612)) (node (node (lf 2214830101) (lf 16644735060) (lf 2214830101) (lf 2214830101)) (lf 34638576148527) (lf 68725718556749) (lf 3244315)) (node (lf 810742502000967812) (lf 954875284410613892) (lf 53332555800657) (lf 3391851))) (node (node (node (lf 1188959098322862084) (lf 1884295) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1466419) (lf 16040714439) (lf 8523735119)) (node (node (lf 99516339626131) (lf 17047027838) (lf 99516339626131) (lf 99516339626131)) (lf 34638576115755) (lf 123709622509781) (lf 141304358887615)) (node (node (lf 2080595991) (lf 15436873824) (lf 2080595991) (lf 2080595991)) (lf 17114325151) (lf 139103322218653) (lf 3359031)) (node (lf 92919941079177) (lf 8486466157489772093574) (lf 9445746397715736690848) (lf 3375485))) (node (node (node (lf 918828892453732484) (lf 12482723857) (lf 918828892453732484) (lf 918828892453732484)) (lf 12550824099) (lf 6107619411) (lf 7449976913)) (node (node (lf 118209782145171) (lf 117659958689846) (lf 118209782145171) (lf 118209782145171)) (lf 855787295844221082) (lf 51133398278219) (lf 17249018081)) (node (lf 8191210140627843104918) (lf 17248526521) (lf 69825498701855) (lf 3227973)) (node (lf 129204227498147) (lf 58829979607107) (lf 6644342821) (lf 1089553))) (node (node (node (lf 1695919) (lf 2031633) (lf 1695919) (lf 1695919)) (lf 828761849185206420) (lf 12544200349672429617172) (lf 140754200232120)) (node (node (lf 10404224882845128286226) (lf 138550948364346) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685107357) (lf 999920078253867210) (lf 3178765)) (node (lf 15235063971) (lf 15235326147) (lf 140202833862863) (lf 3490135)) (node (lf 11879686315) (lf 5167996997) (lf 131407546245291) (lf 1884165))))) (node (node (node (node (node (lf 1204357) (lf 2031749) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 13758980293) (lf 129207851638955)) (node (node (lf 401425) (lf 17046839422) (lf 401425) (lf 401425)) (lf 11437260579666835947542) (lf 990910679573217476) (lf 8389615707)) (node (node (lf 120407060603027) (lf 15034024032) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021037) (lf 1810525) (lf 3326221)) (node (lf 15235113123) (lf 8338874188302428700867) (lf 140202699612367) (lf 3490139))) (node (node (node (lf 1351813) (lf 1638407) (lf 1351813) (lf 1351813)) (lf 12819226791) (lf 6375989319) (lf 8389500973)) (node (node (lf 14161207443) (lf 12215189558) (lf 14161207443) (lf 14161207443)) (lf 12416639145) (lf 122609976533143) (lf 140754468831452)) (node (node (lf 14832345243) (lf 15436791894) (lf 14832345243) (lf 14832345243)) (lf 69823216672815) (lf 139103322218715) (lf 3227943)) (node (lf 127004935774371) (lf 127007083520195) (lf 123710025212121) (lf 3482023))) (node (node (node (lf 630801) (lf 16912449543) (lf 630801) (lf 630801)) (lf 3959873587) (lf 6510223437) (lf 131407411994831)) (node (node (lf 954848892909928580) (lf 117659824472116) (lf 954848892909928580) (lf 954848892909928580)) (lf 94905178124557991190806554) (lf 136903762043081) (lf 1153061708313116862)) (node (node (lf 6375858207) (lf 15705358442) (lf 6375858207) (lf 6375858207)) (lf 140200551866527) (lf 9298167940976811344028) (lf 3178809)) (node (lf 828755251310133384) (lf 114912455614601) (lf 811043) (lf 3506557))) (node (node (node (lf 385055) (lf 14228267092) (lf 385055) (lf 385055)) (lf 11363464596172608782372) (lf 14295916739) (lf 811091)) (node (node (lf 963870386419851398) (lf 16644489270) (lf 963870386419851398) (lf 963870386419851398)) (lf 33539064504365) (lf 104576584825608357357895706) (lf 3219847)) (node (lf 10625756950164884652048) (lf 1153025970829459616) (lf 69825364451359) (lf 3342663)) (node (lf 129205167022243) (lf 120410282221763) (lf 130857387704486) (lf 12080685108)))) (node (node (node (node (lf 1335431) (lf 17046741118) (lf 1335431) (lf 1335431)) (lf 8707709976289488486564) (lf 14832771277) (lf 1062978719843958954)) (node (node (lf 1450129) (lf 12482723864) (lf 1450129) (lf 1450129)) (lf 105015642742935) (lf 990910679573102740) (lf 8523833403)) (node (node (lf 120409073901723) (lf 16913072252) (lf 120409073901723) (lf 120409073901723)) (lf 16980091061) (lf 68725718605901) (lf 3260687)) (node (lf 3557138469) (lf 5704884293) (lf 9371954918371161194702) (lf 3375457))) (node (node (node (lf 319495) (lf 14362001415) (lf 319495) (lf 319495)) (lf 1450033) (lf 14027448519) (lf 138554371817644)) (node (node (lf 1220629) (lf 14362673238) (lf 1220629) (lf 1220629)) (lf 16711622837) (lf 999917878962077846) (lf 2089087)) (node (node (lf 12684861589) (lf 139652339056726) (lf 12684861589) (lf 12684861589)) (lf 12819325103) (lf 121510733455517) (lf 3522861)) (node (lf 100617059360931) (lf 118211393151171) (lf 141302345490649) (lf 3473779))) (node (node (node (lf 1679505) (lf 1187864) (lf 1679505) (lf 1679505)) (lf 12282405043) (lf 1008921229322190992) (lf 140203773452495)) (node (node (lf 47830836387863) (lf 128654940913716) (lf 47830836387863) (lf 47830836387863)) (lf 103916399648923) (lf 136904298930377) (lf 17249067261)) (node (node (lf 14966595743) (lf 16644915306) (lf 14966595743) (lf 14966595743)) (lf 12819341497) (lf 1826911) (lf 3522875)) (node (lf 58827831877675) (lf 972891882211819716) (lf 15504007331) (lf 3408255))) (node (node (node (lf 1433745) (lf 14630920282) (lf 1433745) (lf 1433745)) (lf 103916265447603) (lf 14430134419) (lf 1859795)) (node (node (lf 84628054252200188107210772) (lf 116560715481146) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 68723570860061) (lf 122610379350171) (lf 3350935)) (node (lf 1335331) (lf 5033730115) (lf 123710025195735) (lf 3391829)) (node (lf 1053944579064422562) (lf 129206509461699) (lf 1925227) (lf 1638405)))) (node (node (node (node (lf 1597603) (lf 1105944) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 15906611405) (lf 8389501035)) (node (node (lf 1812111379) (lf 14630469656) (lf 1812111379) (lf 1812111379)) (lf 855785096552431766) (lf 103366625961301253300994070) (lf 2072701)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 53332555767837) (lf 3522841)) (node (lf 99517413531813) (lf 117111747322053) (lf 9371954918370892693662) (lf 3514795))) (node (node (node (lf 1368199) (lf 15033171975) (lf 1368199) (lf 1368199)) (lf 11879702697) (lf 14966972619) (lf 8523735147)) (node (node (lf 29139004497941) (lf 15704850538) (lf 29139004497941) (lf 29139004497941)) (lf 1531963) (lf 48934106603545) (lf 1720444884026638398)) (node (node (lf 2214846487) (lf 16644784218) (lf 2214846487) (lf 2214846487)) (lf 12819292319) (lf 139103322218709) (lf 3424565)) (node (lf 6715398561535624495238) (lf 7896134315035445444742) (lf 8302034753247350751392) (lf 3449251))) (node (node (node (lf 1417373) (lf 12080783412) (lf 1417373) (lf 1417373)) (lf 12550856883) (lf 6107603027) (lf 1076488969238724782)) (node (node (lf 84022336846697872777953286) (lf 102266795671606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015911211163) (lf 1117015867454554312) (lf 141304224751841)) (node (node (lf 12819095703) (lf 17047683198) (lf 12819095703) (lf 12819095703)) (lf 17248542905) (lf 69825498701911) (lf 3350935)) (node (lf 10994736874783114616866) (lf 972891882211803272) (lf 811045) (lf 57349))) (node (node (node (lf 1695879) (lf 1884305) (lf 1695879) (lf 1695879)) (lf 103915996881045) (lf 12544200349672429731908) (lf 141303956054201)) (node (node (lf 50031738724379) (lf 15436562490) (lf 50031738724379) (lf 50031738724379)) (lf 11658900734477227884572) (lf 122610245066907) (lf 3547567)) (node (lf 2886000675) (lf 6644392003) (lf 123710025162959) (lf 3359063)) (node (lf 7315234859) (lf 1053955576194228418) (lf 109412288167125515646877738) (lf 14362386518)))) (node (node (node (node (lf 172037) (lf 12080701492) (lf 172037) (lf 172037)) (lf 16040468655) (lf 6376005711) (lf 1024109)) (node (node (lf 12013707411) (lf 2031640) (lf 12013707411) (lf 12013707411)) (lf 171527639580696) (lf 12617996332616565440534) (lf 14020088513050138345532)) (node (node (lf 4093911069) (lf 138552693194836) (lf 4093911069) (lf 4093911069)) (lf 34638576148511) (lf 68725718556701) (lf 3277083)) (node (lf 810742502202318980) (lf 954875284611965060) (lf 12986944728738600517712) (lf 3441003))) (node (node (node (lf 756683911430455428) (lf 15704342535) (lf 756683911430455428) (lf 756683911430455428)) (lf 3691421747) (lf 16040845519) (lf 8523735087)) (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 34638576050203) (lf 119311441764553) (lf 141304358756543)) (node (node (lf 4228112411) (lf 128657893703776) (lf 4228112411) (lf 4228112411)) (lf 105015911309487) (lf 139103053717709) (lf 3408183)) (node (lf 97318121824393) (lf 8486466157489704943750) (lf 9445746396616225063072) (lf 3391869))) (node (node (node (lf 253969) (lf 12483436602) (lf 253969) (lf 253969)) (lf 12550824083) (lf 5839151171) (lf 909393)) (node (node (lf 118209782210711) (lf 119858981978166) (lf 118209782210711) (lf 118209782210711)) (lf 855787295844155546) (lf 52232909905995) (lf 1157564759124410592)) (node (lf 1318945) (lf 17248526513) (lf 52232909938767) (lf 3342661)) (node (lf 129205167038635) (lf 12175256455500821782594) (lf 1603340847549022244) (lf 1187973))) (node (node (node (lf 927837191354318982) (lf 2031761) (lf 927837191354318982) (lf 927837191354318982)) (lf 846776247694688404) (lf 121510599237829) (lf 16711876792)) (node (node (lf 10404368998033204142098) (lf 139650460008506) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16980091067) (lf 999920078253867162) (lf 3195149)) (node (lf 11476983971) (lf 13624729795) (lf 140202833862815) (lf 3539287)) (node (lf 11611234469) (lf 6241755211) (lf 130307900334251) (lf 1884293))))) (node (node (node (node (node (lf 1335429) (lf 16912449541) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 14832738507) (lf 1071986469458690250)) (node (node (lf 663569) (lf 1376280) (lf 663569) (lf 663569)) (lf 11437233557518980268054) (lf 990910679573217428) (lf 8389615675)) (node (node (lf 120409073885339) (lf 1884360) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021021) (lf 53332555817045) (lf 3162383)) (node (lf 8338730055520019054755) (lf 1613893) (lf 140202699612319) (lf 3342685))) (node (node (node (lf 1613957) (lf 1638535) (lf 1613957) (lf 1613957)) (lf 16040452263) (lf 7449731143) (lf 139104127639757)) (node (node (lf 12013756563) (lf 12483625018) (lf 12013756563) (lf 12013756563)) (lf 16711622839) (lf 999917878962176198) (lf 140754468831420)) (node (node (lf 10805813397) (lf 128657222615126) (lf 10805813397) (lf 10805813397)) (lf 69823216672799) (lf 123709890977949) (lf 3309863)) (node (lf 100617059377319) (lf 118211393167559) (lf 123710025212113) (lf 3359091))) (node (node (node (lf 9887797121271134814212) (lf 16912539772) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3691405347) (lf 114912858317001) (lf 131407411994799)) (node (node (lf 954862087519248516) (lf 119858847760436) (lf 954862087519248516) (lf 954862087519248516)) (lf 105016045559987) (lf 123709622493385) (lf 140203706269886)) (node (node (lf 10805829787) (lf 2031846) (lf 10805829787) (lf 10805829787)) (lf 140200551833775) (lf 9298167940976811278492) (lf 3359035)) (node (lf 828759099802173576) (lf 119310502125705) (lf 7181459523) (lf 3539325))) (node (node (node (lf 647199) (lf 14362001425) (lf 647199) (lf 647199)) (lf 11363464596172608782356) (lf 14295916691) (lf 811059)) (node (node (lf 18143619768341) (lf 138550679928886) (lf 18143619768341) (lf 18143619768341)) (lf 33539064504349) (lf 104576584816600607743361050) (lf 3227907)) (node (lf 10805829789) (lf 1153025970829394080) (lf 69825364418639) (lf 3162443)) (node (lf 837765199746654370) (lf 129206375243971) (lf 127008761233574) (lf 12214902838)))) (node (node (node (node (lf 1597575) (lf 1187847) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 15906513101) (lf 1071985919098699946)) (node (node (lf 1712273) (lf 1638424) (lf 1712273) (lf 1712273)) (lf 855785096552530086) (lf 1761367) (lf 8255266907)) (node (node (lf 120409073868947) (lf 17047289982) (lf 120409073868947) (lf 120409073868947)) (lf 16980091053) (lf 68725718605853) (lf 3326223)) (node (lf 95119098552483) (lf 11953868503918561476612) (lf 8265145767599913156766) (lf 3408225))) (node (node (node (lf 581639) (lf 14362402902) (lf 581639) (lf 581639)) (lf 1369121227842879504) (lf 14966989007) (lf 130307833036972)) (node (node (lf 29138736029715) (lf 14631108698) (lf 29138736029715) (lf 29138736029715)) (lf 136901614280873) (lf 999917328870719638) (lf 1720444884832075870)) (node (node (lf 14832345237) (lf 123159932829786) (lf 14832345237) (lf 14832345237)) (lf 12819325087) (lf 139103053766861) (lf 3244337)) (node (lf 127005338427555) (lf 127007486173379) (lf 123710025179297) (lf 3506547))) (node (node (node (lf 1286277) (lf 1376273) (lf 1286277) (lf 1286277)) (lf 12550840499) (lf 1008921229322158224) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 16644472884) (lf 47832447000599) (lf 47832447000599)) (lf 103916399583387) (lf 1008925627905638600) (lf 141304358969569)) (node (node (lf 10671579287) (lf 138554169589866) (lf 10671579287) (lf 10671579287)) (lf 12819341473) (lf 53332690034775) (lf 3277117)) (node (lf 58827831894059) (lf 936859236700815496) (lf 15772442819) (lf 3441023))) (node (node (node (lf 1695889) (lf 15033171985) (lf 1695889) (lf 1695889)) (lf 101716973740181) (lf 14698569923) (lf 1859763)) (node (node (lf 84628054252196339615170568) (lf 117660227125306) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723570810925) (lf 121510733439179) (lf 3416479)) (node (lf 2617548835) (lf 5033746499) (lf 123710025195727) (lf 3424597)) (node (lf 1417261) (lf 129207314800843) (lf 61030076801099) (lf 1638533)))) (node (node (node (node (lf 873787397950718084) (lf 1376263) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 8707854109071898132676) (lf 8389501035)) (node (node (lf 1812127763) (lf 15033171992) (lf 1812127763) (lf 1812127763)) (lf 855784546461073558) (lf 12617996333166656897046) (lf 1711436586065690716)) (node (node (lf 2214830107) (lf 15436775508) (lf 2214830107) (lf 2214830107)) (lf 9298010295745849426076) (lf 68725987057741) (lf 3162395)) (node (lf 774711505958748292) (lf 918844288368394372) (lf 9371950412022486253726) (lf 3424613))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (lf 11879686313) (lf 16040714443) (lf 7449960527)) (node (node (lf 46732801155093) (lf 2031784) (lf 46732801155093) (lf 46732801155093)) (lf 34638710399019) (lf 53332287348761) (lf 14093884496544365527102)) (node (node (lf 4228128799) (lf 138553095848026) (lf 4228128799) (lf 4228128799)) (lf 17114325175) (lf 123709890928797) (lf 3506485)) (node (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 9445746397716005191840) (lf 3187075))) (node (node (node (lf 1679517) (lf 12214255633) (lf 1679517) (lf 1679517)) (lf 12282388643) (lf 5704933443) (lf 1144045712696787118)) (node (node (lf 100615985488019) (lf 13423263798) (lf 100615985488019) (lf 100615985488019)) (lf 102816351084699) (lf 1794139) (lf 17249050873)) (node (node (lf 14966579351) (lf 139654889193596) (lf 14966579351) (lf 14966579351)) (lf 17248542897) (lf 53332690001951) (lf 3547567)) (node (lf 102816082665643) (lf 1663051) (lf 7315677253) (lf 1089543))) (node (node (node (lf 1433759) (lf 15704342545) (lf 1433759) (lf 1433759)) (lf 846777897163571364) (lf 12544200349672429731860) (lf 17181909208)) (node (node (lf 50031738740763) (lf 128655343566906) (lf 50031738740763) (lf 50031738740763)) (lf 12685107381) (lf 122610245001371) (lf 3383707)) (node (lf 11208532131) (lf 13356277955) (lf 140202833862871) (lf 3408215)) (node (lf 7315365933) (lf 1053962173398221003) (lf 131407546245347) (lf 14630821978)))) (node (node (node (node (lf 565253) (lf 12214255623) (lf 565253) (lf 565253)) (lf 11745452199) (lf 7449747535) (lf 8389501005)) (node (node (lf 14161191059) (lf 16912449560) (lf 14161191059) (lf 14161191059)) (lf 12416639157) (lf 119311441748167) (lf 141304224653533)) (node (node (lf 10805813403) (lf 139652204838996) (lf 10805813403) (lf 10805813403)) (lf 69823216705591) (lf 105180088500219139439820828) (lf 3178785)) (node (lf 1368103) (lf 1630279) (lf 12986944728738600517664) (lf 3457387))) (node (node (node (lf 900799099506311300) (lf 15704580202) (lf 900799099506311300) (lf 900799099506311300)) (lf 3959857203) (lf 8781650092566125297862) (lf 69826438324303)) (node (node (lf 117110136283283) (lf 102266661453876) (lf 117110136283283) (lf 117110136283283)) (lf 94905178124558541550665770) (lf 136903762043093) (lf 140754603065566)) (node (node (lf 6375596059) (lf 16644833376) (lf 6375596059) (lf 6375596059)) (lf 105015911309471) (lf 139103053717661) (lf 3424567)) (node (lf 101716168335497) (lf 114912455614661) (lf 1859683) (lf 3416479))) (node (node (node (lf 385041) (lf 1638417) (lf 385041) (lf 385041)) (lf 6863008549520194945170) (lf 5839151123) (lf 909361)) (node (node (lf 819742003734659206) (lf 123157516910646) (lf 819742003734659206) (lf 819742003734659206)) (lf 846779546229620890) (lf 52232909905947) (lf 3162371)) (node (lf 53328528793625) (lf 17248526497) (lf 69825364451415) (lf 3162439)) (node (lf 102816082649251) (lf 12175328513094859710530) (lf 131407143526567) (lf 1089560))) (node (node (node (lf 1187857) (lf 16912449553) (lf 1187857) (lf 1187857)) (lf 846777897163456660) (lf 121510599237781) (lf 140754200232120)) (node (node (lf 102815008792731) (lf 14228717652) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665325) (lf 999920078253801626) (lf 3244301)) (node (lf 12013854883) (lf 14161600707) (lf 122610245099727) (lf 3359067)) (node (lf 12684992683) (lf 5436448837) (lf 130307900137643) (lf 15704342533))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x246c49484b3127d 0x256e0c8827a92b3 0xeac4aec1ab0bcd 0x25860d285e692bf) (w 0x258e1bd83790c0d 0x1a24b2c6f10f81 0x25a637289678e12 0x1a437187b90e11)) (q (w 0xfac1c2496b8006 0x25be1d584a692db 0x25724b8c31f0d61 0xbdc16d495d8cde) (w 0x161427d4973849e 0x189c02d497587de 0x1b2449f49778c52 0x25ee36486c092f3))) (q (q (w 0x193c4a3497d927e 0x260636486be92ff 0x1f2c39d4983927e 0x1b7c3db86fa930b) (w 0x5a4c3c003008e 0x18324c4c5cf0ba2 0xa4c5c5cf07e2 0x25dc4a046df8dbe)) (q (w 0x11c37286fc931b 0x1f24c8c709131f 0x250c4c9c64b0c92 0x424497868b132b) (w 0x173c2e88017021e 0x20dc3fc860d0c16 0xfa402d499790e2 0x1a2c4a0892f060a)))) (q (q (q (w 0x266643887f90d02 0x1a944cdc6c9128d 0x1f432586090b92 0x1a2c4a18871106e) (w 0x267649786851282 0x24ea4cfc6c90d85 0x174430489a18c86 0xf8c4ce8109002e)) (q (w 0xc1402d83e7080e 0x21c441b87f90246 0x25043458943132e 0x25da4cec92f0d0a) (w 0x1a2c4a0892f020e 0x10dc4a189970d02 0x1fe4114807d0c92 0x268e0a88871106e))) (q (q (w 0x1f434583431285 0x20dc1f883ed125e 0x1b2435449a590e2 0x1a1409289431282) (w 0x269e49781130d16 0x1f41048225030d 0x269c08383ef00b6 0x183c20489a5002e)) (q (w 0xb640a889a30c12 0x1fe441b898910e2 0x250434089949347 0x262c1f889770c1e) (w 0x20dc3fc810d020e 0x267c4a0499590e2 0x1a2c34281531286 0x5c4ca892f134e))))) (q (q (q (q (w 0x26244d1825b05a6 0x265649f87f9106e 0x25dc4cfc9790d4d 0x1a2c34289431282) (w 0x26540878103125e 0x26324cac8710ff2 0x1fe4497899d0d0a 0x26364ca812310e2)) (q (w 0x183c105840900b5 0x25dc4cb499d8c12 0x250c34089991282 0x43c4c4899d1326) (w 0x2654091898d021a 0x263643888370ff2 0x14c416f86710a01 0x26563068977060e))) (q (q (w 0x1a044a083071331 0x96c12e8016932f 0xfc44cb82df1333 0x1a2c4a0892f132a) (w 0x21c441b87f90d02 0xc1402d4995931a 0x24bc3428941060e 0x1fe41f883e71347)) (q (w 0xc1c4bb49a990e2 0x24bc2c385029357 0x18344d589410d0a 0x96c12e80171352) (w 0xd1416e82e10ce2 0x263443888370ff2 0xb824d6c9951286 0xfbc03e83431332)))) (q (q (q (w 0x26a44a08685125e 0x18244c687f91356 0x250c4d689930c1e 0x26a641b8871132a) (w 0x96c12e89a5002d 0x183c4d482df05ba 0x26544a189ad1326 0x263443888370ff2)) (q (w 0xf8c1f789a2932b 0x250c1a2834300fa 0x21c441b87f9132e 0x265433782df05c2) (w 0x161428149a3931a 0x26ac4a08685125e 0xd0c4c9807d0c16 0x21c441b87f9068a))) (q (q (w 0x19bc16f82e10cda 0x26964d1898d132a 0x14044d4c52f00b5 0x25044978307060a) (w 0x26944a186810d16 0x19b433782df1346 0x21c43fc898d132a 0x11c42378016931b)) (q (w 0x268e2978501132b 0x2504497830700b6 0x20dc3fc86810d16 0xb3c0f281dd10e2) (w 0x1bdc3b549a5931a 0x19b44d08606935b 0x26c62e48672935f 0x1ccc13349b39276)))))) (q (q (q (q (q (w 0x26bc4d949b58dde 0xb2c43887f91356 0x26be4d28943131a 0x26ce2c3858500f9) (w 0x1a1449789950a06 0x26944a189af1282 0x21c441b87f9059e 0x26964c681e303ca)) (q (w 0x25044d1853100b5 0x14044d989430d02 0x268e43888370ff2 0x1a7c36082d10ce5) (w 0x1af416d49af8c0e 0x26de33785fd0d4e 0x26e62fd86b90d4d 0x2694345894312fa))) (q (q (w 0x268c49786851282 0x26340ee81e503c6 0x26ec35e86a89377 0x25044db89b9135e) (w 0x24bc34586851286 0x78c0f281dd1346 0x19ca4d1c9a5131a 0x26be16886ab0bfa)) (q (w 0x26bc35585fb0d8d 0x1a2c4d08942935f 0x268c28189a1925e 0x181c2e4893a936f) (w 0x1afa4ddc9b71373 0x25044d789bb0d3e 0x24bc34589430d0a 0x26344d289a30a06)))) (q (q (q (w 0x25dc4dc49a3936e 0x26be43887f9024a 0xb5c4d786010ce5 0x266a4d7c98d1346) (w 0x26944d786a91362 0x266e4c689a305ae 0x16c27d84150c0d 0x41c4d989931312)) (q (w 0x1a14497810d021e 0x20dc3fc899b1282 0x26340f181dd10e2 0x10f427d49939346) (w 0x16c303852f1337 0x41c03e898912ee 0x2504497810d021e 0x264c4a186810d16))) (q (q (w 0x21c441b87f91346 0x26264c681e303ba 0x7944c489951341 0x264e3fc8837131a) (w 0x2a407f89a7127d 0x181c4388977134a 0x1a144a0866d1326 0x7944c48995125e)) (q (w 0x26863fc8837131a 0x1dd24d1c5e31275 0x33c14249a7935a 0x1afc21c89a2935f) (w 0x2504345894312f2 0xb6c1a2807d0d0a 0x1a2c4a189931342 0x19b43388995125e))))) (q (q (q (q (w 0x20dc3fc89a51312 0x26340f181e510e2 0x264e08784fc9313 0x24bc1f889b3002e) (w 0x1fe434086851286 0x78c0f28871106e 0x13f24d0c989131a 0xb6a4d1c2db02b2)) (q (w 0x43c12e83450262 0x5c03e805b1342 0xfc41f783e9132a 0x1a043428943125e) (w 0x77443888370ff2 0x26244c681e303ca 0x2504301897c9343 0x26964c689891342))) (q (q (w 0xd1403e84351305 0x78c4388837134a 0x25044c689890c06 0x14c44d149a59342) (w 0x1f402d810f04ba 0xfbc1f48995002e 0x1a2c4cb892f07e2 0x77443888370ff2)) (q (w 0x26244c681e303ca 0x19ca4c4c9a11282 0x162c363498d88ce 0x26944a14995868a) (w 0x193449d49899312 0x1a244a189790d7e 0x1f44d986831282 0x250c41b83450686)))) (q (q (q (w 0x1a3c49788710d12 0x267a4cbc989127a 0x250c4cb82d90402 0x14c402d83050d12) (w 0x24bc29788710ff2 0x24f434189410d1e 0x25e436149979312 0xfac28182d3133f)) (q (w 0x250434489430b0a 0x24f4347892f0d06 0x96c00b86711312 0x265c12e88370ff2) (w 0x1a244bc8942932f 0x262449e86831282 0xd141a1807c92f3 0x13b40eb82dc9343))) (q (q (w 0x25e436149a39366 0xc144cb89a11346 0x1fe4297853100b6 0x1a3c4978871106e) (w 0x1a244a186831282 0x25024bcc989127a 0x1a244a18683133e 0x13f24cbc989127a)) (q (w 0x1a924cfc671059a 0xb2435449a38812 0x1aec4d0843709fe 0x24bc4388837132e) (w 0x250c34189410d1e 0x25e44c4893d0d12 0x26cc327893a92f3 0x21c4347892f12f2))))))) (q (q (q (q (q (q (w 0x24f43448943106e 0x102428049799312 0x26cc1a1897c932f 0x1a3c4978979106e) (w 0x2504344894310e2 0x25f64c4893d0d06 0x260a4d0c1df05c1 0x1a244a1897d12f2)) (q (w 0x262449e86831282 0x25f6114807c92f3 0x1f2c3cc4983886e 0x185c2f849898f76) (w 0x184c2f949a58b82 0x79430749b38b82 0x193c21d807c936f 0x25f621d897c9373))) (q (q (w 0x1d663b387b70eb1 0x1d9e23084bf0951 0x1b9437185c30005 0x268e20389a28dcb) (w 0x188630f8621008d 0x13142f3866d0955 0xa8c14949bb8756 0x12f425549bd849a)) (q (w 0x115423c49bf88c2 0x1d8e3d987629383 0x1f3a4e1c3ab0bcd 0x26fa4e2c7790f6a) (w 0xa9c33d49c78756 0x1d1e37b87469393 0x1b5c4e5c2a70cf1 0x1c963d98724939b)))) (q (q (q (w 0x201e4058681100d 0x1f224e7c581095d 0xabc33e49d18f96 0x1db63df876c93a7) (w 0x1cde3b887950e6d 0x1b5c40349d584d2 0x1b5c33d48078da2 0x1bce379877093af)) (q (w 0x1dc612682a10525 0x1ce24ecc30f00b5 0x1b5c33c46f58dea 0x93414f82908e73) (w 0x27762a684a893b7 0x25ca4efc6cf0ced 0x1b4433c49e18662 0x2796262867693c7))) (q (q (w 0x1b444f3c2ad0cf1 0x27ae25f867693d3 0x270600f801d1381 0x19f24f6c4bf0cf5) (w 0x1b6c33b49ef897e 0x27ce3df87bc93e3 0x1b444fac2b10cf1 0x27e631d86ae93ef)) (q (w 0x12124fdc51308f5 0xfbc28149fd8726 0xa8c14849ff8afe 0x114c23c4a01849a) (w 0x280e151867888f3 0x281600f801d08f1 0xa42503c4c90cf9 0x109c3574a0984aa))))) (q (q (q (q (w 0xbf416d44278926 0x2836265867c9417 0x1c62505c2551415 0x93c16d47198f72) (w 0x141417186a8941f 0x1acc21486b09423 0x284e25886768853 0x19f238bc7b70e2d)) (q (w 0x15b42544a158562 0x1cce3df8732942f 0x1aba50cc2ad0cf5 0x26b43e4441f883e) (w 0x286e14c8678935b 0x1e3250ec22500f9 0x6ac3b84a1f93a2 0x28861d585e28ee3))) (q (q (w 0x1624511c64d0d7d 0x289e2aa86b2944b 0x2822514c1ab0bc9 0x25943b74a098656) (w 0x25964b287349457 0x19f2516c4b113a5 0xa9c33e4a2f8552 0x28ce18686a89463)) (q (w 0x1a5a51ac10f05c1 0x1bc43e08a378c3a 0xddc1db46f18ede 0x28ee14c867a9473) (w 0x182250bc469142d 0xc645134a3d8cde 0x1a4376870e947f 0x9da387c78b0ddb)))) (q (q (q (w 0x27ea3c5c24f05ee 0x107a4fdc01f003a 0x187434c441d883a 0x1c343d08752883f) (w 0x1dd23a9c0690652 0x1ed43bc4a418f96 0x29164e887ba9487 0x17242f14a478d2e)) (q (w 0x292e18f8a269493 0x26c2526c1b10525 0xe9c2564a4f849e 0x8dc0e44a518aea) (w 0x29561d485e294a7 0x1b0a52bc30d04f1 0x13743354a59866e 0x1bdc3cc87a70be2))) (q (q (w 0x26a226ec69d0f76 0x1a9c18787998a62 0xc4435449a98d4a 0x2976208839a94b7) (w 0x297e26284cd1245 0x1afc361833b12f9 0x298e4d183f294c3 0x251c532c3ab1215)) (q (w 0x29a6152828e94cf 0x2762535c1af0bc9 0x6ac0e349d98622 0x29be05180de94db) (w 0x1eec37b87c912e1 0x13f2538c6810d36 0x10141cd4a7388c6 0xf644c34a7586f2)))))) (q (q (q (q (q (w 0x138407a80f907b6 0x3d60e681d109c6 0x21821ecc46913fd 0x185c34b4987899a) (w 0x1b7e37086de93ff 0x11da370c9690df9 0x29de2298969816e 0x12c42628869109a)) (q (w 0x1bee37d804694f3 0x1a223cc0b708f1 0x1ee437149919322 0x1a44122866a8dc7) (w 0x29f630b869894f7 0x117436f4a7f8d06 0xa8c12682769503 0x2a16067884c9507))) (q (q (w 0x19e2543c2b110a1 0x28ac34e4a898d92 0x2a2e229851308ee 0x2182546c5550d5d) (w 0x174c3394a8f8996 0x2a4e1fa85029523 0x179a54ac5250d51 0x6c42f54a978362)) (q (w 0x2a6e31986ae9533 0x19e254ec45308ed 0xaa41494a9f855e 0x2a8e15388589543) (w 0x442552c3190d65 0x18d43574aa788e2 0x2aae52087309553 0x99a556c45308e9)))) (q (q (q (w 0x1dd424b4aab9556 0x2abe3b580cf0dee 0x2a8a558c0cf092d 0x1bdc3ba8497019e) (w 0x2dc54e87758ed6 0x219442684b308a6 0x2ace15688549547 0x153428288711546)) (q (w 0x16a433b4aa390d2 0x152a551c67b1546 0x2a8c2d485950d92 0x1bc035804d0092) (w 0x16962d28aa390fa 0x2ad63bb87bf0f51 0x174e00880130ba5 0x2ade3bd87950e81))) (q (q (w 0x2acc229877514f1 0x21c4259884d099e 0x1414544886510d2 0x1694551854d09a2) (w 0x152c2b885488eeb 0x152602680490eea 0x1ac2a485a50b29 0x1724303454980de)) (q (w 0x1dd63da873e8b4b 0x2dc1344a798f9e 0x2ace262867c9547 0x2241d584c507a5) (w 0x2ae643a8089811e 0x21f2554c6891551 0x15262a488611572 0x19ca55cc60105c1))))) (q (q (q (q (w 0x2fc13e4abb8ba6 0x21f436489ea957b 0x12402685810a8e 0x164a026c5490aee) (w 0x1bc035852b0a6a 0xb2c33945778a92 0xd842e4860f062e 0x18cc18c887910ea)) (q (w 0x12435786b31552 0x1a04046808b0096 0x12fc51840499102 0x1aba025c87d0a92) (w 0x2afe34b8317948a 0x2172560ca450d35 0x12418c831f12e6 0x1eec37b87c90d66))) (q (q (w 0x2204340861d0d2e 0x26dc0da4049910a 0x21d442e85c90bca 0x2aa4319831f10f2) (w 0x1b440886af0d66 0x1eec51b406d90b2 0x1b43e4c7c90dee 0x220434080490562)) (q (w 0x13b443e8859110a 0x1ac2d4859309d6 0x11842a6850500de 0x12c02685770a92) (w 0x15244f5887c8093 0x14842cb40498092 0x1524037806b0b2a 0x14d42c7404b8092)))) (q (q (q (w 0x1524037806b0a56 0x1ef434b404d8092 0x324055406b8dde 0x1a1c174869a80db) (w 0xd8435e836a80df 0xda22bbc08d0116 0x2340458337054e 0x2a1c1b445978da2)) (q (w 0x21f4368808d0116 0x2a1414245a98096 0x2a3c33d46ef8532 0x1eec37b873b0dde) (w 0xb8c15685768ddf 0x1bbc037869b10aa 0xcc442e8687048a 0x152428285a90632))) (q (q (w 0x134440804910d2 0x21f42cb88590da2 0xb5c28140498096 0x12e33883f11316) (w 0x136009810f1525 0x25ba2a4c68313fd 0x1e543c9457788c2 0x16a63668a588b2f)) (q (w 0x1bbe3598a790509 0x1a237bca1f0b3d 0x1184253470b8e16 0x1e4e12986728e77) (w 0x179242ec7a50f45 0x37c2574879834a 0x4424ffc0130762 0x18141704a85814e)))))))) (q (q (q (q (q (q (q (w 0x2b0e34486b0951f 0x9e23a1c7570e85 0x12f42bb4ac5817e 0x2b1e36886be8aef) (w 0x1b0a564c6d10cf5 0x1b5c33b4acb8da2 0x1c4e3da8712959b 0x1aba567c6c90ced)) (q (w 0x2b463bd87950fa6 0x19ca3cbc7b50f2d 0x190c35f4ad384aa 0x1dbe3da876e95ab) (w 0x2b5e34b8a2b08e9 0x2a3256cc6810d2d 0x1f0434e4a8d8d02 0x2b6e0738a9c8d3b))) (q (q (w 0x99256ec341052d 0x1e843884adf847e 0x35603480d50e1a 0x122a388c3310d8d) (w 0x240a570c023004e 0xfd2571c9350996 0x1edc3834ae586f2 0x29ec55a8ab08e0f)) (q (w 0x2ad6091850094f7 0x12ba573c5c11289 0x210c03e4ae982aa 0xd242c586c295d7) (w 0x118425f848695db 0x8fc11e88d495df 0x8c013848895e3 0x287601a8a1c95e7)))) (q (q (q (w 0x3123d4c7a90cd5 0x2bd613d8277025a 0xa3a57bc4b31559 0x16a57cc35b06a2) (w 0x16a29cc5390a76 0x2a5a57dc53f0a7a 0x15a43594a978b9a 0x4742cf4afd864e)) (q (w 0x1f043c885190d36 0x48c4d1805a823b 0x29cc57fc4fb0416 0x2c06231852b0d52) (w 0x2c0e02b80550c5d 0xb02582c1b1052d 0xa3a583c245063e 0x1edc3af4b098356))) (q (q (w 0x2c2e34189b28ebf 0x18b255dc0a91575 0x2672315c62b00b2 0x18b617082d90246) (w 0x244a586c0c90529 0x1b6c33f4b0f88b6 0xa3c0d589169623 0x5aa589c255054a)) (q (w 0x19ca58ac147023e 0x16043634b1788d2 0x2c6e1d184a69633 0xd8258ec3a30955) (w 0x66a58fc2db162a 0x2c8612d82dd03fa 0x178a591c1e505b1 0x180c32b4b25874a))))) (q (q (q (q (w 0x178c1c281a9086e 0x19f41d283c90bce 0xb7433786711332 0x2c9e1b08b15163e) (w 0x702594c9c51561 0x9941438189033e 0x1f043da87350e7e 0x1874067829b0d32)) (q (w 0x1b4448f88910d02 0x99658988d9047a 0x1a5a595c0cf1121 0xb62596c6850a12) (w 0x5f416c4b2f83d2 0x5e40cd4b3182fe 0x2cd617e86a69667 0x2464524c3ab1491))) (q (q (w 0x2cde3198635122e 0xb623adc7b30eb5 0x1b8c0014a3d947a 0x2ce634086988dc7) (w 0x19cc2e485cd165d 0x2aa45228548965f 0x2cf64f987769677 0xa6c1438ab70935)) (q (w 0x244a55bc23d019e 0x42400b4b3f8a12 0x1efc3de841e9683 0x157c22d84929687) (w 0x11c3c48702968b 0x26645a082da8e07 0xbc41334b4180fa 0x1b8431040b5816a)))) (q (q (q (w 0x2d1e2ad86b28c43 0x145c0234b49864e 0x1a6434b82f105de 0x2d36178869a9697) (w 0x8040f44b4f8a32 0x2d245a7862096a3 0x1c1c03446218d02 0x2d243708b4a8e0f)) (q (w 0x1a0431d863d0c42 0x1b860ee82d88c43 0x246a5a9c15305b5 0x51c16d4b558da2) (w 0xea41d2807d1332 0x17942f181a911fe 0x21943f982b106c2 0x49416d49999056))) (q (q (w 0x17244cc891a96af 0x247c48b86351232 0x24424ccc63316aa 0x246c47f8b3704ca) (w 0xb8c5aa891f06b6 0xbf448e82f71186 0xe945a049999332 0x178c59888ff0752)) (q (w 0x20ac43287f30bca 0x18d448b89190b92 0x8d41ae8b55123e 0x11a4ccc6331332) (w 0x1bf45a5861b0c32 0x18fc03487090f72 0x2ada30cc681169e 0x47c1b246fd8aaa)))))) (q (q (q (q (q (w 0x1c264fa891a823f 0x2acc48849999332 0x1efc3cd426584ca 0x1cd63da87348f37) (w 0x2c8259bc5ff0a01 0x2c5458f81c912e6 0x2c7e1588361164e 0x126c0cf839f0bcd)) (q (w 0x1ed439f8779050e 0x2a34067829b0f9e 0x131448888910aaa 0x93c461823d0962) (w 0x2ac42288b2f0cde 0x19842cd867d1122 0x8b411a82370d2e 0x1a043f9861d163e))) (q (q (w 0x1f3c3da87790aaa 0x1e8c3e687bf0f7a 0x244454687d10f4a 0x20ac48b82b11566) (w 0x245458988d910ca 0x1b6c48e891f1332 0x8b648d86d10dae 0xd741ad82e304c9)) (q (w 0xbf448e82f71186 0x8b6384891b045a 0x1682132c7a50f3d 0x8b447f459b943e) (w 0x1c2614d89ae845b 0x266a3cfc469094d 0xa240cf85e91306 0x33c55884510cd2)))) (q (q (q (w 0x20ac43284b11122 0x244c33e83a90632 0x1ef434b85050a12 0x1ed43df873f0ef2) (w 0x155451387cf0f9a 0x1a0418c8ab31222 0xcbc03e861d11fe 0x245c4158865065a)) (q (w 0x1b5c48e832b11b2 0x8b4198891f06aa 0x2242116c6db122a 0x17242f546699562) (w 0x172432286068e7f 0x8b448d477987de 0x17aa116c91b13ea 0x95458447a38766))) (q (q (w 0x1ef60138a748f4b 0x2c524c1c40515c9 0x940cc49998116 0x65e01281968333) (w 0xe720cdc0250335 0x9c1cb439d804e 0xe6e013839a872f 0x6720dbc035036d)) (q (w 0x8c063419d804a 0x6d601a81b4818f 0x392071c03301c5 0xcc07040e58066) (w 0x37e01980de81c3 0x5aa4bec03712f9 0xc401f416b8116 0xf6018803c807f))))) (q (q (q (q (w 0x312046c08d0471 0x8c06140c58046 0x8e6047844a8187 0xe62225c08f0899) (w 0xdc1db4399804e 0xeee01b83ba876f 0xed21dcc0370771 0xdc1de43b5806e)) (q (w 0x1136047844e877b 0x2972227c03314dd 0xdc51c499b804e 0x28e6156878a943f) (w 0x2cca52ec6d71669 0x1a0c4d24a6f83fa 0x6e00d803a934b 0xe3a01dc5cd12c1))) (q (q (w 0xbc1d0438f803e 0x68601681a08743 0x25c2042c085045d 0x20c0b2422f8d1a) (w 0x58e041816282cb 0x2c124b8c0371371 0x1a3452549b984ae 0x298601b8a609497)) (q (w 0x27fa026c4710099 0x29c55d49ff801e 0x3d634880f4814f 0x26da26ec68309b9) (w 0x1b9c00149b78ba2 0x1ba637480028dcf 0x11a001c6eb0005 0x1bfc02346eb8e02)))) (q (q (q (w 0x11e38280468dff 0x7e2034c70d00d1 0x1eb433541f98e5a 0x1c163d3866a8e03) (w 0x19aa386c7ab0cd5 0x1ec4335472d8f5e 0x1dee3ca877a8cd7 0x1c523c2c7950f09)) (q (w 0x1d5c3a647158eae 0x7e63ab81f88e9b 0x1c123abc7cb0efd 0x1efc3a447058f96) (w 0x1dfe3df87808e93 0x1c323c0c7bf0f51 0x1edc3a8470d8f6a 0x1ca63dc87288ea3))) (q (q (w 0x1b9a3b4c7b90ed1 0x1e8437546e78f66 0x1a63d080688dd7 0xa374c7890dd1) (w 0x1d5402340038eaa 0xce0198016808f 0x5a03ac075002d 0xd400b40318062)) (q (w 0xde01b8016806b 0x5a038c071002d 0x204400b407380e6 0x1e2641980168eab) (w 0x5a3cac819002d 0x205400b47a19076 0x1ea640e80168f4f 0x5a3d5c827002d))))))) (q (q (q (q (q (q (w 0x210c00b47ad907e 0x1ec641b80168f5f 0x5a3d9c847002d 0x20ac00b47b59042) (w 0x5e41780168f6f 0x1f2005c00b00f9 0x3c03e400d801a 0x1f63ec807c801f)) (q (w 0x6e04080290035 0xf2014c021007d 0x94537403d8042 0xc60108030807f) (w 0x1f23aac7dd0ea9 0xcac505407d8fba 0x1e263fb87888f73 0x1e823cac7e30f29))) (q (q (w 0x1f7c3d347a18ffa 0x1ea63f287a88f4f 0x1eb23d5c7ef0f55 0x20143d747ad9002) (w 0x1ec63fc87b08f5f 0x1ed23d9c8090f65 0x1fcc3db47b58fce 0x5e3fa80168f6f)) (q (w 0x2a2a3dfc46b13fd 0x80430747cb8966 0xfc41c247d98c0e 0x9e410381968fef) (w 0x202605f880184f6 0x13ac29687d900b5 0x181c3ec863089d7 0xdc01a85ea9023)))) (q (q (q (w 0x94011827e902b 0x207602b81109033 0x24fc49484b71139 0x209e3438a369043) (w 0x202600882531011 0x20ae1bc83931021 0x20be3c485090f61 0x20ce342868711e1)) (q (w 0x13aa41bc0db0521 0x2632275c0490a52 0x4bc242483b84a6 0x33c46e483f8912) (w 0x1c12f4843912a 0x28344544847800a 0x19cc0bd8276931b 0x172c2f1417b84a2))) (q (q (w 0x11942e7867293ff 0x1a1c34088fc9417 0x1d4038859494df 0x164403c858c94eb) (w 0x164612886728b1b 0x1dc2ca4a8b8ba2 0x2b9618f86b29577 0x238a582c1530221)) (q (w 0x2542589cae51552 0x14244994b158c2e 0x1a0c4994b1f927a 0x2b944454b218d0a) (w 0xcc2554b27911a 0x1a0c47b4b2f806e 0x1f640f34b338d0e 0x1ec21a8b358c1e))))) (q (q (q (q (w 0x2d2e0d785ea9683 0x2d561118227030d 0x126a5acc14d02d5 0xc2c13c4b5b819e) (w 0x110c4c84b5d8182 0x7943164445888a 0x10bc21c83d296bf 0x16242c5800e96c3)) (q (w 0x2d96122828296c7 0x250c496854f1271 0x15442aa892096cf 0x24bc2af892296d3) (w 0x23c25b3cb6716d2 0x125a5b4c68d0d16 0x17144b54b6b88b6 0x2dbe38c896696db))) (q (q (w 0x24925b8c71f02c5 0x24f25b9c9270c86 0x2dcc2a7893b0c86 0x153c4884b758b82) (w 0x23125bbc9151226 0x23245bcc8c70a9e 0x2df61c6847496f7 0xb9436f86fb0a22)) (q (w 0x170c2e280b90166 0x1ccc3c0826915be 0xb9650d823f0eda 0xe1d080030ec9) (w 0x1c825bfc02f0842 0xa5c0c1630dd6 0x170c0178a9d0166 0x1e043e640038b8a)))) (q (q (q (w 0x225a5c2cae51707 0x224a5c3c4b50966 0x272c4524b898972 0x2e363e68ae51717) (w 0x1e0423a85db05c9 0x141c2598b8d0eda 0x213c3f08817115a 0x22bc22a88b11176)) (q (w 0x25da172c23f16ce 0x176e35286a90622 0x24e2172c2e51155 0x2dfa5c6c68d0d26) (w 0xb944514b8f8b8a 0xe2c1d042e5971a 0x1154479850708ea 0x3ea5c8c8ed11e2))) (q (q (w 0x45e09a8097022e 0x138c3c1876f1721 0x1a43b2871d022e 0x106c09a82170dda) (w 0x16742cf86b30d5e 0x1e3c3e68493092e 0x141c42d88230eee 0x12cc478845516d2)) (q (w 0x1c6a08bc8ed11e6 0x1e0407d82410dce 0x124c24b8b8f0276 0x85c5b780fa8837) (w 0x1abc2cf81370846 0x29043e9878d0d66 0x2e4059841b0ef6 0x2a7427184e10716)))))) (q (q (q (q (q (w 0x45c3b6877f08ea 0x141c5b484550966 0x216c45f88f111de 0x23b447e87e91046) (w 0x1b0c5b382e511e6 0x108400142e5916e 0x124c458850709c2 0x290c386877f1382)) (q (w 0x114c3e787cd0ede 0x1acc45d4421847e 0x22bc5c388a30842 0x22ac5b388ad171a) (w 0x2e4059841a8843 0x2a7427184e10716 0x1db43bf8a4315ee 0x1acc08b84550f9e))) (q (q (w 0x23bc28384b316d2 0x1fa441188bf11e2 0x2d9c47988ed11fa 0x106e11f8780822f) (w 0x221a08bc421022d 0x114c23b8421816e 0x22cc32188b48e37 0x1bcc38d47e98b82)) (q (w 0x22e44c087e90e5a 0x228c2838453047e 0x224a38dc8af1162 0x2dca3f4c477016e) (w 0x1fa43b587050b82 0x260422a823f0a0e 0x24ac49088c51246 0x190c48c471b8e36)))) (q (q (q (w 0x23624e0c5c1122e 0x1cb43bd83370cd2 0x116c11f89811382 0x244c48888c3123a) (w 0x1c6e45b8a130e36 0x3c005800d0f11 0x8a4324833b10da 0x1a4c457486d9302)) (q (w 0x153c457471b8e36 0x1dac3f44b6f9162 0x11542838b750e0a 0x24ac49089231302) (w 0x2dec11f8a1316de 0x24dc43689328fd3 0x1fa63f486930d22 0x22bc458854f1251))) (q (q (w 0x229c38d8b770fd2 0x45e1728319022e 0xb964bb89d90d4d 0x1c6e2ed853f0a7a) (w 0x168604380830b41 0x99a3f4c4cb0ced 0x1c6c45a486d8532 0x2dbe3f188510b82)) (q (w 0x1f3438d8aa91169 0x21443f18b6f0f02 0x2e3411f88bb1172 0x2e0a5b7c8a308b6) (w 0x2dbc4574b73848a 0xad408b8b67115a 0x10ec1da41178b1a 0x2dd63e686ae96df))))) (q (q (q (q (w 0x23fa5bbc31f0509 0xafa5bdc9050966 0x1d2e3a5878301ea 0x164a3c1c2a711ad) (w 0x271c510843d02ae 0x20e44c84b8f8aee 0x27ac45b4b9190e6 0x1d9a08bc1171727)) (q (w 0x25a25cac54d0192 0x2e5e44389698972 0xdd4190842316d9 0x1acc35780f901ee) (w 0x274438284e309c2 0x8fc5cb876b0eae 0x115440b87e1109e 0x22bc2a888ab0a0e))) (q (q (w 0x115c22c86de81ef 0x2dc4ea896896db 0x1454288898e93ab 0x45c5c680f6972f) (w 0x18d411740f79176 0x228c07b88b0822f 0x16c1bc8ab481ef 0x122c2658413072e)) (q (w 0x118c2958ae1090e 0x26c5824ab58416 0x16c4d18501160b 0x2b845808ab5025a) (w 0x1aa4352820b08c6 0x10d44c14ab58a56 0x2e364bb86a69603 0x176c297853105c9)))) (q (q (q (w 0x1a9457f84fc85cb 0xa9c1b14aff8d52 0x1404582848a9733 0xc444ec89a30826) (w 0x4641604b0595fe 0x2c01a4b9b84ce 0x5341b34b9d801e 0xb9c05c8266973f)) (q (w 0xb9445a42e7847e 0x22b406788869743 0x22cc064819f1376 0x229418f82850506) (w 0x1dd411f89cb1152 0x1abc50d89bb8f9e 0x2e9622984969747 0x1f8c42886351741))) (q (q (w 0x22925d1cba31743 0x1ac411783191732 0x276435382051376 0x11a457f87990a5e) (w 0x2e8c2a68555115a 0x286c5d088510fc6 0x115c2e3870c9377 0x2e6626283d49437)) (q (w 0x182252dc53114b5 0x10742ce4ba18b92 0x115c1c48474883b 0x2e5c1c6847a8713) (w 0x2e8e38389670df6 0x11ec5b6838d0df5 0x2e9e07984fc871b 0x22da5d4c5c11299))))))))) (q (q (q (q (q (q (q (q (w 0xecc5ce49bb9376 0x114c4964bab8362 0x26ee4dd88ba975b 0x203444282e512a1) (w 0x3dc4dd868d0d22 0x1acc06489dc81ef 0x26ee39e87cd050a 0xe224eec17d03cd)) (q (w 0x1c2c37386fb172e 0x1b8a1c4c70712ce 0x25a422bc45708b2 0x3dc45c46e3972e) (w 0x2e5e31a893c81ef 0x2e9207bc0f71161 0x17143724baf8aaa 0x2ec631a88cc8dcb))) (q (q (w 0x2c125d9c5c11199 0x14ac35286a908c6 0x3de07b88a2960b 0x99a20ec5590839) (w 0x115a210c23f0842 0x2dc4b4826b0316 0x1c1c4b38745053a 0x1f84427823f083a)) (q (w 0x12e44434bb5902e 0x27442cb8421176a 0x1eec3e2876f0e6a 0xba4289806f0f82) (w 0x1086190831f0646 0x22c2213c567084d 0xad407b8a6f0842 0x116405984768843)))) (q (q (q (w 0x99c05980fc88b3 0x115a173c23f05ce 0x2e4135847702e2 0x1a44b3871d01fa) (w 0x27ec22c884f102e 0x1f0439a876f09ae 0x1d1c15f82130582 0x156c35882e9047e)) (q (w 0x1eec4e886b30ab2 0xb9a22bc51300de 0x205c034871d1476 0x22dc22b84b1109e) (w 0x1acc109855b0ab2 0x274416082bf0d62 0x1f043dd87350e8e 0x8fc174851300de))) (q (q (w 0x29bc21088b109ae 0x167a173c0f7056a 0xb9c45d4421826e 0x1f142cb859e85cf) (w 0x22944e588b688af 0x1d1c5cd4459863e 0x2d3c3e087bb0e6a 0x1eba2acc23f05d2)) (q (w 0x2e4c45649fb801a 0x1940ea4a3b8aaa 0x1cac38e80fd14fe 0x25428b87030dd6) (w 0xb0415f81f102e2 0x1d2456f826700de 0x1f3c3e6873513e6 0xba42ac8a3b0d66))))) (q (q (q (q (w 0x1963f0884f047e 0x2e2a0b8c00d0f29 0x19445b88870536 0xad453784591156) (w 0x22c417384d701ee 0x4ec04b80fc80cb 0x19603288ba812f 0x4ee211837512d5)) (q (w 0x1bc0f8ca450d65 0x2dc2173c5090aa2 0x167c1bac7070236 0x4ea22cc5a1083a) (w 0x2cc38684e102e6 0x39c5b5413b88aa 0x12c425f859f115a 0x4ec455867b110e))) (q (q (w 0x99c35788b7054e 0x1d5c4e8859715be 0x1f1445287351486 0xc7c19087c10f76) (w 0x1544173806f0646 0x1f8440b88af0a12 0xad453788b1109e 0x19411f80f705d2)) (q (w 0x5ce2898b3e8277 0x108c38387450539 0x1abc22a896909c2 0x3a45b5429d8aa2) (w 0x12c425f859f115a 0x22ac45b88870cf6 0x1d5c4e88597053a 0x1eec3e2876f1486)))) (q (q (q (w 0xc8c18f83210f82 0x14242a882e700de 0x22c44278817115e 0x3dc537813b0532) (w 0x167a032c065056a 0x19445d40e981ce 0x3c00687a880cb 0x1a6207bc8550016)) (q (w 0x10044c8413b8c4a 0x1a5c2ce841d05d6 0x1acc19083230d36 0x10061228b76853b) (w 0xbac34c81f5057d 0x19603288a283eb 0x30a2acc1210915 0x17aa381c1210136))) (q (q (w 0x1a4390472b8366 0x54c280416382c6 0x1d161d889fe8e43 0x95c42ac5d10ce5) (w 0x2b7e18f89ae9477 0x2cfe23882590ce5 0x2bba390c72109f5 0xa9c4c64b6b8e06)) (q (w 0x2dc6216844a931b 0xe825bbc4c512dd 0x114c249437386e6 0x2e4e0648ba49717) (w 0x22dc03286d71171 0x1116043844480cb 0x1f324b2c96504cd 0x26344524b439686)))))) (q (q (q (q (q (w 0x2d0a5cdc8b7063e 0x27cc39e4b4385d2 0x68445282890c42 0x28c3ca816d04ae) (w 0x32439285c90ce6 0x1c2c45a88b30762 0x18d425f873b0ece 0x15342ad88ad0c7a)) (q (w 0x1acc51384290d62 0x1f84427823f1686 0xb9c4578463102e 0x19445b8b9b0d1a) (w 0x12e45da826682db 0xc7c1908887016e 0x1886346823f0646 0x22cc2e48a211151))) (q (q (w 0x22b43198635116a 0x165c3108a270d62 0x1f143b7873513a2 0x144c03787c10f76) (w 0x194174816d1156 0x1212032c8b10d1a 0x11d20b6c461097a 0x19445d462188aa)) (q (w 0x115e22b806e9687 0x10161bc8405072d 0x2e925a1cb431145 0x290c2cb8a9d01d2) (w 0x1f3c3e980e98ede 0x1dbc56d8ba49737 0xbac09d4adb9486 0x1464176869a976b)))) (q (q (q (w 0x145c30f8696976f 0x2ee65da8bb70df6 0x1aa24b7c4c112dd 0x23c2dd4bbb8a6a) (w 0xc3c29c4bbd8116 0x121a29cc5db171a 0x1242de4bbf88c2 0x1232024c08b011e)) (q (w 0x8c01387f30a6a 0x1260248bbc8117 0xc84047c63d0d61 0x14ec29c43218d1a) (w 0x133433b45398bb6 0x22a45dec6db0a77 0x15aa5e0c8b71686 0x1484243456b8e1e))) (q (q (w 0x1bcc396470f88c6 0x1d363a687c69787 0x2f163dd875709c1 0x138a588c2a71621) (w 0x13244e44bc788aa 0x12ac21c8a1e9793 0x8c013848c9797 0x340078032891b)) (q (w 0x2f3e1ca816c979b 0x71259ac66f1669 0xa1a5e8c1ab0552 0x37a10ac285042a) (w 0x1cdc23b4bd3829e 0xba4285873784ce 0x2f5e151828e97ab 0x1c3209dc2ef0275))))) (q (q (q (q (w 0x1ec25ecc5c50482 0x1ec6438800d0016 0x2f6e343897911e5 0xb625eec3fb071d) (w 0x8845a84bdf8682 0xb825f0ca0f05be 0x1cf25f1c2db03fe 0x2f9614289b5936a)) (q (w 0x2d6a5f3c4b514ed 0x25a25f4c4b70aa6 0x2fb622a8beb8a0e 0xc14183841300b5) (w 0x2ad429586a90d4a 0x2fc63a1866a97df 0xc4e189831500b5 0x2efa3b0c7610741))) (q (q (w 0x2ad43c44bbf8976 0x2ac45d2845b0f6e 0x33c14287410ef6 0x1f740048007000a) (w 0xc3417e825e8e83 0x2a223eec007000a 0x1402136c84704da 0x191459a4a89886a)) (q (w 0x1b5c3ee86a897e7 0x269c4b447dd939a 0x2fd625984531562 0x1f9c2898bf78fbe) (w 0x20625fcc7f50aaa 0x15345fb4819855a 0x20341988bfb8d86 0x20643d4825f17f2)))) (q (q (q (w 0x1fd40048007000a 0x1fd25fcc7e70a26 0x2b843f987f917f6 0x2fda5fdc7e70ce2) (w 0x20325fbc5130aaa 0x97c1638bf717f6 0x1f9c28987f504c2 0x243ee87b317f2)) (q (w 0x2b843f98005000e 0x1eea163c7f90ce2 0x279c3f24bf78e0a 0x18f422c42c7858e) (w 0x2a745588afd151a 0x1dbc52189d10b2e 0x114c3e087bb0f8a 0x155434085130966))) (q (q (w 0x1b444068681146e 0x144c3fa87d7058e 0x243ee87b30ff2 0x2b843f98005000e) (w 0x1ff2163c7e70ce2 0x19e43688bc117a2 0x1fac1268021004a 0xb1e16382a704aa)) (q (w 0x1fba22cc3311595 0x2b2e57987dd8996 0x13c02986950a96 0x2062579c2c70ce2) (w 0xcc419b884704da 0x155440686c90d86 0x2fd43f3426d8a9a 0x1412782550f52))))))) (q (q (q (q (q (q (w 0x1e5240cc009000e 0x2064156825f0552 0x2400380050f4e 0x1fe43f9826d0a0a) (w 0xf445b883d484bf 0x19c4565825e84db 0x2457987b3058e 0x1ce43fa8005000e)) (q (w 0x240038af30f66 0x2aac558425f800a 0xb1e22984b5016e 0x97c36d89f50f29) (w 0x97e00280070012 0xf561e883ab0f41 0x1c00287ef098a 0x97c01380210012))) (q (q (w 0x170c2e286de84bf 0x206636d8a188dbf 0x54c16e48478986 0x175c23a4aab82b2) (w 0x27cc34b876d0f02 0x144c57087b68baf 0x2400380050a0a 0x2b860f186089597)) (q (w 0x1c002825f0f5d 0xccc14a425f8012 0x15c43614af3834e 0x8ae11a822a96e3) (w 0xb2c0f34bf98352 0x2ff636586be97f7 0x2d1a5ffc45508ed 0xb625a3c68d0646)))) (q (q (q (w 0x19343d04c0185ee 0x1f40048007000a 0x1e2422d87f49807 0x301e156827a980b) (w 0x8c012830d04f9 0x193c3d04c0984be 0x300c0048005000e 0x161c2c58c049807)) (q (w 0x30160048007000a 0x1b0c605c6d10f5d 0xcec0048007000a 0x301a602cc03180a) (w 0x301e12f8023004a 0x7125eac0b717a9 0xa1c0cf87e30562 0x301c3d4823d0536))) (q (q (w 0x240038005004a 0x1df43a180cf0042 0x1fd43d384b71562 0x15342be858b0ff2) (w 0x1c00286d10d86 0x2ee2606c33b0012 0x30343d74bb98d0e 0x143f38c03180a)) (q (w 0xbca601c009000e 0x1afa179c6eb0e9e 0x1c00280091816 0x10862ab8420980b) (w 0x155e14c86791009 0x2f52605c3530b6d 0x300c6024bd588aa 0x30364fa87e2980b))))) (q (q (q (q (w 0x1b02607c8050d9a 0x2460187af0da2 0xf72608c005000e 0x17ac3fe43dd86da) (w 0x1c3414185bf033e 0x1f5c00c874b0eea 0x1a72141c2450fb6 0x182c2df86110e1a)) (q (w 0xba414187ad1682 0x1a1c122854d0aae 0x20bc21a84390fd6 0x16243fa845b0af6) (w 0x2400385850f12 0xd3413e4283800a 0xa0c3f2855784f6 0xce419d81e700fa))) (q (q (w 0x304418c86bd0662 0x300c6028c0f0f66 0x240038005004a 0x1f9c12f80510046) (w 0x1460387ae80a3 0x1eda03ec009000e 0x142898acb08c6 0x25a12fc009000e)) (q (w 0x25e13382850232 0x25c141c29b0fbd 0xafc10989670e32 0x1d1c5a484290582) (w 0x1eec39a877513a2 0x97c0378a710f82 0x1ea417382e90f12 0x1c00287f900fa)))) (q (q (q (w 0x9143ed87d70012 0x1fac34687e7063e 0x2f0204bc051101a 0x1b6c130867f0562) (w 0x33c05b8be484bf 0x13243fa87f30f4e 0x1c002825f0986 0x203418f82450012)) (q (w 0x143d7828305d2 0x1a5a12fc009000e 0x1f43f242e78a36 0x1443f3809704be) (w 0x1324045407d8fd6 0x2400380050f6e 0x1e9c2af87408117 0x1425884c30fea))) (q (q (w 0xc7c1228009000e 0xb8c4da40978fd6 0x33c05b8a95050a 0x25c3fa87a70f12) (w 0xa0c0458acd0986 0x1b5c3f5831f048a 0x140048c090f52 0x27d45a1408b800e)) (q (w 0x20340458c090fd6 0x1ecc36b87e700a2 0x14003800900fa 0x1c00287ae80fb) (w 0x1d3a03ec07d0012 0xb6a045c2f50dd6 0x1acc271831901e6 0x122a04bc5510d16)))))) (q (q (q (q (q (w 0xa0e295825f88c6 0x32e19380cb0509 0xc9c14281430d65 0xbd631f87068287) (w 0x1a6231fc6351615 0x130c50b469d92ca 0x142c00b87f90f12 0x1a5c06480cf0a26)) (q (w 0x1cd44c287c1050e 0x2400380050e62 0x19fc26687ee8dd7 0x1cc628987f90db6) (w 0x1f043b7838d08ed 0x9a40c587310d2e 0x1a7417882ef0dd6 0xac40e2819f0c3a))) (q (q (w 0x1f5c0108019004a 0xa6c340823d0fb6 0x1444068795016e 0x1f44028a390f52) (w 0x1c0028009004a 0xf5200cc7df0fce 0x1eac25880270042 0x1460048005000e)) (q (w 0x1443fa84b50fbd 0x13244f840198032 0x1234231854680a3 0x9c01180530912) (w 0x1a5402887dd009e 0x2440280190f6e 0x303200cc007000a 0x643d988050dae)))) (q (q (q (w 0x6600280070012 0x12d453b855f155d 0x88c170402388aa 0x13e06f84ae804f) (w 0x14e35984290ad5 0xb8203ec6351585 0x6821c6c1e30686 0x78c17043d58e4a)) (q (w 0x15ae289806e891b 0x11da375c1a90bd1 0x2ac2398c4550a16 0xcdc3604741896a) (w 0x6de11281b68e97 0x89609b81390d65 0x1d3e32485850d8d 0x1e2627d843d0c0d))) (q (q (w 0x2ab23d4c4530931 0x153c24b47d78a26 0x157c35947db88b6 0xd0436047dd8d16) (w 0x116c2af84968fbf 0x7140d587a08fcb 0x240038005004a 0x1e52010c0190042)) (q (w 0x840048007000a 0x9606e82968043 0x1eba3f3c3b7095d 0x1c00287e30552) (w 0x1601080190012 0x2aa2003c6d50a75 0x53c07040098abe 0x8632186c08033))))) (q (q (q (q (w 0x1f8e2e4864715c1 0xa523f5c6db1791 0x90413447ef854a 0xcac3d247f38316) (w 0x1b6429c47f5854a 0x125c09c80ec8a73 0x109424b40ed819a 0x15542ce41398932)) (q (w 0x14e60028538884b 0xd9413c824f0695 0x1b5c354812b025e 0x1cc3d789bd055a) (w 0xc5403880350066 0x143aa8977000a 0x9f415781968ff3 0x190c3d047fd84f2))) (q (q (w 0x298c3fe824f166a 0x1b243548799025e 0x18a403980750ff2 0x143aa8977062a) (w 0x49408947f98f5e 0x2036095816a900b 0x1aa2417c2ad0f5d 0xdaa4f8c30d0256)) (q (w 0x27c618689f1105e 0x9fc0b585350189 0x1a9c20a862f0412 0x1d544f88b8d00e2) (w 0x14186882f06d6 0x18ba3aac30d0d52 0x1a9c3fc8205082a 0x1d563aa830d1466)))) (q (q (q (w 0x1d563aa86d70f5d 0x442417c1fd03cd 0x7fc5fd49f18246 0x1a2c2af86ae942f) (w 0x29de209839694c7 0xd401b85e70f41 0xb72557c0050cde 0x26aa565c131024a)) (q (w 0x144bb49ab800a 0x2676002899c92ef 0x1e6202dc00500b5 0x144ec4799800a) (w 0x2b360028af493b3 0x2bea316c0050c59 0x1440a4ae1800a 0xde0028036902b))) (q (q (w 0xd257ac005165d 0x1403a4035800a 0xce002803280eb 0x13aa038c00500e1) (w 0x1453a44eb800a 0x1ce002807294eb 0x176a57dc00516bd 0x1458245db800a)) (q (w 0x2cbe0028b9c960b 0x26a25a0c0051755 0x1417249a9800a 0x2bfe0028afe85cb) (w 0x2e3238dc0050e35 0x145e64b5f800a 0xc4e0028312971b 0x2b32002c00517dd)))))))) (q (q (q (q (q (q (q (w 0x30a5cec27b013e 0x2c3d34bab825a 0x1e9e426800d001e 0x21362318a8914e5) (w 0x93c59a837d0bc5 0x94c2e48251102a 0x2c00787b49513 0x1b0242cc859001a)) (q (w 0x1b3459ac64f0672 0x2f3619d86c29793 0x1d4437d4be58b16 0xca617482ef0652) (w 0x1e023a8c1a90bc9 0x1b9c37280fb0496 0x1a438589670e3a 0x4f404a8119042e))) (q (q (w 0x13845e386b30846 0x16a034c77f0d16 0x121238ec4150262 0x195a5f7c461097e) (w 0x2fee114834b00f2 0xf3a3c2c7850fa5 0x30162678c03807a 0x1a6c30f82ed0df5)) (q (w 0x9743da4c078d2e 0xc0402d47b584b6 0x93c13b830185fe 0x30360f2860c9813) (w 0xa42607c0130189 0x17c20dbc293036e 0xc444bb4c118c26 0x304e0cf85e68623)))) (q (q (q (w 0x28e05280a30ce5 0x1f72052cb310369 0x71a5c1c45b1706 0x1cf44d74c158562) (w 0x29da60cc781182f 0xdec1cb4a7786f6 0x307608785009837 0x2b5a60fc5130a91)) (q (w 0xa941484ad78c2a 0x43c16f4c218cde 0x30960af859e9847 0x309e13d80991599) (w 0x122614c9d11535 0x13ea024c87d130e 0x31413e498787e2 0x30b636d887c9857))) (q (q (w 0x109a4c9c4711325 0x2c22213ca4113a2 0x15a424b4c2f854a 0x11bc33940cd819a) (w 0x30ce0648a009863 0x1dda61ac51d0d35 0x50424b406b80d6 0x12261bc6b30283)) (q (w 0xdf41db4049985a 0x30b60bb8196876f 0x2b4a5d7c4b3175d 0x9345eb4c3988d2) (w 0x124c59e8ad897af 0x30ee2aa84530a26 0x214261ec51315b1 0xdd261fc6d713ea))))) (q (q (q (q (w 0x1074210821715b6 0x289c5468a9d0b3e 0x22443485550966 0x1dbc4e8859710c2) (w 0x2b643e087bb0f8a 0x2204340861d0a26 0x203c03f8875187e 0x2832024c04910e2)) (q (w 0x1260248865150e 0x1c2203fc0130185 0x1244304089847a 0x27dc43e404990fa) (w 0x1b4433b437590a2 0x1c2611e82868843 0x12602483751109 0xdd600881771599))) (q (q (w 0xa3a407c3310d81 0x11a44e748518346 0x21960f2860890c3 0x1a62434c179032d) (w 0xa6c133487185d2 0xba434e4875816e 0x3a43e2469d8d0e 0x271451340e98f82)) (q (w 0xa3a440c49b10fb 0x2aa2442c2550682 0x144c57b49cf8aaa 0x2bde18f8b64950f) (w 0x2cba5b2c2fd0d51 0x12450e4b2f801a 0x22dc0d58946943b 0x3c0068814987f)))) (q (q (q (w 0x62620c0490016 0x295462040198142 0x2c00787a094ab 0x2f4a621c049001a) (w 0x5e44174bd38142 0x60e0c18a16905f 0x27721dbc433076d 0x9545ef49dd843e)) (q (w 0xdb61b68bdc942f 0x1cfa579c2a515e5 0x1744606473f8c86 0x2c1e3468b0697bb) (w 0x2d2a572c68d15c9 0x1a1c4384b4b8b9a 0xdbe1b78b7e90e3 0x2eda5bfc6871769))) (q (q (w 0x17046084bb58d0e 0x2e463fd8b90976f 0x58a415c37b1055 0xa6c16341638106) (w 0x2f5611f8bd4858f 0x192589c68d1625 0x1a1c0fa40658d5a 0x2f061308bc083eb)) (q (w 0x2b5a56dc4b515b5 0xbc41944ad78d06 0x150402b85448653 0x194403d86528a83) (w 0x124090805a8a8b 0x194e12c88368ca3 0x192163c23d058d 0x1ab45e0406584c2)))))) (q (q (q (q (q (w 0x2f060b98696906f 0x89c597c049165d 0x30360aa897c97bf 0xf441e9840b0735) (w 0x3c00587b28737 0x26ba3d9c049001a 0x8a432a49b5936a 0x311632586c09823)) (q (w 0x311e2c486490d7d 0x2f7a624c3471889 0x2ac444f4c4b82ae 0x313e0d3828e989b) (w 0x13ec09284110a95 0x112a628c7bd0a06 0x152a201c42b0806 0x140c27d8125081a))) (q (q (w 0xf1420b442b8806 0x142c49743c58786 0x2e320b9c173122a 0x1afa5c6c0490016) (w 0x314e02486c3181a 0x152a62ac0a10221 0x4940884c5780aa 0x1a5a62cc50309f6)) (q (w 0x31762298c5b97ee 0x22f262fc40707e9 0x316a630c8bf048a 0x2ec44694c63848a) (w 0x31962598c3a9763 0x319e34183170a91 0x1ade3c087cd0d6d 0x130c2534c69863e)))) (q (q (q (w 0x36408580aa98d7 0x31be0d281c498db 0x29a2638cadb0b3d 0x1a0455f41a7834e) (w 0xc7c122828898e7 0x31d63e6822e8513 0x1c263bc1550155 0x5642dc40d981b2)) (q (w 0xcec19c80f698f3 0x5640a884fc98f7 0x31fe08382de98fb 0x178a640c50b15b1) (w 0x53c62a4c838866 0x321632786c698ab 0xa5a643c01301c1 0xfb40f44c8981b6))) (q (q (w 0xdf41f94c8b802a 0x1b5c1724c8d8866 0x8840f342e58092 0x181c30585d1191f) (w 0x181c11181e69923 0x1a2c4aa4c938c1a 0x1a2c49b4c95926a 0x1a1449c4c978d02)) (q (w 0x140264bcc9712ae 0x14dc02d4c998a52 0x6d229bc0490a66 0x179c4ff8c9b844e) (w 0x5645a94c9d8cde 0x327e04c80de96a7 0x13ec650c12518a9 0x328e234850310c2))))) (q (q (q (q (w 0x30342f24ca5886e 0x303602482930bce 0x5c6024800f02e1 0x16c3cc83e909fd) (w 0x12418383050592 0x300e0248c02994f 0x32a6105820904fd 0x37a180c0490601)) (q (w 0x10542454cab88da 0x2f7c14b4cad8826 0x2d8c3d74caf8d82 0x1242c58589001a) (w 0x162c2c4800a9963 0x2baa658c0491962 0x2bae02485850b0e 0x27ee024800f13f5))) (q (q (w 0xc4c353820904f9 0x172c3d74cb38092 0x81c0cd4cb58b9a 0x14b4294805a996f) (w 0xdc2f44cb98092 0x2cbc005800f001a 0xea42f44cbb8092 0xb640a88804997b)) (q (w 0x7dc179480585be 0x26ae02489aa85e7 0x26724bbc04912ed 0x12402d499d8092) (w 0x25f6024897c80b7 0xf2014c0490051 0x1244b8403d8092 0x1e66024879892e3)))) (q (q (q (w 0x29824ecc04913b1 0x1243164a618092 0x2b860248ae08c5b 0x3a5b1c04916c5) (w 0x124005400f8092 0x36024800c8017 0x176a57dc04915f5 0x12458245db8092)) (q (w 0x2d060248b40960b 0x2ad24d4c0491351 0x12457f4ab58092 0x1c6e024871a95ff) (w 0xc4a5afc04916bd 0x12400243138092 0x14e60248538800b 0x3022602c0491809))) (q (q (w 0x12438e4c098092 0x12602483108e3b 0xc4649f85071269 0xa3a647c2d5191d) (w 0xc145704cbf8656 0xc1c182805a9983 0xbec17c805a9987 0x331e32786c0998b)) (q (w 0x17ca0f0c1e10019 0x1f343cd870d0572 0x2dbc2f342b98f9e 0x187456c4b6f8bca) (w 0x332e0c882769993 0x23c2666c6d70e35 0x28ba667c6910d1e 0xc143704cd18996))))))) (q (q (q (q (q (q (w 0x1b8625f873a860b 0x13ec08383e900b5 0x334e2318a730e77 0x16a39dc73b09f9) (w 0x2bbc5f7812d0826 0xc2c184805a99ab 0x139e28584e68613 0xbd266bc1ab0525)) (q (w 0x4ac02d42f58c82 0xac41b18365046e 0x2b2c10c808c99b3 0x23620a820500b6) (w 0x51c12e85250225 0x80416e82d91332 0x2341b3812b00b6 0x22a046c4150dae))) (q (q (w 0x144c28a8511031a 0x22e5fa8aa3058e 0x12ba288c3410d8d 0x2e325b1cb6308d6) (w 0x2cb266dc64d0c9e 0x1540cb4cdd93e6 0x338656680c519bf 0x338e2e685cb0065)) (q (w 0x12ba672c12f0189 0x5a5a0c1b31682 0x5e007800b001a 0xec41d9800b006d) (w 0x9341508b0899cf 0x33ae1f88c9299d3 0x2d8c257846d00e1 0xd2403b89b90bc2)))) (q (q (q (w 0x2e325b1c58b01ba 0x339a676c6470c8a 0x2e341494cef801a 0x2874126829f0666) (w 0x11b42574cf1866a 0x8a40064cf381b6 0x30ba67ac43d02b2 0x36c6714cf7981a)) (q (w 0x33ee19582da99f3 0x17aa67ec2a519ad 0xccc6774cff8762 0x179a677c3b3066a) (w 0xd240124d0197be 0x338c67f8032804b 0x9414b8c8919b6 0x340e1d880369913))) (q (q (w 0x257265ec64d1979 0x20fc0614d05874a 0x95c0384d078912 0x21c43a682c09a13) (w 0x7fc0f44d0b85d2 0x54c12a82e116a6 0x34362c48b2e83ff 0x271c2c585891719)) (q (w 0x162c6864d0f8aee 0x1ef63de83ce9a1b 0x9fa688c3ab0bd1 0x190c3634d13832a) (w 0x31be0c88c6e9a2b 0x118c42689830a01 0x4340b583669a2f 0x14c429287b90656))))) (q (q (q (q (w 0xda23dcc799061e 0x16f268cc2350666 0x261a68dc40b0822 0x142c498498788de) (w 0x53c1704d1d9292 0xc0463f4d1f82aa 0x3486127870298ff 0x2b5a183c30700b5)) (q (w 0x24444938d238a26 0x2e244884d259246 0x12dc48a4b899246 0x2e1e5c48b871122) (w 0x2e264948555127d 0x349e4a18a87123d 0x34a6340868312a1 0x24b2693cd271259))) (q (q (w 0x34ae4a1891f0966 0x2492696c5cd0ce5 0x2502697c93b0aaa 0x34c64ab892b0aaa) (w 0x332a699c2af04ed 0x1a244a74d35855e 0x114c4764d378d02 0xa7c13b4d3991de)) (q (w 0x19ca69ec3091a77 0x44269fc5eb02fe 0x64c02d4d418242 0x64e12b8d3d0182) (w 0x255a69ecb4311e9 0x8843044d439a6e 0x34bc3594d458452 0x34a66948d429a8f)))) (q (q (q (w 0x350e30e8613129d 0x35261a183450019 0x29ca6a5c1df030d 0x20726a6c15902a2) (w 0x20761cc839d0026 0x353e33d83530b79 0x3546237847100e5 0x2ccc47d8691129d)) (q (w 0x350604d8d409aa7 0x355647e869112a1 0x3554346868911ed 0x355e14f88009aab) (w 0x3566237847100e9 0x295a6adc58509f6 0xddc1da4d5d849a 0x3c0058af49abf))) (q (q (w 0x184c4384d618afe 0x23e44a68953119e 0x260c1bc80749ac7 0x359e30a89269acb) (w 0x233c11f86151a15 0x302a6b4c8f9129a 0x195c6204c0b86aa 0x234c58a88709ad7)) (q (w 0x12ba6b6c8fd12ae 0x8fc6854d6f97a6 0x232c41b88f49a17 0x359e2298d669ae3) (w 0x2af26b9c3510419 0x11c460e4abd84a6 0x35d60058435183b 0x35de4c98d6509f5)))))) (q (q (q (q (q (w 0x544038847109f9 0x35862348d609af3 0x4426bdc30104f9 0x19ea6bec12502a2) (w 0x27226bfc5bb06a6 0x260c28149c98dae 0xd2a6c0c07902a2 0xc2413c434b80f6)) (q (w 0x355e1268d569b07 0x155a6c2c55518e5 0xd542dd455784a6 0x33c446435386a6) (w 0x152447b45bb91de 0xd2e03c834a9b0f 0x3626097813104f9 0x362e03785491199))) (q (q (w 0x23b448f88371185 0x9441298af49b1b 0x2474229892a9b1f 0x364e2bf800c9b23) (w 0x1c26cac52700b5 0x365e3398a8b04a6 0x9dc13f82530189 0x366e0aa8b8c9b33)) (q (w 0x1e7a6bdc24f1af5 0x96c0cc479f8b02 0x36060ac8d809b3b 0x36726cfc1dd0c19) (w 0xab413c4d9d849e 0x368e31a89449b43 0x4426d2c5211335 0x14ac4cd4da78016)))) (q (q (q (w 0x23ec18f88e69b53 0x227425c891a9b57 0x54c6a04dad927e 0x2bc65788c609b5f) (w 0x318627d8daf0a01 0x36c62e881db0c19 0x36ce255809915e9 0x260a161c2e90585)) (q (w 0x65413b4db5886e 0x1b1c6da84fa9b6f 0x36ee30e88709b73 0x227a684c2591a11) (w 0x24ac48e88d108f2 0x23d457288e09b7b 0x181c111860c9b7f 0x370e155827a9b83))) (q (q (w 0xca6e2c5131275 0x2d2c40a4dc78132 0x91447248159882 0x372617488c29697) (w 0x372e49185131221 0x35426e6c5a110dd 0x23b26e7c67116aa 0x48c08f4dc99b92)) (q (w 0xb0e34382c2823f 0x24a448d84b51139 0x232423c88969ba3 0x226223cc9151246) (w 0x1fba6e9c9251562 0x8326eac033006a 0xfbc3c442338466 0x13fc0a385b88f13))))) (q (q (q (q (w 0x2eb448f4dd78ae6 0x37660a784fe975b 0x37625c4cb8912a9 0x144c4764dd982ae) (w 0x36fa6edc8fb11e6 0x2840194ddd9a5e 0x2c4c55488f69bbf 0x2cbc5c682949627)) (q (w 0x11a42b684fa9bc3 0x2dc63678b709bc7 0x19c428087211509 0x37166e289489bcb) (w 0x245a6f3cdcb1255 0x2dec4804de99b8a 0x260c03c8d4096f7 0x37ae2318c611a2e))) (q (q (w 0x2aea6f6c1b3051d 0x37640704abb80f6 0x37c65a188a69bdf 0x37ce3038dc10cb1) (w 0xb826a5cd4b0019 0x144c48c4df589ea 0x37e60f282e09bef 0x35aa692cd251255)) (q (w 0x37ee039807500e2 0x229218bcda3062d 0x96c6fd4dfd847a 0x352c0d7800c9bff) (w 0xb826a5c25b0b9a 0x96c6fc4e01821a 0xb3e167860c9bf3 0x2a3a591c25b1645)))) (q (q (q (w 0x1832547c66f09ee 0x2bd453a4e0385ae 0x1e246e0800e9c0b 0x8ca3c4c46f0e42) (w 0x253a119c2f903ae 0x8641b14e078b82 0x37dc49e421985b2 0x237c28988d89bef)) (q (w 0x382e12786729c13 0x38362b78573001d 0x3a707c43d0cad 0x3a708c57f0b06) (w 0x384e2c28587198e 0xb724d4c6d71351 0x10441ce4e15998a 0xdc01984ac9c2f))) (q (q (w 0x386e0ca827a9c33 0x11bc007810d0a05 0x387e15688009c3b 0x283c16f822103d1) (w 0x315e02c8c569c43 0x1d2711c3eb001d 0x2f8c65c4e2587d6 0x134e26984849c4f)) (q (w 0x1f9a714c5210909 0x12ba3f3c00f171a 0x148c6ca4e2b876e 0x1ed612a87b49b2b) (w 0x1c2716c67105c1 0x27ea717c46f08e2 0x27cc53e49fb8016 0x4c4203854a94fb)))))))))) (q (q (q (q (q (w 0xb6c2818cb91b2a 0x38c6087899317c6 0x13ec08383e500b5 0x122a719c46f09fa) (w 0x291c3584e359972 0x181c21d8df29c6f 0x37ce23783f1070a 0x140a611c25d1845)) (q (w 0x356a71cc2d307d6 0x144c4824e259c4a 0x32e45394e3b91fe 0x33ee12a8cfa9c7b) (w 0x38fe17c820105b1 0xafa720ccc519f5 0x38d215fc2e9047e 0x1bea71ac4630182))) (q (q (w 0x1f42721c51d0a36 0x2fc12f47d184ca 0x391e67882909c8b 0xae63e682b914f9) (w 0x21a253ec70304bd 0x131c714486983fa 0xbc461a4e2988c6 0x39263cc873a986b)) (q (w 0x1fda725c1dd00b5 0x41c72547f78b9e 0xc1a725c2db05b2 0x5c2182ce4b060a) (w 0xc0472541718016 0x32e46694301849e 0x334e12e8e30860f 0x2bee2e8825b15f5)))) (q (q (q (w 0xb842c181e30015 0x43c12e8e3107b2 0x31fc02d4e4d88d2 0x31dc0054c7f849e) (w 0x83263bc25d1c62 0x33aa0c7c18f03b6 0x2ce20edc0150b9e 0x23da106c62505d6)) (q (w 0x9da312c8cd05d2 0x33ae17f8195049e 0x188e28b862315b1 0xcac718ccc51c95) (w 0x95c4284e4b84aa 0x21c04185a290a3 0x394623184849c9f 0x174c729c25d0ce5))) (q (q (w 0x1ec600787b08ba7 0x13fa72ac45311b1 0x1c12553c4fb154e 0x88416d4e57847e) (w 0x2e7e0ac8b9e9cb3 0x363a72dc25b05bd 0x6546cc4b1b9636 0xc3429587990a62)) (q (w 0x2cdc63f4d8f8556 0xfc43aa4b37820e 0x18a459b80bb18c2 0xc34355862712ee) (w 0xc3413b827f04a2 0x106e346841a8eab 0xd8a59bc68d16ea 0x31fe3cc869f046e))))) (q (q (q (q (w 0x121c72887031a2d 0x39462298b369b33 0x97a72ec9ab0d51 0xc4c209840918c2) (w 0x118c35486a50606 0x323c28143138a56 0x11bc3fb46bd8d7a 0xcec2c386c48fef)) (q (w 0x323e02a8e348d8b 0x1e262e783f10f11 0x38d61a18afb00e5 0x2a4e6d3800f1525) (w 0x389a72fcdf7129d 0x1a4472b4e2789da 0x29cc6a0825e9caf 0x97c0a88d409cc3))) (q (q (w 0x1a1c15f4d4194e6 0x398e2038502857f 0x1c4669c47119a5 0x2f9c4684e65868a) (w 0x2a9a733c91d1256 0x342a734c057082a 0xcec3d94d0b8d0e 0x37a44134e6b8672)) (q (w 0xaac6c14e6d91ea 0xaac0c8827e9b07 0x39c61f788109cdf 0x1f62739c3370d8d) (w 0x362c6c34e7587de 0x362e0fe898a9b0f 0x329273bcc5709f9 0x1b4c5e64ca58876)))) (q (q (q (w 0x1e403b86549cf3 0x10dc1c280749cf7 0x1b3435f4e7d8876 0x22f44b4888a9cff) (w 0x16a45ec8df11b2 0x2c0c3554e818246 0x10dc60886c29d07 0x10dc27f4e8589f6)) (q (w 0x14943658e849d0f 0x3a1c6084e8597fa 0x11c454a86c313e2 0x14945fe8e7b1d0a) (w 0x10dc1fa46cb8d96 0x31762898c5c97fb 0x3a1619c833b13f5 0x1e6427786291b61))) (q (q (w 0x13ec650850289df 0x36c66528c109943 0x1b0a362ce7b0d89 0x2bfa6d8c6bf1b62) (w 0x37a743c4630a56 0x5dc01a4e898026 0x1dee3bd872c9d17 0x2002746ce691ce1)) (q (w 0x3940554e8f9b8e 0x3a4e5228c3c9d23 0x32e274ac2ad1591 0x391412980bf1c36) (w 0x1c37 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,56494198007217252920441580942581473284),(2,9445872513348911407301),(3,139104932864201),(4,1720444883825287255),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,963883581633183830),(12,14362566807),(13,2162697),(16,1153061708111863998),(17,314464578630037007611051024409),(18,9408807852129016660127),(19,8818399453978650075290),(20,1638537),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(29,127006881947811),(30,1376393),(31,12080996517),(35,15089778950057228369924),(36,139104127639741),(37,71335294326897291684176051),(38,70730351788226115544768659),(39,67103316034428399917449362),(40,16711950549),(41,519972560624318741048569393385471217893382),(45,13691617436),(50,1008898684031033397),(52,312071340344536793053234263152011549192619384494931972),(53,1544803399852982364),(54,7748434236364012281879),(55,1711436584052023349),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,210015244607550),(63,107214464581781),(66,167129056133164),(68,11437373172956055117849),(69,28134988232722636951518755016411298188626011226116),(70,626472924255425520687281299624),(71,1720444884831682607),(75,63477654977974575030106340879084773458),(81,15167840403),(82,57430913249739798144680103),(83,128658296758419),(90,93091900048575593386844185),(97,98966516703378),(98,116558702747794),(99,116560313417877),(101,93696436745360302324047897),(102,103367843446410118131081241),(106,1582161660512826952449269436645382),(108,968380583385489559),(111,100066162565266),(112,117658348609682),(113,117659959222418),(114,117659959279767),(116,943339629854987689638083862553),(118,6937277357470449232260528605437972),(122,470968576149796767899684002923542193684484),(123,927840490963058740),(139,1720444883825025079),(142,126941823295046977894154269),(143,1153025970560802971),(156,12617969311018801291286),(157,1711436586065240109),(160,103366625961301253300936735),(161,945879886451073128450752921631),(177,23575750731575332442406918),(178,1297089471455674396),(181,123156108132508),(182,990910129817329860),(184,113261375979678),(185,1008926177526521949),(189,945859288190328995),(193,103915862737067),(199,71335294173751263377039523),(201,7859231810341714550933),(203,94569275629730),(204,98967322140834),(205,98967590576290),(206,98967590600869),(208,161631296610338),(211,855784546461147305),(218,819750800968704162),(219,69520023853916902279889046),(237,8707921669112951423148),(240,1058459173606678686),(248,1715941285204574270),(250,114859537981652103437107245),(252,130870204740245898366631972),(255,579423343010606505986220114079),(262,1711437685778243629),(266,11437233557518980341782),(268,77378263064863823443148975),(274,1720444884831445023),(277,8781505959233624285350),(278,116560783286356),(279,1720444884026351671),(281,1062952328142102692),(284,114912791199944),(303,990912328840544404),(306,3481963),(310,8265114234705067671688),(321,1139531116543770772),(324,11437553315291882373142),(334,2341937568356089564804747016488723339349790449652193083396),(348,7768472400084707385830518158934075),(351,11585118262331840045098),(353,94905288791508336031121434),(355,28412966877251568434323481),(359,71335294344902343942168731),(370,139104932946139),(371,14020088513050138288205),(377,269893900405549592242462785540),(378,117572721930475793989894150),(384,8670956115124821647541),(386,76473229046740420121813170),(387,8670969634171584471212),(388,13691756725),(392,1117015867520688213),(393,1153060607526346933),(395,14057472952931844046942),(400,210015244214319),(404,20770729053268071102268319071845089284),(421,1144028117624897718),(425,8302034751047790485689),(438,178126521458757),(439,337809006997422084),(441,179227039744071),(442,7822248249102035116195),(452,254427066361588396300845661517396213053130167845699588),(454,9408897926320587399322),(455,1459212463857246274),(459,112163609419970),(460,116561655931074),(461,7969948313477736579208),(462,116561924391109),(464,179225630400578),(474,963883583378350274),(475,126457461932231),(476,1035945575462789314),(477,1035945575865450695),(478,1035945575865442498),(482,71334740848004541286244489),(490,218256145440802),(492,1058466323385409690),(494,12175256455500821782597),(512,11437553315291949621270),(513,15034097867),(514,13624737989),(525,15385156568508015271989),(526,945892580172179104599559045199),(527,208915598884924),(528,17114800344),(530,106390158035981836896362576),(531,124826276897692723404488783),(532,1720444884831821886),(533,76170591776986187913904337),(546,240184850066509599230654464004),(549,123159329751244),(550,123159329751240),(551,100067571908759),(555,309514329740872988887852949536),(556,140204444467387),(572,841866934456118331796368326724),(582,8670825501388973662362),(617,614085967448978315448292016324),(622,20771418766623103065175181218470658098),(627,856692290618761535677872554010),(629,71939757254721205549359317),(631,9335110968720198623395),(648,1148548761762881719),(667,123709890928812),(668,16980467937),(669,140754200305865),(672,1135030266232520916),(674,139654017663206),(676,208915598762076),(683,860287045637144723),(684,8117526774614708166811),(693,14020088499304699224117),(699,1040453574143418569),(710,1144037465621479638),(712,124258908283043),(715,3514721),(717,14130642861308324216864),(720,1585320401457315857),(722,1071986469458731210),(724,140204712902839),(733,963872578731434007),(745,1053968770736283795),(747,1032479776197290039962644398130),(749,140754468823260),(780,4237314471934653280185028529401894961879760900),(784,12544200351321898524740),(785,1711437685778554957),(786,8633913994991197044797),(789,16913375466),(790,71939757254703061325463722),(799,1630372892485967914),(808,112161730027669),(809,968378385838825619),(820,846815063408023933836258328631),(821,1945622115810689074),(846,37782916625420250870333460),(859,314473646274709936676339695666),(862,5213210683754952009138687094120610),(866,9445881512302567186591),(869,631425893227746743614176977082),(879,1751954682080706564),(880,1121518367436087494),(881,534980374957140320869804416960873074049028),(882,1769969080590188548),(883,14647012050793696116740),(884,14942159955973048942596),(885,1071983718196175017),(886,15089787958356128956422),(887,314473645684251975838515740694),(888,187475122143324),(889,3514709),(890,3547445),(891,14130642861308592717856),(893,14315015698961427202052),(894,2576106206630961587887512691720217),(895,14610163604140780027908),(896,1909593318791725106),(897,12080865429),(898,1860053722890649650),(899,14351918195407746891782),(900,11437233557519181594646),(901,14610172612439680614406),(902,1896082519909613618),(903,1013430327178862740),(904,140203706269883),(905,3449113),(906,3547417),(907,3186971),(908,3219739),(909,140754468823253),(910,130306960498860),(912,990912328639266975),(914,3252519),(916,3219755),(917,8781690634857772146863),(918,1927607717301207090),(920,12544348970109601751060),(921,3416373),(922,3449141),(923,1866199586675567109017255218135060),(924,16980582584),(925,71032583247640519694049452),(927,1148547113099509926),(928,103366625956796554161872921),(929,3547447),(930,130857387614403),(931,3383611),(932,3416379),(933,140754603065527),(934,3121467),(935,1148547112294277310),(936,1071983720075223209),(937,193137688850243785514731831302),(938,626468692387858574774638125220),(939,3383643),(940,2711877),(941,3252549),(943,3187015),(944,215509514117186),(945,3252551),(947,1121518367436087446),(948,3219787),(950,3416405),(951,3449173),(952,1040432131384615062),(954,3449143),(956,1062978720179642575),(957,1544801748974714930),(959,3416411),(960,1878068121400131634),(961,136902620946486),(962,3137883),(964,1062978719441445059),(965,102816686710948),(969,124258908283027),(970,106663903510674),(971,3449189),(972,139103053766828),(973,3416427),(975,1148538315999994054),(976,126456857641106),(977,8781690634858913194150),(978,8523251548799699968169),(979,113261375897624),(980,12617969311019002544150),(981,109964183224466),(982,1053948976305422442),(983,136352462291090),(984,1008919577906888800),(985,1135020367473262716),(986,106665178718262),(987,954869784503271508),(988,77380587503253490937290928),(990,7822356347589263671432),(991,8523395679381676802206),(996,210564866326620),(997,309521886043776931834188234772),(1000,3137899),(1003,102763306790159455443656772),(1004,1071985919098699949),(1005,12618009845614873600022),(1006,1720444882751512638),(1007,1153061708312830135),(1009,1062978720179380399),(1010,12618144953603694714902),(1011,569519521387309359252769194142),(1012,140754200207561),(1013,136904298897591),(1015,855784545857093782),(1017,1387139475112747028),(1018,127006143865001),(1019,1058466322244468931),(1020,76473302905768810835624082),(1022,75262569062031781549850772),(1024,6789217068525479542932),(1026,66801195160903945496641682),(1027,141303955283973),(1028,959367887847751827),(1030,123160134688926),(1031,140754603065531),(1032,9298230999068712730826),(1034,589329282504779927391449628818),(1036,136904298922165),(1038,7822320315492702863515),(1040,136354475982937),(1043,208915598639163),(1045,9298230999067840258243),(1047,102266259726501),(1049,119859250700411),(1051,92367500042293),(1053,124259109609619),(1055,972894631594852509),(1057,981884780365406231),(1059,136904298913973),(1062,990912328840634522),(1064,855785096552456355),(1066,129206710583459),(1068,927841590474686518),(1070,3481969),(1072,1148538315932745878),(1074,8781713157805590405283),(1076,11476992165),(1078,11364027548325053349908),(1080,1711436585125765173),(1082,93090424327065194845323289),(1084,1071983720075174051),(1086,12655038458794148028478),(1088,2576168106353267286533591844503574),(1090,1148520721666203814),(1118,841866934382196247512440520758),(1196,1117015867253227609),(1197,6789217068525546659988),(1198,1040440377856123049),(1199,8523413693780588945577),(1200,1040455772025462947),(1201,1071986469458452675),(1202,14056689230934203318292),(1203,14462598659850004201478),(1204,102762273749971679968665625),(1205,1582191371073917402547305542893572),(1206,68312389428000567644946627),(1207,8523409194030192017609),(1208,1148549312122773662),(1209,104466155479194),(1210,9408897944465281007823),(1211,139104127639708),(1212,123157852676192),(1213,1148557009912447166),(1214,131404995747998),(1215,140204377497775),(1216,1148557009912447198),(1217,128656686538949),(1218,3383607),(1219,1058467972988494019),(1220,3121515),(1221,1062978719374139562),(1222,136903493345448),(1223,14499483139698522718212),(1224,1582216129875072045039775274549252),(1225,999920078253678739),(1226,1148548761293119647),(1227,8744747603266966757530),(1228,15033704603),(1229,121510263562434),(1230,8781708649255677542556),(1231,8191345281054270775475),(1232,7010605019008228155546),(1233,140754468577483),(1234,1630371791967707210),(1235,2810197),(1236,139104932954331),(1237,1139541013624758459),(1238,3137877),(1239,93694961032856553415655449),(1240,129208120131762),(1241,1630370142700265514),(1242,1764723158218520291320311362822164),(1243,1071985917487964323),(1244,1040435979809480854),(1245,69124237313667704336075293944535506994),(1246,1121496924677259414),(1247,968391031363518614),(1248,1148549310846885972),(1249,1040455773166575782),(1250,3137879),(1251,1040449725718405270),(1252,139104932790455),(1253,17181909175),(1254,16980582583),(1255,1720444883825336407),(1256,3383679),(1257,136903694655657),(1258,1967621538214139726163142689194009),(1259,139104932790456),(1260,16980213949),(1261,104465887043734),(1262,102266125508775),(1263,140204444491992),(1264,140200283381914),(1265,17114800312),(1266,140754200223945),(1267,17181909173),(1268,17114800309),(1269,140754200223957),(1270,1153058408234655928),(1271,136903627808952),(1272,851282594758877330),(1273,3416445),(1274,17181909161),(1275,17114800297),(1276,1720444884831944783),(1277,136353267695774),(1278,8117540287063797637315),(1279,130857387475139),(1280,1121500773102297238),(1281,140754199961781),(1282,1531272257656758277),(1283,136904298897592),(1284,102816686727318),(1285,129206912049330),(1286,136903493492920),(1287,855787295844245658),(1288,140754467659837),(1289,17181909081),(1290,16711876777),(1291,1148521271623344298),(1292,140754200232117),(1293,15532708008047558549554),(1294,113262516822174),(1295,1035941177416278213),(1296,1071983720075550921),(1297,1153061707843354831),(1298,1153061707843297487),(1299,14093884496543493054526),(1300,1071983720075288745),(1301,3121493),(1302,136901345747033),(1303,136903694672041),(1304,16711876791),(1305,140754468700341),(1306,8080529691030267969683),(1307,208915598884956),(1308,136901748498596),(1309,129206710624419),(1310,71939794188723605458084010),(1311,14094172729670101639255),(1312,3383639),(1313,3449175),(1314,3137917),(1315,1724947384947802204),(1316,1071985919434350793),(1317,14093884482798926389303),(1318,8523224525002509672598),(1319,1058472920119468213),(1320,8302007728900203421846),(1321,828757450534715528),(1322,8781690634857973399710),(1323,1139511872942653588),(1324,140754602934455),(1325,140754468692125),(1326,139104932954299),(1327,1121515617716535382),(1328,140754602934471),(1329,1720444884026613847),(1330,136354945753287),(1331,16644759751),(1332,855784546461098150),(1333,1071983720075223203),(1334,8523224525002375504008),(1335,139650460000379),(1336,38388006954229444257472567),(1337,999920078253891738),(1338,76775054691294352141205650),(1339,130307363242181),(1340,3137847),(1341,2170460492251432449655246120476697),(1342,8117553797861740019867),(1343,208915598762044),(1344,117571246064808974679588868),(1345,1121499673590669476),(1346,837767947586076827),(1347,12544348973408069525572),(1348,8781708652003919814830),(1349,129206710608035),(1350,14093884498193632993367),(1351,71032767728592055201939643),(1352,8634112169872106864802),(1353,38884422113922013366774196199052525724),(1354,1153060607929049276),(1355,127006882062499),(1356,8781690634857772146851),(1357,1720506457818873950),(1358,12544200349672563974164),(1359,140754199945385),(1360,9187302805307043135638),(1361,93090424309049696622772249),(1362,1720480069539807326),(1363,67103500542403732950991004),(1364,210015244607582),(1365,1004406083547381919),(1366,12544200349672563974212),(1367,106664641708178),(1368,103366625961301253300871193),(1369,136903627710648),(1370,9445872513348911407290),(1371,232759326963731764562383650841),(1372,72241988714110318246510746),(1373,1144037465621446831),(1374,959370086870974611),(1375,38388007008282538612080732),(1376,1724947384947671100),(1377,1720444884026744894),(1378,7859159753297432559763),(1379,140204444598494),(1380,140204444418232),(1381,995399983804268701),(1382,7822248249102035091602),(1383,140204713124056),(1384,1544804499364626526),(1385,124258908332215),(1386,1153061708111864030),(1387,37782879880568485488246852),(1388,1711437685778645084),(1389,127242910916704578211946521),(1390,9408681751339450286230),(1391,767561210961707746907247755289),(1392,139103053717676),(1393,119861331796058),(1394,1720444882952609847),(1395,15705358435),(1396,8191322758108935610527),(1397,1148554259388391598),(1398,1153061706769293471),(1399,1121517267924459668),(1400,102266796671027),(1401,100617059377302),(1402,7969961829224152318098),(1403,11437553315291949621286),(1404,1157529020365422758),(1405,1071985916682657955),(1406,14093884496542821703711),(1407,9445872498505571590354),(1408,128657827389637),(1409,15906717853),(1410,1153060607526346938),(1411,11585127268431583174682),(1412,8523251547150365376681),(1413,1630371791967707178),(1414,855785096552431639),(1415,981901272838471763),(1416,136904298922167),(1417,14094366416893698367582),(1418,1144042956669296749),(1419,124259512541362),(1420,1148548761561784510),(1421,67103352950441143818428595),(1422,7969961829224622350486),(1423,8634085152667758051421),(1424,128657491206267),(1425,1058450378654703779),(1426,1071983720075436227),(1427,115459278781717465495486488),(1428,115758115612351202341609497),(1429,954810955395948567),(1430,1711436585126076507),(1431,113261375971486),(1432,855787295844130979),(1433,128655343722619),(1434,140754603008175),(1435,38387453497865138430500917),(1436,1711437685778645052),(1437,572025879334207580),(1438,3121495),(1439,124259512279187),(1440,571995401465880107155968999574),(1441,1144037462735388731),(1442,12618144953603694714950),(1443,1720444883153936415),(1444,14093884496543492792351),(1445,136351656140851),(1446,14020088513049064284189),(1447,14020088513049399828509),(1448,1067481766225600674),(1449,1004406083547447455),(1450,8818561578617231671459),(1451,8154316667875466035357),(1452,123160268906652),(1453,103366625961301252495564825),(1454,959367887847833757),(1455,1153060608599883932),(1456,1004421478052601992),(1457,77077839584549566758051999),(1458,140754468700347),(1459,1144037465285902431),(1460,119859250716795),(1461,9187469458837173862555),(1462,14351949740946371952644),(1463,8523413693230766112934),(1464,1148554809278423230),(1465,14130755453497628909623),(1466,1873567272162672734),(1467,9187519002281500098761),(1468,8043744285420178628660),(1469,1008923978503880793),(1470,12544200349672429731917),(1471,208915598368813),(1472,188180185373013794954013704196),(1473,38387896219721258527866930),(1474,314473645831970057910187647026),(1475,123159665344601),(1476,1144050659828088927),(1477,12617996333166656921670),(1478,113261375897751),(1479,628943363761993171978040287433),(1480,69516112662215539636289564),(1481,12618253041644019048533),(1482,1121514519010205719),(1483,1053965466630742112),(1484,9187446936989941137544),(1485,948291390012129210737680359449),(1486,7822369847941442977956),(1487,1153044112771252383),(1488,1071986469458731178),(1489,31057991499217333532818073915550196949525066727428),(1490,12617996333166656921622),(1491,999920078253867035),(1492,16644915299),(1493,103915929641106),(1494,1144031967324389459),(1495,12618144956902162472982),(1496,1144042960293060660),(1497,128654940856372),(1498,1711436584387567645),(1499,1630370142700265546),(1500,117279824591118332900540420),(1501,1153060607929000124),(1502,16711950537),(1503,1013430876867567764),(1504,114855996598637757629038689),(1505,1535794549719973938),(1506,115154685747236362636640330),(1507,104576584825608357357985818),(1508,140204712976559),(1509,569519823655680271254642270358),(1510,140754602934431),(1511,990910129817362633),(1512,9187518980837935972488),(1513,12215083159),(1514,309512516130751096919064748057),(1515,1121500773102297254),(1516,1896082518835634211),(1517,123153691926624),(1518,1062978718233223331),(1519,131405465313438),(1520,586854307718535750471763902618),(1521,855786745484386458),(1522,140754602877087),(1523,12544200349122673680409),(1524,103366736637257697078992921),(1525,102762273745468080341295129),(1526,12544222869319833788441),(1527,1121517267924459716),(1528,1400686560898859058),(1529,581901641568073349944506171554),(1530,240188780772717486579110027289),(1531,1715938534814793778),(1532,8781690615065019236521),(1533,9372022478411073536182),(1534,1076488967493869762),(1535,12544200351321898524692),(1536,855786745685754026),(1537,936859236700815528),(1538,554662729721725797818724548776),(1539,7870515798430138296375207937572868),(1540,918837140670292132),(1541,8302034753247350612153),(1542,69823804871354847736512678),(1543,116561320050837),(1544,1076488969238724799),(1545,127008761233447),(1546,1121493075581255816),(1547,125731495252644226545369113),(1548,2474696634190365848155684715511833),(1549,124808261599429),(1550,990912328102273171),(1551,1711436585058967637),(1552,1022421581300048022),(1553,986391685037899923),(1554,106389051217826615440695321),(1555,7822248249102035091607),(1556,1860118046267359326),(1557,64080005230596461146898578),(1558,94569275646117),(1559,1040435979809603753),(1560,124259512377522),(1561,1121500773102297111),(1562,14020088513048594522141),(1563,7748727257969705503761091743334431),(1564,1017933926738911415),(1565,314474552895283164455555997766),(1566,14020097521898660569173),(1567,16644497575),(1568,8781690634858308944030),(1569,126457663045790),(1570,1153061708111528111),(1571,1153061708111732943),(1572,1153061708111470767),(1573,1076482920313839767),(1574,846827153773051746698299850807),(1575,7010591510958326538409),(1576,76170591776986187913904325),(1577,1153061707239186583),(1578,102265051635863),(1579,1135030266232471725),(1580,67103463608383188885553298),(1581,37783433354953788840624178),(1582,309521886043781440931508166706),(1583,1053963822665654466),(1584,8117553796212875280533),(1585,309521886043781438182393339959),(1586,38388006945224995593953350),(1587,4686036005155968368732),(1588,2576168110282423801252574585610290),(1589,9187491980683735875782),(1590,66196621669706431376556179),(1591,8523224523902394065032),(1592,8539765982244929684115486726070297),(1593,4686036005156035477596),(1594,1873567271356948535),(1595,41875185104438074080731194292605976723),(1596,77379554481075716529324191),(1597,1148531167496405044),(1598,990912328639176863),(1599,626469296887661859241796763817),(1600,14020097521898660520021),(1601,1071983720075485387),(1602,1148544913472209071),(1603,117660831694999),(1604,631419243434582421274960904354),(1605,7637866384454172639403),(1606,119860459299015),(1607,986405429537317021),(1608,71939794188730202729169068),(1609,71335294344902343740719266),(1610,139654621511803),(1611,139654889947259),(1612,8080633286467893411994),(1613,1076460377775333538),(1614,69822771871700018730959010),(1615,100066162565269),(1616,8191340772507713486999),(1617,77077212341207866380173498),(1618,77077839544019371282784442),(1619,76473229060259465408258235),(1620,1067454278904684692),(1621,968389930576494743),(1622,1067470223769706644),(1623,633902376736029476273035395222),(1624,1148554259388358830),(1625,77380587426671405947003028),(1626,136354945851538),(1627,103915929772194),(1628,121510733455532),(1629,1071983718733037726),(1630,1148544912465666214),(1631,842274297670418598),(1632,1139532216055341243),(1633,139101912670395),(1634,13691756731),(1635,1153061707843092655),(1636,208915733127260),(1637,6936804533563976655011),(1638,139104932946133),(1639,119859250684011),(1640,1121513418693992617),(1641,9298158932676165722259),(1642,75264377018611734270156972),(1643,8523224525002509721750),(1644,77380439929292655125037225),(1645,1148549312122437783),(1646,1878069771338784859),(1647,92370051023005),(1648,524942193923226597285644378258),(1649,127008827957394),(1650,121510263169170),(1651,8523364145386782736542),(1652,1040435979809628329),(1653,842274297536159913),(1654,1076489519061254295),(1655,1040449724778799287),(1656,113262516953269),(1657,999917328065290387),(1658,131406606360739),(1659,69823804839829100253487270),(1660,1040456322922242199),(1661,103366643867802),(1662,1040432131183288470),(1663,8781690634858913095846),(1664,8818584123005728243870),(1665,1040449724778561682),(1666,8523301092793580413097),(1667,7969952822025031942290),(1668,106664910282911),(1669,4612172441275964235802),(1670,1148540514955804839),(1671,9408879927317589729454),(1672,1071983719337238694),(1673,6936804533563641110676),(1674,1148547113099706558),(1675,8634067138824910708890),(1676,9445561728687785975968),(1677,9445746394416463519904),(1678,1135033564565053525),(1679,842270998262964375),(1680,102816350953621),(1681,37782879903086483625099332),(1682,5111746643766348564497646872051780),(1683,841876001768709347782824009796),(1684,139654890078331),(1685,9371954913422955495513),(1686,127007687327907),(1687,1035951073959862367),(1688,9372081019710214209631),(1689,9187325324955051434148),(1690,9187325324955051434147),(1691,138554169614459),(1692,963886880972759098),(1693,846777347407757476),(1694,9371981940516533469352),(1695,8781690634858577576099),(1696,67103500542409780936302778),(1697,16913350765),(1698,1062978719843868847),(1699,115460902284394965377171518),(1700,1148531167496462499),(1701,8523323606392395554974),(1702,990912328840503455),(1703,77380439947315851472535743),(1704,120410684645538),(1705,138554170097787),(1706,139653681725563),(1707,824258248886730900),(1708,120410684907682),(1709,9408830389920309264546),(1710,1139511873076895892),(1711,963883583378350277),(1712,67405695090315589963759774),(1713,14020660539480503435444),(1714,1053953926456688786),(1715,8634040065543119741011),(1716,614088988508995584237230342170),(1717,76775423662211221226373278),(1718,114857324944414977490845822),(1719,8191322758108935536795),(1720,1035930180957569151),(1721,77682191633727012845469860),(1722,67405731997299143102152851),(1723,579423041886100376784526074018),(1724,67103500542399335240056991),(1725,918837140468826260),(1726,995400533492850834),(1727,77380439947316950984163519),(1728,8634062630276407222431),(1729,918833841732657300),(1730,38388006954238242833793111),(1731,14020579440598725927004),(1732,995395035397914781),(1733,8707921669112951316645),(1734,9371900854832117121108),(1735,1139532216457928873),(1736,1135024768069632083),(1737,8228234263402032423070),(1738,123709890977964),(1739,8670987643621016510623),(1740,70730278001255318868869300),(1741,113262516879511),(1742,102816351060133),(1743,8707921672961711890605),(1744,1121499673456427156),(1745,128658296529007),(1746,1013431426891686082),(1747,7600896323567142273179),(1748,1139532216458059970),(1749,9297996782744386895935),(1750,136354475966553),(1751,122608030015637),(1752,633902377769227309829093777594),(1753,65289927305006456960729237),(1754,131407344656581),(1755,6936804533563976687785),(1756,631420150387336677060953809086),(1757,208915598368821),(1758,841875396936855634202470318148),(1759,14094348402495188885598),(1760,1062978719843958959),(1761,815249400431673492),(1762,1135033564967706709),(1763,106663500767381),(1764,7822257255747976593469),(1765,8265105231898758324310),(1766,1585390220445679633),(1767,8818561601159636050084),(1768,136353804877913),(1769,103371644043146704041164855),(1770,7158192485145163088018),(1771,77379554481081764984471711),(1772,990912328102043799),(1773,9298167936026860560442),(1774,115460902284394969337086079),(1775,106663500800151),(1776,7600914343464887763102),(1777,1013430877136019658),(1778,8117553791813754970268),(1779,9298167937128117018710),(1780,1135033564968681565),(1781,70730278001253668527489173),(1782,8523251547150365376687),(1783,8117553798411898249362),(1784,1144037463138140328),(1785,628944875251336109587359629507),(1786,67405695067783848804106410),(1787,8634085149369223168093),(1788,1058450378587398298),(1789,76775423662211220420968594),(1790,100066832850995),(1791,628944270640834317690252714130),(1792,8080529691030267969695),(1793,71335294344902343807885467),(1794,628941248031092348738252062866),(1795,138554169589859),(1796,8265096208206829166646),(1797,124258908332213),(1798,1013432526403297454),(1799,1144045712696926382),(1800,1004423127856865454),(1801,77380661335267983220039870),(1802,918838790138970266),(1803,121510263587013),(1804,8191327264457073377426),(1805,66196547819683041766613139),(1806,67103463590368790980288686),(1807,9187293798107721253012),(1808,579412764798977389192006615194),(1809,986399931912011934),(1810,9408830389920308936850),(1811,67405768890801585246396594),(1812,1013430326977437892),(1813,69521425950599286816833686),(1814,950363987530563738),(1815,120410684539039),(1816,8670956115124821647538),(1817,8191345281054673428652),(1818,77077802709064273244840082),(1819,38388007008282538612064318),(1820,549711573879897606298606723251),(1821,1008922878186332253),(1822,999919528095088794),(1823,1067457577842262189),(1824,112162736890010),(1825,117270416607518954876960772),(1826,8117553797861740028051),(1827,7600887321317233541270),(1828,76473229060259466683310252),(1829,1058466322647048375),(1830,76170997591842810142089363),(1831,1585320401323098129),(1832,314470019054511216773187461173),(1833,124258908332179),(1834,954863182399823926),(1835,15237492543925791449141),(1836,6936818042713390014618),(1837,846779545692692634),(1838,9445872506752915439803),(1839,9298212978621948969053),(1840,67103500542409780936261790),(1841,8191349784655307579546),(1842,631425590553520425547173478559),(1843,841875396936855634202470350873),(1844,71637046152936537535758494),(1845,1148556457270567036),(1846,114857251058353995037229181),(1847,846776247090700436),(1848,76171108344370895697600716),(1849,140203706269879),(1850,8781708649257691111597),(1851,623989487837070851390704033946),(1852,140202833854623),(1853,131407344877727),(1854,72241656596165144261968018),(1855,140204713033950),(1856,112162871017627),(1857,1139539363350675613),(1858,140204377227455),(1859,1153060607727722709),(1860,107214598815895),(1861,106663836426386),(1862,343044175196693548614710660753373657514142),(1863,58639691468378040452792471),(1864,529901812135089096124200550547),(1865,14130777986340917878869),(1866,140204444418229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476082,get4 s2476082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c403a80731525 0x3a5e6b888ba9527 0x227a74cc4150c61 0xedc6b74e679cce) (w 0xede23484fd09f6 0x2ebc619c3191865 0x24ec4a589251a8e 0x1eec52189d11d37)) (q (w 0x23d43438e6d0f82 0x2b3274ec949122e 0x2740624acd8322 0x3a7e1048ca904ee) (w 0x296c1868a330f32 0x3a864d486d7055a 0x31fc1b5833502d5 0xaa44d489d9046e))) (q (q (w 0x3a8e3cc85310a5e 0xdac1a5814b1439 0x103c6eb8aa69d4b 0x149452d89d91346) (w 0x2ff42814a95952a 0x3a9e053801308e2 0x3aa604d81210189 0x3942755c20700b5)) (q (w 0x39464ab892b1a62 0x37764a58e9b1bb9 0x3a6e33e84c5120d 0xa6eeca6f1bba) (w 0x114c62e8493083a 0x1fec4928d2f0966 0x62c37140039296 0x10741358967031a)))) (q (q (q (w 0xc8444c84b9016e 0x21cc41c87fb168e 0x8fc17487351296 0x165c6ee88cb11ea) (w 0x290c3dd89d10f8a 0x29bc73687c10ede 0x9ae4a489171bd2 0x1b8e15682b11a79)) (q (w 0x9ae371826b1275 0x5440aa8e2b0a05 0x21ce23484c50fce 0x22ca135c9e304d5) (w 0x9ae1358b478562 0xf44224800f1b49 0x39e419c8c0b06a6 0xac401e8b7114c2))) (q (q (w 0xd4e36d84cd0cfe 0x252c15682b11ae1 0x1b6c26683530cfe 0x56a135c26b120e) (w 0x1f5c23c43538256 0x18323ebcb871a4a 0x237a605cdc1105e 0xa6c4da4d3d845e)) (q (w 0x28ac5f349b5816e 0x37a444c8d7180de 0x31c62aa8c709b4b 0x19a2540c45f1501) (w 0x722334c911170e 0x192c4394ddd86ba 0x1afc6d886c3188e 0x2cae595891090e7))))) (q (q (q (q (w 0x36a46d8c46f0a05 0x1aa41e78ea71afa 0x10dc734803d099e 0xac4530834d0862) (w 0x1b2c6088e7b1352 0x21cc33c86c31302 0xb9413586c90cee 0x3a940e046cb84d6)) (q (w 0x14bc4ec82b118fe 0x1e644d482050412 0x3a84365826b1d2e 0xac4602487384d6) (w 0x103c5538079077a 0x2c0c31789a30826 0x1aa4105846f08d2 0x2bfc33b86790d4a))) (q (q (w 0x1a921dec87304d6 0x37c2439c525152a 0xef450186790552 0x1b5c365826b10e6) (w 0x102431743bd84d6 0x21ce6e988e08d97 0x9ae13582e50779 0x2fdc03743bd928e)) (q (w 0x2a5611f85130d0e 0xf7238ec20b0e39 0x1ec64543dd87f6 0x2fde14f8d5c87f7) (w 0x3262602c66d1b9d 0xa9468c4c1188c6 0x2a662e68a9898ff 0x34d2645c20b19a9)))) (q (q (q (w 0x35d44c94c9984a2 0xb0e11f82c299ab 0x38d268cc57d1cf1 0x19c458d4d358c96) (w 0x1a7611f869c9637 0x3272651c5811945 0x1a142734c9d802a 0x35760ac8d7889cf)) (q (w 0x2f82241c4831bd5 0x1646594be1849e 0x236351808c9967 0x34fa0ffc07703fd) (w 0x93c71046a38b9a 0x86619682189a7f 0x29f26bac66f1bfd 0x2e1c23c4d798a56))) (q (q (w 0x35f636b8ea288f3 0x31da599cb331ad1 0x1a1c6034c77821e 0xae634882b8980f) (w 0x1a2045c29b0115 0x168414e401d803a 0x35142048c8c80d3 0x17ac62082210c1e)) (q (w 0x15ec3608159143a 0x1b3c35f85710b92 0x1c7464542218c86 0x139e22a84e6853b) (w 0x7fa046c08d14b9 0x160c6b041ff82b2 0x322e12e8d748b43 0x2e0a4dac23d1369)))))) (q (q (q (q (q (w 0x14946be4b838d16 0x301e5bf8c069a8b 0x186215cc6150571 0x115400e46198c82) (w 0x2e428a8476803b 0x1c0613287008c83 0x2fd23dbc00d0f6d 0x1eaa508c2c71422)) (q (w 0x3586005800f001a 0x1ede005800f0f6d 0x35a64508ab111d1 0x2b9254ac4531529) (w 0x2bcc4584d75948a 0x225c3d88ab111be 0x1ddc5d280c9152a 0x114c11f86870f02))) (q (q (w 0x2e941538b0c952b 0x1e0453d877711ce 0x2f7c3258d53129e 0x1ecc735889f0d82) (w 0x8fc3688453152a 0x1cd44368368952b 0x1b043e0815d043a 0xce405b806f08ae)) (q (w 0x379c00b889305d2 0x1b4454a89231256 0x216222bcb87047e 0x27c2436c7a71422) (w 0x10246028501014e 0x2764187871d033a 0x8741b483670562 0xb9436883390d82)))) (q (q (q (w 0x21b400b40a79352 0x1ec432a86c1066e 0xb9452d8b59014e 0x16142a6826108ae) (w 0x3112053c6d10b0e 0x28ac34b44578672 0x29c47a486d97ce 0x273c4a240a7922e)) (q (w 0x1a44a449f185ca 0x1bcc32089f11b8a 0x1cb43c787cd0f82 0x252c346841b0e1a) (w 0x12cc229823f014e 0x245c3fd892511ea 0xef42a688391276 0x1b043258ae680d3))) (q (q (w 0xb9457340a78672 0x1b440538c428837 0x2522053c5850b0e 0x249448b88f51b4a) (w 0x19fa034c0690836 0x133441b86f38562 0x15c4483894b0db6 0x251c1de806911ea)) (q (w 0xef611386c080d3 0x1cb6122877b1561 0x1fee3e78a43175d 0xcdc5eb83bd1bc1) (w 0x11da1dec6d1055a 0x18544a248398ede 0x1b04122864b18ba 0x310c1de833911c2))))) (q (q (q (q (w 0x24942c285870da2 0x2dcc6df43bd8d0e 0x252c74e88f511c2 0x3a844a48687077a) (w 0x249447a88cb08a6 0x9ac2a6893b122e 0x31ec62280f6877b 0x3de2c285870da2)) (q (w 0x2ebc6df8c330d65 0x252c2eb87770f9a 0x37144a484b3014e 0x232c49d8917124a) (w 0x198c33286670836 0x1a4135854d077a 0x9145c24069928e 0x1a344ab40a78d1a))) (q (q (w 0x8f462d43bd8d0e 0x255c4748b150a26 0x34a448f8943175a 0x198e2e78c308837) (w 0x1abc18c863315f5 0x315c74c46678d66 0x3a6416a860a93e3 0x35646ad850318ae)) (q (w 0x1d3c1f78649136e 0xfc43074a5b8b0a 0x78c69a85cf152b 0xfc470e4af38c96) (w 0x1dc2c38e65161b 0xe325acc10d1bf2 0xe36579825d021e 0x1ecc579c34516b1)))) (q (q (q (w 0x2a825b9ca5b071a 0x5842cf4aa184aa 0xd1436145158a2a 0x9541474b858b0e) (w 0x30ce5f181e89863 0x1af63078d590d79 0x2e3442c87b515b9 0xb723dacb2f001e)) (q (w 0x3a644cb485989e6 0x81c61149978c62 0x1ad2434c869032e 0x22e256ec5551b46) (w 0x1abc3e689f3187a 0x31ee12486e6988b 0x37a44e78615148d 0x24ec4a589451292))) (q (q (w 0xa9c4424a479a52 0xfbc6ac8500910b 0x1acc4d68a9c9a6b 0x26b634085130aaa) (w 0x1d043bb87330115 0xca2045c23d08a6 0x289c1798225042e 0x1a6c6e6859f151a)) (q (w 0x1f3c08e8a05187a 0x290c3b689f30f22 0x1a042aa8baf0eee 0xfe44a585130966) (w 0xa9c5048e310192 0xad4140832b04aa 0x1dbc00142259276 0x1ddc3c787cd0f82))))))) (q (q (q (q (q (q (w 0x8f430e85d7187a 0x12cc34088cb11c2 0x8944a5851308a6 0x24ec48b894900d2) (w 0x2fd43d3400385ca 0x1ec43db87b50a26 0x2dcc5c2854d01ee 0xcc43618a5b071a)) (q (w 0x1a417280030da2 0x155437b8adc8007 0xd8c1b5831902ba 0x1b5c5b2850505fa) (w 0x290c43940f78966 0x23418c8add0f9e 0x2d942aa80f70562 0x252c25984530dae))) (q (q (w 0x1e6410287b90006 0x1a436b8b651352 0xc523893b122e 0x89666c808c81ef) (w 0x1b4417e8b650a5e 0x8f462e42f38662 0x22c44f43298d06 0x2382045c87f11ce)) (q (w 0x232c4a289490652 0x245c49d8d4315ce 0x16145ef888505e6 0xcc436186c50d82) (w 0x1a400180f70da2 0x2a745158c3c8007 0x252c4a48de90c3a 0x3a8448b893b0966)))) (q (q (q (w 0x93c17b8279015a 0x278c00182ad00d2 0x25a2001c003055a 0x259434d40f79786) (w 0xe00189248653 0x367a094c12902d5 0xd414946c590b2 0x104c1ce47b98066)) (q (w 0x21ce105899690b3 0x140a442c2070339 0x129c254837d17a6 0x4b4063496588d2) (w 0x95419e8c4e932f 0x160c00685a0940b 0xdec1cd45a18afe 0x1e462f437b87a2))) (q (q (w 0x2f4c06f850309fa 0x259623484a912ca 0x160c2518b2f1541 0x368c6224a478afe) (w 0x13f2550c8bb1a86 0x2f4c56ec50318be 0x129c25483a70746 0x102c2254ae788d2)) (q (w 0x223a1e8c3d307a2 0x291a5b9c8ff0972 0x28142d082a9140a 0x96c42a45a18552) (w 0x11a46b7850290ab 0x2ce430b8e5e948f 0x37c58e46178d36 0x3745c64b1d95ea))))) (q (q (q (q (w 0xe0c1c08a46970b 0x311672c82de8707 0x104421f87f70a89 0x41c6a2854b081a) (w 0xfac1d6850309f6 0x28144288b2f1baa 0x194c61884690b42 0xa9c50480dd0656)) (q (w 0x2345b243ad8006 0x13141bd408d8dae 0x6043dc8381120e 0x30c4329846915a6) (w 0x9541538003007a 0x37ca0c0c32b075a 0xf643f343818706 0x3934087832f065a))) (q (q (w 0xedc4f883810f42 0xc2348c510302 0x7a42038e148703 0x1dc08680711c3a) (w 0x31cc487438380f2 0x1844319890d0a26 0x173c1f8898b0c1e 0xcb40f18e4d0f42)) (q (w 0xeb642a893b1886 0x3a6a1dbc29b1545 0x252a2a2c0030562 0x25922d0c51318e6) (w 0x241c2628b1d1b26 0x2342e9832f065a 0x604001846905ca 0x21541c045d38a8a)))) (q (q (q (w 0xe062e9800308d2 0x15342bf85830759 0xc23489170702 0xcb400543818ba6) (w 0xeb62c1857f1c9a 0x371c726832d18ed 0xe8c42a84691c32 0x11a425384a9074e)) (q (w 0x16844a44653898a 0x245c49d86110c66 0xfc40f18dc10c1e 0x21547028e110b9e) (w 0xeb42a684c508d2 0xc2e983810ca6 0xdc01984ae8703 0x20f443b8990875b))) (q (q (w 0x265c62245a18ffe 0x974087800b0156 0xe040c08ae68ca7 0x6060018907098a) (w 0x2b621adc35b1889 0x2a8448b4317862e 0x6042a6893b1a52 0x6062a285d30702)) (q (w 0x15c1c0c0550c61 0x1314371867c8a8b 0x6060018181120e 0x26541a28b591cf5) (w 0xcc436145d380f2 0x28bc01e8b988dc7 0x334c62880df098a 0x10ac2e98b8d0686)))))) (q (q (q (q (q (w 0x12a41d38c530d92 0x9ac48384c50f3e 0xc23481810b02 0x1b542928b648007) (w 0x1dc03c8b0c8303 0x334c6fc807084d7 0x1cea2e9c26b021a 0x8f443a479f9b2a)) (q (w 0x1fde3408e368fcf 0x27d23ffce5511b5 0x86c6f0483d8db6 0xa9c2d783691862) (w 0xda636d8b110656 0x77c0eb8e3300e5 0x38b427e41d79326 0x8240cd485183ae))) (q (q (w 0x25965228b3890eb 0x28d24c8c6810d66 0x114c3a0499584ba 0x308c12d8072940b) (w 0xf9420b4a35988a 0xc5de89069543 0x164291873a9547 0xed401a85e695cf)) (q (w 0x179421d85e6961b 0x2d6621b8c82963b 0x11bc00a89871aed 0xed401d8b0c9733) (w 0x179c5ef85e2961b 0x12e4bb804a9887 0x1eae2e685cb0f55 0x1aaa3d2c2a90f49)))) (q (q (q (w 0x19cc724899f0c52 0x1aac16784fe8c53 0x19c4182862707d2 0xf1c0e342cf8c52) (w 0x77436243058cfa 0x330c3cc853112ee 0x100c1e746298a5e 0x13ec6bb80370062)) (q (w 0xc41e746c59326 0x5f4700499f806e 0x32ea627c5eb102a 0x17940d7817d1c02) (w 0x2e5e5cb894298a7 0x327262fc6351231 0x340440a4c83874a 0x2bec323800c902b))) (q (q (w 0xb6420b8eaa9a03 0x75c602810709f2 0x19cc627865710a2 0x2a8c6458dfb0732) (w 0x35160d485e6989f 0x179c2f182270cad 0x205601b8814844f 0x174c3f1800f001a)) (q (w 0x9c32b4d7d99a6 0x364e3398c5309e2 0x1eac628842b133d 0x267e33685cb0b9a) (w 0x17926d2c37d044d 0x1d26d4c21f0446 0x264c322898715f6 0x26e421b8dee9b8b))))) (q (q (q (q (w 0x388c27d49b99532 0x2a6603d807908de 0x373e3bc862913e1 0x348e4a88d2312ad) (w 0x89a6e9c91f1286 0x341d64dd59a06 0x11a42e987e3001e 0x1b5c5b24de199a6)) (q (w 0xd401b85e69bd3 0x1cec17c8b231bd7 0x1cee4c98aa3130e 0xb646ce862b0465) (w 0x38cc1be82f91a8a 0x253a0ebc1d71bd2 0x30ee49e89271876 0x35ac0eb8c8b0ce5))) (q (q (w 0x13ec27e810d0e76 0x205455141d79546 0x2a8c2e98d0108de 0x1cee0eb8de91326) (w 0x22f240acc3b1231 0xed46274c3b9c12 0x75c2378993089a 0x313e6f4873b0c56)) (q (w 0xbe41e28c150339 0xb6427c82f7198a 0x874602822310a2 0x89c62985e10cae) (w 0x1cec6fd862b189e 0x2a8c0eb867108de 0x1eaa0ebcde91326 0x172c2e685c90d8a)))) (q (q (q (w 0x1b164c98aa30cda 0x105c218842d0bc5 0x10b658e8b31198a 0x240448289cf1211) (w 0x18ac1cc842c8e77 0x397c6c248519bd2 0x301649e8927129e 0x1f043868dfd1145)) (q (w 0x301445c86170b82 0x34ac6914c4f9a86 0xb8c627891f1286 0x3a2c59883871472) (w 0x10b44dc803b0c66 0x21441d48a55163a 0x18ac5ac84fb08a2 0x371454c8d291bf6))) (q (q (w 0x1b140eb807900f6 0x75e55189931bd2 0x234216c6d713e9 0x21444f88d7c90a3) (w 0x7024dcc1d71546 0x2a6615881a9046a 0x89c1d2819b1152 0xe0c237800f1c16)) (q (w 0x334c0eb8c571bf6 0x313e4dc8aa310a2 0x313c12d8d931545 0x2a8a4dcc1d71372) (w 0xebc4b6499f933e 0x35646fd8c5112db 0x300a627c99f1546 0x35f64548d238752)))))))) (q (q (q (q (q (q (q (w 0x2cc40d28cc5081a 0x313c58e80151336 0x267c0eb89b91b9e 0x75e551885119a6) (w 0x261c2fc8afb0759 0x2a8c6f089f109f6 0x267c6ea846919a6 0x2a8c42881d719a6)) (q (w 0x313e12d8d2c9373 0x2a8c0eb84691372 0x314473e85e29373 0x37c1538c310362) (w 0x26e403c83b3095e 0x334c4cf81d708d2 0xda06fcaa310a2 0x13f40868c4306fa))) (q (q (w 0x12c6d241d789f6 0x75c16985310a06 0x12e6f5846f0ce6 0x12c4dcc4711ca5) (w 0xb7c08389768097 0x329c27781e50d56 0x1f4456144ef84b6 0x184c2e087d18be2)) (q (w 0x1f42561c6350d12 0x8a432b47d18d12 0x17941978a1c994f 0x96c69684ef194e) (w 0x12e06f8aa30096 0xc401b83cf0f55 0x14bc4cd844b009a 0x17242e685cb0d8a)))) (q (q (q (w 0x1792025caa30096 0xf3e6218a1d12fa 0x112e23784711bd5 0x2a8c277c32f079d) (w 0x398c02647ab81be 0x267c362810f009b 0x12c3d5866d0b92 0x38e403a404b9546)) (q (w 0x1b166ac89b90ce6 0x12a3d5c3af0709 0xb7a362c0df0d8a 0x14bc3cc8cc303b2) (w 0x19cc6f484f104b6 0x26da0ecc6c504b6 0x274439d44f18c8a 0x267e34b899b8f76))) (q (q (w 0x2a8c58e81a51af9 0x1f42215cc510856 0x12a3e8c5c10c6a 0x10ae0ec86c50856) (w 0x19a2278c3ef09e1 0x30ec23c87d70aaa 0x1f3c3b78a431b7a 0x374c5c38d250d62)) (q (w 0x10c46018387170e 0x22a41d48a550c66 0x2c740d281771472 0x11a4228807b00f2) (w 0x10ac55184f11a52 0xc6436281d90656 0x297206fc04b01be 0x1ec6618c2316a2))))) (q (q (q (q (w 0x140c4c984070b92 0x17342e58075021e 0x12c06f866d1546 0x7a40988c2283b3) (w 0x101c0ec8c570a96 0x1d408789930a06 0x19b42e585cd0b92 0x2a8c025807b01be)) (q (w 0x25442e0841a8097 0x12cc49540df91a6 0x1344c941d99282 0x191c408404d821e) (w 0x334c6f583f1001e 0x31c63b441b879e 0x106c03b826b00e2 0x2b9c3cf8e0b00aa))) (q (q (w 0x12c0c08aa30896 0x13bc2e98d008837 0x2a8c02581810836 0x331466c81988837) (w 0xf3c31586db0466 0x148c6ca8e1d00ee 0x13401b81d706fa 0x2a8c22582271c16)) (q (w 0x66620d804b0302 0x71c33f83c70051 0x81c36d819d0562 0xf3c629821d05b2) (w 0x352c12d8e0b044e 0x43400681af03be 0x106c551801515ba 0xed20cec1990096)))) (q (q (q (w 0x1b6c1138677099a 0x66400a819d08d2 0x6660258aa30836 0x19f20cecd9509f5) (w 0x75e26683d3037e 0x2b4c0da4233873a 0xe142f184310466 0x148c0878075075e)) (q (w 0x2c745ac84fb0a06 0x2a8c0cc8d5900f6 0xecc63542338096 0xea401e839a8837) (w 0x2c740d288a9099a 0x54551804b0332 0x31c74841998466 0x21a419585271472))) (q (q (w 0x1d40878cd31326 0x60455180790836 0x60402687948303 0x19bc33686db13ea) (w 0x6642e485cd0b96 0x308a025c04b1546 0x10f42f1418183d2 0x86c2f241998872)) (q (w 0x2c6f54233843a 0xda215c5731c1a 0x78c307899507e2 0x30cc17044798c8e) (w 0x16546818c4289df 0xfc44398a348cd3 0x191c0f1860f09ee 0x1ffc249467f8fc6)))))) (q (q (q (q (q (w 0xb3433946c591b6 0x1e5666285230a02 0x1e541b385af0ced 0xdc334837d0db6) (w 0x36a44ca82331886 0x12c0cc83cf1ad6 0x113420b45af9546 0xf1458683990ada)) (q (w 0x18ac44282b1038e 0xb6427684f7198a 0x96c6a581af05c2 0x310c70585af002a) (w 0x35ac6d489950466 0x2a8c0258199079e 0xe643388df48733 0x6646b583cf1b52))) (q (q (w 0x38521ccc04b1546 0x35aa1e2c4f707ca 0xe64428832d0332 0x10aa1ccc04b1546) (w 0x310c680856f08f2 0x10ae551856f079e 0x393457a867f0019 0x310c2ca83b10942)) (q (w 0xb942158199079e 0x11e6551804b0732 0x10ac53a84f10b29 0x11e4237847108d2) (w 0xe660258aa30732 0x350c06f899f1219 0xe941be87210a0a 0x1e44b98573044e)))) (q (q (q (w 0x13bc64588511a52 0x2a8c03b8159021a 0x12c1cc858303fe 0x195c12d8c5283ff) (w 0x7fa215c07700f2 0x2a8c21584ef0ce2 0xe640ac810d00ee 0x332473341ff8096)) (q (w 0x1f3c3e6876f13e6 0x2344045892a8857 0x1abc3408979100e 0x2282045c2b50856) (w 0x250c46988e917ea 0x8b44fa808b125a 0x10446628e41014a 0x15341d285e7070a))) (q (q (w 0x4344b9858300ee 0x3a6430386330a0a 0x564428872118ae 0x12c1cc85731546) (w 0x3322045c1ff07e2 0x29635787cd13e6 0x10ae487890d0d02 0x11e63408ac10d5d)) (q (w 0x974055899716a5 0x25cc0ab808b00e2 0x56408681ff1bf2 0x1c82045c04b0732) (w 0x13de1f883851c2e 0x14144868479121d 0x2d4c30182e30e42 0x13dc038825d132a))))) (q (q (q (q (w 0x21442a685e30c66 0x4340ff8df91546 0x12c1cc808b02b2 0x181c319842a89ef) (w 0x1c842828c571d32 0x22c27b83b506fa 0x21442b980790a9a 0xe642c181ff02b2)) (q (w 0x7fc6fc8e2f0096 0x12c1cc810d02b2 0x7fe26786768117 0x1dc038825d09dd) (w 0x88c4ca80728733 0x87c4ca442b9c1e 0x10ac65d85e900e6 0x287465385e88857))) (q (q (w 0x268c60e442b8856 0x394329803689ef 0x172c336842b13ce 0x15b455185c90b9a) (w 0x12c2b783690db6 0x315c0c043698116 0xac44fa873906a2 0x33542f484ef036a)) (q (w 0x29d421c843d021e 0x19bc02585951576 0x22c2e485cd0b96 0x19f20c0c3691546) (w 0x339c087867706b6 0x15fc21580370942 0x172c337804b0302 0x2a8c04585c90b9a)))) (q (q (q (w 0x1ee408784ee8303 0x60419582a71bda 0x17242e685cb0cde 0xdea0c0caa30116) (w 0xd6e1d584c5007a 0x60408681590731 0x22c2e585cd0b92 0x3212025caa30096)) (q (w 0xe944ff408b8686 0x314a0c0c64f00e6 0x96c0068d490c9e 0x1d043d343698b9a) (w 0x144c2a487c11486 0x2c3d687b308a6 0x1ed43d887b7001a 0x15342c08585002e))) (q (q (w 0x331c5b88e130042 0x1b4419882f308b2 0x116200bc04b1546 0x5e02580170b0e) (w 0x37ac2f485c90cad 0xd601b803500e6 0x19e2179c6470c1d 0x22321bdc67d0b5a)) (q (w 0x23b469c88d50e82 0x3384400442b91de 0xa541bd8ca088b3 0x112c2f3897d06fa) (w 0x6ac15485e51bd6 0x2d641be8c4286f7 0x194e31a89088b5f 0x2c741d4844903ad))))))) (q (q (q (q (q (q (w 0x6ac1548cf683af 0x19fe32387508cd3 0x1d4636885871799 0x19dc3cac4cb120d) (w 0x1d440b8479f8da2 0x1b443cf8b3513ee 0x1eb62c28a228f4f 0x1e7e368879f0f4e)) (q (w 0x1aa40028bab0915 0x16231852b0626 0x1e9e2028a770c1d 0x274a3d8c4050c16) (w 0x318424347b38996 0x3c01847b788c6 0x161c00740318016 0x95c69647b98b0a))) (q (q (w 0x201e1be89fe8faf 0x35ec17f81fd05bd 0x15c62a42ff849e 0x214665083f515ba) (w 0x38920bfc17f0bc9 0x3a434cb590b9a 0x3102439c5cb12da 0x254a4bcc5850b0e)) (q (w 0x2edc4a7497d9666 0x267e19c8c84932f 0x26e62e585cd00e1 0x242a51aca7d09f9) (w 0xcec6204a398f3e 0x32e473a899f14eb 0x29de3218d150b92 0x2c1253ec10b15b9)))) (q (q (q (w 0x1e7c4a34ac18d9a 0x232c174894895cf 0x77c6a482d895eb 0x3a1a582c25b001a) (w 0x118c51a4b0d8d9a 0x2bce57989fa946b 0xe542048d790a01 0x87c1e24b5188c6)) (q (w 0xe942e585eb070a 0x1ca1e2c4630722 0xe122f5c5cb0b9a 0x29ac0394b71874a) (w 0x6042e685e494d7 0x82c3174bcd8352 0xc4c35286a916a2 0x1d641ee43138a56))) (q (q (w 0x1b34189436d86da 0x22146a543139472 0xf763d78bcd160a 0xb8c13287c314fd) (w 0x72c1eb82db0bea 0x265460e825d021e 0xf723acc6830b82 0x161c2c28a39078a)) (q (w 0x251c3cf8aeb0686 0x2bac1a189530eb2 0xc4c4bf879f0c26 0xc4e3cf894d15d6) (w 0x239404c8347052d 0xe7c3378b5b04be 0x17a42f28821113a 0x153451c8bcd0352))))) (q (q (q (q (w 0x1e7c2c0892915d6 0x290c45b89470c9e 0xc4c5608d630f82 0x2272189c79f15d6) (w 0x30bc472882116b6 0x19bc2f4839f1252 0xf1632781a90bca 0x290c45b89471d0a)) (q (w 0x14ac4a985490f82 0x16042a683130a0a 0x1e7c4a68aeb0b0a 0x81c6a589468627) (w 0x41c3d7805b160a 0x81e2c38585183a 0xb0c45b81cb17f1 0x25f43dd83190e8e))) (q (q (w 0x193c56089531ac6 0x23e407988cf15d6 0xe545808d17040e 0x1e7c1898a390722) (w 0x70a1eec79f128e 0x17a40c483c38786 0x1e5c11881a90bba 0x251c3e088b70c9e)) (q (w 0x14ac4a986830d2e 0xe1c1ee85051972 0x17045758a390626 0xc4e3cf894d0c26) (w 0x86c137827106c1 0x32d42f28673143a 0x391412f89470c9e 0x1e7c575858508c6)))) (q (q (q (w 0x161c1898c8f02d6 0x86e0af844482d7 0x165c2ce859f02c2 0x7bc4a985490f8a) (w 0x5ac2828cb90a56 0x16042a68821113a 0x24fc4a688411006 0x5863cf8aeb041e)) (q (w 0x193c2f481a9116d 0x81c3db83c1128e 0xe443cf8aeb1a2e 0x5845808a39072a) (w 0x8c41e185e882d7 0x22dc32781a9032a 0x5840b58cb9128e 0x28e43cf8aeb0626))) (q (q (w 0x5ae57a88f482c3 0x1a0c2f88989083d 0x8c64c489a4840f 0x140c28283d70a92) (w 0x19344fd810d09fa 0x118c04587110c66 0x2c344a3879f12a6 0x22e3cf894d02c2)) (q (w 0x15c1f280710221 0xc4e0b08a348223 0xf0e73d81510d8d 0xfd45fe84330d45) (w 0xdf456e43dd802a 0x110c33044338866 0x18cc397870b010a 0xc740e886c70dce)))))) (q (q (q (q (q (w 0x2ccc16183190636 0x253443d88411006 0x2272042c8f9119e 0xf5c2fa82bd0112) (w 0x117404280f30a06 0x118c4728e5708be 0x354c6a18cb903de 0x170447c8953127e)) (q (w 0x1f0c132885d0eea 0x358c3e087bb0e8e 0x2534189852b0116 0x5842bb8929119e) (w 0x1fba044c79f1472 0x27ec1eb83491942 0x30fc319864d0be2 0x118c4cf80891ce6))) (q (q (w 0x17046a98d4302c2 0x358c45b87c304ca 0x2534189852b0116 0x2263cf89470f3e) (w 0x35ca0f7c1611619 0x288c36381ed037a 0x36d41ee83d30bd2 0x10cc56e847d0806)) (q (w 0x3cc27e85031c7a 0x1c3422f845d010a 0xe541c8846311ca 0x23e411f8691127e) (w 0x1f0c42e862b12a6 0x6340c487bb0e8e 0x24a44cf88b70bba 0x1f043cb89470aee)))) (q (q (q (w 0x170404581ef1ac6 0x233c1c3894d0c26 0x1e7c51c81610112 0x36046848296810b) (w 0x30fc32689fb10a2 0x251c4cf80851ce6 0x1e7c23180890722 0x21604581611472)) (q (w 0x19441d282371939 0x386c404408986c2 0xd44439817b1526 0x1afc363833b06aa) (w 0x7b64cf8c8f08c6 0x2dc433982511525 0x7be281810b1372 0x214414b81511b4d))) (q (q (w 0x19342e585df15ba 0xaf67398463133e 0xc241aa825304f1 0x36d44c186bf10d2) (w 0x6d2161c4fb1b72 0x2a140088cbd1b06 0x140c51c8c591b4e 0x1644038431388c6)) (q (w 0x140c189810b1372 0x6ec0da410b88c6 0x32f46b283d30aae 0x260c1ee84330d8e) (w 0x42c20184f31b6a 0x118c161852d08fa 0xe544cf84830722 0x14b415e410b9472))))) (q (q (q (q (w 0x9346da867309f6 0x251c231810b1ce6 0x1ebc08880888217 0x19cc128827104de) (w 0x350412f8999196a 0x118c27d84fd1c8a 0x7ba044c79f1472 0x9944fd85f107ae)) (q (w 0x7b43e186330c9a 0x22428285290a92 0x254c6a1899f0b82 0x25343488463161a) (w 0x584647808b11f2 0x226042879f1472 0x22412682bd0ce5 0x323c045816108c6))) (q (q (w 0x42c3cf8947010a 0x1e7c0b0808b010a 0x2147148a38810b 0x112436985b28113) (w 0x131c27d80891306 0x118c04285210ae2 0xe3457540859472 0x1ca044c0850f3e)) (q (w 0x318404e83f102fe 0x1724231825f1362 0x25e404480850c86 0x2b9c04285c90c86) (w 0x13ac2e48ae68113 0x2b9a045c0850c96 0x3400580370e7e 0x22404587b9165e)))) (q (q (q (w 0xde04285850b0e 0xcc41804089946a 0x2a2c038408b810a 0x224722808b1cc2) (w 0x118c4c384fb07d2 0x3162044c037010a 0x2b9a045c07907de 0xdc044808514ee)) (q (w 0x190c5358978806f 0xdc1c889470b92 0x2263cf8a39010a 0x17244ba8d4d079d) (w 0x2142318a771a2a 0x1e7c044810b928e 0x121c1e085e28113 0x17244d884eb013a))) (q (q (w 0x2c3258a3908c6 0x1e7c4a385850b0e 0x42c0428089006e 0x34544a340378f3e) (w 0x6b412b8296810b 0xd143634089868e 0x42e0f48a16813b 0x32f20b0c4330a05)) (q (w 0x2a74491417f8356 0x26846a841ad922a 0x12520f6c67109ea 0x1cb444e41ef88a6) (w 0x9c601b891a84df 0x9740878b930155 0x2b448583690302 0x1f043b78a43153a))))))))) (q (q (q (q (q (q (q (q (w 0x185434185130d2e 0x9c44a6893f12a6 0x161c2c2854d03da 0x2f242c089590672) (w 0xce41e24181806e 0x1a5c3e08a43116e 0x24fc4a986150a26 0x6046a98271129a)) (q (w 0x24a45e485810a9a 0x2cd20c0c9470b02 0xdc0c08aa30da2 0x7b636684568303) (w 0x246c49484530bad 0x9142c08687006e 0x9c61c688f911ca 0x58c08e811b1071))) (q (q (w 0x16742cf80d30886 0x1ddc3c78ba51562 0x83c2a688e504e2 0x160449484531082) (w 0x1a1c01b891b0a26 0x23e208dc38d11f2 0x110c06a4271904e 0x167c049813501ce)) (q (w 0x165c54e81ef0b3a 0x1f043e2876f1486 0xa04395839f04e2 0x246c4a985130236) (w 0x210443d893f1252 0xe34107854d0b92 0x7b42c089590c96 0x1a2049c0370302)))) (q (q (q (w 0x6041c680930b02 0x16141e74093806e 0xdc55185c90b0e 0x46e2e4867e81cf) (w 0x2a8c07386d10041 0x24e01b81810126 0x27dc0b840e795d6 0x161404980e702e3)) (q (w 0x100c3de40938b0e 0x17042898c6281cf 0x24c4cf418188a6 0x13520f7c94703db) (w 0x2a8a138c4a90756 0x7b601b81ef03da 0x7be2e681a51639 0x20b215ec8790895))) (q (q (w 0xb0e017802b0f52 0x3a12180cce9116d 0x1b34189c6c31446 0x7a218dc9470126) (w 0x195428841fd83fa 0xda636686e2863b 0xe36086834505b5 0xe3427781b115f1)) (q (w 0xe3619b8255021a 0x1ed21e0c5c118b9 0xc021c6c281071a 0x8f41e04301866e) (w 0x4344728973119e 0x193430a89fb071a 0x24fc0f686c70d86 0x1a0c49480371236))))) (q (q (q (q (w 0x24c1988953129a 0x23921c6c9470636 0x253430a86830302 0x22720c0c9531252) (w 0x60418088cf1ae2 0x144c1c6806911f2 0x24fc48d892912a6 0x1af2034c0370636)) (q (w 0x31041f784f11cea 0x190c2e483450d7e 0x77430541819a2a 0x35646ad8e490d3e) (w 0x251a180c3ef136e 0x24c03481ed0302 0xb3e31482ce8303 0xb3c03886011329))) (q (q (w 0x1afa167c10d1bf2 0x1ed2180c6490602 0xa041a0874f0ba6 0xd14167809c871b) (w 0x27618089fb04d6 0x251a135c0931cfd 0x9ae034826b0c86 0x345432185c914e9)) (q (w 0x251c03481ed0126 0x2dfc7218c06859f 0x172474687788603 0xb3c1f7864900f2) (w 0x24c034818104d6 0x25c44304069928e 0x24c1b44181971a 0x352400783ac84d7)))) (q (q (q (w 0x315c1c142cf868a 0x43456e84fd002a 0xb3c58c80370302 0x24c0f68469009a) (w 0x2182026c65500d2 0x11a40aa815102c2 0x315c74c81da8303 0x252403788ca859f)) (q (w 0xda60868adc80df 0x13a1c1c3a71215 0x43408789fb0876 0x18cc4d283d70a06) (w 0x11a40f680930e22 0x307c3e1826500d2 0x246c1358953127e 0x2bca1d3c94d006e))) (q (q (w 0x7b401b83a714b6 0x7b4026426b84d6 0x92026c0930e22 0x14444fd831d16c6) (w 0x19344a3402584aa 0x144404e8025063b 0x941c6804c804b 0x24c0f6826b00d2)) (q (w 0x24c1358511063a 0x1365328068804b 0x27ec0c08b190caa 0x276034809303da) (w 0x24fc4a98231183d 0x27465183d7129a 0xdc48d831b004a 0x27ec0c08b190c66)))))) (q (q (q (q (q (w 0x276034809303da 0x168a0c0c0690706 0x4541c4815f0cba 0x7440e684fd0a96) (w 0x18e404880a1113a 0x17045db804f0bea 0x1a1c43d88411006 0x218420c851311f2)) (q (w 0xcdc1eb84a70962 0x1dbc30a8ca51632 0x165c3e182650f82 0xf8403c8c1f0f8a) (w 0x27401281811946 0x2534049806908d2 0x246c18d893f12a6 0x1344a3404f806e))) (q (q (w 0x152c7348c90809b 0x25d4045810518ae 0x1d3c32483ef07b2 0x22e234803700f2) (w 0x21204ec29b0651 0x27ec026886102aa 0x13c0f680250116 0x9603480930636)) (q (w 0x1364d785c117e1 0x39c2f3866d18b1 0x2cbc00680311ac2 0x1b1c32689710016) (w 0x5c55181ed0126 0xfd2018c025006e 0x2b7462c800b0222 0x19b41e7404f8016)))) (q (q (q (w 0x288c007800d009e 0x5c55181ed0126 0x1b440188025006e 0xdf41da4031804a) (w 0x2166c48c2a80d3 0x22e12285c118b5 0xc601287510061 0x2a8c0188643158d)) (q (w 0x9601b80250126 0x193c35f40318da6 0x15c401889470127 0x187c1734105804a) (w 0x4561a086c28223 0x15c4007800d009d 0x1eb44a3404f804a 0x27ec68c802482bf))) (q (q (w 0xc40af4105820a 0x19b42f34031820a 0x1d44530804f17be 0x1eb40498221002e) (w 0x1b3c35f80371546 0x9601880250ae2 0xc609b81350509 0x942bf84a1044d)) (q (w 0x1a2431a8bb6806f 0x24e6c581da809f 0x41635c86bb02b5 0x3024060820900b5) (w 0x16a09ac24f04f2 0x24da09bc3091a26 0x71a0afc1730a0e 0x24820c0c1a9046a))))) (q (q (q (q (w 0x11da0f6c45508a6 0x150a0afc1ed02be 0x942ca4231882a 0xcec1b2426b8b1e) (w 0x19c41c242858d9a 0x8dc0cd42e78cde 0xe8218dc1c7038a 0x2e9424980d50002)) (q (w 0x6376876508a6 0xfd206ac15704d5 0x1bf4446431d96b2 0x23bc46a88f3117e) (w 0x1724334438391fa 0xe365b989048713 0x24dc4a085071239 0xc4448d43a782e6))) (q (q (w 0x33c25b87da8623 0x55c50f86e0875b 0x2f2c3b343b580f2 0x16a1e0c4bf08c2) (w 0x1a2c49943c59b6e 0xed464f43d38d12 0xf6636b89ea876b 0x23721eec4bf1429)) (q (w 0x2c3a201c8df0aa2 0x7b4488441983da 0x2eb401281ed8832 0x248c22989148833) (w 0x1f3c3ba84008867 0x111670488e68887 0x11c46f581a516dd 0x352224c66d08de)))) (q (q (q (w 0x13f428084a3086a 0x26422c448399ae 0x142449044599002 0x32ea24ac9231256) (w 0x17344dc85eb00ea 0x128e1288d2c8943 0x11e226ac1b10bc9 0x1542a344eb85c6)) (q (w 0x13d6264870e89e3 0x153c474802511b9 0x9444145438aaa 0xaac675454b90d6) (w 0x1b6c26686f28aaf 0x160664d85e68ae3 0x9343b88cf90cd1 0xabc55989028b0b))) (q (q (w 0x1a2c00e86ae8b0f 0x276c0d88458803b 0x163e12682ad17ae 0x129625281571885) (w 0x164648f851312ad 0x168e244841115dd 0x16ce22e85c70f01 0x2c00680350f41)) (q (w 0xcdc14a400b801e 0x2e0b8800a801b 0x3e3f2855f15a1 0x275201ac00b13f5) (w 0x167a0b8c50708aa 0x1aaa0b1c41d02c6 0xbbc59c429592ee 0x187459645c78c36))))))) (q (q (q (q (q (q (w 0x311c5f2800a8ba7 0x179a2efc6d108ae 0x25a2facb6f06fe 0xf4204bc9d10eae) (w 0x2acc487461b96c2 0x4bc0bc87fc8c53 0x804570805b010a 0x1aa420a824f100a)) (q (w 0x1ff2042c3030d4e 0x32ca100c055025e 0x2d7c02d8be10136 0x105412780110402) (w 0x80618186a70d52 0x9432ec52b0095 0xc0c3548201010a 0x121c2098650810b))) (q (q (w 0x1b5c0424201890a 0xc0e1518278810b 0x275a330c4130909 0x85c3594691855a) (w 0x1c2440f42178d5e 0x183a351c02b005a 0x5fc01a46b993ba 0x1f920bfc3470692)) (q (w 0x316a35dc7dd138a 0x348428046bd88aa 0x1bac01a46ed98c2 0x1bce2c4858b0756) (w 0x272a37ec6d31669 0x157c49b470f8da2 0x331419783668e23 0x1cbe08085008e57)))) (q (q (q (w 0xd821a5c34b079d 0x59c3a7c13302a2 0x179c32281b917be 0x122c1c883770f4e) (w 0x19c41298aaf105e 0x295c13f8e6f026a 0x25dc024862715c2 0x1261558ca90b92)) (q (w 0x4d61558ca90c61 0x11946e181911bd5 0x122a3a8c67108ce 0x32b409a47598826) (w 0x17243a8867f0092 0x178401481c48093 0x1024544838516e2 0x7162e4867f0ce2))) (q (q (w 0xe4402d802914a5 0x17e42f145e18826 0xa41d28b710ea3 0x71402d82370392) (w 0x17241558deb0bc2 0x94433880c1017e 0x35d2024c04904e6 0x2b920e2cad90abe)) (q (w 0x24a42af845b1652 0x227449a88e511f2 0x340c269476592aa 0x2abc51983850db2) (w 0x94c12886710cde 0x1d403980348ef3 0x1d6589895480e7 0x2c0c31782090bc1))))) (q (q (q (q (w 0xfda2f0c2ab0826 0x178c5ac8657004a 0xa40d483a516e2 0x18bc11b81c90382) (w 0x10545b8877887ef 0x1de6338866f0812 0x1de4317820907ed 0x19c415587390bc2)) (q (w 0x94c128866f1bd6 0x12431543f78092 0xc241e2404987ee 0x1ca1e2c2ab16ba) (w 0x33c4674407180e2 0xaac6ee89e680e7 0x1786630876487ef 0x1c423289b10c55))) (q (q (w 0x119c24547798092 0x17ec2f2479f817e 0x6442e681870c56 0x10543cf8779034a) (w 0x1de602483c50826 0x1b640b48c7906c9 0x1e8636b89e682d3 0x60401a816909a6)) (q (w 0xe1401483af1a06 0x1c42e5846516e2 0x1de418682770322 0x102420784150f3e) (w 0xaac02483c50826 0xb7c04f85e08093 0xc3452b8ea9018a 0x1c843b241699ba2)))) (q (q (q (w 0xd40b48671049e 0xa4637818103d2 0x1cc3d08dd10556 0x9441298dfa875f) (w 0x14043b245e18cde 0x3140c8809f17c2 0x178452b82771d52 0x1cc1d783cd074a)) (q (w 0x374434f830d0556 0x15c36c84d10d9a 0x103c204841300b2 0xebe02487a10c4e) (w 0x31404c8cfd02d1 0x1a7c36682ab14ae 0x102402b80490f42 0x1ec31381ef03d2))) (q (q (w 0x17820b4c059075e 0x5a433786710f56 0x104c2048627075e 0x3a7c31741698d9a) (w 0xc3402482ab1606 0xb7c3b2416982d2 0x178c2f385fb0356 0x64422587f906fe)) (q (w 0xc3415582770ce6 0x1243d086cd1ba2 0x25dc05d81210b92 0x16bc5f943af82d2) (w 0x1d921e6c5c9006a 0x93c12682730eaa 0x1a7c15583af0ce2 0x1e840b486cd1ba2)))))) (q (q (q (q (q (w 0x4043b243af8092 0x1fe41e681670266 0x39bc5fb824f04a6 0x25dc33f83af04f2) (w 0xaac6e881690b92 0x1b343d0830d0092 0x6e43a741018d3e 0x340c1e685e702ce)) (q (w 0x39bc12782530ff2 0xc34155827f04f2 0x5a62e4867f12ee 0x246a1d7c15915d1) (w 0x11ee3b7831108f6 0x13464aa8c951535 0x1ac4201831f11f1 0x1f3c268895516d2))) (q (q (w 0x6f41e884b108f6 0xe1c1ce83af06c2 0x1e431985f9070a 0x1d541e685e30bce) (w 0x93413987f91a06 0xaac3388251049e 0x1b343d0830d0092 0x172433f86270db2)) (q (w 0x5a409380bb015a 0x1fe20dec9770d3e 0x9dc339819108d6 0x25dc0b480bb037a) (w 0x1a7c18682ab0b92 0x295c58180c482d3 0x6f6155867108da 0x2ffa138c271095d)))) (q (q (q (w 0xc4449a891b0972 0x1f3c3b7893f113a 0x33f4138854d00ea 0x2f843658dc718c2) (w 0x2b475482090b96 0x12452b82770ce6 0x1a7c36c86cd0f42 0x1d618682ab02f6)) (q (w 0x89c03c81990f7d 0x93412985e11a06 0x6f40bd80750cde 0x124155810102d2) (w 0x1c203ac6cd061a 0x28ca080c47108de 0x2ec104805b082a 0x2ee1298a5704ee))) (q (q (w 0x5a603a830d0556 0x4ac2f381b906d5 0x39bc09b866f1a06 0x1054672827f04f2) (w 0xc3402482ab1466 0x28ca0b4c16900ea 0x5ee03a804919ca 0x8d41e682850ec9)) (q (w 0x4dc095836b1606 0x28cc03884151b1e 0x9e47378bf7049e 0x1d418682ab02f6) (w 0x1e8402481691ba2 0x6e45fd85e482d3 0xd2a0bdc36b06ca 0x2c7432b41bd8296))))) (q (q (q (q (w 0x8d40dc82858bca 0x5ee0bd81bd06c6 0xaac03a80bb02d1 0x39f41134075861a) (w 0x5a668180bb8bc6 0xd20dec32f0069 0xb62188c6450c8e 0x20cc34c434b865e)) (q (w 0x24b423c892a873b 0x1b14572892c875f 0x11e46b444038926 0xe7c2f18633075e) (w 0x290c4e8842b0806 0x7b41ce87c10f76 0x36ac43e8740875f 0x255c495894111ce))) (q (q (w 0x2d9c1d7889f123a 0xebe64b83a703da 0x1f344f9839d1219 0x100e57288d6873b) (w 0xe76487839d11d6 0x161c4828551121d 0x1b441d784c5073a 0xaac33e84b10db6)) (q (w 0xd4467482f705c6 0x2b34225439d93ce 0xe746f2867308e2 0xc2438e82f70812) (w 0x12415586110616 0x4d21cec5c900ea 0xfc4390841519ca 0x1e4c3398071079a)))) (q (q (q (w 0x1d4024804b0896 0x279c368811b0b92 0x94c1c080c4875f 0x9dc10486308703) (w 0x12415581350702 0x35d209ac39d00ea 0x27c3c942098aa2 0x32642e487fd018a)) (q (w 0x133a1c0c05900ae 0xe145b883cd8762 0xe04338825300e2 0x172402481350826) (w 0xaac33e89e70db6 0x1d4209ac39d1932 0x4d42e48409191a 0x4d61ce8c99075e))) (q (q (w 0x1cfa1c0ca651ba1 0xe762e486430d72 0x310a1d7c6711739 0x1154053444b8332) (w 0x246c4aa893511ca 0x329c11182e111f2 0x344421e8cdb006a 0x153461381bf014f)) (q (w 0x16fc05080db04a6 0xe6c01e844b0b92 0x12c425384ab02ae 0x4c1c08dd11216) (w 0x6fc0dd80a6837f 0xe6c2df85c9007a 0x36c129854d0896 0x12ac0ab80130142)))))))) (q (q (q (q (q (q (w 0xe046e8890b094e 0x338c22540a18962 0x129c0ab856d0142 0x37441c084b10956) (w 0x69401e40a19b5a 0x1c4336839b0bce 0x226a053c46d08d6 0x2820ddc8a10c6a)) (q (w 0x37441c0890b014e 0x129425340a18962 0x129c2ba80a78956 0xe062e583b1037f) (w 0x17340d78b550bc9 0x237c57288f2835f 0x14245e28b2c8737 0x12960f28e5a88f7))) (q (q (w 0x13466408a2b0e61 0x161e4c3899300e1 0xb621dbc23d076d 0x37a468e462785fa) (w 0x245c49880230a0a 0x2f403846b99546 0x38fc092805a817b 0x154463946c585b6)) (q (w 0x331436b82248e63 0x5c2168540844b 0x162e2c580348a83 0x225c5f389a70e81) (w 0x1a9a39fc8c91246 0x1cfc46f47419606 0x1d464ae8cd68e9f 0x210a246c33d0919)))) (q (q (q (w 0x1d5624984990a9e 0x11b6236846b00e1 0x1824307840907e5 0x1de632287a28ecb) (w 0x1e4e30484370c19 0x93c16f479f8cda 0x1e9e2e281a08f47 0x2dba3d4cbc50d2d)) (q (w 0x1c23d5c0150b9a 0x15f401a47ad84ba 0x1ebe36d89e68afb 0x39ec3dac43d04d5) (w 0x15f23dbc6c30d82 0x94c038457b8af6 0x1e4655457d84a2 0x186c1e884a7095a))) (q (q (w 0x12b63fd89ce87a3 0x2de42aa802511a5 0x2bb401a461b918a 0x1d023dccc471892) (w 0x8c43534315862a 0x86c2ce42318d52 0x16042f1421b8b3e 0x1d063da86c08b03)) (q (w 0x1b1620a871d0d89 0x1ef6361833b0069 0x29a3f2c6d1101d 0x13141d58b77087a) (w 0x1ae635c88988ff3 0x333c47b86931265 0xce06b80328ff7 0x35e36081590d7d))))) (q (q (q (q (w 0x224a055c0ab00e1 0x116c49c480597da 0x115447f4809925a 0x1c4c078480f9206) (w 0x94c6818580905f 0x34347074839849a 0x195c03c87be9087 0x6944e147bf9086)) (q (w 0x24ec5f588ca9087 0x2332428c8991262 0x217644d893317da 0x21865f684551785) (w 0xd242ec85d1231 0x24f2325c6490c96 0x1a3c49b485d90ba 0x19c4336866890d3))) (q (q (w 0x21f64b4888e90e7 0x11b401d849f0cf9 0x22a41588907093f 0x127e158849e9137) (w 0xf4c4a8868f1271 0xcc420a822487a7 0x8963648b6514ba 0x8945908869129d)) (q (w 0x12112c7fb07a6 0x5c3548cc309ee 0x13ba002c0250cba 0x213455d859518fa) (w 0x94087825d1326 0xdf4376425d88c6 0x118c01282830176 0x112a05dc0710b96)))) (q (q (q (w 0xddc6b28b990e42 0x1c42e586730176 0x1b5432e84bf04ba 0x118c6948c4f000a) (w 0x8940128d55002e 0x34a432e80851b32 0x946aa801708c6 0x118c6cc40bb844a)) (q (w 0x1974042801707a7 0x8940128d291aaa 0x2514344890e89ef 0x5c27b84cb0176) (w 0x2ee11280251aaa 0x896295808507a5 0x241c62789ff00e1 0x2aec1358e0f0872))) (q (q (w 0x43c086840509f6 0x14ac23180251a2e 0x89426584bf0daa 0x2eac74143d3800a) (w 0x4412e40c38186 0xf4c14180c30a56 0x2142958225097e 0x2ad2061c0050daa)) (q (w 0x22a2061c0c30dae 0x17ac2d742258392 0x10dc32b8bfd00ee 0x201c250831c84bb) (w 0x12c6f8425d84ba 0x94204825c8507 0x256a18ec0c31546 0xc744d443d3855e)))))) (q (q (q (q (q (w 0x172c2e68070863b 0x1e40cc8e688813 0x375c5a183828943 0x12841138035073e) (w 0x12c40f58187033e 0x22144e58677035e 0x2c5c18789f51466 0x1b5c35489d9081e)) (q (w 0x3794339846f00e2 0x9402589a91606 0x30c5518409063a 0x348c29d8594830f) (w 0x7ae4fa88a8835f 0x37c20d7c9f5035e 0x103c39081af1bc6 0x2bfc4ec89a30826))) (q (q (w 0x1b5c4fa86a91466 0x2a8c012804b1352 0x61e0c384710186 0x24220d7ca9f1151) (w 0x52c406430f80fa 0xa0a0a5c36b06c6 0x1b5c06189f5004a 0x52c15681870a4a)) (q (w 0x26a436b89d9040a 0x61c29785250f32 0x61e12888388187 0x15402c80c5026d) (w 0x94c1848d32863b 0xabc02c8195063a 0x265c31a894e863b 0x1f344f9879b083e)))) (q (q (q (w 0x1f2c4ab436b9626 0xe0e48f8943125a 0x247444f8adb1255 0x14140d6841f0b3e) (w 0x105c3b789f30b2e 0xf5c3e787cd0fa6 0xdae315836b1626 0x155446d831f11dd)) (q (w 0x141431981ad1c6e 0xf843b78417087e 0x56c34c80350f82 0xe0c1b5854d1a62) (w 0xf1c1e58ab30792 0x2a641a8835f0052 0x4b402d86db07ee 0xb8c3b880ad1d52))) (q (q (w 0x2ec6998c2704f6 0x350c15780250096 0x12c454f80c30c56 0x9ee18e8aa313a6) (w 0x23bc6f3863514e1 0x23ca1b5c8db124e 0xdac2aa8b971a7a 0x34c434c87bb13a2)) (q (w 0x3644396892a86d7 0x381c44f88e70707 0x290c4f9842b083e 0xdac58987cf0f9a) (w 0x1644045436b9a86 0x23f420c88e912ae 0x350c1b589511286 0xa24079806c8117))))) (q (q (q (w 0x1d1c46b88eb160e 0x67c3e087bb0eea 0xa448681c70d32 0x33a40458ab3121e) (w 0xb8c13a835d06a2 0x350c157804b0176 0x9ec23889d30962 0x945518a9f04a6)) (q (w 0xc7c187406d8186 0x27cc61e88fe84eb 0x350c48282750f9a 0x2e5a13ac0c3121a) (w 0x8bc6988c5f187a 0xc3e3e087cf1626 0x317c72f8a9d124d 0xdae18f822f00fa))) (q (w 0xdbc4488be906d9 0x7442198453003e 0x18fc3e882b90bba 0x379c6fb85c10c6a) (w 0x27cc18f8d430d2e 0xfc7cd0f36 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3813555389741971563807845075196699275849498630),(1,1121522766086627540),(2,1153060609539662011),(3,139104932864201),(4,1720444883825287255),(5,136903023509662),(6,1148519072331514006),(7,38387896273764454123626518),(11,136903896236219),(12,14362566807),(13,2162697),(14,567654461237022866989639338716439488102406),(15,19235222246812786849597664178967829903251781113030001394221074),(16,1153061708111863998),(17,314464578630037007611051024409),(18,2089179),(19,8818399453978650075290),(20,1638537),(24,11437233557518980227103),(25,873798943896756375),(26,13825851550),(27,70730683861153986564006103),(29,127006881947811),(30,1376393),(31,12080996517),(35,15089778950057228369924),(36,1067480119575486633),(37,1144051209248342203),(38,2474718917111072985000632899747865),(39,199020128329802),(40,16711950549),(41,519972560624318741048569393385471217893382),(45,13691617436),(50,1008898684031033397),(52,963883583579685063),(53,1544803399852982364),(54,5050899414955578020722073926967443),(55,14020660529581274136635),(56,13020446866),(57,1040444775902650537),(58,1139541013356257449),(62,210015244607550),(63,107214464581781),(66,139104932552885),(68,1148518522038804630),(69,345768760220179212806229407279395075981372),(70,1139547607674609832),(71,1720444884831682607),(73,8707921669112951423141),(75,8377100688286760867958216534483026),(78,2535603285633552143932917880659988),(80,1117019715409453145),(81,15167840403),(82,4686036011753239461980),(83,69823804983961882663174342),(85,63475763668198435427893396),(90,93091900048575593386844185),(93,16712024187),(94,959373384130732181),(97,139104932937947),(98,116558702747794),(99,116560313417877),(101,93696436745360302324047897),(102,103367843446410118131081241),(106,1008928926440472727),(107,140754603065503),(108,968380583385489559),(111,5152356031837749672028860289810558),(112,117658348609682),(113,117659959222418),(114,117659959279767),(115,8265096219756802392200),(116,943339629854987689638083862553),(118,6937277357470449232260528605437972),(122,470968576149796767899684002923542193684484),(123,2474696637213049435670816789774361),(128,14698569890),(130,77682892826165798889537686),(133,631420149132809441467375648930),(136,1711436586065502285),(138,1153061707239088311),(139,1720444883825025079),(141,129208119845033),(142,126941823295046977894154269),(143,1153025970560802971),(148,123157987205278),(154,9187546031027163406505),(155,7527100343922078220436),(156,12617969311018801291286),(157,1711436586065240109),(160,103366625961301253300936735),(161,945879886451073128450752921631),(165,9445741893564474261680),(175,56497301542742076772539275214978719764),(176,8634076146023964139674),(177,34897276695313963652184837164111694729003690819590),(178,1297089471455674396),(180,5152311465089714825106787933634706),(181,1135033562418282557),(182,990910129817329860),(184,240187873819958729394325061657),(185,1008926177526521949),(189,348491351462563001529346640543915883962533),(191,9408879919619531792553),(192,1040432680737775752),(193,103915862737067),(195,8523413693779246735528),(199,71335294173751263377039523),(201,7859231810341714550933),(203,94569275629730),(204,127008761438415),(205,98967590576290),(206,8302034752697192235180),(208,161631296610338),(211,855784546461147305),(214,841866934456118285616611524628),(215,140754200101045),(218,819750800968704162),(219,69520023853916902279889046),(221,139653681111064),(222,113262516986030),(223,69823805024494829400899782),(226,314474552895260648106686373943),(235,75264155684709944675344553),(236,9298167937122211405909),(237,8707921669112951423148),(240,1058459173606678686),(245,17181909192),(246,119861130461267),(247,127007485927587),(248,1715941285204574270),(250,114859537981652103437107245),(252,130870204740245898366631972),(254,1053937981793280162),(255,9445854485206171025608),(256,71636972352453842398707867),(259,37782990633100968016298044),(260,14056990994651775721527),(262,1711437685778243629),(266,11437233557518980341782),(267,1720444884831944751),(268,9445579745285922767023),(269,479133691420904558969941265896560167796740),(272,1148554809949610209),(274,900821092356358280),(275,9371999958766018216134),(277,8781505959233624285350),(278,116560783286356),(279,1720444884026351671),(280,77380587516763741741351068),(281,127008761061551),(284,114912791199944),(302,9371999958764541796498),(303,990912328840544404),(306,3481963),(309,1008928926440472734),(310,8265114234705067671688),(311,5030339668697350862734867349069879),(312,614088083216772623535689056406),(314,5050899414955578020728117616140343),(317,616564869805195599630019403940),(321,76775977033004387233333416),(322,9371999958766017953958),(324,11437553315291882373142),(330,1139539913106489500),(334,1121526613773295805),(348,115759259409573960326201403),(350,8781690634859181662377),(351,11585118262331840045098),(353,1540348726211158023),(355,28412966877251568434323481),(359,623992812456870778963452518586),(370,139104932946139),(371,909835989534924979),(377,8671010170415783207082),(378,117572721930475793989894150),(383,7527113854721228750996),(384,117279824591111735830773764),(385,9187325326054764462228),(386,75263048758445790094237862),(387,8670969634171584471212),(388,13691756725),(391,38367250517619925310958035490106862073180789891127),(392,131407411994782),(393,1153061708984279262),(394,1153060608532717725),(395,579425456306221821583440986204),(397,6789212559977915629704),(398,1121512867595919529),(400,210015244214319),(404,309521885453314471244692078612),(421,846779546229620895),(425,67103537305263849730162838),(429,75264155689208047080120488),(436,579423041849166354041236054175),(437,4259905158813790002077559820082308911693488148),(439,337809006997422084),(441,179227039744071),(442,7822248249102035116195),(445,338959623496014708693858780314708812742802),(448,8523409190731657134275),(449,343040187005371099650432168786461456785433),(452,9187537021625664159913),(454,123159531028569),(455,1459212463857246274),(459,112163609419970),(460,70729318639943150436868250),(461,115460680752311702836215902),(462,77077692010589831262847148),(464,179225630400578),(467,1135030266031145053),(470,12618009845614806229017),(471,954879131828789412),(474,5050889508714959228579277161291925),(475,11363577185613537116185),(476,1035945575462789314),(477,1035945575865450695),(478,139654889168955),(480,75264118741675603815604374),(481,9408893446363412684955),(482,959378882964111529),(486,69823731201487537513750723),(487,1040455772562514078),(488,67707815860243510402138248),(489,9187293798107788370068),(490,218256145440802),(492,139104932782293),(494,136903627808937),(509,932356736383549611),(512,11437553315291949621270),(513,14094213292303653257275),(514,13624737989),(516,15504007314),(524,117661972283475),(525,75264155680204696317477071),(526,945892580172179104599559045199),(527,208915598884924),(528,17114800344),(530,106390158035981836896362576),(531,124826276897692723404488783),(532,1720444884831821886),(534,16980582569),(545,14130777950053544157206),(546,9298167936026592124982),(548,8523382168034112766121),(549,1040455773703422110),(550,123159329751240),(551,100067571908759),(555,140754603040943),(556,64079857656643871738970263),(566,14430134434),(572,4686036005155095937084),(573,309521886043776935682881765450),(577,314458129881501514017148109060982212731034),(582,8670811988391068295322),(586,9298167939327274491990),(591,1121523315238396073),(593,127007687352483),(594,1058449279075770522),(598,4685954933214507868182),(616,38388006945221697126178836),(617,614085967448978315448292016324),(618,1071983720075288739),(622,20771418766623103065175181218470658098),(627,12765709898993914953754),(629,6973441285741746045020),(631,70729171052474814881349786),(632,9298167940976811278509),(634,1121520016971964564),(648,1148548761762881719),(650,106389051217824416216096793),(667,123709890928812),(668,16980467937),(672,9187487476534151176361),(673,819708464871432246),(674,16913375389),(676,208915598762076),(677,8456454161),(683,102816485318825),(684,8117526774614708166811),(693,14020088499304699224117),(696,136904298799273),(699,1040453574143418569),(701,140202833862830),(702,13020602547),(704,8523413684433464918178),(706,9187518998431061680297),(707,8670969634721742938274),(709,1148540514956066990),(710,1144037465621479638),(711,75264155621640306827894952),(712,9372081013107238641757),(715,3514721),(717,14130642861308324216864),(720,579387977797812130688010534940),(721,75263602232841540619313300),(722,1071986469458731210),(724,140204712902839),(729,15385134055458016354354),(733,963872578731434007),(739,14020097521898593099821),(745,208915598680155),(747,1032479776197290039962644398130),(749,140754468823260),(751,140204444573911),(752,9371999958763870527667),(762,8523413693231504359590),(779,7707939641897860136392281627246652),(780,517250301749835605491336490396707723460612),(781,963869282814124084),(784,12544200351321898524740),(785,1711437685778554957),(786,8633913994991197044797),(787,1139515171880190122),(788,1144051208979677310),(789,16913375466),(790,71939757254703061325463722),(800,102762273731957281459183645),(805,140203773485214),(808,112161730027669),(809,128656283263087),(816,8744747601617900683469),(817,129207314702514),(819,115461086585174478713471070),(820,9187519004478375608489),(821,1945622115810689074),(831,1058472921193111721),(840,139104932790453),(846,4612172439626495467540),(849,1396215943801511943),(859,314473646274709936676339695666),(860,616563660621008948285304922165),(861,4685882870672667426838),(862,309521886043781438182997532722),(866,1067474620473893042),(869,130307833028780),(879,1751954682080706564),(880,1121518367436087494),(881,140754602934459),(882,1769969080590188548),(883,14647012050793696116740),(884,14942159955973048942596),(885,1071983718196175017),(886,8117553796212875223189),(887,314473645684251975838515740694),(888,187475122143324),(889,77077802691065819533222057),(890,3547445),(891,14130642861308592717856),(893,14315015698961427202052),(894,140203236532399),(895,14610163604140780027908),(896,1634873741522124850),(897,12080865429),(898,1860053722890649650),(899,14351918195407746891782),(900,11437233557519181594646),(901,14610172612439680614406),(902,1896082519909613618),(903,17114800311),(904,9298140867695691423831),(905,3449113),(906,3547417),(907,3186971),(908,3219739),(909,140754468823253),(910,15906611389),(912,990912328639266975),(914,3252519),(916,3219755),(917,9445651802879423676575),(918,2474696636306207506014454889766937),(919,8117553796212875059357),(920,38388006954238242833793115),(921,3416373),(922,3449141),(923,1866199586675567109017255218135060),(924,16980582584),(925,14094366437786567377023),(927,4543789643959992398631254421553207),(928,77380661303742785492861086),(929,3547447),(930,130857387614403),(931,3383611),(932,3416379),(933,140754603065527),(934,3121467),(935,4543789644567554370451251449733202),(936,8523287575947384266902),(937,193137688850243785514731831302),(938,846816880043420845699504947270),(939,3383643),(940,8744747599968431874196),(941,3252549),(943,3187015),(944,215509514117186),(945,3252551),(946,71939757254718455763452074),(947,1121518367436087446),(948,3219787),(950,3416405),(951,3449173),(952,1040432131384615062),(954,3449143),(956,8671010170416655884454),(957,1544801748974714930),(959,3416411),(960,1878068121400131634),(961,136902620946486),(962,3137883),(964,1062978719441445059),(965,102816686710948),(969,1062978719843999914),(970,136904634474709),(971,3449189),(973,3416427),(975,1062978718837366954),(976,16980582581),(977,846779546430947482),(978,9187518984687434784937),(979,161634853437479),(980,309521886043763423784488026186),(981,1040449175089889443),(982,106665178718370),(983,16711950517),(984,1071985917353828522),(985,1121513418693976233),(986,1076483471210889374),(987,77380661348782630728548542),(988,1153061708111732919),(990,1153061707239243950),(991,5152323845396986511052998624788647),(996,210564866326620),(1003,127007687368867),(1004,1071985919098699949),(1005,12618009845614873600022),(1006,1720444882751512638),(1007,1153061708312830135),(1009,1062978720179380399),(1010,140204444598459),(1011,11363577188362450542617),(1012,140754200207561),(1013,136904298897591),(1015,855784545857093782),(1017,1387139475112747028),(1018,127006143865001),(1019,4686036005156035461182),(1020,75264450855133672457781449),(1021,128657491705979),(1022,75262569062031781549850772),(1023,963886880704323638),(1024,6789217068525479542932),(1026,102766590310606224944177205),(1028,1144034166481862739),(1031,119860996145235),(1032,9298230999068712730826),(1034,41875428505733927440540375657554313286),(1036,136904298922165),(1038,7822320315492702863515),(1040,136354475982937),(1043,208915598639163),(1045,9298230999067840258243),(1047,127242689393615866515603464),(1049,119859250700411),(1051,92367500042293),(1053,124259109609619),(1054,16711950505),(1055,972894631594852509),(1057,8523413693780588830883),(1059,136904298913973),(1062,990912328840634522),(1064,102767181178443561622478930),(1066,129206710657187),(1068,130306356609221),(1070,102767328752396153447153770),(1072,302086991847291570088711700505),(1074,8781713157805590405283),(1078,309521886043754413836051324953),(1080,1711436585125765173),(1081,1121523314969731241),(1082,130304208838818),(1084,1071983720075174051),(1086,102766073801772710765412405),(1088,2576168106353267286533591844503574),(1101,136903627792584),(1118,841866934382196247512440520758),(1196,1117015867253227609),(1199,8523413693780588945577),(1200,1040455772025462947),(1201,1071986469458452675),(1202,1724948484660756540),(1203,14462598659850004201478),(1204,102762273749971679968665625),(1205,1582191371073917402547305542893572),(1206,69823804997469932564807875),(1207,8523409194030192017609),(1209,104466155479194),(1211,139104127639708),(1213,1148557009912447166),(1216,1148557009912447198),(1218,3383607),(1219,1058467972988494019),(1221,1062978719374139562),(1222,136903493345448),(1223,14499483139698522718212),(1224,4686036004055584063548),(1228,15033704603),(1229,14057472949639148273791),(1230,8781708649255677542556),(1233,140754468577483),(1237,1139541013624758459),(1238,314474552489414261887409307668),(1240,129208120131762),(1241,1630370142700265514),(1242,26297272802366881110859801),(1243,1071985917487964323),(1245,69124237313667704336075293944535506994),(1246,1121496924677259414),(1247,968391031363518614),(1248,1148549310846885972),(1249,1040455773166575782),(1251,1040449725718405270),(1252,139104932790455),(1254,16980582583),(1255,1720444883825336407),(1256,3383679),(1257,136903694655657),(1259,139104932790456),(1260,16980213949),(1261,104465887043734),(1262,102266125508775),(1263,140204444491992),(1264,140200283381914),(1265,17114800312),(1266,140754200223945),(1267,17181909173),(1268,17114800309),(1269,140754200223957),(1270,1153058408234655928),(1271,136903627808952),(1272,1135037413259452628),(1273,3416445),(1274,17181909161),(1275,17114800297),(1276,1720444884831944783),(1278,8117540287063797637315),(1279,130857387475139),(1280,1121500773102297238),(1281,140754199961781),(1282,12617996332616766644249),(1283,136904298897592),(1284,102816686727318),(1285,129206912049330),(1286,136903493492920),(1287,855787295844245658),(1288,5192923285514625536350110685241369),(1289,17181909081),(1290,16711876777),(1292,140754200232117),(1293,15532708008047558549554),(1296,1071983720075550921),(1297,1153061707843354831),(1298,1153061707843297487),(1299,14093884496543493054526),(1300,1071983720075288745),(1302,136901345747033),(1303,136903694672041),(1304,16711876791),(1307,208915598884956),(1309,129206710624419),(1310,71939794188723605458084010),(1311,14094172729670101639255),(1312,3383639),(1313,3449175),(1314,3137917),(1315,8191340775256492654774),(1316,1071985919434350793),(1317,14093884482798926389303),(1318,8523224525002509672598),(1319,1058472920119468213),(1320,8302007728900203421846),(1322,8781690634857973399710),(1323,1139511872942653588),(1324,140754602934455),(1326,139104932954299),(1327,1121515617716535382),(1329,1720444884026613847),(1331,16644759751),(1332,855784546461098150),(1334,8523224525002375504008),(1335,139650460000379),(1337,999920078253891738),(1340,3137847),(1341,2170460492251432449655246120476697),(1342,579423041849166354041235824787),(1343,208915598762044),(1344,14351958748145626693636),(1345,1121499673590669476),(1347,12544348973408069525572),(1349,129206710608035),(1350,14093884498193632993367),(1351,71032767728592055201939643),(1352,8634112169872106864802),(1354,8781708649257691013290),(1355,127006882062499),(1356,1121523312553697444),(1358,12544200349672563974164),(1359,140754199945385),(1360,71334740911058234872725699),(1361,136904634491092),(1362,1720480069539807326),(1363,67103500542403732950991004),(1364,210015244607582),(1365,1004406083547381919),(1366,12544200349672563974212),(1368,103366625961301253300871193),(1369,136903627710648),(1371,232759326963731764562383650841),(1372,72241988714110318246510746),(1374,959370086870974611),(1375,38388007008282538612080732),(1377,69826169618494),(1378,7859159753297432559763),(1380,140204444418232),(1381,995399983804268701),(1383,140204713124056),(1385,124258908332215),(1386,1153061708111864030),(1387,37782879880568485488246852),(1388,1711437685778645084),(1389,127242910916704578211946521),(1391,767561210961707746907247755289),(1392,139103053717676),(1393,119861331796058),(1394,1720444882952609847),(1399,1121517267924459668),(1400,102266796671027),(1403,11437553315291949621286),(1405,1071985916682657955),(1406,14093884496542821703711),(1408,128657827389637),(1409,15906717853),(1411,11585127268431583174682),(1412,8523251547150365376681),(1413,1630371791967707178),(1416,136904298922167),(1418,1144042956669296749),(1419,124259512541362),(1421,8191327264457543295155),(1422,127008761307302),(1423,8634085152667758051421),(1425,1058450378654703779),(1426,1071983720075436227),(1427,115459278781717465495486488),(1429,963886874127425559),(1430,1711436585126076507),(1432,855787295844130979),(1435,38387453497865138430500917),(1436,1711437685778645052),(1437,572025879334207580),(1438,3121495),(1439,124259512279187),(1440,571995401465880107155968999574),(1441,1144037462735388731),(1442,12618144953603694714950),(1443,16711991481),(1444,14093884496543492792351),(1445,136351656140851),(1446,14020088513049064284189),(1447,14020088513049399828509),(1449,1004406083547447455),(1451,8154316667875466035357),(1452,127008761307339),(1453,103366625961301252495564825),(1455,1153060608599883932),(1458,140754468700347),(1459,1144037465285902431),(1461,9187469458837173862555),(1462,14351949740946371952644),(1464,69823804956933137469309123),(1466,1873567272162672734),(1467,9187519002281500098761),(1469,1008923978503880793),(1470,12544200349672429731917),(1472,188180185373013794954013704196),(1473,4685914397519326462002),(1474,968387181864665239),(1475,123159665344601),(1476,1144050659828088927),(1477,12617996333166656921670),(1479,628943363761993171978040287433),(1480,69516112662215539636289564),(1482,1121514519010205719),(1483,1144042963245850720),(1485,948291390012129210737680359449),(1487,1153044112771252383),(1488,1071986469458731178),(1489,31057991499217333532818073915550196949525066727428),(1491,999920078253867035),(1492,16644915299),(1495,12618144956902162472982),(1496,1144042960293060660),(1497,128654940856372),(1498,1711436584387567645),(1499,1630370142700265546),(1500,117279824591118332900540420),(1501,1153060607929000124),(1502,16711950537),(1503,1013430876867567764),(1504,114855996598637757629038689),(1507,104576584825608357357985818),(1508,140204712976559),(1511,990910129817362633),(1512,9187518980837935972488),(1513,12215083159),(1514,309512516130751096919064748057),(1515,1121500773102297254),(1516,1896082518835634211),(1517,123153691926624),(1518,1062978718233223331),(1519,131405465313438),(1521,855786745484386458),(1523,12544200349122673680409),(1526,12544222869319833788441),(1527,1121517267924459716),(1530,240188780772717486579110027289),(1531,139100503318676),(1536,855786745685754026),(1537,936859236700815528),(1538,5111746643766348564519088959619178),(1541,8707921672961711882405),(1542,69823804871354847736512678),(1543,116561320050837),(1544,986405430141468826),(1545,127008761233447),(1546,1121493075581255816),(1547,125731495252644226545369113),(1548,2474696634190365848155684715511833),(1549,124808261599429),(1551,1711436585058967637),(1552,1022421581300048022),(1554,106389051217826615440695321),(1556,1860118046267359326),(1558,94569275646117),(1559,1040435979809603753),(1560,855786745887121574),(1562,14020088513048594522141),(1563,7748727257969705503761091743334431),(1564,1017933926738911415),(1566,14020097521898660569173),(1570,846779546229661850),(1572,1153061708111470767),(1573,1076482920313839767),(1574,846827153773051746698299850807),(1575,127007687401635),(1576,76170591776986187913904325),(1579,1135030266232471725),(1581,37783433354953788840624178),(1582,309521886043781440931508166706),(1583,1053958869560975444),(1586,38388006945224995593953350),(1587,4686036005155968368732),(1588,2576168110282423801252574585610290),(1590,66196621669706431376556179),(1591,8523224523902394065032),(1592,8539765991311984011689647793676313),(1593,4686036005156035477596),(1594,1873567271356948535),(1597,119988322814695694584037380),(1599,1153022121666224288),(1600,14020097521898660520021),(1601,8523301092793513304232),(1603,117660831694999),(1604,631419243434582421274960904354),(1609,71335294344902343740719266),(1611,139654889947259),(1615,100066162565269),(1619,1144045712696787135),(1623,633902376736029476273035395222),(1624,1148554259388358830),(1627,103915929772194),(1628,121510733455532),(1630,1148544912465666214),(1631,842274297670418598),(1632,1139532216055341243),(1633,139101912670395),(1634,13691756731),(1635,1153061707843092655),(1637,6936804533563976655011),(1638,139104932946133),(1640,1121513418693992617),(1643,8523224525002509721750),(1646,1878069771338784859),(1647,92370051023005),(1650,121510263169170),(1651,8523364145386782736542),(1652,1040435979809628329),(1654,1076489519061254295),(1655,1040449724778799287),(1657,999917328065290387),(1658,131406606360739),(1659,69823804839829100253487270),(1661,103366643867802),(1662,1040432131183288470),(1663,8781690634858913095846),(1665,1040449724778561682),(1666,8523301092793580413097),(1667,7969952822025031942290),(1669,4612172441275964235802),(1671,9408879927317589729454),(1675,8634067138824910708890),(1676,17114603679),(1677,9445746394416463519904),(1678,1135033564565053525),(1679,842270998262964375),(1683,841876001768709347782824009796),(1684,139654890078331),(1685,9371954913422955495513),(1687,1035951073959862367),(1688,9372081019710214209631),(1690,8670960626971926872218),(1691,138554169614459),(1692,963886880972759098),(1693,846777347407757476),(1695,70729097265500169176367258),(1697,16913350765),(1698,1040455772025512105),(1699,115460902284394965377171518),(1703,77380439947315851472535743),(1706,139653681725563),(1707,824258248886730900),(1710,8117553787416043864223),(1711,963883583378350277),(1713,14020660539480503435444),(1714,1053953926456688786),(1715,8634040065543119741011),(1716,846827760375927985049873080402),(1718,114857324944414977490845822),(1719,8191322758108935536795),(1723,579423041886100376784526074018),(1727,77380439947316950984163519),(1731,14020579440598725927004),(1734,9371900854832117121108),(1736,1135024768069632083),(1739,8670987643621016510623),(1741,113262516879511),(1743,8707921672961711890605),(1744,1121499673456427156),(1745,128658296529007),(1749,9297996782744386895935),(1750,136354475966553),(1751,122608030015637),(1752,999919527357079706),(1753,65289927305006456960729237),(1755,6936804533563976687785),(1757,208915598368821),(1759,14094348402495188885598),(1760,1062978719843958959),(1763,106663500767381),(1764,7822257255747976593469),(1765,8265105231898758324310),(1766,1585390220445679633),(1768,136353804877913),(1772,990912328102043799),(1773,9298167936026860560442),(1775,106663500800151),(1778,8117553791813754970268),(1779,9298167937128117018710),(1780,139104932823227),(1782,8523251547150365376687),(1785,628944875251336109587359629507),(1788,1058450378587398298),(1790,100066832850995),(1793,71335294344902343807885467),(1795,138554169589859),(1797,124258908332213),(1798,1013432526403297454),(1799,1144045712696926382),(1802,918838790138970266),(1803,121510263587013),(1806,67103463590368790980288686),(1807,9187293798107721253012),(1811,67405768890801585246396594),(1821,1008922878186332253),(1822,999919528095088794),(1827,7600887321317233541270),(1829,1058466322647048375),(1831,1585320401323098129),(1832,42208100588053018892130434807633502261),(1835,15237492543925791449141),(1838,9445872506752915439803),(1839,9298212978621948969053),(1847,846776247090700436),(1848,76171108344370895697600716),(1850,8781708649257691111597),(1851,623989487837070851390704033946),(1853,131407344877727),(1856,112162871017627),(1858,140204377227455),(1860,107214598815895),(1863,58639691468378040452792471),(1865,14130777986340917878869),(1866,140204444418229),(1868,138554371711148),(1869,136904634458296),(1876,14228349077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227c1b6cd310705 0x290c1b5801f1c0e 0x2acc18787970ede 0x12c26b80bb04ea) (w 0x30c6a182af004a 0x62404889d30962 0x2643b880ad04f6 0x44129806d0ffa)) (q (w 0x319a00fcaa3063a 0x18d455988db0a86 0x111447188df11ae 0x62615780c311ce) (w 0x15544758ab311dd 0x23ec6ed863518ce 0x62400f88f711e6 0xabc012804b0186))) (q (q (w 0x1b43fe80990ee2 0x2a8c18e801104a6 0x2acc62e892c803f 0x255c48785c1048a) (w 0x25444a188fd11d2 0x2643b8801f123e 0x12c05d806d0ffa 0x30c6a182af004a)) (q (w 0x94c008831d1546 0x97200fca9f0db6 0x13ec036c02507ca 0xa42248c6f00e2) (w 0x16b426685b10986 0xabc55189d3153e 0x17841e980708133 0x2dc40b484ce8313)))) (q (q (q (w 0x10244e980c318a2 0x62423780150132 0x94551801f1d52 0x94754818900da) (w 0x6220b4c01f1546 0x9740368057018a 0x622062caa3004a 0x5a427f8ce51b62)) (q (w 0x7c06280251546 0xe946378070818b 0xdc11384cf078e 0x102404c80c50332) (w 0x944e982af003e 0xa460a401f9546 0x179432b821d006f 0x9455181ef034a))) (q (q (w 0x26415883048133 0xec2f28657043a 0x9403881ef034a 0x3da01dcaa30812) (w 0x23cc45f8ddb1a72 0x31744624099911a 0x372404c82e91192 0x234204ccd430b82)) (q (w 0x381c48e88fb1ca2 0x37c0458c050132 0x27fc0d5863315e2 0x3165c38d430bce) (w 0x2e1c57880990115 0x243440a8a2f0133 0xe7c1d2890f099e 0x12c05d8b87018a))))) (q (q (q (q (w 0x2a8c2048d43003e 0x31606180250076 0x35142f381ab0f7d 0x542048d030e8a) (w 0x1e403b865681bf 0x94025837b1452 0x13fa0b4caa30812 0x25b40eb8e17103a)) (q (w 0x12c706865700f2 0x1b42378409004a 0xe9401b41899546 0x6246a281a90466) (w 0xec06f80c50812 0x5ea01bc0251546 0x6720bdccb70db6 0x11bc0bd81c9046e))) (q (q (w 0x6a470682b10052 0x179402589ff074a 0x540b48409006e 0x1b401280df018a) (w 0xde00f8aa30076 0x11c4009807914f9 0x3165ac8a468077 0x239a04cc0990c49)) (q (w 0x381c47d889f06da 0x22e5c3808b0132 0xea04cc2590cd1 0x66406240df8b06) (w 0x4406f803519ce 0x30c05d80990116 0x7c55180250096 0xa244754099806e)))) (q (q (q (w 0x14146c387c10eea 0x35bc0cf80c909fa 0x339c18d857f095e 0xa448688d7006a) (w 0x22c55980df121e 0xd5c04c866f1612 0x2ec11a89f50db6 0x2a8c012804b0186)) (q (w 0xdc2388011003e 0x39dc0cd40998562 0x33cc6b780290392 0x15fc1d98b770836) (w 0x4400f8aa30186 0x264158803708e2 0x66c62b8482818b 0x33f40e0867d0032))) (q (q (w 0x2ec04581ab04b2 0x2a8c012804b0186 0xdc2388011003e 0xd2045c0990562) (w 0x2acc014818118da 0x315c1fa80c71bca 0x30c0cd805900aa 0x7c55180250096)) (q (w 0xac423880130022 0xd42c18b76803f 0x7c0e48a990052 0x26441e808b018a) (w 0xdc2388aa30562 0x29b4101819a803f 0x1f5c014803797a2 0x2882025c2a91566)))))) (q (q (q (q (q (w 0x3594683408b8ff2 0xee231803b0a06 0x26646f854311b5 0xc6a01bc2a9006d) (w 0x132c48740c58f56 0x1dd43e7873a818f 0x1c24067890081bf 0x132c46b888f01be)) (q (w 0x223a06fc4bf0992 0x37c26588d70536 0x9406384cb1182 0xa415880c5033e) (w 0x7c50a84bf0996 0x12fc15880c50356 0x7c50a84cb0052 0x29b41ab8ce8818b))) (q (q (w 0x19bc562840881bf 0x178403686ec82d3 0x6e413b8abd04fe 0xd7465c8169050a) (w 0x5ee2318025046e 0x16c4b6844d1541 0x32e423180c10902 0x13ec70785e28183)) (q (w 0x1b4060825f06ee 0x32e4231802500e2 0x2b12036c169032a 0x1a62036c06d04a6) (w 0xb8c487890d1336 0x6040bd81c900da 0xabc6378d430c56 0x132401480c5153e)))) (q (q (q (w 0x2ec50a84bf0996 0x1b600f80c3004a 0x7c03687950cf9 0xe5432840c18562) (w 0x32e424284871a2e 0xac455940c588c6 0x2a5c236808a82f7 0xf3a0c0c3ab06b6)) (q (w 0xa345a0418982b2 0x33bc19a85e70896 0x1aa429f8b5e8337 0x6e62848730833b) (w 0x1a9a0e0c1f71701 0xe720ebc30d00ea 0x16a0f7c5c90fb2 0xd941b1812b040a))) (q (q (w 0x2d9435381f7882a 0x1aaa101c32b05fa 0x191452a421d80ea 0x96c3d64227806a) (w 0xef453788fa8467 0x97633f822684a7 0x1c212fc51312d1 0x250a13acb3f1476)) (q (w 0x282c038427b8b22 0x28c071427f9076 0x192419d800a8147 0x1b4422b86bf0d86) (w 0xa364288916850b 0x24dc4a0854f1255 0x224c05b84d0860b 0xc3e4628921125a))))) (q (q (q (q (w 0xc6e2c2849f0095 0x44a070c01101c1 0x4c07140118022 0x4e009811281c7) (w 0x1c2048c09100e1 0x26c038411384b2 0x96623380708137 0x1c204fc09f00e1)) (q (w 0x43c03840a98152 0x36e06d8070821f 0x1c2084c10900e1 0x2fc03841038206) (w 0x2fe12b811280e3 0x30a089c46504b1 0x341405f425985ca 0xc7632185a485cb))) (q (q (w 0xe0219dc2550919 0x9441e9435788d6 0xd6e0808d7684a3 0x14521b5c46d1b65) (w 0x4241cc436d8972 0xe06509895886f7 0x2b7a1c1c4690891 0x190c0f74399848a)) (q (w 0xe762be8e8e83df 0x37ca1dec1530785 0x155444043c3804a 0xf2e69b86168793) (w 0x19ca0afc47302bd 0x13040df43cf8226 0x21c43a682be837f 0x172c2e68dc6857f)))) (q (q (q (w 0x68639381a087a7 0x9a21fac57b0d85 0x3552059c2430166 0x156c61243f7804a) (w 0x104e5378a368813 0xd8e19b82a506c5 0x23ec12980251065 0x14e41fb87fa8837)) (q (w 0x3a42e943f78836 0x27e2215c54f0a16 0x27d445344338ace 0x23cc224c6db088b) (w 0xe261728388889b 0x23c2045c4690115 0x16642838ddb04b2 0x23aa226c473089a))) (q (q (w 0x23b4232c2b1141a 0x1c2226c8a7089a 0x55407044679516 0x6c414789bd02ab) (w 0x104a235c2a3049a 0x18cc3fb441393e6 0x119623288a688df 0x9d2222c6d70889)) (q (w 0x285401e42758b92 0x27941d586db07a2 0x23d44758471898a 0x104c3bb44838502) (w 0x23ec47e88f3175e 0x113436b86d10db6 0x16ec477846511da 0xf5438544138906))))))) (q (q (q (q (q (q (w 0x4e407683b702de 0x1c5437a8709042a 0x1dac3b989851482 0x2bc405b829b17ce) (w 0x113442d8823117e 0x12d42dd82811a72 0x23b4446848311de 0x104c4f340ed88ca)) (q (w 0xa401b40ed81da 0x19a41c48257049a 0x12e2c2804a87ab 0x12e42628c7111dd) (w 0x223447688f31462 0x1f0407688d511d6 0x187434b87c50b2e 0x111447d844d0836))) (q (q (w 0x112438788fd08ca 0xa3a076c0ed11aa 0xecc2534413981a 0xefc6af441b8976) (w 0x4a1dfc5a7090a 0x42222cddf029e 0x391a0a7c445029e 0xcd401a4445849a)) (q (w 0x15a461b44498666 0x11961ca8488889b 0x120e336896108d9 0x2d0c076448d8956) (w 0x128653c8a4a893f 0x135e2ba85790069 0x1afa27bc10d12e5 0x143c5a645158af6)))) (q (q (q (w 0x14fe2c4858a8a77 0x12222a1c4111835 0x17bc62d455b8e06 0x159e284845b08f6) (w 0x1f043e78b490c31 0x162e2e580da8b13 0x16461538a091872 0x165607688371145)) (q (w 0x12722d2c6ad1685 0x331c1fa45a786de 0x241a2d6c6cf07eb 0x16b62d685af899a) (w 0x6be36784cd035d 0x16b2054c0a91521 0x133444745bb8662 0x240402689088bc3))) (q (q (w 0x13414d88a2809b 0x13657880bb13ea 0x178402689f51149 0x132420c84cd0d9e) (w 0x16b418c86ad0986 0x1362dd85af0442 0xd242bd8a230069 0x16b4367804d068e)) (q (w 0x337c607404d8b5e 0x19cc40083af013e 0x277c0d7804c8443 0x6be1148d9a809b) (w 0xb721a4cdfd0e19 0xe5c244457b825a 0x27aa1cbcc9f1d12 0x5c07645ad8db6))))) (q (q (q (q (w 0xc0e12683028b5f 0x16ee00b84630ce5 0x15762ae85610e15 0x12121fac6d307e9) (w 0x61c58b45618ce2 0x130c71d41878b92 0x1f9a261c4bf098a 0x357454745e185d2)) (q (w 0xcec280884d006a 0x2b4c51d8587021e 0xcee12a866308c6 0xcee19d85291c95) (w 0x20622c3c42b1131 0x93c70f45eb8992 0x8140a545ef815a 0x30620a5cae10e3a))) (q (q (w 0x185e22d829b047a 0x18d436b89f51169 0x2b6c3e08c3c8c33 0x1554212859f0cb6) (w 0x27cc6a18c3c8c4b 0x317c72f86250f1e 0x253c26284cb124e 0x12c42cc86350c32)) (q (w 0x18d448482ad0cfa 0x242231fc6ad0376 0x22d431a82b1141a 0x16bc49946518c6a) (w 0x22d22d7c4d10d3a 0x187c2d0465d8c6a 0xca42d782f105de 0xc6c471823d0536)))) (q (q (q (w 0x189420489270cba 0x317c72f84b9016e 0x18f46d180bb0ca2 0x2ec40dd85990c76) (w 0x18644a786ad0c7e 0x5c6c341bb8c6a 0x10264a78e5f10ba 0x18d430c861d129d)) (q (w 0x282400c8cfa8b5f 0x2d2447182a70b22 0xb8c23185a1189e 0x2ce458f851701da) (w 0x10242d7869710e2 0x27cc4e88b4f0276 0x1e443c7878d0ede 0x166431f8bb10376))) (q (q (w 0x18ec31e8da30176 0x1ab431a8619129e 0x172c2e680708377 0x22d42b886528813) (w 0x6ee31a81bb127a 0x15da2c8c6d10e95 0x142449845a18de6 0x27ac49245af9276)) (q (w 0x22643f383ad122e 0x1bc3e087351486 0x3b4465816b11c2 0x1f9436889e90b22) (w 0x18cc34a85af1262 0x252c026893b004a 0x2d1c33c406f8376 0x252c03789490d92)))))) (q (q (q (q (q (w 0x150c244406f8376 0x5ae23084bf15de 0x6ec2a1c9e3121d 0x11c445445af9566) (w 0x1bc2d782a70562 0x186621c89808b5f 0x22a40dd82b10a85 0xa2c21c85e88a87)) (q (w 0xd1c0ac8679006a 0xa2e4c0897b0d92 0x124a1a3c4cf145d 0x9241238a4306de) (w 0x2cb42b3847b0f82 0x2fd444f447b8a9e 0x27a4468456791ce 0x24741d385670c3f))) (q (q (w 0x1ecc45c45679282 0x1ddc626462591a2 0x239c312823d0f02 0x189425b889e8c4b) (w 0x150c05d8e070ace 0xc144a081bb12ae 0x6244bd45678b5e 0x10b445d46259302)) (q (w 0x6d2328c1bb0c7f 0x66465e85cd13ee 0x564329c26b00f6 0x159c328898112f6) (w 0x18cc03785af0a86 0x132c56789368acf 0x159c404841908b6 0x159e2a185af0376)))) (q (q (q (w 0x197601280c312ad 0x19460dd865112ad 0x19420bfc17f19d1 0x18cc32e85670b22) (w 0x116c23d45678376 0x22bc3f48381114a 0x185401286d10b22 0x2ec3f088b51176)) (q (w 0x16bc2a185670c66 0x2e5a2c8c8b10376 0x1642328c59113ee 0xea4224465d93ee) (w 0x6ac1728c2f0bd2 0x11ec06089388cd3 0xac450684191a56 0x254432885af0176))) (q (q (w 0x19a44748b151016 0x1bc2a185670b22 0x11ee32e81bb0c66 0x244414c8bd51125) (w 0x1fa433c8381118a 0x1f9436889e901da 0x150c31980251242 0x11ec2d781bb125a)) (q (w 0xa2c06b86528703 0xe0449589810d92 0x18cc2a1847b125a 0x1be2d7806f0376) (w 0x35e4ab8007121d 0xa2e48785711175 0x1be0dd806f009a 0x24e400b87af1ad9))))) (q (q (q (q (w 0x11cc05d86970a16 0x35c4a886150d2a 0x250c60f895681af 0x35e4a880d70c7e) (w 0x174c49c80c11175 0x14431f89571286 0x3b206bc0d7123e 0x2d9c07a8d690fea)) (q (w 0x21243d984cd04f6 0x24b449c88831016 0x243c4e984b11012 0x18fc4ab40f58d2a) (w 0x1f04521894b01ea 0x9944d987bb0eae 0x1bc4a880d70f86 0xabc31480c10176))) (q (q (w 0x2fb445040f59176 0x1dbc48f80c11272 0x3d446980d70f82 0x1c121c0c8bb1286) (w 0x30411e85c11012 0xe041ee8cd111d2 0x1eec4a880bb1176 0x243c07a88d301ae)) (q (w 0xcf401a40d78516 0xcfe16c80f5867e 0x1824306843707e5 0x5460a880108703) (w 0xa8c126846b0441 0x12ac0ab839687bb 0xe5e23084bf0dc2 0x2862070c0e10739)))) (q (q (q (w 0x5dc2658a8306a2 0xab414981b706ea 0x321c07041b7849a 0x3861568335036e) (w 0x15f20dbc37508b1 0x24e219ac24d1906 0x8cc339439d8856 0x11ee080867287e7)) (q (w 0x32022a1c73f1229 0xc7c3fb4567948a 0x20622c8c8db1b96 0xc5c4a445af899a) (w 0x2a8c5b38d43074e 0x2afc45c46098176 0x6ec05d8b67074e 0x163a30ac8bb1a86))) (q (q (w 0x1abc45d46298632 0x22c44d688aa8c7f 0x368458580ad056e 0x1a5c1718e5f1bce) (w 0x350c0dd80bb0796 0x22e415bc79b13e6 0x6ec05d863f0f9a 0x13fa1e5cb871176)) (q (w 0x9dc61680e718ae 0xd4475489bd0752 0x163c6ab84590892 0x1f34117809908d6) (w 0xf2c2a68d31056e 0x2e1c30a801701da 0x182419a89e7007a 0x22ec0dd87a1055a)))))))) (q (q (q (q (q (q (q (w 0xf741178098856f 0x22ec5b3801701da 0x5c12943cb8b92 0xf2c31f43dd992e) (w 0x17941ba82208797 0xf7455983cb0c66 0xcd42e482ad0f42 0x124c23b89108443)) (q (w 0x2b40f68b67074e 0xe7c1ba8e1f08f6 0x2acc3d085e30bca 0x1724156867d0962) (w 0x174c48943cb866a 0x1dbc23b81ad123a 0x7b43e689f30f9e 0x11e445c4609874e))) (q (q (w 0x18240568da105c6 0x163a304c3a71176 0x18742c846158892 0x179c45c839f0926) (w 0x3b4339837508a2 0x22ec304801708f6 0x1724156867d0962 0x22c21bac7cf1486)) (q (w 0x187456c8de70aaa 0x191430a83751a62 0x290c4f983cb0c66 0x8843e787cd0ede) (w 0xadc3d088bb066a 0x17ba110c2ad1566 0x1f3c0af8dbf0cce 0x2ac43bb8a430eda)))) (q (q (q (w 0x249449d88bb11c2 0x6dc500433596ce 0xcd412680e117ae 0x2a8c48b889903da) (w 0xadc33e84b10442 0x1e841ee82ad1566 0x6de2eb87cc81c3 0x24c2110c3150461)) (q (w 0x2b6215bc93b0aa2 0x38218ac61d1a3a 0x319c60240e18b5e 0x19ca0ddc1bb1a86) (w 0x17441c04335817e 0x15cc5394375802a 0x2aa1e5c521021a 0x4c4096872f07e2))) (q (q (w 0x397435244938202 0x1644660819c8b23 0x17141258704833b 0xfc45b883c28497) (w 0x2c0428043c38b9e 0x243a1adc10106b6 0x16be01288bb19a2 0x16c419a83cd0bcd)) (q (w 0x6ac43983890cf2 0xaa45518a150b92 0x3042d780251176 0x1c219ac0251176) (w 0x1fc24443cd9416 0x243a2d8c3910b5f 0x1b943b045c58ae2 0xe2c05885530932))))) (q (q (q (q (w 0x2a746b480cf18ba 0x290c49684191a4e 0x243c3e084c50ede 0x187414589430d2e) (w 0x228412c895707ba 0x23f450a82450962 0x202c424891f002e 0xcd447488bb0a0a)) (q (w 0x283448740b1804a 0x9445d80b10562 0xa2e36c871a8163 0xf5219ac0251061) (w 0x27cc6dd43d58b92 0xa6c2218ae48aa7 0x229414d88868887 0x6260cc81888baf))) (q (q (w 0x14520ccc021050a 0x25aa19cc6c10672 0xefa28ac8411006 0x192401a43bf8b56) (w 0x16ae36983391a32 0xfd419c864d1d09 0x115c2d543f58da6 0x17244a544578da6)) (q (w 0x247c551839c8b57 0xf0c6cb439d925a 0x35a41138b670202 0xe741c481350236) (w 0xe1c05682510b56 0x1dbc521847508ee 0x35c30e86970f82 0x1064496891f1286)))) (q (q (q (w 0x9ec1ee89571142 0x97a06bc8bb085a 0x250c06b88d30de2 0x131420c891f0962) (w 0x9ec1ee89571142 0x31c45d890f085a 0x31c50a88ba818f 0x35e39187a6818f)) (q (w 0x31e45d85c5018d 0xaac3c5422792aa 0x9ee2be83c484a3 0x219a08fc11f029d) (w 0x373472785550986 0xe76258886f1106 0x34ea1e1c3910909 0x32fa261c24d061a))) (q (q (w 0xe442b045ab84aa 0x15542a54561817e 0x40c02d454b8a9e 0x17be33685f48b8b) (w 0x213a2fac5531375 0x1826441887b13ee 0x185642782b110f5 0x21c2a5859b144d)) (q (w 0x185439c40878106 0x2854427459b90f6 0x131442f461590f6 0x212a30ac87b0c2a) (w 0x21fc304850b0046 0x18fe30a88670b36 0xba418f89b51095 0x18fc435801710b6)))))) (q (q (q (q (q (w 0x21fc304887b10c6 0x18fe30a88670b36 0x33c14d882f0f21 0x19f442584b1073a) (w 0x20c158863f00a2 0x1ab4427887b0102 0x219c2cd887f0c12 0x1e9442d40818c2a)) (q (w 0x21c3c783190aa6 0x1a04356886f073a 0x219c304859b10fe 0x215c51784b10c2a) (w 0x1b6c43d884f0102 0x20442b82a90cf2 0x217a040c84f10f6 0x20442989d3099a))) (q (q (w 0x9e2041c87b109e 0xbdc57d837f013e 0x216c2f18e0b049e 0x21dc319831f0b92) (w 0x33a455486af10ae 0x21c3c6831913a2 0x20c437839d0a96 0x214c4e982af0962)) (q (w 0x1a0430a88670102 0x213c43d859b10fe 0x1145c886090d5a 0x17c02180610082) (w 0x146c5be404180ba 0x11625b8ab68087 0x1762f186190c49 0x71c0e481a5196d)))) (q (q (q (w 0x1a4408405f86ba 0x1862e485e31ce2 0x16a034c7111255 0x77408480ff07ce) (w 0x186c464408183ca 0x30341e982788107 0x6ac67482a10ee2 0x91c63d4087849a)) (q (w 0x71e25b881281ff 0x93c37182190a7d 0x28c423841c985ee 0x205c0bd88248433) (w 0x155419a884886bb 0xac017849b0fb6 0x204c022881e8057 0xb401784cb1462))) (q (q (w 0x20d44248555104a 0x1092016c35d105a 0x144c6328a8d0cb6 0x1f3c3c686d7108a) (w 0xbc2598b8b1486 0x1161ae882d0aaa 0x1a6c2cf83ff0381 0x2a1c632825f084a)) (q (w 0xbc42283dd0a26 0x1e343dd80630faa 0x12cc32088490aaa 0x1dac1ae882d08a6) (w 0x1a8a031c0411052 0x18c39c89cd0532 0x12cc5c5877d0e86 0x1554017802d1052))))) (q (q (q (q (w 0xd7441688351092 0x28340228828805b 0xb440d82ad13ce 0xb641a88251092) (w 0x1fa44148bed1025 0x27a436888311036 0x209441a802d004a 0x15c440b402d8ed6)) (q (w 0x204a016c825005a 0x290441482c3096a 0x1441ae882d005a 0x20b40e3802a805f) (w 0x20d40168a4106ba 0x1b340eb402b805e 0xeac241896e805b 0x1d4454b858a805f))) (q (q (w 0x1161d582a512be 0x58a015c02b1081 0x18e0158217023a 0x371a08ec14f0955) (w 0x172412e4163981e 0xc3436682208383 0x2d2c47c41c7804a 0x9760a987b48443)) (q (w 0xa3a12fc537177d 0xdd20aac29302aa 0x2d0a147cbdd080e 0x3044544293855a) (w 0xcd602086fa8587 0x1bfa1aec041131d 0x10402343758082 0x1040158706808f)))) (q (q (q (w 0xac020870a86ff 0xac0208966873b 0x109601586e687ff 0x2e8a28dc02b0dd1) (w 0x1b922a5c0410056 0xac5b6458b8056 0x18260208bb88b37 0xbd6015804105e9)) (q (w 0x2a0230ac02b0dbd 0x10418046198056 0xac02080008603 0xac020801c8003) (w 0x86e015821a803b 0x186e01580410ea5 0x162601580410b11 0x14e015804100a5))) (q (q (w 0x157601580410ab9 0x3fa020c0410a29 0x15c4070402b8056 0x145640288c481ff) (w 0x1e3c3e683ad00c5 0x1e0438683270eee 0x223a031c45b1706 0x1c941ce46258996)) (q (w 0x153c01289348c7f 0x190649f89291712 0x1946080810f0a01 0x1c8455583e51989) (w 0x1dc2318cb903d2 0x124c02d4653802a 0xb6c5f183e91bf2 0x29fc4a94493821a))))))) (q (q (q (q (q (q (w 0x18d631a894c8cb7 0xb841bd81850ce5 0x1e4231836902b2 0x1c820c2c233021a) (w 0x5640ab8e270926 0x6160c2823308c6 0x8cc71e832f17c5 0x38520c2c10d030a)) (q (w 0x1c846088cb903ba 0x614086846307e2 0x9436e4369865e 0xac42d888a886f7) (w 0x5341b0846306f6 0xdec33a86dc86f7 0x38540fd872b06c2 0x32e4296852905f2))) (q (q (w 0x43427b83cb0a56 0x940c2814d065e 0x194c02a807e86f7 0x118c1bd835b0916) (w 0x13dc0c28015021a 0x23921bdc369065e 0x28dc3e08775050e 0xacc0e1819f12a6)) (q (w 0x28c25e86750052 0xd8406482990076 0x8ec337815b0e56 0x5403b84ef04aa) (w 0x34a417c8505030a 0x7ec1b480250a56 0x14a470a803f1c7a 0x13dc086837b14e6)))) (q (q (q (w 0x19042cf403f865e 0x28dc3e28597127e 0xb0a0e1cd2912a6 0x12bc25881c30996) (w 0xfc0ae81490076 0x29cc0b085050a56 0xcbc27b836906f6 0xf2c0868463004a)) (q (w 0x94201dc185002a 0x1bc31a403f8322 0x5863198ba10293 0x113a0c2c10f06b5) (w 0x6943d541c382ae 0xa1e3b483fe83f7 0xa2159c5cb16e1 0x183a161c03719a2))) (q (q (w 0xd862e4835b8c8a 0x13c21b4c071090d 0x2aac2c9437b80b2 0x240c2a789048797) (w 0xa1e14383de8927 0x10020aac25702a9 0x3b21efcae5172a 0xed41e044f1863e)) (q (w 0x10d421c81ee876b 0x2b5401083311d0a 0x1b0a0f7c9470d9a 0xf065128cb11d0a) (w 0x2274410872d11c9 0x24a422d86410d1e 0x1b0419b8025126a 0xf041fa83130f6a))))) (q (q (q (q (w 0xcc447c86cd1792 0x8145cf87b50d82 0x1a9c20a8ba90c5e 0xfd40f7894d0d52) (w 0x251c1898bc90782 0x1dc13541ef8d9a 0x93c600431380f6 0xfd617382328783)) (q (w 0x8656a81890041 0x31a047c325011d 0x1f0430e8ad913ee 0x5ec49041898ede) (w 0x24da0c4c18917ce 0x6264818189085a 0x3a630e80e915b1 0x24bc51680c716ce))) (q (q (w 0x274c2628921099a 0x278c0c488c71206 0xabe0c488c7055e 0x231c15787a1126d) (w 0x1afa0c4c8950312 0x2b8c33e42af8c66 0x62448984f78562 0x21cc3eb82c28313)) (q (w 0x2fbc1da8aee8587 0xe9c2b88902876b 0x62621684f70312 0x165227bc0c90959) (w 0x31c504859381c2 0x6260c488ae8c5f 0x33ea31ac63b07fd 0xa9c504832b023e)))) (q (q (q (w 0x72412e87e4823f 0x1b4402689e10dc6 0x2c0c11841c9855a 0x194e171825d8d4e) (w 0x33da32ec66d090d 0xa94334c2e50356 0x876186821c8cdb 0x15dc1d585830895)) (q (w 0x1a76666890a8cff 0x153c06380250311 0x24f4493854f8aaa 0xb0411d89b08aab) (w 0x27740b0423b8d0e 0x8ea0b0c9f118ae 0x1ab45b3854d174e 0x68628d81a08477))) (q (q (w 0xb06458854f1159 0xffa28dc123029d 0x315c0ed46878e52 0xb3e167898683b7) (w 0x6440bb80e10bdd 0x15f413b867308f6 0x5c15685c9059e 0x22a20bbc003004a)) (q (w 0x31c697806d01c2 0x1a542a68177004a 0x2d9c03682c082ef 0x387213bcd2f0d5a) (w 0xfcc1f8835b05e6 0x118c0ee8d2f0b92 0x2d9c2a68017060e 0x1694076447b8d5a)))))) (q (q (q (q (q (w 0x18cc29480608b4b 0x26418f822f0476 0x16941588a0d0586 0x21c43e687bb0e8e) (w 0x1a54041855305d2 0x118c697861d01da 0x1863568b6708f6 0x14a418f846f1021)) (q (w 0xfc44c380990a0a 0x1874030857d049a 0x118c69785c90ce6 0x1ab45b386950a9a) (w 0xb3a030c47b01da 0x302c1d742c3802e 0x19cc156801713e2 0xc241f480030b92))) (q (q (w 0x1a54161857d02ee 0xb0e2a6828516ce 0x3cc2228b070131 0x2a9c27f80791bb2) (w 0xfa43dd87470586 0xb8c18583090d32 0x1a04156861d02ee 0x2d9c00b80ed018e)) (q (w 0xaf20bbc54d050a 0xc7c117823b0c66 0x154c3e682e90b92 0xc063801701da) (w 0x8ee2a6828516ce 0x179215ec87304e9 0x8bc11d863302c2 0x1eec3a382bd0132)))) (q (q (q (w 0x1a5416785a51b76 0x154c3e680030b92 0x5c07681770106 0x153414280c716ce) (w 0x153414280c700c2 0x18606382770007 0x136426e4099804a 0x18742e082af040e)) (q (w 0xba40c480030aaa 0x1b4437180ed047e 0x20c2a6809916ce 0x187a030c06113d2) (w 0x266026894117ea 0x227c04c870f11cd 0xe9c48e83051256 0x13401287e913ca))) (q (q (w 0x100204cc6d1121a 0x37c01b41618942 0x172460940378562 0xe7c3ba80c10512) (w 0x1aec1e487cf126e 0x3b41298dab1496 0x37e473809912ae 0x22e41588a0d1219)) (q (w 0x2a8c1ea801e82ef 0x81e08482da803f 0xb9466b84f7129d 0x247404c89570712) (w 0x7211dc90d02ee 0x1f3c55684770716 0x763bb8a430eda 0x239c00e8a05113d))))) (q (q (q (q (w 0xe9c0ec89490476 0x22e42b882b11282 0x243448e818900d2 0x255c49581771b22) (w 0x7c2c940698132 0x33c06f401f802e 0x7c473889f1172 0x243448e894103b2)) (q (w 0x2a8c04c89571256 0x1a60bb8069002e 0x1a445c85711219 0x131410c894880d3) (w 0x1c034c90d00d2 0x26436a81ea8133 0xbf408f409980d2 0x157c35b4005800a))) (q (q (w 0x1bdc57240df88b6 0xc6c1a3411f8aa2 0x282421e8c4a82ef 0x1b4415381150b56) (w 0x281444b41158fca 0xe6c46f87cf1486 0x24144918061003e 0x940638473002e)) (q (w 0x7ae262821883b3 0x24120ecc90503b2 0x28bc3a7423b8432 0x8ec03088b113a6) (w 0x62422a847302e6 0x1ac502423b83b2 0x1ae44b806117b6 0xc0c400835119d1)))) (q (q (q (w 0x1f043b781ad015a 0x280c151846b0d2e 0x237c2588bdb049a 0x8ec2628a5f00d6) (w 0x11cc0ec8173120a 0x21b4464406b8c3a 0x8ec52f889700d6 0x2f6c23981d902e6)) (q (w 0x1ae49d861d120a 0x5ce3e689f30ba5 0xbdc1278ea91b41 0x10ac46d41ad92e6) (w 0xf740768b2715ca 0x31c2a8869508e6 0x222421588c483b3 0x1acc18c81d9035a))) (q (q (w 0xac45598b8702e6 0x11cc1ee81890aa2 0x6b603580c70d2a 0x3a4a074c51301d1) (w 0x76646d8ae50c3a 0x222c5938245036d 0x144c0ec845301d2 0x3b40458061170e)) (q (w 0x2a8c00b806d0b92 0xf74063806b035a 0x22f2074c69508e6 0x144c0308ae50ffe) (w 0x11cc2a987cd04c2 0x31c2b587c10ede 0x36fa0d6c06b01d2 0x6de26280c70432))))))))) (q (q (q (q (q (q (q (q (w 0x2a8c03685c90115 0x6b40db85510312 0x11cc07685530f9a 0x22e074806b018e) (w 0x238449280231131 0x5c0c480e90a26 0x1ac06384730116 0x1a540dd402382f6)) (q (w 0x6b6035851308e6 0x8cc084805f05b5 0x18cc2f183a5078e 0xcbc0b986af0cce) (w 0x17240e086790cfa 0x1a541ee82b1035a 0x6242a880e904c2 0x31c239808b002e))) (q (q (w 0x8e011817b00d6 0x19145ef84eb0695 0x179c12d817d0c66 0x17e2e485810bc6) (w 0x169400b81730311 0x1ac063802301c2 0x78c0da408b88e6 0x199c31985e50eca)) (q (w 0xea41d2808b0d5e 0x17242d2801700be 0x144c03081ad01c2 0x31c34a847307ba) (w 0x17e0f5802300d6 0x3dc0b885d909a1 0x22642eb84b9016e 0x238411e84550a26)))) (q (q (q (w 0x1a541ee80e11196 0x31c2398aa30312 0x8e035802300be 0x1f2202fc3db0055) (w 0x1ac34a83dd0a26 0x8c460408b88e6 0x1cd42f0888e81d3 0x235c035856b0f82)) (q (w 0x5c07680e90046 0x76c3c440e988e6 0xe0c09a86730afa 0x4d655185c9002e) (w 0x8c06380610805 0x11cc045801701da 0x2a8c09a818682e3 0x1bc11788d6826b))) (q (q (w 0x22c0748171026a 0x1a54239801701da 0x292045c023018e 0x25cc27840a580de) (w 0x1d5c27180f311ae 0x1acc18c85d30f76 0x11cc1ee851302e6 0x31c2a884550d2a)) (q (w 0x1dbc43e88c081d3 0x144c07484550f82 0x22c0c480230ba6 0x46407d402380d6) (w 0x2fb4460408b812a 0x241a04ac189111e 0xaa4559889b0096 0x144c51b404b8046))))) (q (q (q (q (w 0x1ac34a847307ba 0x62422a885081d3 0x1f043b784731546 0x2dc44740fb81d2) (w 0xa0c04a41199182 0x1f043b780fb03d6 0x1ac239804b01d2 0x11cc31487f68097)) (q (w 0x8c03580c70a26 0x6240c3861d00de 0x161403580c70aa2 0x292074c0230096) (w 0x31c1ee8513030e 0x11cc34a858500d6 0x2a942c740fb8046 0x3a407d818902e6))) (q (q (w 0x1a5423983dd0b0a 0x8c025806b018e 0x8c02582a31d36 0x32400e8bae8097) (w 0x144c6a383191402 0x18401180c707ba 0x11cc55181ed0312 0x1ac34a89250966)) (q (w 0x249425988991736 0x12c030806b0a26 0xc6422c8a00803b 0xa8c12686b308d6) (w 0x8c03080c707ba 0x12c2398695003a 0x5c049827481d3 0x11dc0af84511ace)))) (q (q (q (w 0xb8c1818a83015a 0x27cc56c869b0c22 0x3a43e787cd0ede 0xf7428980e116f6) (w 0x1ac063869508e6 0x24e00e804b0046 0x2a7c6748351010d 0x8c00e8093010f)) (q (w 0x1bc4e886b4803b 0x2c7441385c90f76 0x3b40d583190892 0xb940bb40938fea) (w 0x31c0d5809314d2 0x31c61885a48127 0xa9c267867c81d3 0x3ee01184730096))) (q (q (w 0x18cc30e800f061d 0x178a0afca55026b 0x57c01983a5026a 0x7c31781890192) (w 0x19f425883dd01f6 0xa9c07481b10366 0x7428980610126 0x11cc03580c70096)) (q (w 0x29200fc0230d2a 0x1a541ee801f0b92 0x144c063804b00c2 0x165200fc47300d6) (w 0x18400e80930656 0x144c06380230096 0x7e00f847300d6 0xce3e689f30629)))))) (q (q (q (q (q (w 0x1a541ee83191a8e 0x12c00f84731546 0x1a540194093818e 0xce2398aa3018e) (w 0xa9c504801905b5 0x15ac17180ed04aa 0x200cc5130d36 0x290c2138bed089a)) (q (w 0x643e087bb0ede 0x24942598033042e 0xa0434a83dd1196 0x2a8c0f68189018e) (w 0x7400f809308e6 0x8c035804b00c2 0x4f4211861a8003 0x1abc10b84e109c6))) (q (q (w 0x664e887570d66 0xf4200ec70f0001 0xf445484c50756 0x27dc000401f803a) (w 0x200fc01f0047 0x11cc0ff403393d2 0x1d5428a404b803e 0xe1c2208c03073e)) (q (w 0x290c2cb84750b3a 0x2f043e087c50ede 0x1a1422a806b0a26 0x2e1c03080250312) (w 0xcc0118473003e 0x12c00e80010c3a 0x214200ec0010da2 0x1ac2e987c10ede)))) (q (q (q (w 0x4012818908aa 0x74459401f803a 0x742c389248047 0x12c403580250312) (w 0x600f80011d2a 0x426289d30045 0x600e8907003e 0x200ec4cd1621)) (q (w 0x1b6c4fa88a9177a 0x159c3ee40018002 0x8e0008916803f 0x2962019c23d0429) (w 0x10b4473404b8e82 0x23641588a0c80d7 0x229403588d70002 0x24e36b87e880d7))) (q (q (w 0x9fa010c5c90041 0x78c01a40e98afa 0x8cc08782e1109a 0xda207dc03b0f12) (w 0x2f402d41358226 0x44c2428487072a 0x57e0008068827b 0x210c1d5846d095d)) (q (w 0x5ce0c4893482e3 0xc020bbc51b05b1 0x4d20bdc32106fe 0xd20c3c11313fa) (w 0xce437e8d190c9a 0xc40b241898da6 0x59619681bc8063 0xd41f183fb0b89))))) (q (q (q (q (w 0x2060f181dd0102 0x8a40ac843d0069 0x6b628d82e082b3 0x4d20dac255067e) (w 0x4f209ac1130786 0x12a09ec1130786 0xcdc366800d02ae 0x54c0918010801b)) (q (w 0xd9a025cb231bf2 0xaac0cb41b7828e 0xbdc127827d04f2 0x3746768cfe832f) (w 0x112461787ef017e 0x2fe2e481ab0ef2 0x1b345e48a230f79 0x6f65e4853e8377))) (q (q (w 0x2b820ecc2430849 0x1aac0edca3d03ba 0x67434f81da83db 0x7fe2e8886483b7) (w 0x2e0a10ac0ed11f1 0x1fc2454217847a 0x1636b80048433 0x8b20c0c31b0301)) (q (w 0x8ee00280690002 0xb7a04ac09511fd 0x90e2e785fd0206 0x172118cb570461) (w 0x22aa02ec5c90c86 0x8ec00280690002 0x40c089168477 0x8c034418180d2)))) (q (q (q (w 0x94e3f5823a8047 0x263212dc2551361 0x33ea130c23b0fea 0x1a6c1718b231bbe) (w 0x116c50580190f76 0xa0415a8925014a 0x31c345823b04aa 0x661538a090656)) (q (w 0x954505885501b5 0x187418b427588c2 0x24ec284801904ea 0x31c345823b056e) (w 0x2824130825302e6 0x140344019854e 0x6b459840058032 0x454002401982fa))) (q (q (w 0x154091810a800b 0x9546f684ee8217 0x14140f88a36822b 0xc6419e800b109a) (w 0x17342e5810f022a 0x94063803b120e 0x95411d84630ce6 0x30c03480610176)) (q (w 0x27bc11d8a07000a 0xa9c11d8a0d0476 0x1611d80050676 0x56416f866f1ce9) (w 0x32e42818cc503ba 0x59469a83ef0a52 0x30e231885508c6 0x3684252809f08cd))))))) (q (q (q (q (q (q (w 0x27e1278a0b05ee 0x232c44c86171249 0x1b6c6a741158ece 0x105c240836b0b1a) (w 0x11fc1b5858c82fb 0x10bc21c817d0a6e 0x2f46e3805b022a 0x2f664b81730632)) (q (w 0x3940bec4bf0b45 0xa6c37741ad8226 0x232c44c82b7047a 0x2ac06480e504be) (w 0x7742fe8605017a 0xfcc16f85bf0b92 0x44c04f83190466 0x333464b832f02ca))) (q (q (w 0x1ac19880c70186 0x1b6c6bf40bd800a 0x18440dc893b0992 0xd6c31981590862) (w 0xfb4168860f0c1a 0x30c0b98a0b0b9e 0x31c666806902ca 0x163408a41598662)) (q (w 0x19ec4f680e50992 0x16fc2e48351069a 0x325c0ac83f3017a 0x1ac666832f0662) (w 0x30c0b98319000a 0x67204fc113013e 0xd0c00540bd8d92 0x1c741474115868a)))) (q (q (q (w 0x6e449d415983ca 0x33d432285b903e3 0x31c4ce840f0c66 0xbec1a88cc5069e) (w 0x26ac03481650662 0x7942e881730c22 0x30c04f84a502b2 0x30c3cf81648187)) (q (w 0x27e04f885503ca 0x15c1c08ccd0a89 0x21542e8846302a2 0x27c1698a0b05aa) (w 0x5f452885468187 0x54625f8aef02d6 0x31c46582171249 0x5941988da102a2))) (q (q (w 0xc64002806b199a 0x40c6ef809b0592 0x282c08781730226 0x30c1e785c90b7e) (w 0x1ec204fc09f05a6 0x44c243848b0996 0x1222061c09f15f6 0xb6426482331056)) (q (w 0x44c6668cc50a8e 0x27c0618acb15f6 0x1054203860a82a3 0x15ea061c0c302a2) (w 0x93c119807f0e06 0xb820a8c0c3013e 0x30c0a88a0b0136 0xb82061c09f15f6))))) (q (q (q (q (w 0x8ca0a8ca0b021e 0x30c0a8866f152a 0x198a061c09f15f6 0x10d4426865105ae) (w 0xec1838cb9006a 0x163201dc1e303ba 0x5461dc843f0fca 0x122c26484cb0816)) (q (w 0xd4302803b0cba 0x16c0be81e30212 0x26c06181dd0206 0xf3c2e481131416) (w 0x5420b5c09f15f6 0x104420684890996 0xd40be816b0a6e 0x40c04d810900b6))) (q (q (w 0x282c01d81e303ba 0xf3c2e486050226 0x546061809f15f6 0x5ae08981ad0155) (w 0x232c44c823d0139 0x5ac04ec0ad08ce 0x282c002806b00f2 0xb8c1e785c90226)) (q (w 0xb6c098805b0a0a 0x2b84034868502a2 0x30c01d817303ba 0x19ea056c09f15f6) (w 0x1aa0b5c35906be 0x44c5058005013a 0x141417183cf0b92 0x1a4342815105b6)))) (q (q (q (w 0xec0b981dd15c2 0x276061809f15f6 0x2494465823d00c5 0x125a031c6851276) (w 0x18a0d6c45b0ef6 0x5cc04f806b12e6 0x31c0348003000a 0x35425886c700c7)) (q (w 0x274055817d0912 0x14dc02d8411015a 0x774282813115c2 0x44c50580c30076) (w 0x2bec1e785c90b7e 0x27604f815105b6 0x1254464823d0359 0x25cc031c0630a12))) (q (q (w 0x32407281570d8e 0x12c40a885bf00d6 0x1a141e785c9000a 0x2bec061803b02e6) (w 0x12fc0348003013e 0x18c03540ad8992 0x5cc34280050962 0x132425f80690006)) (q (w 0x396067862480c7 0x119c3f28063124a 0x44c03580ad0156 0x1450581510b7e) (w 0x30c01d83cf0b92 0x333425f809f15f6 0x10fc0ad800a80c7 0x163436d8d1a8157)))))) (q (q (q (q (q (w 0xee43f2816b0156 0x306c2058dc7076a 0x18c2428487027a 0x18140a882db013a) (w 0x1450583cf0b92 0xec0f181dd0226 0x18e04f8afb0186 0x18c1198ccd1055)) (q (w 0x7746668e98813b 0x44c04e848b0186 0x2a055c09f15f6 0xf9c1f6805b06a6) (w 0x27424580ab0c0e 0x1f942c682d703c6 0xec11980510146 0x2bec08980c303ba))) (q (q (w 0x14031866f013e 0xd41f68810813b 0x1fc02b812702b6 0x1442c680a3013a) (w 0x78c0028ccd0fca 0x19bc04f8afb0076 0x18c16b8233049e 0x16340ad409d8186)) (q (w 0xf9c41f805a8157 0x1982056c60712c6 0xddc1cb4131882a 0x16c41f813d8722) (w 0x27425f80ad0262 0x774031866f0466 0x1457d81130186 0x2b2c1004063813e)))) (q (q (q (w 0x13b41bd409d80aa 0x11841bb85ad094e 0x25dc5b5855b097e 0xfcc16e809d00b6) (w 0x4c42fd829d1c16 0x12fc031809f0bee 0xdf408e409d88c2 0x19bc1198d9f1316)) (q (w 0xbe40ee82d905ba 0x27c23084bf013a 0x8cc1bc8d9e815b 0xf9c70140c38cde) (w 0x47604d8a0b0b9e 0x282c0a8c24f00fd 0x2b402d817d02af 0x2ae41f9416b88c2))) (q (q (w 0x4740b581ad8466 0x27c056805b02fa 0x274230885500c6 0x20fc02b813c813b) (w 0x6b2056c461097e 0x215404e80ad0206 0x18c04f800508c2 0x27400280e2813b)) (q (w 0x192c0828676815b 0x2c322890681c7 0x38c082c58d02b6 0x14dc09580ad01c7) (w 0x27441f84870722 0x183401d8dc100aa 0x27c03181ad0b9e 0x10ec00540ad90aa))))) (q (q (q (q (w 0x11f409583f502b6 0x396072800e823b 0x2c322812b924a 0x31c34584b10c66) (w 0x163408e813302ce 0x282c1658dc100d6 0x2154306803b02e6 0x173c05680a30992)) (q (w 0x1404f8063035a 0x59c099400b813a 0x19241dd82e708fa 0x132c005831d0c96) (w 0x27430682cb015a 0x18c0d68a0b0b9e 0x2b2c245400b813e 0x6b400583790c06))) (q (q (w 0x2aa005c09f00c6 0x132c1dd80350c86 0xfd441f843b0992 0x18c0d68a0b013a) (w 0x10c42da40ab813e 0x1b6c2de40ad887a 0x120407180ad0472 0x78c30180ab0722)) (q (w 0x49c16e80fb0146 0x15c005812d025e 0x173c42a809d000a 0x2e04f8063035a) (w 0x1a8457081dd05b9 0xee01d898a80af 0x18c0d6800b02ad 0x167c49140ab813e)))) (q (q (q (w 0x1f4c5218597168a 0x4140ae86af0f9e 0x10ec1dd8643018e 0xf9c6e083f5073e) (w 0x27c282847d0a8e 0x28c50580630c66 0x27400180050b9e 0xec0b980690d0a)) (q (w 0x16a051c4cb0962 0x672056c3930186 0x1324051405780ae 0x2b4244848b00ae) (w 0x282c42a800b0156 0x2e04f8063035a 0x15e245812d00fd 0x26ac02b83930c61))) (q (q (w 0x17ec16e820b0e3a 0x6b4505824f0016 0x18c2005c063013e 0x89202bc055199a) (w 0x26641b380290cea 0x2c166809f0992 0x1fc24340a39416 0x15c02d82050146)) (q (w 0x21541c9839110ea 0x1fa02bca0b049e 0x2c02b848b0242 0x2c202bca0b049e) (w 0x1414001854718e6 0x2b2c0a8407f80d2 0x2c50582d700ae 0x6dc00940a3813e)))))))) (q (q (q (q (q (q (w 0x28c03f84f50db6 0x10544bb805b040a 0x27c30880571596 0xb5c04e80630c66) (w 0x15e0058a0b059a 0xde412784c90b5d 0xb5c2e780570c1a 0x1aba03fc00b1416)) (q (w 0x1a2c27280a38f0a 0x151c05e80c716ce 0x27403186330a0a 0x3cc03f821902e6) (w 0xf5c42a803b049e 0x15c306837907ce 0x2c50582d70b9e 0xec56585588077))) (q (q (w 0xb5c02b860d06f2 0x2c04f8a0b0b9e 0x31c345812a8077 0x1724319806b0962) (w 0x4243258173000a 0x197404e810f00c6 0xec005809b07e6 0x330c2a3405790aa)) (q (w 0x14f423c806880ff 0xb8c0638b6700fe 0xbe429b407f8a0a 0x192c16c805700fe) (w 0x40c08781090c02 0x2c01d823307e6 0x18c319809f10aa 0x1b6c2db400b813a)))) (q (q (q (w 0x51c0ac804b0992 0x118c59181230022 0x27c00581131bf2 0xf5c05184e88023) (w 0x31c00186850c66 0x18444b286668077 0x15c01d8bdc80af 0x1a140018285018e)) (q (w 0x114404e806300d2 0x3cc171804b02e6 0x44c6fc84631646 0x3334008809f0016) (w 0x12940928de88007 0x2e52e89ab12ee 0x90a008c44f095d 0x2164173403b8cde))) (q (q (w 0x12e33883b116ee 0xb440b283ed0c1d 0x26ac01d8233011a 0x164400185410016) (w 0x45202bc9770dae 0x1ae446540638c92 0x214002806b124a 0x19140b2407f818e)) (q (w 0x17ec16e806300fe 0x1b5c2c881251356 0x1fe001805712ee 0x5c32c83cb0095) (w 0x17ec2fc82330006 0x10f421d80108097 0x18c03f804b00f2 0x15c2fd82dd0452))))) (q (q (q (q (w 0x4944d580050ce2 0x464bb86d70b22 0x1dbc04a8a550519 0x1e42a186b30f9e) (w 0x1a2c5b3831900d6 0x140b28173018e 0xb7c2fd87e5002e 0x3114339845108da)) (q (w 0x49400b80110462 0x26ac4bb803b0a0a 0x1b5c2c880850016 0x22aa005ca5d0006) (w 0x1a40008011845a 0x22aa005c0030016 0x2c04c80010006 0x2640008003045a))) (q (q (w 0xbf412e40038016 0x26400b80030dae 0x2e008800100d2 0x28dc0b980e50929) (w 0x19f4258806b00da 0x1bc35787cd13e6 0x10b4034805100c2 0x27dc06380030176)) (q (w 0x2c15889ef000a 0x14072806a8023 0x5e25880030176 0x5c49384950a91) (w 0x1abc3e689f302e6 0x2ec034806100de 0x33745ba40178006 0x5cc30e88b10aa2)))) (q (q (q (w 0x31c0b4806f0b76 0x2ec0e482f7055a 0x44005824f0006 0x2c2f5808500d2) (w 0x146028800a8097 0x24c02bc0111151 0x7ac45440638016 0x17041a4406d8022)) (q (w 0x2c7c3e788c908b6 0x29435781b9092a 0x140b986d1018e 0xc03780110176) (w 0x14403480610096 0x2c02b87e900da 0x16c42828184800b 0x154052803d04da))) (q (q (w 0x3140638c4f00b2 0x132c002802508c6 0x2ec034806100ae 0x12c008800b0006) (w 0x16031806d00a2 0x1874034861114b9 0x15046f44005800a 0x2e00080690132)) (q (w 0x2e0058005122d 0xac456481f1018d 0x12fc03780c102e6 0x142d680030c3a) (w 0x2e00583d900d2 0x2e00580051165 0x1eda008c68703a5 0x1400186d10662)))))) (q (q (q (q (w 0x5e40fe403d8016 0x15e15889d68097 0x1b5c6f4814b14b9 0x5a031c0510562) (w 0x18c01e80c70182 0x1440058003142a 0x8b46f4815e8007 0x22cc02880030a82)) (q (w 0x16245464003800a 0x70c25540058f9e 0x9cc1e6400b894e 0xe8c0e189be802f) (w 0x223a01ec57d1636 0x940b94051896e 0x5cc012822680c7 0xc07686930d1a))) (q (q (w 0x1be2a9877680db 0x1f3c4fb8a4b018d 0xc07687db1486 0xb1403380fc80f3) (w 0x1d7c30c81750742 0x11743048bb50e2e 0x1d24144849708be 0x1f343ba8a4313e6)) (q (w 0xc7c35983c90f9e 0x9412c890f00d2 0x1fb4067807902e6 0xac45068051111e) (w 0x3b4122854f00da 0x1ac45480518006 0x2834368829280cf 0x166400180ed0fd2)))) (q (w 0x146035805100ce 0x19e40fd8029006d 0x241c45482a7091e 0x132c518402980a2) (w 0x14c0510052 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711131221),(1,2039995),(2,69787045954249633096477155650387222532),(3,139104932864201),(4,1720444883825287255),(5,7969961829224420917427),(6,631425892858780330892729966758),(7,38387896273764454123626518),(8,23576193511987594215571486),(9,981891931754954907),(11,8670929080880995778709),(12,65893467774016297712771223),(13,2162697),(14,136904298799287),(15,38388006945221697059070014),(16,140754603040999),(17,138555177091284),(18,2089179),(19,8818399453978650075290),(20,136903492640855),(21,1787965339641208836),(22,1148557008704020649),(23,8523409194030191943849),(24,767609870557975117709327999004),(25,11437233557519181668374),(26,13825851550),(29,71637525804301904147398813),(30,65289927318518904305131699),(31,102816485286051),(32,74956278805445373977673746),(33,12544348968460132958285),(34,1040449724912951465),(35,1842014031989407748),(36,1067480119575486633),(37,128654538793125),(38,17114800353),(39,199020128329802),(41,7748194942240696267017266055725086),(43,139104932790441),(45,13691617436),(46,1148557009912422631),(47,119989835609852520901795844),(48,1121519466879885407),(49,2089050),(50,1008898684031033397),(52,16913473660),(53,16711598134),(54,2039931),(55,188574633254965),(56,959373385405841557),(57,1040444775902650537),(58,1139541013356257449),(62,210015244607550),(64,8670884048183659610267),(65,1008923976355536948),(67,1121523313090666665),(68,1148518522038804630),(69,1270046982769172501),(71,1720444884831625263),(72,13020446739),(75,8377100688286760867958216534483026),(76,16711950460),(80,1117019715409453145),(83,69823804983961882663174342),(84,8634112161074939969691),(89,11363577186163292930067),(90,93091900048575593386844185),(95,1058472920454979753),(99,17047691390),(101,93696436745360302324047897),(102,103367843446410118131081241),(106,1008928926440472727),(107,215510923198503),(108,968380583385489559),(109,968380584794800279),(111,314473646274709935027407798322),(112,9372067502313390383272),(115,8265096219756802392200),(116,8670987645270283952290),(118,16711630906),(122,113262516986039),(123,2474696637213049435670816789774361),(127,9372067509460954325173),(128,14698569890),(129,873801142919995547),(133,631420149095897933972839309467),(135,986394983572717723),(136,1711436586065502285),(137,14295916706),(139,1720444883825025079),(140,109963243069461),(141,129208119845033),(143,314466089824223030092983885856),(148,123157987205278),(152,1067471873238515917),(154,8117540287063193460898),(155,7527100343922078220436),(156,12617969311018801291286),(157,1711436586065240109),(160,103366625961301253300936735),(161,945879886451073128450752921631),(164,15704514671),(167,119857237680279),(170,963871487609323683),(176,38386973832960382882734102),(177,954852191914614933),(178,13825990843),(180,8523418196279832281269),(182,990910129817329860),(184,69823805010983479823114390),(185,1785946),(187,65893467774016297914032279),(189,7748821341412801832588530250137604),(191,9408879919618994905257),(192,9298280527668557979831),(193,103915862737067),(195,8117540287063461896354),(196,17114652897),(199,71335294173751263377039523),(201,7859231810341714550933),(203,842272647664648340),(204,9445881520549240037602),(205,8523413693781192990903),(208,2435177404755278446596),(211,855784546461147305),(215,131405465510039),(218,65894058083342404176658583),(220,4686036005156035502171),(221,140204712976606),(222,1148557008704364759),(223,69823805024494279309467846),(224,1058472919515340958),(226,314474552895260648106686373943),(227,9408979016955490631861),(235,1153060608331391145),(236,14647012061241271402500),(237,626469599635634616806730596539),(240,1058459173606678686),(246,626469599672591155348932886715),(247,140204713115836),(250,114859537981652103437107245),(251,9445800440359764328632),(252,130870204740245898366631972),(255,1071986469458370723),(257,1153060605378625719),(259,58639912860837070832418975),(260,14056990994651775721527),(262,1711437685778243629),(266,1523770),(269,58487999441028388546135408434638692356),(270,1139537714083176617),(272,136351925583923),(275,2080894),(277,8781505959233624285350),(279,1720444884026351671),(281,13020651699),(293,1860053721816719395),(296,102816485286052),(300,16980582619),(301,1058472920119468215),(302,77380587561803036952789180),(306,3481963),(309,1008928926440472734),(311,5030339668697350862734867349069879),(312,614088083216772623535689056406),(317,959378883836551337),(319,8670987645269411512482),(323,32039412254177979615526942),(324,11437553315291882373142),(325,139103993340117),(330,1139539913106489500),(345,8523341629039725543619),(348,115759259409573960326201403),(351,4612172441275964235818),(352,1121519466880237663),(355,28412966877251568434323481),(370,1040442027123564713),(377,8671010170415783207082),(378,1751970081485447198),(383,7527113854721228750996),(392,131407411994782),(393,123160269340847),(404,309521885453314471244692078612),(410,1747438439814627332),(412,140754603065569),(427,1040455223477985475),(430,1769956437951479812),(432,1058472919918264490),(433,9445881487010645278889),(438,12986944728738130272281),(439,337809006997422084),(441,179227039744071),(442,1783467236833591300),(447,213860246470686),(454,123159531028569),(455,1459212463857246274),(460,93696436884974090198638617),(462,217708537167902),(470,12618009845614806229017),(471,954879131828789412),(475,11363577185613537116185),(478,1148546563276267675),(479,557140423189030485012162134215),(480,104466155479210),(482,959378882964111529),(484,314473645795049550914521645078),(489,127008827957397),(495,7748648066682860368017192259092535),(505,124258908389563),(507,123707541381178),(511,215509513912350),(514,13624737989),(516,1040456322788008085),(521,8523413676736950714534),(524,117661972283475),(525,69823768117495333209653455),(526,945892580172179104599559045199),(527,208915598884924),(528,17114800344),(532,1720444884831821886),(533,37782510941183411804086297),(534,16980582569),(537,1720444884831887439),(545,38386863026392951834222614),(548,13825990839),(549,1040455773703422110),(551,100067571908759),(555,17114685665),(562,7969952822025636094100),(566,14430134434),(568,1121523315238314166),(577,1040449725584162985),(582,8523368657784113799318),(585,1008926176720969815),(591,9372067508909453508776),(593,127007687352483),(594,1058449279075770522),(598,4685954933214507868182),(609,139100503318692),(617,614085967448978315448292016324),(618,1071983720075288739),(619,123710025162926),(627,12765709898993914953754),(631,70729171052474814881349786),(648,1148548761762881719),(668,16980467937),(669,14020088513048997175325),(671,140202699579566),(677,462800137686987720918924717836829974495236),(681,229256563482677),(683,102816485318825),(686,1783477685348655150),(688,8117540287063193477299),(691,14130777986340917829717),(696,136904298799273),(699,1040453574143418569),(702,13020602547),(709,216060678782980),(715,3514721),(717,1751946989861617668),(720,77077802691061421352493225),(723,6936816843473419116916579118497796),(724,140204712902839),(725,102816686727334),(729,15385134055458016354354),(739,14020097521898593099821),(745,208915598680155),(749,140754468823260),(751,140204444573911),(757,136904298897589),(762,2408773159171670371260025847982514219205959730),(778,213861655527428),(780,1751948089373245444),(784,12544200351321898524740),(785,1711437685778554957),(787,1139515171880190122),(789,16913375466),(790,71939757254703061325463722),(794,1765480880367058974),(799,162183199965214),(800,136354475982943),(805,140203773485214),(809,77380587561803036952789053),(813,1711506413509763132),(814,1022438076189417620),(819,115461086585174478713471070),(820,8523413686082866700457),(821,1945622115810689074),(822,1040455772226904233),(831,8523413695980551971017),(840,139104932790453),(846,139103993241800),(861,4685882870672667426838),(862,309521886043781438182997532722),(866,1067474620473893042),(869,130307833028780),(885,1071983718196175017),(889,77077802691065819533222057),(890,3547445),(896,1634873741522124850),(897,12080865429),(898,1860053722890649650),(900,11437233557519181594646),(902,1896082519909613618),(903,17114800311),(905,3449113),(908,3219739),(910,15906611389),(916,3219755),(918,2474696636306207506014454889766937),(921,3416373),(922,3449141),(923,1866199586675567109017255218135060),(924,16980582584),(927,4543789643959992398631254421553207),(930,130857387614403),(931,3383611),(932,3416379),(939,3383643),(940,8744747599968431874196),(941,3252549),(943,3187015),(945,3252551),(950,3416405),(951,3449173),(954,3449143),(956,8671010170416655884454),(959,3416411),(960,1878068121400131634),(961,136902620946486),(965,102816686710948),(969,1062978719843999914),(971,3449189),(973,3416427),(976,16980582581),(977,846779546430947482),(979,161634853437479),(980,309521886043763423784488026186),(988,1153061708111732919),(1004,1071985919098699949),(1006,1720444882751512638),(1007,1153061708312830135),(1009,1062978720179380399),(1012,140754200207561),(1013,136904298897591),(1017,1387139475112747028),(1018,127006143865001),(1019,4686036005156035461182),(1031,119860996145235),(1032,9298230999068712730826),(1040,136354475982937),(1057,8523413693780588830883),(1059,136904298913973),(1072,302086991847291570088711700505),(1084,1071983720075174051),(1207,8523409194030192017609),(1211,139104127639708),(1213,1148557009912447166),(1224,4686036004055584063548),(1233,140754468577483),(1241,1630370142700265514),(1243,1071985917487964323),(1248,1148549310846885972),(1249,1040455773166575782),(1251,1040449725718405270),(1252,139104932790455),(1254,16980582583),(1255,1720444883825336407),(1256,3383679),(1260,16980213949),(1261,104465887043734),(1266,140754200223945),(1268,17114800309),(1270,1153058408234655928),(1271,136903627808952),(1273,3416445),(1282,12617996332616766644249),(1286,136903493492920),(1287,855787295844245658),(1288,5192923285514625536350110685241369),(1292,140754200232117),(1293,15532708008047558549554),(1300,1071983720075288745),(1307,208915598884956),(1311,14094172729670101639255),(1313,3449175),(1316,1071985919434350793),(1317,14093884482798926389303),(1318,8523224525002509672598),(1319,1058472920119468213),(1323,1139511872942653588),(1329,1720444884026613847),(1331,16644759751),(1332,855784546461098150),(1341,2170460492251432449655246120476697),(1364,210015244607582),(1368,103366625961301253300871193),(1377,69826169618494),(1387,37782879880568485488246852),(1388,1711437685778645084),(1394,1720444882952609847),(1400,102266796671027),(1403,11437553315291949621286),(1405,1071985916682657955),(1406,14093884496542821703711),(1408,128657827389637),(1411,11585127268431583174682),(1412,8523251547150365376681),(1425,1058450378654703779),(1426,1071983720075436227),(1429,963886874127425559),(1435,38387453497865138430500917),(1437,572025879334207580),(1438,3121495),(1441,1144037462735388731),(1444,14093884496543492792351),(1449,1004406083547447455),(1453,103366625961301252495564825),(1458,140754468700347),(1473,4685914397519326462002),(1474,968387181864665239),(1475,123159665344601),(1479,628943363761993171978040287433),(1492,16644915299),(1495,12618144956902162472982),(1497,128654940856372),(1498,1711436584387567645),(1499,1630370142700265546),(1501,1153060607929000124),(1502,16711950537),(1507,104576584825608357357985818),(1511,990910129817362633),(1513,12215083159),(1516,1896082518835634211),(1526,12544222869319833788441),(1531,139100503318676),(1547,125731495252644226545369113),(1548,2474696634190365848155684715511833),(1552,1022421581300048022),(1556,1860118046267359326),(1559,1040435979809603753),(1562,14020088513048594522141),(1566,14020097521898660569173),(1570,846779546229661850),(1572,1153061708111470767),(1581,37783433354953788840624178),(1587,4686036005155968368732),(1588,2576168110282423801252574585610290),(1593,4686036005156035477596),(1594,1873567271356948535),(1599,1153022121666224288),(1600,14020097521898660520021),(1604,631419243434582421274960904354),(1609,71335294344902343740719266),(1615,100066162565269),(1619,1144045712696787135),(1623,633902376736029476273035395222),(1634,13691756731),(1637,6936804533563976655011),(1652,1040435979809628329),(1662,1040432131183288470),(1669,4612172441275964235802),(1671,9408879927317589729454),(1679,842270998262964375),(1695,70729097265500169176367258),(1713,14020660539480503435444),(1734,9371900854832117121108),(1743,8707921672961711890605),(1750,136354475966553),(1751,122608030015637),(1755,6936804533563976687785),(1757,208915598368821),(1763,106663500767381),(1768,136353804877913),(1782,8523251547150365376687),(1797,124258908332213),(1802,918838790138970266),(1835,15237492543925791449141),(1847,846776247090700436),(1853,131407344877727),(1856,112162871017627),(1876,14228349077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1b4415882ad093d 0xc5de87e9141a 0xa642a98c16806f 0x223c57888c1063e) (w 0x1324063806b0cf6 0x2643f586db0bd6 0xa401b8905009a 0x17d2014c00301da)) (q (w 0x2304447831f0536 0x1fac423806b15e2 0x1b400180ed0132 0xa44808461097e) (w 0x27b4158806480a3 0x230402880291202 0x1e0a028c00301da 0xa4480829907be))) (q (q (w 0x1a42a987cd0e7a 0x3b446080510dae 0xa448089ef0006 0x14415689ee80a3) (w 0x10840148901018e 0xdc0148901097e 0x13144e481808053 0x1a440038b42806f)) (q (w 0xc076802300ae 0xde01b8471098a 0x1c21687a11685 0x1772003c00301da) (w 0x199430c838f02de 0x2ac4144861d06e2 0x2e1c4488b2b0936 0x188c1ba83350eb6)))) (q (q (q (w 0x27cc3a48bb503ea 0x1f343cb87751486 0x18448a8a4b0f9e 0xc076831f048a) (w 0x43f88911018e 0x3fc6c640518052 0x1a400080510ae2 0xdc001806b000e)) (q (w 0x28fc53440078052 0x154c0d582e50f9a 0xc07688c31686 0xdc48880c700da) (w 0x1a4000801d122a 0x38200ec2a70e72 0x8a00ec01d010e 0xa4003801d139a))) (q (q (w 0x230c0378ab0800f 0x403089111122 0x765c3800301da 0x232a011c04d0581) (w 0x1cb42df8bb30332 0x230c46484b31112 0xc07688c50106 0x27a4368804d00da)) (q (w 0x221a01bc6ad0832 0x1cfc45686d11422 0x1742ed89170a0a 0x1ce415880370da2) (w 0x10644f4801d00d2 0x221a028c04d0d5a 0x29ea02bc8ad058e 0x244444889191382))))) (q (q (q (q (w 0xb8c1a6897b00ae 0x1ce4158805104ba 0x945c3801d00d2 0xc07686d1009a) (w 0xdc356841913d2 0x1ce41588022806f 0x106400e803700d2 0x27944f4804d0d5a)) (q (w 0x7600380290da2 0x1c00e870f00d5 0x1a44e6806a800f 0xa400388ff0002) (w 0x284450c88c0803b 0x96448084cf0926 0x1a404c89050dae 0x7401488ff0002))) (q (q (w 0x1cda011c007111e 0x230408c829b0ca6 0x2414283880f0dae 0x914034825902e6) (w 0x223c00180ed003a 0x23fc0008099071a 0x8c2ef80070052 0x26401185df038e)) (q (w 0x1c47f800100d2 0x1e84034401d8052 0xa400388ff0002 0x742168b428047) (w 0x23fc000809900d2 0x3b400380230052 0x6f40dd40018006 0x1e00089528007)))) (q (q (q (w 0x940038681044d 0x5cc3428952803b 0x81a00ec001003a 0x1540a740238466) (w 0x22da014c4ef03d2 0x42c00940378002 0x68c27783bd0152 0x9414b80370356)) (q (w 0x5da026c34104aa 0x29a2014c4ef0052 0xd0412a80250032 0xd040268029006e) (w 0x6d200cc255004a 0x943ef8caf0446 0x1dc03d834104aa 0xa436983128053))) (q (q (w 0xd040da82230a22 0xa600c802500f6 0x9540148c89128d 0xd040da81df043e) (w 0x400c802500f6 0x2a409180128053 0x87c0d982d905c2 0x1dc01482970112)) (q (w 0xd0412a80250032 0x6600089468027 0x2394494826f11f1 0x441040258002) (w 0x1360008dac8053 0x2932028c45b18b5 0x444e405581ba 0x17600088ce80af)))))) (q (q (q (q (q (w 0x24a2030c0011235 0x448540658002 0x1a600088e480cf 0x200a035c0011299) (w 0x449f406d8002 0x1de0008a6680df 0x358a03cc0011ba1 0x4269407b8002)) (q (w 0x20e00080a080ff 0x102042c0011751 0x413840418002 0x2260008220810f) (w 0x7ba046c0010cb5 0x432040938002 0x2b942a987cc8003 0x26634686b2812b))) (q (q (w 0x210a04dc50302e5 0x14f45e7409d8b9a 0x2060f28080813f 0x4da050c5c905e5) (w 0x17243bc40a38556 0x2a638e81f6814b 0xce2055c4610835 0x95c02a40ad8da6)) (q (w 0x2c619981a680ab 0x3a05dc05905fd 0x10bc1df400f8d16 0x30633f8b8e817b) (w 0x12061c6850f51 0x7434d40058d06 0x118c0b940c58d2a 0x3762348172818f)))) (q (q (q (w 0x5ca070c10102e5 0xfc40b940e387d2 0x3b61f0817281cb 0x5ca079c57f02e5) (w 0x14840b940fb87de 0x3fe291817281fb 0x5ca080c52502e5 0x15b40b941058a4e)) (q (w 0x42e2b781728213 0x5ca08ac57302e5 0x14bc0b941198b06 0x4861f28172823b) (w 0x5ca091c52b02e5 0x4340b9412589f2 0x41e0838172821b 0x5ca093c4f302e5))) (q (q (w 0x14b40b9412b8a62 0x4be2948172825b 0x5ca099c3eb02e5 0x13f40b9410f821e) (w 0x4f627d8172826f 0x2aa0a3c50102e5 0x12f401e40ab8aea 0x52e25a842a807b)) (q (w 0x53e2e681b10825 0x51a0a8c61300d5 0x31a20abc13d1b5e 0x4744ec41598112) (w 0xd20adc6a70d4a 0x12a079c11901e6 0x3aa4025c7a3188a 0x57e1eb813c82bb))))) (q (q (q (q (w 0x8f410a801300d1 0x59e08781468027 0x4f2008c2110021 0xa6c02b416b81c2) (w 0x3fc082805a82df 0x37b45c2829081ff 0x5ae080816a820b 0x1ac00380011675)) (q (w 0x5de083814682e7 0x3ec085c10b0279 0x5f607d860682f3 0x6063b183730939) (w 0x620c2c38f0bb9 0x4c44ec41998006 0x2bf41fc82868263 0x170c1eb89d11022))) (q (q (w 0x1eec319863d0c76 0x1a5c6398c5b0186 0x116c2f68007003a 0x34402040c38abe) (w 0x78405040d181a6 0x69423640d3806a 0x15d41d980a5094e 0x1a40b7805c833b)) (q (w 0x146028806482df 0x3e426f858b0e19 0x14e09f83ff00a6 0x3e630380e300b5) (w 0x5f62e4864502f9 0x23c5a486350d5d 0x69e31e8634834b 0x59401a8cc50045)))) (q (q (q (w 0x181c07d80e501c6 0x8e3f185c903fe 0x38520d6c31f057d 0x7746cf8165024e) (w 0x4f40a980d2824f 0x5f40718c93028e 0x173c08782de81a7 0x1e4c09340e38cde)) (q (w 0x154c63a40e381c6 0x54e2e68878824f 0x6c607285cf0c0d 0x18cc0a480230031) (w 0xd40868a0e8047 0xbdc0be87e302ca 0x195c11183c082fb 0x142c35e41b3994e))) (q (q (w 0x6de0248036836b 0x1c62be8ccb00e1 0x3a020ddc0fb0279 0x82c09e81371346) (w 0xaca0dec6a50d52 0x1fd403441c38722 0x854386823d006e 0x5244e78b370f9e)) (q (w 0x8520e3c5ed044e 0x1bca0acc06902b2 0x7262bb8d0f0c9e 0x1aaa0a0c1450281) (w 0xa040b7830d036e 0x5560d18154828b 0x620d1c4610226 0x4cc085417f82fe))))))) (q (q (q (q (q (q (w 0x51c58081368217 0x6de20486728267 0x4ca0bfc17f006d 0x10140a341338e06) (w 0x4cc24341478916 0x70a099c4bd02da 0x33c02b416d81ca 0x190c514803683a7)) (q (w 0x76612081d883bf 0x1292066c0cd00ad 0x25dc07c4107820e 0x78634683f681f3) (w 0xeac37584d7005d 0x7ae06e896e83d3 0x19422980790199 0x172433440cd80c2))) (q (q (w 0x67424180a683df 0x6401b83ab0b92 0x2cc2c5419d8982 0x43408a813683e3) (w 0x172426a846c822b 0x7de5f6805683eb 0x1dfc23b808b178d 0x7ee50280568117)) (q (w 0x22e22a876d0115 0x2f4c6e380bb1a7d 0x7fe38085f283fb 0x1b2c4ec81570eb1) (w 0x31c0ad8bbb0416 0x1b6429a8b650516 0x33f41e9865c82af 0x57a0adc5610cda)))) (q (q (q (w 0x57e554804f0a9a 0x1a920cec19d00cd 0x14d436c8bbb0262 0x2c94119413188c2) (w 0x2040e181028403 0x44c100862705b6 0x2bec0ed82950076 0x30201dc2fd03da)) (q (w 0x19c00c80818b92 0x27c01e83c48207 0x5b6063816c83b7 0x17fc11981650c4d) (w 0xa540bb80e501f6 0x38a0bbc2fd0d56 0x16c0ee8237031e 0xbf4095811d12ee))) (q (q (w 0xa5408380e081c7 0x38c083c2fd02ee 0x15f46db80f881c7 0x1d410e81b10256) (w 0x1d6155830d0b92 0x93c3c5815d14ad 0x43401a40f9861a 0x26a086c1bb026e)) (q (w 0x7045e980d901ca 0x37404e85c902e2 0x4dc32380f2826f 0x58c051407580ea) (w 0x274043812b023a 0x41a051c0dd043a 0x11840db41078246 0x11542838096823b))))) (q (q (q (q (w 0x69438c808a812f 0x22e34585071692 0x4ae15281ef00cd 0x11b40fa80550621) (w 0x27c0c9801680ab 0x5e2618bf70d3a 0x620aec04500cd 0x4642254163817e)) (q (w 0x4de2e481370756 0x32010c6cd0041 0xa942d480030356 0x183420389d88007) (w 0xa4461083650306 0x176c06a814d0152 0x10f43dc8c490c96 0xa9419b85a90d82))) (q (q (w 0x4a41b1400d8d9a 0x39ec32a823518fe 0x1b0421e8003001a 0xe2d486cd066e) (w 0xd74057818d04d1 0x30a4524400d8b16 0x15445f680670ed6 0x4dc03340a98d16)) (q (w 0x89c03780570152 0x64081805d00c2 0x852054c03702c6 0x3245e9844305be) (w 0x271c1d5800b13b2 0x72c03384bd013e 0x2aa43e6879b1366 0x89c344806f0aa2)))) (q (q (q (w 0x2e02b806908c2 0x2c091813300cd 0x89c0a4806b00ba 0x2e00c84610152) (w 0x19c04fc0450031 0x1c4c077400b8016 0x39c02780390f3a 0x3245e9809b07ae)) (q (w 0xe602683ab010e 0x2bda043c32d0c4d 0x286c10a87f30342 0x21c04887350eea) (w 0x88c33785cb0f9e 0x112c554820f0dd6 0xe42a680f30232 0x15c23680b710c2))) (q (q (w 0x1bc036809d0756 0x8f403082270d12 0x1740b7801900d2 0x1ac0058067010a) (w 0x664033809f0152 0x42406e81bc8017 0x56201cc6d90202 0x2f4c22781af004e)) (q (w 0x153426b85750af2 0xbc0f4848d08aa 0x19c26083ab0072 0x1ac34480850292) (w 0x640058199044e 0x4c2013c01902ba 0x2c01380610976 0x75a005c00b033a)))))) (q (q (q (q (q (w 0x2c00c80278db2 0x11dc0758af68073 0x8543b78775023e 0x67c3578e0b0f9e) (w 0x154422a863308da 0x270c02b804d0d16 0x19c03a8a49013a 0x172410e80690a0a)) (q (w 0xe40378227017e 0x184005830d0126 0x76c34e40758032 0x5e0058075002e) (w 0x1534282836d0435 0x28c0e781cd043a 0x1e6c2cb84551366 0x1f3c3e687d30e1a))) (q (q (w 0x1140348089022e 0x15c035868900da 0x19c07c8215009a 0x1bc113814900c2) (w 0x21418680930072 0x6400582ab002e 0x19c02281da802f 0x2e00c80170016)) (q (w 0x1fcc13381f30021 0x1bd40a0831f0272 0x19ac60c81ff0eee 0x1e405b84530f02) (w 0x15c067823d00c2 0x562008c68900ca 0x14d422d855f16ca 0x524344801102ae)))) (q (q (q (w 0x14e40a8806b010a 0x17436c800b00ca 0x9c0b78189044e 0x37c0b5401180d2) (w 0xea42f48437087a 0x52453483190892 0x7bc17285bf0b9a 0x78411f80670cda)) (q (w 0xa9410181ab042a 0x62402e82270022 0x2c03286d9004e 0x85404580e28023) (w 0x1ddc52187cf1496 0x184000806f00ca 0x1840fd800b170e 0x1a4005800100ca))) (q (q (w 0x5e0088021044e 0xc6418f803b0429 0x19400786bb0c66 0x58410a400f8016) (w 0x3c0918107028a 0x1940148057019e 0x89c00b806f0016 0x19c03480110042)) (q (w 0x1bc0e984ac801f 0x3dc02b401780c2 0x174283868f047a 0x5c1138063005a) (w 0x1bc032806108a6 0x17200bc0690016 0x8740a281750e12 0x2d6c22f812306de))))) (q (q (q (q (w 0x15c0678ab1075a 0x1bc032806d0052 0x13c2f9800b0002 0x1f343ba8a430f36) (w 0x52434489cf0f9e 0x1a4037800b00ca 0x5440358085002e 0x9200bc011001e)) (q (w 0x116c34782fd0052 0x5c11380630126 0x194007806b010a 0x3e00580110002) (w 0x7441b740178256 0x13c2f980290792 0x1e6c04883190192 0x17342e58a6919fa))) (q (q (w 0x273c33682e50f9a 0x1ac04280670292 0x854346801702a2 0xc0d587f5044e) (w 0x1b4008806f001e 0xdc00c800b00ca 0x7aa005c01d0007 0x2e4194400f8212)) (q (w 0x4600582f10a3a 0xda009c23f0025 0xc0034017808a 0x4ec088835c803b) (w 0x175405940218016 0x114c11e87810c2a 0x3c3fa806500d2 0x4446408215066a)))) (q (q (q (w 0x1ccc2a98c350276 0x1c30e806d13e6 0xffa012c0030016 0x1a457e8433011e) (w 0x85400787f500ca 0x30d46dd8c810042 0x2c003861d00da 0x395c03540218006)) (q (w 0x19b410a81ef0b7e 0x192013c7f5054a 0x16fc042819d0186 0x9c034823d036a) (w 0x1c30e84550a16 0x2c0018067006e 0xffc2ea81f08053 0x8f40a1808f0e1a))) (q (q (w 0x114c219802700d2 0x1b4014800f00ca 0x1f0439a87bb0e7a 0x19c01287cd0042) (w 0x18402e800b006e 0x4c3824021844e 0x82009c00b010a 0x9c3dd40218312)) (q (w 0x16ac032807b08a6 0x19c0d5804503de 0xa64030805d006e 0x86001802102de) (w 0x19b402285c902e5 0x152a012c003044e 0x2dc1db841d031a 0x23c0088057009a)))))))) (q (q (q (q (q (q (q (w 0x94034823d1692 0x19c02e806d006e 0x27443e087350ede 0x1a5c3e285970f76) (w 0x84030806f0a26 0x2c11380070c3a 0x7dc03140118006 0x1dbc02e8011004f)) (q (w 0x1bc28986970f82 0x1c30e802100c2 0xda008c0030016 0x440b78513004a) (w 0x1c010806f00ce 0x1dbc013800300c2 0x1bc28986970f82 0x1874030805d0042))) (q (q (w 0x64001800b000e 0x98c30c8780800f 0x46005818b0baa 0x118405583ab014d) (w 0x3640f28d1e8043 0x8cc26b80350952 0x1e02012c3570236 0xdd41ed84db03b2)) (q (w 0x28dc2e385f10a1a 0x18744f9879b0a76 0x2c34c40278016 0xb600585f28053) (w 0x26ca01cc0030c55 0x2c162403b8016 0x13e00586b2809b 0x1ac203ac00b09c1)))) (q (q (q (w 0x2c35740798016 0x21e0058afc80f7 0x10a2045c00b0e19 0x2c09d40918016) (w 0x26e0058bd88127 0x107a04fc00b176d 0x2c33340a38016 0x2a600585b2814f)) (q (w 0x28da057c00b0495 0xc04640b38016 0x2de0058432811b 0x14205cc00b038d) (w 0xc06140518016 0xe0018172817f 0x6d2029c00b00a5 0x2c04740c38016))) (q (q (w 0xdfc19280788017 0x78c115407985ea 0x23e0d48647065a 0x28605080e507e5) (w 0x1534243850518cd 0x1ac0a480d9193e 0x11404e84bd0b96 0x30404089c70aee)) (q (w 0x118400c803700ce 0x206113801d000e 0x1a418c82e5185d 0x7417480951322) (w 0x17fc36281668193 0x18b4089802302da 0x2fa011c6330b92 0x35600e861d0a12))))) (q (q (q (q (w 0x1ec05383190045 0x8e0b68233009e 0xc4407d89b702cd 0x14140868b5304d6) (w 0x27cc0148ad905c6 0x5b411980230f9a 0x172404780d5018e 0x194000822700de)) (q (w 0x1fd4034801d0c3a 0x440c240238032 0x24c02383350eba 0x11743cb89f3011a) (w 0x1428b85190f9a 0x21400189cf0172 0x1a411e802300d6 0x187406482150fea))) (q (q (w 0x19400c803700ce 0x1c23980810002 0x1bc02e801d00da 0xeb402b4001844e) (w 0x18c03781df00d2 0x116c00980650b92 0x19c00c81c900ca 0x1f043dd8a43006e)) (q (w 0x17400e80070ba6 0xe000806300de 0x92002c13f00e9 0x1c05584bb08c2) (w 0xd40f180a08023 0x31c07e811502f2 0x21c0d340138b92 0xc645c1402394c6)))) (q (q (q (w 0x1942df80fd047e 0xb940ad82151612 0x1fd415280450cda 0xe640294025898e) (w 0x1f34109863b1a16 0x25418f87c10e7a 0x36ec2a981ad024e 0x16a022c23d0c3a)) (q (w 0x1ea02dc12d025e 0x6041ce40758ace 0xc8c04c408181a2 0x5e401a408d8ad2) (w 0x5d40d0408f822a 0xcc384845f0076 0x1dd4045879b0152 0x25611e87cf0f9a))) (q (q (w 0x2d4018849101e1 0x1c4c39a87750116 0x1be438f879d0036 0x1ec043807902be) (w 0x2140678095016e 0x4c032806b0292 0x8f400780c701fa 0x166402b8045042a)) (q (w 0x174033802500d2 0x1c00082270032 0x3e036801d006e 0x6340e581f90f8d) (w 0xd74316809305de 0x187402780230632 0x170c04040138abe 0x290c045809b0196)))))) (q (q (q (q (q (w 0x80400987cf0eea 0x18cc31e863b0cbe 0x172411e806d003a 0x35a009c55f08b6) (w 0x22c0198709001a 0x298c3e787350eea 0x116c287850d0026 0x4403280bf019e)) (q (w 0x85411e861d0b92 0x1a42cc8057008a 0x6402e8067004a 0xdc0038001044e) (w 0x36007806d003a 0x1ec032854d005d 0x21401387cd14c6 0x3c006806b0292))) (q (q (w 0x1b400e8067006e 0x64000822700ba 0x640c480028003 0xcdc61740018002) (w 0x94033400d85ca 0x5bc02e8007006e 0x89c00c80030002 0x600180190312)) (q (w 0xe28e82ed0189 0x1e00084c70269 0x3e00082a102a9 0x172402c812f01a5) (w 0x6441d74011818e 0x82009c00101c2 0x11b40df401b898e 0x105a010c3ab013a)))) (q (q (q (w 0x3b41ca8447025e 0x41268073078a 0x5fc0004023806e 0x54c1d280e8804b) (w 0x42e486430bc6 0x415081ee804f 0x36c3228744805f 0x1540cd89db020a)) (q (w 0x42e4829f029e 0x182c00781e68063 0xf14322805907c6 0x12412680730162) (w 0x934018400f8002 0x72404140318002 0xf400040338002 0x1034205807e807b))) (q (q (w 0x102423283c4808b 0x120c25e803d0182 0x9ea01ec0010756 0x4024816d0022) (w 0x39bc00a80708023 0xa428282e3000e 0x1f62003c00115b2 0x200ac64501f6)) (q (w 0xaac00040298542 0x1660c8800080ab 0x202ec1950001 0x93c000407385ee) (w 0x1ee13c800080f3 0x203fcce90001 0x155c00040818176 0x2561e280008127))))) (q (q (q (q (w 0x2024c0490001 0x5a400040838106 0x26e2be80008133 0x2050c2510001) (w 0x128c00040a78782 0xfe01f80008153 0x2055c1970001 0x293c00040b1830e)) (q (w 0x2e613f8000816b 0x2038c0710001 0x12c00040bb82fa 0x2fe0d980008097) (w 0x2060c11d0001 0x31c339400183fa 0x31c0a340c580f2 0x13a02dc08100b6))) (q (q (w 0x2aa027c565064e 0x78c05340818126 0x43c02d4093865a 0x31406080a90b96) (w 0x2e202dc46100f2 0x29e2e48079007e 0xa601481a304b5 0x70c09e80bd0089)) (q (w 0x12040908417070a 0x26409780b100e2 0x15401f80950102 0x116063807900e6) (w 0x2c8c092836102c9 0x1cc07081e5094a 0x25429980b080e3 0x59201fc079007e)))) (q (q (q (w 0x23c36280ff002a 0x24c03c80710176 0x83419a40158b92 0xe00e806d0006) (w 0x99416c81cb0059 0x30f43fb87c30632 0x7403c80610a26 0x271c2e5800080e3)) (q (w 0x2d402d80c50152 0x124022400188c2 0x174c59e83ac808b 0x1bc02b8049803a) (w 0x16e032806900c6 0x142c22a800509cd 0x187400e4005803a 0x1f3c043817a8103))) (q (q (w 0x21e00e806d0f82 0xa24066863f0f4d 0x21c3ba8a430116 0x15c067863d0c76) (w 0x21e032806108a6 0xdcc3af80430005 0x22c4f981390932 0x1f3c3e6876f1486)) (q (w 0x20c2298087045e 0x854008808900c2 0x4dc0328057019e 0x6400e802f00d2) (w 0x30f459e8bae8007 0x54022806f00c2 0x20402b80cf0006 0xbc09b806500d2))))))) (q (q (q (q (q (w 0xe1138019003a 0x4600c80f500fd 0x3a001c00300cd 0x1a007c0190062) (w 0x1f7403787cd13e6 0x15c02a80810092 0x6c01e4007803a 0x89c2e4800700ca)) (q (w 0x1e00c80690006 0x5600e82090ba5 0x1a418f800700cd 0x1e10a8227001e) (w 0x752007c12b0031 0x1ca4583804d05d6 0x13c04881a700a6 0x2c1178ae5015e))) (q (q (w 0x22418f8015038a 0x27443a3800f00d2 0x142c64087c10f76 0x854003806108aa) (w 0xc11380810bda 0x192003c06d003a 0xc6403080a5003e 0x1fc0d580290022)) (q (w 0x2e00c801d0102 0x3e00c80a7000d 0x84032855f1409 0x1cc04b805700de) (w 0x2c03480790b92 0x32043e08a430f76 0x1c00e80190102 0x89c001800f00c2)))) (q (q (q (w 0x9c033400380ce 0x15a003c0190006 0x18c22b806f0296 0xc3218a4900ca) (w 0x1840338019003a 0x1ac001c037000e 0x6401c8022800f 0x62005c0670006)) (q (w 0xb2007c067002e 0x1f0c04582650576 0x23403e817b0f82 0x19422982b9016e) (w 0x1c04082270292 0x3c001801d00da 0x854042800b00c2 0x116c15c400b8006))) (q (q (w 0x89c0a480650012 0xc00e8007010a 0x2400b80668013 0x2600c82150016) (w 0x6400487f5006d 0x19c01e80368013 0x147c03280610b32 0x7443c386190b36)) (q (w 0xec1768047066a 0x1e6c1fe80a3041a 0xae43fb8ac313e6 0x52408b831f0f9a) (w 0x2140048069044e 0x1b404080070032 0xda005c003003a 0x1cc0048001008a))))) (q (q (q (q (w 0x600c800b042a 0x42c1d280bf0bc5 0x12c07f810f0b96 0x4c050805d00b2) (w 0xc02a807300f2 0x1c403780670032 0x89c0a480850002 0x1c005821500e6)) (q (w 0x601b80030102 0xae43fb84db1585 0x89c0a48117063e 0x214000800900d2) (w 0xc040801d000e 0x131c01f80368017 0x52400081b900de 0x2040058215044e))) (q (q (w 0x2e0338003003a 0x21404f805f0185 0xe7464087c304ca 0x142c3fb83250aca) (w 0x18403a856300d2 0x400481490016 0x74003806d044e 0x18c000c0030102)) (q (w 0x342d0805a8013 0x401b8067015a 0x12005c6330032 0x1ea002c55d0b4e) (w 0x1afc363835106aa 0x1bcc257809b1b8e 0x54c03b84830e8a 0x3600c8001006e)))) (q (q (q (w 0x18428580830c41 0x3e00e80090032 0x34401580050081 0x91c124800f0716) (w 0x1a4006806500a2 0x290c3ab8067004a 0x2cc3e087bb0ede 0x2c03084550a16)) (q (w 0x21431986370c72 0x20400e800900da 0xe00180070002 0xacc13283d7013d) (w 0x2b5c06c87c3070e 0x115428584af0166 0x193c030853f006a 0x72404e80330c9a))) (q (q (w 0xeac01b8483001a 0x7400c80070006 0xe03380010012 0x15c024818900dd) (w 0xc012806900ca 0x19c00480190002 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h52 h56 h58 h59 h64 h76 h96 h114 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u50 Z2648 50) 52) 56)
  have u60 := (R u56 (R u52 (R u50 Z2658 50) 52) 56)
  have u36 := (R u56 (R u52 (R u50 Z2659 50) 52) 56)
  have u20 := (R u56 (R u52 (R u50 Z2660 50) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476082 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3930,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1093 70),(R u6 Z1921 6),Z2739⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4012,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1322,Z2158,(R u57 Z3106 57)⟩,⟨⟨Z610,(R Z4103 u36 36),Z610,Z610⟩,Z1513,(R Z2327 u125 125),Z3376⟩,⟨(R u65 Z834 65),(R u65 Z1682 65),Z2420,Z3735⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3950,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1150 71),(R u7 Z1971 7),(R u56 Z2768 56)⟩,⟨⟨(R u65 Z405 65),(R Z4031 u76 76),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1403,Z2201,Z3200⟩,⟨⟨(R u70 Z664 70),Z4123,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1549,Z2356,Z3472⟩,⟨(R (R Z921 u20 20) u51 51),(R (R Z1769 u36 36) u51 51),(R Z2460 u64 64),Z3823⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3973 u60 60),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1225 57),Z2011,Z2821⟩,⟨⟨Z466,(R Z4051 u36 36),Z466,Z466⟩,Z1451,Z2254,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4145,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1573,Z2376,Z3578⟩,⟨(R Z999 u116 116),Z1827,(R u57 (R u50 Z2493 50) 57),Z3876⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3992 u36 36),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1269,(R u121 Z2093 121),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z522 u76 76),(R Z4071 u51 51),(R Z522 u76 76),(R Z522 u76 76)⟩,(R Z1480 u125 125),Z2297,Z3318⟩,⟨Z752,(R u96 Z1634 96),Z2395,Z3644⟩,⟨Z1043,Z1880,Z2639,(R Z3905 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1102 70),(R u70 Z1941 70),(R Z2748 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4016 u76 76),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1348 u59 59),(R Z2167 u122 122),(R u57 Z3116 57)⟩,⟨⟨Z618,(R Z4108 u36 36),Z618,Z618⟩,(R u96 Z1518 96),Z2332,Z3384⟩,⟨Z845,Z1698,Z2425,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3957,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1156 71),(R u7 Z1978 7),Z2788⟩,⟨⟨(R u65 Z412 65),(R (R Z4036 u20 20) u36 36),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1410,(R Z2219 u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z673 70),(R Z4129 u60 60),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1555 u32 32),Z2360,Z3519⟩,⟨Z931,Z1778,Z2464,Z3835⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3977,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1232 57),Z2042,Z2846⟩,⟨⟨Z474,Z4055,Z474,Z474⟩,Z1457,Z2261,Z3291⟩,⟨⟨(R u71 Z717 71),(R Z4156 u51 51),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1579,Z2380,Z3591⟩,⟨(R Z1003 u116 116),Z1840,(R u121 Z2525 121),Z3880⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3996,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1293 u58 58),(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨Z533,Z4076,Z533,Z533⟩,Z1488,Z2302,Z3325⟩,⟨(R u96 Z775 96),(R u96 Z1638 96),Z2401,Z3663⟩,⟨(R Z1053 u69 69),Z1886,(R (R Z2645 u116 116) u123 123),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1124 7),(R u70 Z1949 70),Z2753⟩,⟨⟨Z368,(R Z4021 u76 76),Z368,Z368⟩,(R Z1371 u123 123),Z2171,(R u57 Z3123 57)⟩,⟨⟨(R Z627 u69 69),Z4113,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1523 96),Z2340,Z3427⟩,⟨Z873,Z1721,Z2431,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3961,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1190,(R u71 Z1994 71),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z425,(R Z4040 u20 20),Z425,Z425⟩,(R u96 Z1419 96),Z2223,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),(R Z4134 u51 51),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1564 96),Z2365,Z3563⟩,⟨Z939,Z1786,Z2473,Z3841⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3982 u20 20),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 Z1251 121),Z2064,(R Z2853 u120 120)⟩,⟨⟨Z490,Z4061,Z490,Z490⟩,Z1465,(R Z2272 u76 76),(R u96 Z3297 96)⟩,⟨⟨(R u71 Z726 71),Z4161,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1617 96),Z2385,Z3606⟩,⟨Z1022,(R Z1849 u116 116),(R u121 Z2532 121),Z3884⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4000,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1301,(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨Z552,Z4081,Z552,Z552⟩,Z1500,Z2309,Z3333⟩,⟨(R u1 Z798 1),(R u1 Z1655 1),Z2411,Z3713⟩,⟨(R u6 Z1063 6),Z1895,Z2721,Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3946 u20 20),Z35,Z35⟩,(R u71 Z1139 71),Z1958,Z2761⟩,⟨⟨(R u65 Z396 65),(R (R Z4026 u51 51) u76 76),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1375,(R Z2194 u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4118,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1534,Z2345,Z3443⟩,⟨(R Z895 u114 114),(R Z1743 u114 114),Z2435,Z3801⟩⟩,⟨⟨⟨Z141,(R Z3967 u51 51),Z141,Z141⟩,(R Z1212 u120 120),(R u71 Z2002 71),(R u56 Z2810 56)⟩,⟨⟨Z440,(R Z4046 u20 20),Z440,Z440⟩,Z1433,Z2236,Z3245⟩,⟨⟨(R u7 Z695 7),Z4139,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1569 96),Z2369,Z3570⟩,⟨Z978,Z1796,Z2485,Z3868⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3986,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1258 121),(R u57 Z2074 57),(R Z2857 u120 120)⟩,⟨⟨Z513,Z4066,Z513,Z513⟩,(R Z1476 u125 125),Z2278,(R u96 Z3306 96)⟩,⟨(R u71 Z732 71),(R u96 Z1625 96),Z2390,Z3632⟩,⟨Z1035,Z1860,(R u50 Z2548 50),Z3898⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4006,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1318 u122 122),(R Z2141 u58 58),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z599,(R Z4087 u60 60),Z599,Z599⟩,(R u96 Z1509 96),Z2320,Z3351⟩,⟨(R u65 Z824 65),(R u65 Z1673 65),Z2415,Z3719⟩,⟨Z1079,Z1905,Z2729,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3933 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1095 70),(R u70 Z1935 70),Z2742⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4013,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1344 u59 59),Z2161,(R u57 Z3110 57)⟩,⟨⟨Z612,(R Z4104 u36 36),Z612,Z612⟩,Z1514,(R Z2328 u125 125),Z3378⟩,⟨(R u65 Z835 65),(R u65 Z1685 65),Z2421,Z3737⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3951,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1152 71),(R u7 Z1974 7),(R u50 Z2770 50)⟩,⟨⟨(R u65 Z408 65),(R Z4032 u20 20),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1405,Z2203,Z3204⟩,⟨⟨(R u70 Z667 70),Z4124,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1550,Z2357,Z3500⟩,⟨Z926,Z1774,(R Z2461 u64 64),Z3829⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3974 u60 60),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1226 57),(R u56 Z2019 56),Z2843⟩,⟨⟨(R Z468 u76 76),Z4052,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1453,Z2255,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z704 7),Z4146,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1575,Z2377,Z3579⟩,⟨(R Z1000 u116 116),Z1829,(R u57 (R u50 Z2496 50) 57),Z3877⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3993,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1274,(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨(R Z524 u76 76),Z4072,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1481,Z2299,Z3319⟩,⟨(R Z760 u32 32),(R u96 Z1635 96),Z2396,Z3645⟩,⟨Z1045,Z1881,(R (R Z2641 u116 116) u123 123),(R Z3906 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1103 70),(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4017 u76 76),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1353,(R Z2168 u122 122),(R u57 Z3117 57)⟩,⟨⟨Z619,(R (R Z4110 u36 36) u60 60),Z619,Z619⟩,(R u96 Z1519 96),Z2335,Z3385⟩,⟨(R u50 Z854 50),(R u50 Z1701 50),Z2427,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1158,(R u71 Z1988 71),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z417,(R Z4037 u20 20),Z417,Z417⟩,(R u96 Z1412 96),(R Z2220 u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4130,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1561 96),Z2361,Z3524⟩,⟨Z933,Z1780,Z2466,Z3837⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3979 u76 76),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1234 57),(R Z2060 u120 120),Z2847⟩,⟨⟨Z480,(R Z4057 u51 51),Z480,Z480⟩,Z1459,Z2263,Z3293⟩,⟨⟨(R u71 Z720 71),(R Z4157 u51 51),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1586,Z2381,Z3593⟩,⟨Z1004,Z1843,(R u121 Z2528 121),Z3881⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3997,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1294 u58 58),(R u121 Z2104 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z539,(R Z4078 u36 36),Z539,Z539⟩,Z1490,Z2304,Z3327⟩,⟨(R Z787 u76 76),(R u96 Z1639 96),Z2404,Z3707⟩,⟨(R Z1054 u69 69),Z1889,(R Z2646 u123 123),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3943 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1126 7),(R u70 Z1950 70),(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨(R u1 Z370 1),(R Z4022 u76 76),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1372 u123 123),(R Z2191 u59 59),(R u57 Z3124 57)⟩,⟨⟨(R Z628 u69 69),Z4114,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1525,Z2341,Z3434⟩,⟨Z876,Z1724,Z2432,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3962,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u96 Z1191 96),(R u71 Z1997 71),Z2806⟩,⟨⟨Z431,(R (R Z4042 u20 20) u51 51),Z431,Z431⟩,(R Z1425 u76 76),Z2224,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z682,Z4135,Z682,Z682⟩,(R u96 Z1565 96),Z2366,Z3564⟩,⟨Z942,Z1789,Z2482,Z3854⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3983,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1252 121),(R u57 Z2067 57),(R Z2854 u120 120)⟩,⟨⟨Z493,Z4062,Z493,Z493⟩,Z1466,(R Z2274 u76 76),(R u96 Z3300 96)⟩,⟨⟨(R u71 Z727 71),(R Z4165 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1619 96),Z2387,Z3610⟩,⟨(R Z1025 u5 5),(R Z1850 u116 116),(R Z2537 u114 114),Z3885⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4003 u51 51),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1303,Z2117,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z580,Z4082,Z580,Z580⟩,(R Z1502 u32 32),Z2311,Z3337⟩,⟨(R u1 Z802 1),(R u1 Z1656 1),Z2412,Z3715⟩,⟨(R u6 Z1065 6),(R Z1900 u69 69),Z2722,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3947,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1142 71),(R u7 Z1965 7),Z2762⟩,⟨⟨(R u65 Z399 65),(R Z4027 u76 76),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1378,(R Z2195 u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u6 Z644 6),(R Z4120 u60 60),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1545,Z2346,Z3445⟩,⟨(R Z896 u114 114),(R Z1744 u114 114),Z2446,Z3803⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3968 u51 51),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1216,(R u71 Z2003 71),(R u56 Z2814 56)⟩,⟨⟨Z453,(R Z4047 u20 20),Z453,Z453⟩,Z1439,Z2250,Z3246⟩,⟨⟨(R u7 Z697 7),(R Z4141 u51 51),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1570 96),Z2371,Z3572⟩,⟨Z980,Z1797,Z2486,Z3873⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3987,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1260 121),(R u57 Z2076 57),(R u56 Z2862 56)⟩,⟨⟨Z516,Z4067,Z516,Z516⟩,(R Z1477 u125 125),Z2281,(R u96 Z3309 96)⟩,⟨Z735,(R u96 Z1626 96),Z2392,Z3635⟩,⟨Z1037,Z1869,(R u50 Z2551 50),Z3901⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4009 u60 60),(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1319 u122 122),(R Z2143 u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z601 u5 5),Z4088,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1510 96),(R Z2323 u125 125),Z3372⟩,⟨(R u65 Z828 65),(R u65 Z1676 65),Z2416,Z3722⟩,⟨(R u70 Z1086 70),(R u6 Z1912 6),Z2730,(R Z3927 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3934 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1099 70),(R u70 Z1938 70),Z2745⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4014,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1345 u59 59),(R Z2164 u122 122),(R u57 Z3111 57)⟩,⟨⟨Z613,(R Z4105 u36 36),Z613,Z613⟩,Z1516,Z2329,Z3380⟩,⟨(R u65 Z837 65),Z1687,Z2422,Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3955 u36 36),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1153 71),(R u7 Z1976 7),(R u50 Z2771 50)⟩,⟨⟨(R u65 Z409 65),(R Z4033 u20 20),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u96 Z1406 96),Z2214,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z668 70),(R Z4126 u51 51),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1552,Z2358,Z3501⟩,⟨Z928,Z1775,Z2462,Z3830⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3975,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1229 57),(R u56 Z2025 56),Z2844⟩,⟨⟨(R Z469 u76 76),Z4053,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1454,Z2257,(R Z3262 u123 123)⟩,⟨⟨(R u7 Z706 7),(R Z4153 u51 51),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1576,Z2378,Z3581⟩,⟨(R Z1001 u116 116),Z1832,(R u57 (R u50 Z2497 50) 57),Z3878⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3994,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1291 u58 58),(R u121 Z2098 121),(R u57 Z2926 57)⟩,⟨⟨(R Z525 u76 76),(R Z4074 u60 60),(R Z525 u76 76),(R Z525 u76 76)⟩,Z1486,Z2300,Z3320⟩,⟨(R Z763 u32 32),(R u96 Z1636 96),Z2398,Z3651⟩,⟨Z1048,Z1883,(R (R Z2642 u116 116) u123 123),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1105,(R u70 Z1946 70),(R Z2751 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4018 u76 76),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1365,(R Z2169 u122 122),(R u57 Z3118 57)⟩,⟨⟨Z622,(R Z4111 u36 36),Z622,Z622⟩,(R u96 Z1520 96),Z2337,Z3386⟩,⟨(R u50 Z863 50),(R u50 Z1710 50),Z2429,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3959,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1163,(R u71 Z1991 71),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z421,(R Z4038 u20 20),Z421,Z421⟩,(R u96 Z1414 96),(R Z2221 u123 123),Z3211⟩,⟨⟨(R u70 Z676 70),Z4131,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1562 96),Z2362,Z3534⟩,⟨Z935,Z1783,Z2467,Z3839⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3980 u76 76),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1246 121),(R Z2061 u120 120),Z2849⟩,⟨⟨Z481,Z4058,Z481,Z481⟩,Z1460,Z2266,(R u96 Z3294 96)⟩,⟨⟨(R u71 Z721 71),(R Z4159 u60 60),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1614 96),Z2382,Z3596⟩,⟨Z1013,(R Z1846 u116 116),(R u121 Z2529 121),Z3882⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3998,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1296,(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨Z550,Z4079,Z550,Z550⟩,Z1491,Z2306,Z3328⟩,⟨Z792,(R u1 Z1647 1),Z2409,Z3708⟩,⟨(R Z1056 u69 69),Z1890,Z2700,(R Z3915 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3944 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1127 7),(R u70 Z1951 70),(R u56 Z2755 56)⟩,⟨⟨(R u1 Z373 1),(R Z4023 u76 76),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1373 u123 123),Z2192,Z3158⟩,⟨⟨Z633,Z4115,Z633,Z633⟩,Z1526,Z2342,Z3439⟩,⟨Z882,Z1730,Z2433,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3963,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u96 Z1194 96),(R u71 Z1999 71),(R u56 Z2808 56)⟩,⟨⟨Z433,(R Z4043 u20 20),Z433,Z433⟩,Z1428,Z2227,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z691 7),(R Z4137 u60 60),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1566 96),Z2367,Z3566⟩,⟨Z945,Z1794,Z2483,Z3861⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3984,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1255 121),(R u57 Z2070 57),(R Z2855 u120 120)⟩,⟨⟨Z495,Z4063,Z495,Z495⟩,Z1468,(R Z2275 u76 76),Z3302⟩,⟨⟨(R u71 Z729 71),(R Z4166 u60 60),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1620 96),Z2388,Z3613⟩,⟨(R Z1027 u5 5),(R Z1851 u116 116),(R u52 (R u50 Z2545 50) 52),Z3895⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4004 u51 51),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1312,(R Z2138 u58 58),Z3097⟩,⟨⟨Z590,(R Z4084 u51 51),Z590,Z590⟩,(R Z1505 u32 32),Z2315,Z3339⟩,⟨(R u1 Z804 1),(R u1 Z1659 1),Z2413,Z3716⟩,⟨(R u6 Z1067 6),(R Z1901 u69 69),Z2725,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3948,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1146 71),(R u7 Z1967 7),(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨(R u65 Z402 65),(R (R Z4029 u60 60) u76 76),(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R (R Z1400 u20 20) u32 32) u60 60),(R Z2196 u59 59),(R Z3183 u58 58)⟩,⟨⟨(R u6 Z647 6),Z4121,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1546,Z2348,Z3446⟩,⟨(R Z897 u114 114),(R Z1745 u114 114),(R Z2456 u64 64),Z3805⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3969,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u57 Z1220 57),(R u71 Z2004 71),(R u56 Z2815 56)⟩,⟨⟨Z454,Z4048,Z454,Z454⟩,Z1442,Z2251,Z3247⟩,⟨⟨(R u7 Z700 7),Z4142,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1571,Z2372,Z3574⟩,⟨Z983,Z1798,Z2487,Z3874⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3988,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 Z1261 121),(R u57 Z2078 57),(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z519,Z4068,Z519,Z519⟩,(R Z1478 u125 125),Z2287,(R Z3311 u120 120)⟩,⟨Z739,(R u96 Z1628 96),Z2393,Z3641⟩,⟨Z1039,(R Z1874 u5 5),(R (R u50 Z2566 50) u58 58),Z3902⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4010 u60 60),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1320 u122 122),Z2154,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4089,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1511 96),(R Z2325 u125 125),Z3373⟩,⟨(R u65 Z830 65),(R u65 Z1679 65),Z2418,Z3724⟩,⟨(R u70 Z1089 70),(R u6 Z1914 6),Z2733,(R Z3928 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3935,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1100 70),(R u70 Z1940 70),(R Z2747 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z4015 u20 20) u76 76),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1346 u59 59),(R Z2166 u122 122),(R u57 Z3112 57)⟩,⟨⟨Z616,(R (R Z4107 u36 36) u51 51),Z616,Z616⟩,Z1517,Z2330,Z3382⟩,⟨Z840,Z1693,Z2424,Z3749⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3956 u36 36),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1155 71),(R u7 Z1977 7),Z2787⟩,⟨⟨(R u65 Z411 65),(R Z4034 u20 20),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u96 Z1408 96),(R Z2217 u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4127,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1553,Z2359,Z3505⟩,⟨Z929,Z1777,Z2463,Z3833⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3976,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1231 57),Z2038,Z2845⟩,⟨⟨(R Z473 u76 76),Z4054,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1455,Z2260,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z714 71),(R (R Z4155 u51 51) u60 60),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1578,Z2379,Z3589⟩,⟨(R Z1002 u116 116),Z1834,(R u57 Z2505 57),Z3879⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3995,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1292 u58 58),(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨Z528,Z4075,Z528,Z528⟩,Z1487,Z2301,Z3321⟩,⟨(R u96 Z768 96),(R u96 Z1637 96),Z2399,Z3661⟩,⟨(R Z1051 u69 69),Z1884,(R (R Z2644 u116 116) u123 123),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3940,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1110,(R u70 Z1947 70),(R Z2752 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z4020 u36 36) u76 76),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1370 u123 123),Z2170,(R u57 Z3122 57)⟩,⟨⟨Z625,(R Z4112 u36 36),Z625,Z625⟩,(R u96 Z1522 96),Z2339,Z3390⟩,⟨Z872,(R Z1715 u36 36),Z2430,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3960,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1184 u20 20) u32 32),(R u71 Z1993 71),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z424,(R Z4039 u20 20),Z424,Z424⟩,Z1416,(R Z2222 u123 123),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4132,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1563 96),Z2363,Z3547⟩,⟨Z937,Z1784,Z2468,Z3840⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3981 u20 20),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 Z1249 121),(R Z2062 u120 120),Z2850⟩,⟨⟨Z484,(R Z4060 u60 60),Z484,Z484⟩,Z1462,(R Z2271 u76 76),Z3296⟩,⟨⟨(R u71 Z723 71),Z4160,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1616 96),Z2383,Z3602⟩,⟨Z1019,(R Z1848 u116 116),(R u121 Z2531 121),Z3883⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3999,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1298,(R u121 Z2107 121),(R u121 Z2943 121)⟩,⟨⟨Z551,Z4080,Z551,Z551⟩,Z1499,Z2307,Z3331⟩,⟨(R u1 Z795 1),(R u1 Z1653 1),Z2410,Z3710⟩,⟨Z1057,Z1892,Z2712,(R Z3916 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3945 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1130 7),Z1952,(R u50 Z2758 50)⟩,⟨⟨(R u1 Z379 1),(R Z4024 u76 76),(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1374 u123 123),(R Z2193 u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u6 Z635 6),(R Z4117 u51 51),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1532,Z2343,Z3441⟩,⟨(R Z894 u114 114),(R Z1742 u114 114),Z2434,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3964,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u96 Z1200 96),(R u71 Z2000 71),(R u56 Z2809 56)⟩,⟨⟨Z437,(R (R Z4045 u20 20) u60 60),Z437,Z437⟩,Z1430,Z2230,(R Z3237 u59 59)⟩,⟨⟨(R u7 Z694 7),Z4138,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1567 96),Z2368,Z3569⟩,⟨Z947,Z1795,Z2484,Z3866⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3985,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1257 121),(R u57 Z2072 57),(R Z2856 u120 120)⟩,⟨⟨Z512,(R Z4065 u36 36),Z512,Z512⟩,Z1471,Z2276,(R u96 Z3303 96)⟩,⟨⟨(R u71 Z730 71),Z4167,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1622 96),Z2389,Z3620⟩,⟨Z1032,Z1852,(R u50 Z2547 50),Z3897⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4005,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1317 u122 122),(R Z2140 u58 58),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z596,Z4085,Z596,Z596⟩,(R u96 Z1508 96),Z2317,Z3341⟩,⟨(R u65 Z821 65),(R u65 Z1670 65),Z2414,Z3718⟩,⟨(R u6 Z1077 6),(R Z1902 u69 69),Z2727,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3949,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1148 71),(R u7 Z1968 7),(R u56 Z2767 56)⟩,⟨⟨(R u65 Z403 65),(R Z4030 u76 76),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u96 Z1402 96),Z2198,Z3198⟩,⟨⟨(R u70 Z661 70),Z4122,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1547,Z2351,Z3469⟩,⟨Z898,Z1746,(R Z2458 u64 64),Z3806⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3970,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u57 Z1223 57),Z2005,Z2820⟩,⟨⟨Z457,Z4049,Z457,Z457⟩,Z1450,Z2252,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z701 7),(R Z4144 u60 60),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1572,Z2374,Z3575⟩,⟨Z985,Z1826,Z2488,Z3875⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3991 u36 36),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1263,(R u57 Z2080 57),(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨(R Z521 u76 76),Z4069,(R Z521 u76 76),(R Z521 u76 76)⟩,(R Z1479 u125 125),Z2289,Z3317⟩,⟨Z746,(R u96 Z1629 96),Z2394,Z3642⟩,⟨Z1041,(R Z1875 u5 5),Z2633,(R Z3904 u76 76)⟩⟩,⟨⟨⟨Z315,Z4011,Z315,Z315⟩,(R Z1321 u122 122),Z2156,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z609,(R Z4102 u36 36),Z609,Z609⟩,Z1512,(R Z2326 u125 125),Z3375⟩,⟨(R u65 Z832 65),(R u65 Z1681 65),Z2419,Z3733⟩,⟨(R u70 Z1091 70),(R u6 Z1918 6),Z2736,Z3929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
