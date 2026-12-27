import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2438390 : Store4 := (node (node (node (node (node (lf 286739) (lf 68723570860085) (lf 13355938164155175485482) (lf 1917034)) (node (lf 837756402579759250) (lf 5704851525) (lf 2072795) (lf 837756402579759250)) (node (lf 1384489) (lf 14027448523) (lf 3211569) (lf 1384489)) (node (lf 3691421747) (lf 12839352759550854397980) (lf 3539325) (lf 3691421747))) (node (node (lf 148439304618014) (lf 69823216705583) (lf 1135039063399416012) (lf 139654083887216)) (node (lf 10805829787) (lf 127007083520195) (lf 210015244632158) (lf 10805829787)) (node (lf 102815948431523) (lf 114912791199944) (lf 3350935) (lf 102815948431523)) (node (lf 101167217803412) (lf 140202699612375) (lf 138549740404776) (lf 101167217803412))) (node (node (lf 46732801187861) (lf 9371806279240076607646) (lf 132507192058063) (lf 46732801187861)) (node (lf 93469629776035) (lf 128107132035269) (lf 3162371) (lf 93469629776035)) (node (lf 15906218149) (lf 121510330671253) (lf 3457381) (lf 15906218149)) (node (lf 66524279136297) (lf 195720318058532) (lf 128655075131446) (lf 66524279136297))) (node (node (lf 14429905047) (lf 1153025970829394080) (lf 8892402629997261095088) (lf 14429905047)) (node (lf 56627600613411) (lf 7315497029) (lf 3260685) (lf 56627600613411)) (node (lf 12819226791) (lf 5839167561) (lf 3391859) (lf 12819226791)) (node (lf 136901614280873) (lf 136904835915945) (lf 131954818023496) (lf 136901614280873)))) (node (node (node (lf 1597603) (lf 68723570810909) (lf 68727060930667) (lf 2080894)) (node (lf 6241361941) (lf 117111478853827) (lf 2089147) (lf 6241361941)) (node (lf 10920724719606218129416) (lf 13893198023) (lf 3391797) (lf 10920724719606218129416)) (node (lf 3959873587) (lf 139103053717709) (lf 3441023) (lf 3959873587))) (node (node (lf 13825851550) (lf 11732412989545260630046) (lf 1957999) (lf 13825851550)) (node (lf 12819095707) (lf 127008023044291) (lf 17249067231) (lf 12819095707)) (node (lf 1053944579064422562) (lf 6107619411) (lf 3211591) (lf 1053944579064422562)) (node (lf 11437260579666835947542) (lf 1004422578034032798) (lf 116560312827956) (lf 11437260579666835947542))) (node (node (lf 117110136283283) (lf 17248542909) (lf 131407411994799) (lf 117110136283283)) (node (lf 3020234789) (lf 1044945627757707400) (lf 3227907) (lf 3020234789)) (node (lf 4228259887) (lf 14295793812) (lf 3424615) (lf 4228259887)) (node (lf 12416639157) (lf 1612345298024710182) (lf 139650191573046) (lf 12416639157))) (node (node (lf 10134659209) (lf 4765294659) (lf 811091) (lf 10134659209)) (node (lf 100616656707747) (lf 15906480331) (lf 3211535) (lf 100616656707747)) (node (lf 1450033) (lf 1794139) (lf 3375481) (lf 1450033)) (node (lf 2039993) (lf 132506789159081) (lf 131955623329876) (lf 2039993)))) (node (node (node (lf 13490266249) (lf 12685058221) (lf 8389533805) (lf 138553901154406)) (node (lf 10805813397) (lf 116561655931074) (lf 2072701) (lf 10805813397)) (node (lf 6789194545579406164104) (lf 16040714439) (lf 3359031) (lf 6789194545579406164104)) (node (lf 31339638579237) (lf 1135028616360984732) (lf 102265856147496) (lf 31339638579237))) (node (node (lf 5570224147) (lf 12819292335) (lf 69826572574799) (lf 5570224147)) (node (lf 14966841503) (lf 1035945575865442498) (lf 1153061708313116862) (lf 14966841503)) (node (lf 7315234859) (lf 6107586579) (lf 3178833) (lf 7315234859)) (node (lf 104465954168998) (lf 876643) (lf 128654940913716) (lf 104465954168998))) (node (node (lf 117110136348821) (lf 17248542881) (lf 9372022478413690945710) (lf 117110136348821)) (node (lf 99517145063587) (lf 129206375243971) (lf 3482023) (lf 99517145063587)) (node (lf 7449600047) (lf 52232641470535) (lf 3457387) (lf 7449600047)) (node (lf 16711622839) (lf 130857454854310) (lf 126456320278586) (lf 16711622839))) (node (node (lf 12416458901) (lf 13356277955) (lf 2039929) (lf 12416458901)) (node (lf 127005875314855) (lf 14832738501) (lf 3178773) (lf 127005875314855)) (node (lf 11879702697) (lf 14967070875) (lf 3473785) (lf 11879702697)) (node (lf 11584834534455804051498) (lf 1080992019110232232) (lf 128657222615126) (lf 11584834534455804051498)))) (node (node (node (lf 1679517) (lf 16980091037) (lf 8389501005) (lf 138554169589866)) (node (lf 1302559) (lf 56630687899719) (lf 1711436585126035516) (lf 1302559)) (node (lf 8560118009301034107016) (lf 1513254010252525640) (lf 3359035) (lf 8560118009301034107016)) (node (lf 11363446580124630417428) (lf 69825364451359) (lf 126455112319016) (lf 11363446580124630417428))) (node (node (lf 10403111059) (lf 105015911309487) (lf 69826438291535) (lf 10403111059)) (node (lf 6644129827) (lf 5436416071) (lf 17249050873) (lf 6644129827)) (node (lf 11611234469) (lf 46734814781461) (lf 3318163) (lf 11611234469)) (node (lf 104465886920854) (lf 7315677221) (lf 102266795671606) (lf 104465886920854))) (node (node (lf 12282159251) (lf 17248428193) (lf 141303419363561) (lf 12282159251)) (node (lf 98967322140834) (lf 5167996997) (lf 3260681) (lf 98967322140834)) (node (lf 16040468655) (lf 14899929238) (lf 3441009) (lf 16040468655)) (node (lf 12416622761) (lf 136905372803303) (lf 138550948364346) (lf 12416622761))) (node (node (lf 101165808386184) (lf 1613893) (lf 16712007864) (lf 101165808386184)) (node (lf 819750800968704162) (lf 7449747535) (lf 3408169) (lf 819750800968704162)) (node (lf 132503030833321) (lf 68725718605901) (lf 3391869) (lf 132503030833321)) (node (lf 855787295844155546) (lf 59930565173291) (lf 139652339056726) (lf 855787295844155546))))) (node (node (node (node (lf 141841429446674) (lf 68723570860077) (lf 1071986469458493610) (lf 1966192)) (node (lf 981871590655615122) (lf 5704884293) (lf 2072763) (lf 981871590655615122)) (node (lf 26940786663461) (lf 14027448519) (lf 3260721) (lf 26940786663461)) (node (lf 3959857203) (lf 121510733455565) (lf 3359103) (lf 3959857203))) (node (node (lf 1433759) (lf 69823216705567) (lf 1135039063399415980) (lf 138555109113976)) (node (lf 12819112095) (lf 118211393167559) (lf 210015244632126) (lf 12819112095)) (node (lf 129204227498147) (lf 131955422773452) (lf 3178821) (lf 129204227498147)) (node (lf 103366241058964) (lf 122610245099679) (lf 139649252048936) (lf 103366241058964))) (node (node (lf 1243039678521843730) (lf 12819341497) (lf 132507192058031) (lf 1243039678521843730)) (node (lf 1351717) (lf 128106595131529) (lf 3187075) (lf 1351717)) (node (lf 15906349229) (lf 14765695172) (lf 3539301) (lf 15906349229)) (node (lf 66524279119913) (lf 1892455) (lf 131953610063926) (lf 66524279119913))) (node (node (lf 118209782145171) (lf 1153025970560958624) (lf 9445818464107209818288) (lf 118209782145171)) (node (lf 56628003282983) (lf 7315628109) (lf 3293453) (lf 56628003282983)) (node (lf 16040452263) (lf 8120885333) (lf 3424627) (lf 16040452263)) (node (lf 16711622837) (lf 128108608430249) (lf 136352864600136) (lf 16711622837)))) (node (node (node (lf 13020446866) (lf 12685107381) (lf 8389501035) (lf 128658296356966)) (node (lf 6241624093) (lf 117111747289283) (lf 1925339) (lf 6241624093)) (node (lf 101716168335525) (lf 14966972619) (lf 3424565) (lf 101716168335525)) (node (lf 3691405347) (lf 139103053717661) (lf 3473791) (lf 3691405347))) (node (node (lf 1812111379) (lf 12819325111) (lf 62129856929895) (lf 1812111379)) (node (lf 14966579355) (lf 127008023109831) (lf 141304358887647) (lf 14966579355)) (node (lf 1417261) (lf 5839151171) (lf 3227975) (lf 1417261)) (node (lf 11437233557518980268054) (lf 1144036915530023070) (lf 117659824472116) (lf 11437233557518980268054))) (node (node (lf 12147990677) (lf 12819308721) (lf 9372026984762366017742) (lf 12147990677)) (node (lf 3557105701) (lf 1044949476249747592) (lf 3293443) (lf 3557105701)) (node (lf 4228243499) (lf 120960574849172) (lf 3457383) (lf 4228243499)) (node (lf 136901614297269) (lf 131407277777063) (lf 116560715481146) (lf 136901614297269))) (node (node (lf 12416376981) (lf 5033730115) (lf 811059) (lf 12416376981)) (node (lf 127004935774371) (lf 14027432133) (lf 3244303) (lf 127004935774371)) (node (lf 1369121227842879528) (lf 51133398278171) (lf 3408249) (lf 1369121227842879528)) (node (lf 16711622825) (lf 136904835670185) (lf 138552693194836) (lf 16711622825)))) (node (node (node (lf 13423149193) (lf 12685058205) (lf 7584194637) (lf 139653412798566)) (node (lf 12684894365) (lf 116561924366530) (lf 208915598770268) (lf 12684894365)) (node (lf 8560081976655523119240) (lf 16040845519) (lf 3408183) (lf 8560081976655523119240)) (node (lf 33538661834789) (lf 1826911) (lf 116559507521576) (lf 33538661834789))) (node (node (lf 5570256915) (lf 12819292319) (lf 69826572574767) (lf 5570256915)) (node (lf 1319071) (lf 1646665) (lf 17249067261) (lf 1319071)) (node (lf 4094009381) (lf 1744981) (lf 3342673) (lf 4094009381)) (node (lf 104465954168982) (lf 811075) (lf 136351522422836) (lf 104465954168982))) (node (node (lf 1237015) (lf 17248526521) (lf 1974385) (lf 1237015)) (node (lf 99517413499043) (lf 981897982156300482) (lf 3547567) (lf 99517413499043)) (node (lf 11879702699) (lf 47834326425623) (lf 3285391) (lf 11879702699)) (node (lf 12416639145) (lf 127558852591782) (lf 128655343566906) (lf 12416639145))) (node (node (lf 101165808402580) (lf 13624713411) (lf 25233924152) (lf 101165808402580)) (node (lf 127005338427555) (lf 15906480325) (lf 3277077) (lf 127005338427555)) (node (lf 132503030849705) (lf 999920078253801626) (lf 3187075) (lf 132503030849705)) (node (lf 11584834534455804051482) (lf 1117020816129196200) (lf 131955757547606) (lf 11584834534455804051482)))) (node (node (node (lf 1679533) (lf 9298010295745849426076) (lf 8389500973) (lf 139653681234026)) (node (lf 4228112411) (lf 12027664488512367419458) (lf 16980353213) (lf 4228112411)) (node (lf 1400875) (lf 114912858317001) (lf 3391803) (lf 1400875)) (node (lf 11363464594523139899412) (lf 69825364418639) (lf 128654135607336) (lf 11363464594523139899412))) (node (node (lf 84672462880915) (lf 105015911309471) (lf 69826438291503) (lf 84672462880915)) (node (lf 11208532131) (lf 5436416069) (lf 17249050865) (lf 11208532131)) (node (lf 12684992683) (lf 6241820741) (lf 3375461) (lf 12684992683)) (node (lf 1515577) (lf 195720318304324) (lf 116560447045686) (lf 1515577))) (node (node (lf 14429642899) (lf 855787295642878112) (lf 141303419347177) (lf 14429642899)) (node (lf 98967590576290) (lf 5436448837) (lf 3178765) (lf 98967590576290)) (node (lf 11745452199) (lf 14430027926) (lf 3457393) (lf 11745452199)) (node (lf 1515701) (lf 132506789404873) (lf 139650460008506) (lf 1515701))) (node (node (lf 1269787) (lf 4899512387) (lf 140754200363192) (lf 1269787)) (node (lf 1035923583082487970) (lf 5302214727) (lf 3457321) (lf 1035923583082487970)) (node (lf 16174686381) (lf 68725718605853) (lf 3416479) (lf 16174686381)) (node (lf 1548349) (lf 61030076801067) (lf 1785946) (lf 1548349))))) (node (node (node (node (lf 1335443) (lf 68723570860061) (lf 1941613) (lf 2031736)) (node (lf 6241361947) (lf 11953868503918762827842) (lf 2089195) (lf 6241361947)) (node (lf 31338833174565) (lf 14966989007) (lf 3309873) (lf 31338833174565)) (node (lf 3557187619) (lf 139103053766869) (lf 3383707) (lf 3557187619))) (node (node (lf 1695903) (lf 69823216672815) (lf 1080994218401956012) (lf 139654620758136)) (node (lf 14966595743) (lf 127007486189767) (lf 210015244501054) (lf 14966595743)) (node (lf 1053937981860438178) (lf 5839167571) (lf 3195205) (lf 1053937981860438178)) (node (lf 846777897163456660) (lf 140202699579599) (lf 100067638165556) (lf 846777897163456660))) (node (node (lf 12147925139) (lf 12819341489) (lf 140203907735727) (lf 12147925139)) (node (lf 3557072931) (lf 1044949476249747652) (lf 3195139) (lf 3557072931)) (node (lf 8707709976289488486564) (lf 120960574849172) (lf 3359079) (lf 8707709976289488486564)) (node (lf 12416639157) (lf 1612349146651181126) (lf 136351656640566) (lf 12416639157))) (node (node (lf 963870386419851410) (lf 1153024871049330848) (lf 9445818464106941382832) (lf 963870386419851410)) (node (lf 56628540153895) (lf 14027432139) (lf 3326221) (lf 56628540153895)) (node (lf 16040583343) (lf 8120885321) (lf 3473779) (lf 16040583343)) (node (lf 1515689) (lf 136905372803273) (lf 1736788) (lf 1515689)))) (node (node (node (lf 1122313) (lf 103916399665325) (lf 7315742797) (lf 131956831289446)) (node (lf 10805813403) (lf 117111747322053) (lf 1925307) (lf 10805813403)) (node (lf 128105521160359) (lf 16040714443) (lf 3473717) (lf 128105521160359)) (node (lf 3959840787) (lf 995415378645057692) (lf 98967321215016) (lf 3959840787))) (node (node (lf 5570207763) (lf 12819325103) (lf 69826572574827) (lf 5570207763)) (node (lf 12819095703) (lf 963883583378350274) (lf 141304358756543) (lf 12819095703)) (node (lf 3020251173) (lf 5839151123) (lf 3162443) (lf 3020251173)) (node (lf 101717107859607) (lf 1144036915261587614) (lf 1474612) (lf 101717107859607))) (node (node (lf 14295474325) (lf 17248542905) (lf 9372026984762366017710) (lf 14295474325)) (node (lf 3557138469) (lf 1044949476249731208) (lf 3416479) (lf 3557138469)) (node (lf 4228243495) (lf 1761367) (lf 3359083) (lf 4228243495)) (node (lf 12416639145) (lf 128108608413863) (lf 117660227125306) (lf 12416639145))) (node (node (lf 10805764233) (lf 5033746499) (lf 679987) (lf 10805764233)) (node (lf 100617059377319) (lf 14832771277) (lf 3260687) (lf 100617059377319)) (node (lf 1369155862660497452) (lf 52232909905995) (lf 3424633) (lf 1369155862660497452)) (node (lf 33539064487979) (lf 1117024664621465800) (lf 139652204838996) (lf 33539064487979)))) (node (node (node (lf 147339658756124) (lf 16980091061) (lf 68727060930637) (lf 131957099724906)) (node (lf 14832378013) (lf 116561924391109) (lf 208915598770236) (lf 14832378013)) (node (lf 8560118005452542083208) (lf 8781650092566125297862) (lf 3424567) (lf 8560118005452542083208)) (node (lf 11363464596172608782372) (lf 69825364451415) (lf 117659019165736) (lf 11363464596172608782372))) (node (node (lf 10134659219) (lf 17114325175) (lf 69826438324327) (lf 10134659219)) (node (lf 1319069) (lf 44535120453701) (lf 17249067257) (lf 1319069)) (node (lf 7315234853) (lf 51132995625029) (lf 3424597) (lf 7315234853)) (node (lf 101167352037526) (lf 811043) (lf 138550545711156) (lf 101167352037526))) (node (node (lf 1252047977422446610) (lf 12685025441) (lf 1657386792662171728) (lf 1252047977422446610)) (node (lf 99517413531813) (lf 1053955576194228418) (lf 3383707) (lf 99517413531813)) (node (lf 11879702695) (lf 122609976533143) (lf 3375473) (lf 11879702695)) (node (lf 136901614297257) (lf 1071984270166769830) (lf 131953878499386) (lf 136901614297257))) (node (node (lf 101165137297544) (lf 13624729795) (lf 17181909224) (lf 101165137297544)) (node (lf 127005875298467) (lf 15906611405) (lf 3227927) (lf 127005875298467)) (node (lf 16174686383) (lf 1810525) (lf 3219847) (lf 16174686383)) (node (lf 11584825526706189451290) (lf 1117024664621220008) (lf 136353804124246) (lf 11584825526706189451290)))) (node (node (node (lf 13691617436) (lf 1564735) (lf 139104396091597) (lf 136355548954736)) (node (lf 6375596055) (lf 113812943986883) (lf 1153060608667254972) (lf 6375596055)) (node (lf 10994736874783114616866) (lf 132505178595529) (lf 3277119) (lf 10994736874783114616866)) (node (lf 103366442524836) (lf 69825364418591) (lf 131952670539816) (lf 103366442524836))) (node (node (lf 1220629) (lf 140200551833775) (lf 132507192090855) (lf 1220629)) (node (lf 11476967587) (lf 128106595147973) (lf 17249018097) (lf 11476967587)) (node (lf 11879686309) (lf 5704818709) (lf 3391845) (lf 11879686309)) (node (lf 31339772813353) (lf 195720318304292) (lf 1490998) (lf 31339772813353))) (node (node (lf 12282224791) (lf 1153025970829459632) (lf 141303419314353) (lf 12282224791)) (node (lf 98967590600869) (lf 6241787981) (lf 3195149) (lf 98967590600869)) (node (lf 12819226795) (lf 122060220711062) (lf 3482023) (lf 12819226795)) (node (lf 16711622837) (lf 132506789404841) (lf 1638472) (lf 16711622837))) (node (node (lf 10404368998033204142098) (lf 5704818755) (lf 2089213) (lf 10404368998033204142098)) (node (lf 1035927981128999074) (lf 6375989319) (lf 3195179) (lf 1035927981128999074)) (node (lf 16174686377) (lf 68725718556749) (lf 3441021) (lf 16174686377)) (node (lf 33539064504365) (lf 13355938164705535475786) (lf 139652607492186) (lf 33539064504365))))) (node (node (node (node (lf 1597587) (lf 68723570810925) (lf 7584194667) (lf 2064508)) (node (lf 4093878293) (lf 112713432342723) (lf 2089179) (lf 4093878293)) (node (lf 10920724715757726105608) (lf 16040730831) (lf 3375413) (lf 10920724715757726105608)) (node (lf 3557187603) (lf 121510733455517) (lf 3408255) (lf 3557187603))) (node (node (lf 1695919) (lf 69823216672799) (lf 1135037413930401964) (lf 139654889193596)) (node (lf 10671579287) (lf 127008023060679) (lf 1720444884026638398) (lf 10671579287)) (node (lf 1053944579064430763) (lf 6107603027) (lf 3342661) (lf 1053944579064430763)) (node (lf 11437260579666835947558) (lf 140202699579551) (lf 102266661453876) (lf 11437260579666835947558))) (node (node (lf 14295408787) (lf 12819341473) (lf 131407411994831) (lf 14295408787)) (node (lf 29140078370853) (lf 936859236700815496) (lf 3219847) (lf 29140078370853)) (node (lf 3288719399) (lf 14765695124) (lf 3408231) (lf 3288719399)) (node (lf 101717107974313) (lf 1612349146651181094) (lf 138550679928886) (lf 101717107974313))) (node (node (lf 10805764245) (lf 1597507) (lf 9445818463007429755056) (lf 10805764245)) (node (lf 96218610196643) (lf 13758980293) (lf 3162383) (lf 96218610196643)) (node (lf 8781505959783715651750) (lf 8120868937) (lf 3252619) (lf 8781505959783715651750)) (node (lf 16711622825) (lf 136905372803241) (lf 128657088397396) (lf 16711622825)))) (node (node (node (lf 17717329929) (lf 103916399665309) (lf 7315742765) (lf 136354877866086)) (node (lf 10537361557) (lf 112163609419970) (lf 1794235) (lf 10537361557)) (node (lf 128105521160357) (lf 14966972615) (lf 3522869) (lf 128105521160357)) (node (lf 1482805) (lf 1135028616763637916) (lf 100066832859176) (lf 1482805))) (node (node (lf 1812127763) (lf 12819325087) (lf 69826572574823) (lf 1812127763)) (node (lf 14966579351) (lf 1035941177416278210) (lf 17114718431) (lf 14966579351)) (node (lf 4094009387) (lf 6107586627) (lf 3195211) (lf 4094009387)) (node (lf 105015642742935) (lf 843875) (lf 126455917625396) (lf 105015642742935))) (node (node (lf 14295670933) (lf 17248542897) (lf 9372026984762365821102) (lf 14295670933)) (node (lf 95119098552483) (lf 12175256455500821782594) (lf 3449251) (lf 95119098552483)) (node (lf 7449468967) (lf 6376054855) (lf 3391851) (lf 7449468967)) (node (lf 1515703) (lf 130857454854342) (lf 1523770) (lf 1515703))) (node (node (lf 10805747849) (lf 5570617411) (lf 203416228479026) (lf 10805747849)) (node (lf 127005338443943) (lf 15906513101) (lf 3293455) (lf 127005338443943)) (node (lf 11879702701) (lf 14967087323) (lf 3449251) (lf 11879702701)) (node (lf 34638576115755) (lf 1117024664621465768) (lf 1753174) (lf 34638576115755)))) (node (node (node (lf 1417373) (lf 16980091053) (lf 68727060930605) (lf 136355146301546)) (node (lf 14832345237) (lf 1630279) (lf 208915598639164) (lf 14832345237)) (node (lf 8560118009301034123400) (lf 1712209) (lf 3473719) (lf 8560118009301034123400)) (node (lf 11363464596172608782356) (lf 69825364451407) (lf 1376296) (lf 11363464596172608782356))) (node (node (lf 10403094675) (lf 17114325167) (lf 69826438324303) (lf 10403094675)) (node (lf 2885984291) (lf 4899528773) (lf 17249067249) (lf 2885984291)) (node (lf 11879686315) (lf 51132995624981) (lf 3277149) (lf 11879686315)) (node (lf 855785096552431766) (lf 7181492323) (lf 139650057355316) (lf 855785096552431766))) (node (node (lf 10671546515) (lf 17248526497) (lf 1657386792662171696) (lf 10671546515)) (node (lf 94569275629730) (lf 1053962173398221003) (lf 3211529) (lf 94569275629730)) (node (lf 12819243183) (lf 14899929286) (lf 3408241) (lf 12819243183)) (node (lf 16711622839) (lf 130857387475110) (lf 136351925076026) (lf 16711622839))) (node (node (lf 101165808402568) (lf 111063963566275) (lf 17181909176) (lf 101165808402568)) (node (lf 127005875364007) (lf 6376005711) (lf 3277083) (lf 127005875364007)) (node (lf 11879686313) (lf 68725718605909) (lf 3375485) (lf 11879686313)) (node (lf 11584834533905444192282) (lf 1925227) (lf 138552827412566) (lf 11584834533905444192282)))) (node (node (node (lf 385055) (lf 69823216705591) (lf 139104396091565) (lf 138554572243056)) (node (lf 6375858207) (lf 118210990497987) (lf 2089087) (lf 6375858207)) (node (lf 102816082665643) (lf 132505178579145) (lf 3309887) (lf 102816082665643)) (node (lf 103366442524820) (lf 122610245099727) (lf 136350717116456) (lf 103366442524820))) (node (node (lf 46732801122323) (lf 140200551833759) (lf 140203907735783) (lf 46732801122323)) (node (lf 11476983971) (lf 128106595147913) (lf 1157564759124410608) (lf 11476983971)) (node (lf 12684992677) (lf 12544200348022960848916) (lf 3424613) (lf 12684992677)) (node (lf 66524279136309) (lf 195719646969892) (lf 126456051843126) (lf 66524279136309))) (node (node (lf 14429708439) (lf 1153025970829459616) (lf 9445818464107210014896) (lf 14429708439)) (node (lf 1368103) (lf 6241755205) (lf 3244301) (lf 1368103)) (node (lf 16040452267) (lf 122060220711062) (lf 3359091) (lf 16040452267)) (node (lf 12416622761) (lf 136904835915977) (lf 128656283091016) (lf 12416622761))) (node (node (lf 120407194820755) (lf 5167980613) (lf 2072811) (lf 120407194820755)) (node (lf 1035927981531652258) (lf 7449862223) (lf 3309867) (lf 1035927981531652258)) (node (lf 1080961229026328744) (lf 68725718556701) (lf 3473789) (lf 1080961229026328744)) (node (lf 33539064504349) (lf 13355938164705535475754) (lf 1884262) (lf 33539064504349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1794314c3630bdd 0xd942ee462b8c0a 0x13c1a443658bde 0x18be06881a08c5b) (w 0x15a2318c06106b5 0x11bc239855f0b0a 0x18d6267857c8c67 0x13a401046378926)) (q (w 0x13142ba84e88c73 0x177231dc0030042 0x87c251463d8502 0x19062c285108c7f) (w 0x19160d386438ad2 0x54260857309b5 0x130400146478006 0x192621583c68983))) (q (q (w 0x5426ec4c709b9 0x18aa274c4e90c97 0x18f42f2464d86ae 0x150626885408c7b) (w 0x145c2a5c55d0a95 0x193e2bd856a8a2f 0x10ac2ff46518a7a 0x19561d884008ca7)) (q (w 0x153232bc1650051 0x102c1fe454d8b0a 0x101c1ff46598762 0xc4432b465b8762) (w 0x13141d980028caf 0xebc1de44c5898e 0x19762c28544898f 0x197e0c182010329)))) (q (q (q (w 0x14aa327c64f0a11 0x14f41df452b8ace 0x198e153835a8cc3 0x1462332c1d108ed) (w 0xebc1df451989aa 0x199e2b584cd0a7a 0x160a334c65d0ad1 0x1504286466b8b0a)) (q (w 0x19b60f084788a1b 0x1982337c4b908ed 0x14240cc4661899a 0x72338c56b0af6) (w 0x134c2874673842e 0x143e21483d089a7 0xd7a33ac17d04c9 0x7140d9435f8746))) (q (q (w 0x19e62bd85788cef 0x13ea33dc0bd0249 0x72c0d944d189a2 0x15c42a583c689f7) (w 0x19fe20884c68cfb 0x1a0625282ff0945 0x11ca341c3eb0cd9 0x11ca342c4cf0ada)) (q (w 0x1a2626a86878ad2 0x133c2b6468b8b06 0x1a3e1f284748d1b 0x14f2348c41f0039) (w 0x1a2c25046938af6 0x1a5e2bd85088d2b 0x11da338c67108e5 0xbe4250469983ba))))) (q (q (q (q (w 0xe5c21b84a685f3 0x1a761ec84748d37 0xf3a34fc1610051 0x1a4c27c46a1854e) (w 0x1a8e07883d089f3 0xf1a352c22b0365 0xf22353c3af085e 0xebc1e246a9875e)) (q (w 0x18d428546ab885e 0x19de11a86768d5b 0x119a348c41d0d21 0x14ec1df46af883a) (w 0x14ea358c58309aa 0x10e425046b38cd6 0x13542a286a88d6b 0x6040cc46878d0e))) (q (q (w 0x1ae613882ae8d6f 0x67235dc20103e5 0x76433a46bd8416 0xbde17b82f88ceb) (w 0x147217cc4110929 0x8411484ed0aa6 0x147632e853a89db 0x15da35fc1e908ed)) (q (w 0x160c25346c18cd6 0x160e29d842f09aa 0x1424266856b08e5 0x1b0e22083ce8a13) (w 0x452362c2a306b9 0x5f412e46c781ce 0x1b2e2b884728d93 0xf3a366c3db07a1)))) (q (q (q (w 0x8540cf46cf854a 0x1b4e17882928da3 0x6c2361c2ab0d85 0x3cc1e846d5839a) (w 0x86433946d78886 0x1b6607881168ce7 0x6b605d81ad0341 0x1b6e13982e70525)) (q (w 0x14fa296c5730a59 0x1b7e1dd86dd8c6e 0x1302370c40b0925 0x18dc2b644c18986) (w 0x136e26d80148987 0xeea274c4e90041 0x18de1d8856d880e 0x6a2371c40b0929))) (q (q (w 0x3941e446438c86 0x1b9e21a83c68dcb 0x115a31ac6350a7d 0x18d437141038206) (w 0x1bae21a83c48dd3 0xef2376c53b0779 0x14f41de46ef8762 0xf5a29ec56b099a)) (q (w 0x10b425046f181ea 0x13542af846e8de7 0x1840e780768abf 0x66419e83be8deb) (w 0x1be62b785488def 0x15bc28a46fb8b12 0x162425045158b12 0x131a267c549099e)))))) (q (q (q (q (q (w 0x9e41a445498196 0xedc1e246fd807a 0xa9c1f746ff8856 0x125c342857c8e03) (w 0x1c0e26184728d0b 0x1552360c6c10941 0xebc37245858b0a 0x11cc20884c28dcb)) (q (w 0x13342bc84928987 0x13542bb8492899b 0x80424b44d58a8a 0x1c1e25a86be8e0b) (w 0x62425285150351 0x13ac0104515843e 0x1c2620386ee89d7 0x6c22adc55d0ab5))) (q (q (w 0x133c355470b843a 0x1c3e03083588e1b 0x1aaa288c6890a21 0x1a7226ac41109aa) (w 0x12d423b4689897a 0x14fe2b7853e8d3b 0x133622a84cd0aad 0x65229ac56f0a69)) (q (w 0x14741dd47118306 0x9cc16a451d878a 0x139e2b984e685ab 0x15ce1d783b10c15) (w 0x1c4e0c181810b71 0x176a2b0c56108dd 0x6ca38ac487091e 0x7202ec23300ba)))) (q (q (q (w 0x6521c5c38b0712 0x2c41ac464f8c9e 0x3d40dc4717815a 0x62410f81f28e33) (w 0x1c7607881b08e37 0x1086210801b0845 0x11ea211c3af078d 0x16142a2471f87d6)) (q (w 0x9e418b82c68a8b 0x161614f8356862f 0xa5c250839306ad 0x1c8e00880768e43) (w 0x1492392c3eb0c55 0x137428045258aea 0x119226ec16b002a 0xbe2177c45f05de))) (q (q (w 0x138a232c57b0af2 0x65a271c0150a72 0x53c0d345798112 0x139c010414f82a2) (w 0x139e2bd854e82a3 0x1e2285c56f0a15 0x15742a8454f8022 0x157600881168aa3)) (q (w 0x119a15ac2b508a9 0x992233c45f060e 0xb9c16a4727816a 0x1760e7805c85ab) (w 0x147238fc1eb0e3d 0x1324001451d875e 0xe26580028993 0x52265c4e10029))))) (q (q (q (q (w 0x139400a44df89be 0x862778020802b 0x11ba270c56508dd 0x15ec28d446f8ac6) (w 0x13be2bd856089cb 0x13f2237c56f08dd 0x15d429744fd8aea 0x13d62b384f48a37)) (q (w 0x1362264c5670991 0x154c28144d98aa6 0x132e2a984ca8a07 0x82001c5390005) (w 0x148400a40218a72 0x32606484c6802b 0x35a290c3df08f1 0x14be0d0819f027e))) (q (q (w 0x32c32f45398092 0xd4e1a981aa8aa7 0x12522b0c0190101 0x80420885530d5a) (w 0x14e600285388ac7 0x1802031c0630365 0x1b942e445658ca6 0x12922b3c5a30c26)) (q (w 0x102c30a456f843e 0xec41dd45758822 0x194e20583ba8af7 0x15ec30d465f8ae6) (w 0x170c37985c08d5b 0x102c30d46e58ade 0xedc37346ad8d5a 0x3ce07983d68dcf)))) (q (q (q (w 0x1ca60af81630181 0x67a395c40b0b81 0xb2a396c0510426 0xa2397c305061e) (w 0x69a1d3c3a5074e 0xe542f741a78312 0x163a398c6090bf6 0x1692399c58d037e)) (q (w 0x1cce39981c10386 0xebc277473588e6 0x13d627a84ea8e6f 0x11d239cc18309dd) (w 0xec4277447587be 0x11cc23f856b0c02 0x17ec30283290386 0x11ca39dc1830b2e))) (q (q (w 0x884274473d8386 0x1cec2d6473f8446 0x18e4206864a8e77 0x8841d88437077a) (w 0x17c40ff81fd0446 0x11fc0ca84a50942 0x15a434986970cd6 0x1cf406581830ad6)) (q (w 0x17e42ca85ab0386 0x181c398873b0bea 0x161c25044378d7e 0x1d0610f81a88e77) (w 0xd862f283610bb9 0x1b9a296c52d09b5 0x31c0ca474381ca 0x1840d9474583fa))))))) (q (q (q (q (q (q (w 0x38c070863a8e8f 0xefc37e819881c3 0x118a31dc6930d2e 0x184331474982f6) (w 0x132619884c88e97 0x6a41c9805306b1 0x7442de856f043e 0xec431d85130b0e)) (q (w 0x60c2cb80cb0c12 0x11fc300474d8376 0x1d3623b874d0e9f 0x11fc30083b10c75) (w 0x18140e184730ad6 0x16b406581830e9a 0x1d3621b86070b2e 0x6642348339077d))) (q (q (w 0x70c0c187448673 0x1d4621e83ce8e8b 0x177430182a707b6 0xa0c1e083670826) (w 0x17fc30084c109b6 0xebc1d88041007e 0x1d140cc83b3076a 0x15ac349869709de)) (q (w 0xc9c0c180cb08e6 0x17ec35f86050386 0x1d3421b85e50b2e 0x32c1e040418b5a) (w 0x32c28487108827 0x103620683fe886f 0x6a40a784f500a9 0x13d61d8861680ab)))) (q (q (q (w 0x1802376c55f0dd9 0x18023a2c603085a 0x1204303474d886a 0x1312020c0410ea7) (w 0xf6c35044c5876a 0xfee1fd811c8eab 0x181421bc1c3086d 0x66a3abc5970402)) (q (w 0x1afc3ab4759807e 0xfe408e40418082 0x31e063819a87f3 0x14da3abc4350c1d) (w 0x11ca1c0c3810996 0x125229bc0e50c8a 0x1d6e10186458836 0x3223a0c1890e81))) (q (q (w 0x88431c40c98836 0x1042d6441b8446 0x7fe0ff85788083 0x15e610f870f0b79) (w 0x1d3a0ffc18303fd 0x10425d86030de6 0x14c28881a88ebb 0x1c3c2de857906b2)) (q (w 0x1d741c987530e62 0x181c2cb86050386 0x1cf430245118306 0x14442c4868d0b2e) (w 0x80421b85968a23 0xa3a21bc6050a22 0x31a288c271057a 0xc8a063c18303fa))))) (q (q (q (q (w 0x7a429041fd8606 0xbe610082f88ea7 0x401580c70239 0x1bf637e819a818f) (w 0x104a232c4650b0d 0x15f429f850b0dfa 0x60c0658411092a 0x180c30382010b2e)) (q (w 0x1bf621b80410972 0xdf41bf84170e7d 0x128438284950862 0x141c269866b0b02) (w 0x1d6426245818402 0xc96192846f0196 0x1d1c2f7446f8bca 0x1284218841b08de))) (q (q (w 0xbe42be85770cd6 0x8042cb81830b02 0x87402084b90c0e 0x179421b821f0b7a) (w 0x1c3c1cd85ee88df 0xdfc20b873f0737 0x804382849506fa 0xdf61c9821f0b7a)) (q (w 0xc921cdc3930735 0x179420d82010306 0xe6c2bc850b0bde 0x11bc1c9837d0afa) (w 0x16f40e886fd0bca 0x180c3038597043e 0xc9602084370972 0xdf610084650949)))) (q (q (q (w 0x104406384c50779 0x10b431c84fd0196 0x7cc0f884a30866 0x14fc28585190cd6) (w 0xe7417c857d0aee 0x16f41cd870f0bde 0xdf41c98563037a 0xfe2063c2010306)) (q (w 0xc9406340b98172 0x12e430385970c06 0x10dc25e8041086e 0xf41a540418082) (w 0x16b40208608818f 0x9cc173828e864b 0x104408184c68697 0x105c24a41038d4e))) (q (q (w 0xf6423c42038406 0xe6e1b185e886fb 0x5b21cec3b709dd 0x41e0848107028e) (w 0xa0431b416d801e 0x88421984a287f3 0x105e2a084e08443 0x18dc219c6b30de5)) (q (w 0x1bcc217860a886f 0x32c38444658942 0xde41bd873e88df 0x2dc096811c898b) (w 0x31e13c80c6825b 0x1ae21cbc3970941 0xedc32443118622 0x142e00882c889fb)))))) (q (q (q (q (q (w 0x158e17e809f0c71 0x524353854508ad 0x5262178411029a 0x5242a2c64b0ac5) (w 0x128c099827f0116 0x131c1dd8493092a 0x155429f86790cd6 0xebc20885590aae)) (q (w 0xae422a4555885e 0xae621784110aaa 0x14fc2ad82b50775 0xae425085890b16) (w 0xad621783af0822 0xb7c0a3808b09b9 0x124c24a84570266 0x131c1dd86a70206))) (q (q (w 0x14fc37c86790ab6 0x10442c485870b16 0xc62081c42f075e 0xc6215cc2fd05b6) (w 0x15042bf849305ba 0x54429882b90776 0x27c1d7841108aa 0xbf415a84a30292)) (q (w 0x52621781030942 0xa1215cc1cb0361 0xb6e16f85250676 0xb6c294834f0535) (w 0x19e41dd849304d2 0x5242ac85570a7e 0xebc20882b505fa 0x52621781030942)))) (q (q (q (w 0xbdc29982bb0631 0x11540458133002a 0x19e42ac84c7092a 0x151c37c82df0d26) (w 0x5241e2851d09aa 0x10441d7842f0206 0xed40c284ee8207 0x9a610386448293)) (q (w 0xa1215ac4170775 0x13bc28942bb85b2 0xb6e13882b085b3 0x78c16ec04f033d) (w 0x33606686ee85ef 0x191a18cc55f0aed 0xb3213ec28304fa 0x13020fec2c903fa))) (q (q (w 0x11ca141c3b3076a 0x128a1d9c0cb0a7a 0x6da0a7c225029e 0x11ca0dbc0ed0462) (w 0x89607281c10cfa 0xb3a1dac55f0ad1 0x90c0d1441784d6 0x12e435f44558342)) (q (w 0x137625d86c889ab 0x104c292c2df0925 0x27425245318832 0xf5a04ec2270352) (w 0x10b432d41a981f2 0x14ce1f08478844f 0x3ea1e2c2fd0789 0x184352453d82c2))))) (q (q (q (q (w 0x10d42514555839e 0x96c22e84be8ab3 0xe64252455b84be 0x734115871c8ac7) (w 0x60432784728af3 0x120c1204581837e 0x24412d458b88fa 0x191e1ca84a08c8b)) (q (w 0x192623986510c6d 0x193e1ee80ef07a1 0x123c050808d0101 0xcbc264408d86e6) (w 0x904012844e8143 0xee4277432f82ca 0x105410284da8993 0x19b220ac493092e))) (q (q (w 0x14f40d9465b87c2 0x1d0c2e9453d836a 0xd4a336c5b90bb6 0x101c1fe435388da) (w 0x1a9e0be845e8cfb 0x672364c1c5033d 0x96c24681530cf6 0x1b24047809103f2)) (q (w 0x24611581c5002e 0x54e16582db0599 0x19216dc04f068d 0x19ee03c8077006a) (w 0x197a37ec3770925 0x1b7a36ec40b0dba 0x102c1de47058822 0x194632883be8e13)))) (q (q (q (w 0x1d660dc810d0365 0x1c7237ec4110df9 0xdfc24b475d839a 0xdec1bc864a86ff) (w 0x1d7e05d80d686f3 0x1d860fd80c30339 0x102c1d886e3077a 0x1a3e25e868e8ec7)) (q (w 0x10ec251814d0845 0x10ee21f86cc829b 0xa4a21fc1810355 0x13c2a746cd8012) (w 0x1504365476583be 0x104c28687108d97 0x143a0dec1bd0196 0x80424a450f81be))) (q (q (w 0x1840e481b48e23 0x1da610f81a68ecf 0x1dae0e282350361 0xa23b6c0470075) (w 0xc0c16646cf8d9e 0x4c405c476f8592 0x4c613582ba8173 0x193a0dbc1cd036d)) (q (w 0xedc375426b8886 0x193e1d8867c8577 0x1021d9c1c30765 0x127c1924041893e) (w 0x1bae08083248cfb 0x112e22580270899 0x197a066c40f0199 0x63c020440f87ee)))))))) (q (q (q (q (q (q (q (w 0x1136080867c8083 0xa20c7c18f0dd5 0x4408c465f82c6 0x195e05686568cfb) (w 0xb2416582eb0525 0x1dc607681b08dd7 0xc8a3b9c05f06b1 0x17ea3bac30105ca)) (q (w 0xeea3bbc5e506ee 0xe40404779875e 0x1df606585908ef7 0x169218cc3190925) (w 0x194a3bfc5a70312 0x7440d846538762 0x10d428e478181ee 0x1b0636086e08a3b))) (q (q (w 0x1e0e2778587094d 0x3ac08a4785843e 0x1e2607686d48f0f 0x2a3c5c3250b4d) (w 0xec41da478d80ae 0xfa42ae43b588e6 0x1dee053877a8f1f 0x9d6184827505a5)) (q (w 0x6d41e9865707a1 0xc260ed819e85a7 0x50e0a181410349 0x195e18783130de1) (w 0x36a3c8c1d30e8d 0xec43844793827e 0x24e04982dc8e13 0xe0e1c383830039)))) (q (q (q (w 0xf6c22082a507a9 0xf560238346870f 0x1cce0dd81a10e65 0x10523cac22b0361) (w 0xe640a8863906f2 0x19e410184a50d02 0x15a433582210ad6 0x13140a884148733)) (q (w 0xe5a0a8c2230406 0x8841cc81510862 0x15ac2b486790cd6 0x80e068819c82a3) (w 0x88621a84cf0dcd 0x154a1cbc0f70361 0x3a400543998a1a 0xfac0ea8478882b))) (q (q (w 0x1316026801c8863 0x84e10982110039 0x133e22e845b0289 0x67a286c0f10369) (w 0x5540bf46398096 0x1e5e09e817e8d03 0x1b3e1e880f70d9d 0x1e6622084430051)) (q (w 0x111e22484470051 0x112611982310051 0x118a093c177024d 0xb4c3ae479b82ae) (w 0x1d7607881cd07ba 0x4423cec2a90015 0x3540d2479f82e2 0x1e8e17882128f43))))) (q (q (q (q (w 0x18e23c3c0d10f0d 0x9da31cc01d0426 0xf7408b47a585ca 0x19a423947a782fa) (w 0x6c10d44238846 0x1924302421b8032 0x10dc30c46698c02 0x6723d4c61f0c4e)) (q (w 0xe7c31541df83be 0x1eb62ba83c08f57 0xeea3d7c1030bfd 0x1ece25287b18d66) (w 0x1ed62c4853f0781 0xec41d947b7894a 0x1ece3d986088f73 0xa6630682990bc1))) (q (q (w 0x188430682210c29 0x17cc14c851c8bc3 0x15d4310860d0c2a 0x18243d884648533) (w 0x14762b985750532 0x181a0f0c1e10405 0x39411042038a3a 0x1ec629f83be8a3b)) (q (w 0x11ca3abc7570c2d 0x1acc20746518ca2 0x185c30786230ab2 0x1ef620583b28f77) (w 0x118a3dfc1db05b9 0x188a125c24d0496 0x1eea126c6170ca6 0x32c2cd47c186ca)))) (q (q (q (w 0x1f0e1df840f0b62 0x1ec23e2c5890949 0xdca3d8c7c50ae6 0x6404087c58f56) (w 0x1b6c00280090526 0x1eca3e3c48f004a 0xe4c3d9c6070aea 0x12041b987c98ae6)) (q (w 0xf941ef84870916 0x6404087c70f97 0x9e414986db0522 0x940048005043a) (w 0xaf41ab47c7891e 0x1f3e0e2819c8f9b 0xedc11247d18426 0x16842e386110856))) (q (q (w 0x896311861f0c32 0x6f21dbc3b7078d 0x104c2c841bd8402 0x18621e3c5750e22) (w 0x60c35d47d38c6e 0x1f562ba83ba8d77 0x1f4e3ea87d30c3d 0x1ec23e0c7c10c11)) (q (w 0xc942d385db0efa 0x92c25e84768fab 0xc4c32b87c10406 0x122c2408393073e) (w 0xb9c175808106e6 0x87413c828f0032 0x121c1208009000a 0x1f06012848f004e)))))) (q (q (q (q (q (w 0x49e06081270221 0x17623ebc3650c09 0x23c04047d9864a 0x195c1868372811f) (w 0x34c00e430d8de2 0x173a32bc7d100a2 0x1f761f487db864a 0x73409380cf0989)) (q (w 0x1f741f7412781d2 0x174408185d4898b 0x1f643efc3250bb6 0x49c26283e50fb3) (w 0xc341a386570902 0x940028347011e 0x1ef42e94127804e 0xc3602085d90b22))) (q (q (w 0x9401381270481 0xb0c15e828d0916 0x123c3e384870f82 0x1a7c0ae80c0824f) (w 0x2a41b944c58052 0x131626287c18162 0xfba3e3c0090521 0x3723f0c0d10d32)) (q (w 0x118c07987e10e4a 0x55c0b284ad0742 0x1404083730052 0x129423986248743) (w 0x14ec2a0866b0ae2 0x1eee3dd8624895b 0x19ac3f0c4a50c11 0x1f8e1c983bf0a76)))) (q (q (q (w 0x1f9e2b987e58186 0x1f9a3f1c5730fc5 0x59410e802901e6 0x1ac425247e78052) (w 0x122c1d087e68d63 0x6c002808106e6 0x1b6c3e08019098a 0xaf400482790526)) (q (w 0xe8609387c70582 0x128c301842f0bfd 0xc9439a85d68f83 0x14ec32e84fc8f8f) (w 0x18842e486ad01ca 0x168c31386130c36 0x1fa637d87428fcf 0x15d430c84070c3d))) (q (q (w 0x162429f87d28fd7 0x15cc3f384a50fa7 0xe8624783a08fdb 0x1efa330c0c30cc1) (w 0xf7423180dd0492 0x16023f7c15702ca 0x172431385b70402 0x160624087150c4a)) (q (w 0x1eb430c84370c3d 0x160425285890a7e 0xfd4068810f036a 0x30c0b0821d0fde) (w 0x13c06e410f8902 0xd541a3810f07c2 0xdcc1c980f3055a 0x6c17584c50102))))) (q (q (q (q (w 0x1413c828f0032 0x59401183a10012 0x43e09382d5090e 0x59408782bd01e5) (w 0x8c43588580821f 0x15cc10e83f301a2 0x16da3f7c0c30726 0x1b8c38881fb05ee)) (q (w 0x1c2420585410afe 0x120438a861b0c4e 0xe4c10e87b10186 0xdcc26287ef0186) (w 0x9e414780190102 0x8c1d08009000a 0x43c09382d5090e 0xdcc047834685ef))) (q (q (w 0x8c40278580898b 0xe4c2b985818d62 0x9e41a3821d0186 0xb54262810f090e) (w 0x5740608005024e 0x1c561d0802302c2 0x1ac23d8c2310fcd 0x1ec41c98573043a)) (q (w 0x1c541f583e50902 0xbdc26280c10186 0x1413c82d5021e 0x58401183a1024e) (w 0x43e245848702ba 0x2a41b9848b05a9 0x43c01442f78162 0x43e247812705ee)))) (q (q (q (w 0x49e15e82710521 0x118a1d0c3630bcd 0x594109824905d6 0x49c32644c582ae) (w 0x1c563f2819c8d63 0x9e41f982c10496 0x1c523f2c573043a 0x87413c87e503b2)) (q (w 0x5840b283d70ae6 0x13162628487024e 0x1c5616082eb0529 0x1582262c4c50d61) (w 0x15861488295000e 0x179a356c6ad0c4d 0x15823f2c5df06ce 0x121c36d83730fba))) (q (q (w 0x1fc624386088fdf 0x1f1c20783e90fc9 0x162429f868d0c0e 0x1fbc1c987f1094a) (w 0x9e43dd84c50462 0xf5c2438023043a 0x1204093816102ca 0x8743f1864c898b)) (q (w 0x1fc433587c08fc7 0x4440dd84730ad2 0xb0c3dd87e30186 0x9e426283ed07de) (w 0xf5c2438157043a 0x1204093816102ca 0x1c5425e8462898b 0x1f8e262816502ae))))))) (q (q (q (q (q (q (w 0x187a2bac5750929 0x180a2b6c6190ada 0x1fbe30387e58f5e 0xdcc2b083eb0fce) (w 0x1eca3f9c6db04f2 0x1f243f947b38ae6 0x13143f1823104f2 0x874243848107ae)) (q (w 0x5840b28023024e 0x23e01b808e898b 0x17e62fc83630c49 0xa23e4c4870fb9) (w 0x1f523eec0b10f56 0x118c06b8245033a 0x87425e83e707b2 0x6743c5424583a2))) (q (q (w 0x19e41e3857503f6 0x16242c380d70a7e 0x181c3d984a507c2 0x6c18982450c12) (w 0x87413c82950052 0x1f740e883930e2a 0xdcc0588241021e 0x1f2c26284870db6)) (q (w 0x87413c83730fba 0x14ba122c4c50db6 0xdc432643c7838a 0xf941ef844a8f17) (w 0x158401483150f16 0x121c12280a906e2 0x131438a81270db6 0x11cc12642458902)))) (q (q (q (w 0x1ab425285890d1a 0x39427e424d895a 0x6a61f081a886e3 0x91206cc0d90289) (w 0xbac1904245891e 0x19242ea444b8582 0x1842256c5d30bae 0x1ee2262c619086a)) (q (w 0x175c2c885a70816 0x13f619285d30bb2 0xd1a156c2710559 0xb54324c373011e) (w 0xb5612280270046 0x93217bc02505ed 0xaf4156468d8376 0x2c02487c8855b))) (q (q (w 0x23c1b982730696 0x19923c5c2f7068e 0xe7c01447b9897a 0xf641ed87d70f97) (w 0xb6c18685ac8fab 0x1eec1b283e90fbb 0x1f2c3dc85730c12 0x9e4118878b0faa)) (q (w 0x91417b810f043a 0x12427e478b890e 0xd1c1eb82710016 0x30c2c044fd87ba) (w 0xfcc1ad80690222 0x9c10e82790d72 0x16062b9815702c2 0xd6c3dcc0350015))))) (q (q (q (q (w 0x1f8e15e82890fab 0x59427e83470b02 0x90401383ad02c2 0x118c25e839305ee) (w 0x55c16a844b0496 0x1e2c120802702ca 0x121c12282f7021e 0x71419284ac89fb)) (q (w 0x14e419244ad8376 0xd2c00583e3095a 0x173c324827904e6 0xf7c1a586488b03) (w 0x1f022c0c2f70b02 0x1e2e2b986090fa6 0x2c1f580350a79 0x9e42c0878a8a7b))) (q (q (w 0x8c43e54581843a 0xf8c16d83248f83 0x1f4e3c587d70b9e 0xc943bec77d0b4d) (w 0x14fc1e080c3033a 0xf8430484a50b12 0x14f23f9c7eb043a 0x9243f982030512)) (q (w 0x1f4c0e883470cca 0x1f041c9821d04f2 0xd1a101c58105ee 0x7ec088826500de) (w 0x1a343d685750186 0x16242c3853f0cf2 0x8741fa8609094a 0x12fc120815702c2)))) (q (q (q (w 0xf54005453d8f52 0x80c13c853d0512 0x1e721eac39305ee 0x23c1eb83550eda) (w 0x1edc304453d868e 0xd6c03481110186 0x14f41f886b903ce 0xcbc3f5821d04f2)) (q (w 0xd1c1c9815702c2 0x1f8c1208027075a 0x9c1d683d5068e 0xb5417b82030482) (w 0x121c27e82030482 0x120412282f7021e 0x80e14487d6821f 0xaea087c48f021d))) (q (q (w 0x1042d542458df6 0xdc42cb42d58b9a 0x180c2ff86010b7a 0x684047837285ef) (w 0xdc63e881c505ce 0x175c312844d0b3d 0x1744336859087ab 0x18443a185a0889b)) (q (w 0x43a27ec6190b8e 0xd8c311410f8916 0x1b7a29ec5eb0bee 0x17363f585818ae6) (w 0x14ec32e823109f9 0xfac2e686270ada 0xf5c2b986b107ca 0x121c1ba816502c2)))))) (q (q (q (q (q (w 0xbc414a812704f2 0xd8c2f845eb821e 0x1eec2c0840b0bce 0x18022f3c3db043a) (w 0x8cc07c46258c6e 0x10a418a83d70052 0x14fc33586ad0946 0x16042be857707c6)) (q (w 0x8742f387eb0926 0x121c1ba853d0012 0x1734303423386ae 0x179e1f283df0b03) (w 0xa541ba85eb0466 0x1b6c09387150da6 0x8ce13c810f05e2 0x25412681bb00f1))) (q (q (w 0xe4c10e8391012e 0x15b42c186108723 0x1ec42b985cd0c3e 0xe441f283eb07be) (w 0xe461c98375043a 0xe4401485e70f55 0x9e424382330162 0xbc414a82c306ea)) (q (w 0x1872119c481021e 0x181a1c8c6230e0a 0xeec2a0857f0926 0xf5c2b9456d8fd6) (w 0x173601382408b07 0x1d2412582510cf5 0x84c3df456d8ada 0x8c42c1856c8bcf)))) (q (q (q (w 0xb0c0b081650046 0xe141ba8279051e 0xbc428883570706 0x43c11980270896) (w 0x160425e87488463 0x8c414483d70fae 0x9c0b281610896 0xe141c1837504f2)) (q (w 0xbc4288823306ae 0xd5c3eb4231821e 0x43c178844b8a22 0x1f2410986c88adb) (w 0x92c0cf458385e2 0x160c120802508a2 0x1eec18685ad0426 0x8741ed83e90ae6))) (q (q (w 0xe1430482310682 0x121c08782f104f2 0x92e119856d0582 0x2a2c1c4ad033d) (w 0x115401d85eb81a6 0x160c12080ad0152 0x173c1f183250426 0x15b4144824b0f16)) (q (w 0xe0c1a0821d04f2 0xbc41198487070a 0x176201dc231021e 0x2a619285d30dba) (w 0x11dc34c824301b1 0x4a41f3817b097a 0x93c12480d88487 0x6a206cc665078e))))) (q (q (q (q (w 0x4a41f080d9065e 0xa3c00482430b02 0xe0c1a0837504f2 0x14441198487070a) (w 0xec118810f05e2 0x4a6109819e81b3 0xfac1ef80a903ba 0xdd413c803b01b2)) (q (w 0x8cc1c2834105e2 0x1e6a01dc487021e 0xdbc01d40d982ca 0x14441ab403b821e) (w 0xee245803a821f 0x17320b2c1c90341 0x1042d44231804a 0x176a119c5cb0bda))) (q (q (w 0x12d434c4243864a 0x92e1f4828e8493 0x93e30b83b10721 0x5760ae81570289) (w 0xd5a197c3e5051d 0x123c01d43918f96 0x183421a86148077 0x10bc216860a88ab)) (q (w 0x1ccc239445588aa 0x103c1df86170186 0x171410f87ba8adb 0x1dec1ac45838bae) (w 0x182e17885cd86e6 0xa230fc2db0c55 0x3dc005831500fe 0xfcc38c83cd0796)))) (q (q (q (w 0x1dec0dc81b3021a 0xa3c1b9801905d6 0x1f34315407f8696 0x2a18ac291021b) (w 0x175a024c6570092 0xc362d68325061a 0xa341a385730092 0x1fc30483db07d2)) (q (w 0x1cac2bd4049862a 0x194c2e9407f8b82 0x1dec1ac87d68c6f 0x18fa329c3730032) (w 0x184430c85c7086a 0x194c14746578bb2 0x1f742c146538696 0xf6c1f485730c12))) (q (q (w 0x9e418a80490ca6 0xc32024c4870076 0xf6c30485730bce 0xbc4369828f0496) (w 0x18da024c4870092 0x171a125c07f043e 0x1f6a18ac5d9043e 0xa441b785c785b6)) (q (w 0x194e3c887d68c6f 0x19ac32b824b0949 0x19b62b585690d26 0xd6c033821b0ab5) (w 0x11cc0dd834705b6 0xabc32985830cda 0x18dc1ee87d7073e 0x9e414782910c12))))))))) (q (q (q (q (q (q (q (q (w 0xc3231bc36f0726 0xdbc31886090c3e 0x14fc2b6430d8ae6 0x118c21484a10b12) (w 0x1e40cf825704aa 0x11cc0dd85730726 0x103c0e0859a84ab 0x87c2e0456d80fe)) (q (w 0x15fc252844d0dc6 0x14ec2a0866b0cba 0x19c2ad81fb0ada 0x6ec303835b04aa) (w 0x1f1c23982db0c56 0xc3430485830cda 0xaf416083db07d2 0x9e41b786370586))) (q (q (w 0x121c02483930076 0x15ac349824a8093 0xc361268473062a 0x15bc2b6c6b30af5) (w 0x185c31185c50816 0xd4c1e445838bae 0x1221a9c65d0c82 0x1c4c3bf40498902)) (q (w 0x187e33384728793 0x7d229bc21f0a6d 0x70c30f46378402 0x16443be85a70ba2) (w 0x1222d3c3250bae 0x1f1401440498916 0x2c04080f30c3f 0x14fc12586ac8103)))) (q (q (q (w 0x1ea412684950afa 0xf1c31587cd0726 0x14bc0d181bb03f6 0xfd43f5827901ae) (w 0xe8c3e6424d8036 0x1404086538c56 0x6436d86d3049a 0xfbc1fa82bd0526)) (q (w 0x194c047861e8103 0x1b6c369800b01e6 0x1f5431540f3857a 0xfbc04080f3000a) (w 0x2063ed83f5057a 0x1282079c10d07e9 0x30406186090f6a 0x9e41c987eb0016))) (q (q (w 0x1401a824c8c3f 0x57c1d6835b0c3e 0x3cc189844f0046 0x10a414983f5057a) (w 0x3ce1f780810796 0x1ca4126c05b0015 0xd6c1d1839f0052 0x187e1fa82bd0f9a)) (q (w 0x8cc2fc836305a9 0x3cc06e861f07aa 0x206149801b0102 0x180a06ec6f10015) (w 0x34c39980f38cd2 0x376127800b01ba 0x14e4079c1bb01e5 0x4ec0d140dd81ba))))) (q (q (q (q (w 0x14ba09dc0d30182 0x3741e5813b01e6 0xb6c1ba83410706 0xfd415e83ef04f2) (w 0x6c2040c7db0102 0x202035c1b900d6 0x1822040c049090e 0xe4c3d480dd8fca)) (q (w 0x49c13c864d01e7 0x4ee243829107c6 0x2c22780eb07ad 0xdc0128023055a) (w 0xdcc1a3864906b2 0xd2c09d83730ef6 0xa3c00c848707da 0x68e0308758806f))) (q (q (w 0xb6c10d817104b9 0x68c2c1830d0376 0x12fc1d1839f0052 0x1acc12541a38726) (w 0x18240d187d68373 0x121c13c828f006e 0xd420a40378276 0x170a01ac7590daa)) (q (w 0xd42df83150206 0x1e2c30485cf043e 0x9e401b83e3068e 0x67201ac13b090e) (w 0xf8c2c0403781aa 0xd41ba82f1051e 0x12401d82790102 0x12606780c0806b)))) (q (q (q (w 0x16fa040c0cf0221 0x175209dc5d10ade 0x4ec21785c30ade 0xd624580348277) (w 0x68e2e084370b85 0xd2119c1890b89 0x52c08e40358902 0x14da08ec1f503e6)) (q (w 0x1752127c1890382 0x4ec25042ad8de6 0x2bc05383728277 0xe601c800a857b) (w 0x1062e980410b61 0xab637282ad0ba5 0x170216ac40908ad 0x93e2e9859b049e))) (q (q (w 0xc5627e86fb0cad 0x6f21b0c3610bdd 0x119435641bd8822 0x15f42bb853f0cd6) (w 0x122c30385e10aea 0xdc40ce839303f6 0xae415e80df0ebe 0x77436d827909f6)) (q (w 0x14ec32e82f686c7 0x122c3f585730776 0xec13c801b06c6 0xf9414986d3090e) (w 0xd414883df07d6 0xf941f583df0fb2 0xa4624380350522 0x168c2db81bd0b91)))))) (q (q (q (q (q (w 0x6f62ed86270c42 0x10217bc53f0af5 0x6f4020c2ad0ada 0xdc616d829086c7) (w 0xd041c185eb0349 0x774109853906e2 0xa44146803507d6 0x121c01a83eb0fb2)) (q (w 0xa3c17882da86e3 0x181c3d782988797 0x19c12d42998c12 0xa4157817106b6) (w 0xa642e683a3073e 0xfc40f383470916 0x6417883cb0436 0x9e41b8834b051e))) (q (q (w 0xd414884870076 0xabe25e86be8437 0x174a10dc0350436 0x92c251871b085a) (w 0x14fc335851900fe 0x7ec24a857d0aee 0x1ec011817f04b6 0x180c1b98649011a)) (q (w 0x1d841e0407b8726 0x161c29f86790aea 0xf2a03fc2ad0b12 0x3d43dc408d87be) (w 0x92e0e881b30362 0xc94020807b0bb1 0x7a402381bd0fd6 0x2341a3848b0496)))) (q (q (q (w 0xd2c147801b05e2 0x86c1ef83d907c2 0xd401d82790522 0x13a2020c481090e) (w 0x1ba4207407b829a 0x6f633c8574811b 0xf5a10dc48f0081 0x1942125c30f0626)) (q (w 0xe7c3eb42918386 0x185c0468622855b 0x74146862a8697 0xf2e320843e86e3) (w 0x118a1eac4550941 0x16c2204c3050626 0x1772046c5b5011a 0x10cc2bd436786ce))) (q (q (w 0x187420386170c3a 0x32c2c944158c2e 0xc342c1443f8b52 0x96c0dd81cd0c12) (w 0x1f6a232c3f302fa 0x18240dd830d038a 0x15ec1cc85b2892b 0x167c2c1840b038a)) (q (w 0x12542eb86230c2e 0x6ec23283dd0c12 0x76c2d343998ab6 0x156c1cc83db07d2) (w 0x8842df43998726 0x4440df80df0b82 0x11940fd8793011a 0xd6c16d806900ce))))) (q (q (q (q (w 0x160c18681bb068e 0xe7c1d180290f12 0x241f9817d0fae 0x121c304839304e2) (w 0x1f6a046c2790916 0xa2c04683dd0bce 0xd9c2f2408d890e 0xa43c485830517)) (q (w 0xfcc3eb82ad0746 0x122c24386090726 0x165c0e085ba855b 0x3dc2c1830d06ce) (w 0xe8c014844307ae 0xab41ee87d7073e 0x18241c98271011a 0xec13c848b090e))) (q (q (w 0x952046c21b091e 0x160c18a866d00ce 0x18c430485a70726 0x84c315835b0732) (w 0xb0416182710076 0xfa42d38289050e 0x9e4243848b07b6 0x236247821b011a)) (q (w 0x19e412e81fb0ae9 0x128434a85870376 0x10a40ac8279082a 0xe8c01480ef07ae) (w 0xfd430487d7073e 0xe4c3d4827107da 0x3ca07bc4bf04f2 0x165a079c4870916)))) (q (q (q (w 0x10540d1830d0382 0x68e256839682b3 0xe4c0d181590c11 0xe8c01480f307c6) (w 0x3dc14487ab0c56 0x9e4243848b011a 0x1204247821b0076 0x23c1a38560811b)) (q (w 0xaf41af87d6811f 0x123c1388373011e 0xa24086408f84e6 0x23610d808d011e) (w 0x17442c8851d0b71 0x77424583250ba6 0xe4c24f84770cca 0x11dc0ee8242811f))) (q (q (w 0xf9c25e808f090e 0x23e247808d07b2 0x14fc3f585730775 0x1f9c13c83d50b12) (w 0x9c400482790352 0x3de1f0829881e7 0x1dc20acc3eb06c1 0xc4c22741a383aa)) (q (w 0x90e1d1839083ab 0xa2412180f70b8d 0xa2121c27104f2 0x1f7a12ac39f0746) (w 0xd841ef80fb0572 0x564303800901e6 0xe4c0ea824304aa 0x5663f5836281e7))))))) (q (q (q (q (q (q (w 0x1e040ac81dd00fd 0xfc430486070fd6 0x5660dc83d480ff 0x68c30486070f66) (w 0x1fe13c807f07c2 0x1843f681590629 0xfac1ef835b0c12 0x9c01183ad00fe)) (q (w 0x9c401d827901e6 0xe4c10d848b011a 0x1fe243848f011e 0x113c0d481d10365) (w 0x19240128023057a 0xa241ab80f707e2 0x24247827104f2 0x23e1578273090e))) (q (q (w 0xfc43ed84fb0351 0x3cc1f087ee81e7 0x9401182bd089e 0x9624385610c12) (w 0xf7c079c7ef0c11 0x121c157808f004a 0x120403f8373091e 0x9cc138808d0916)) (q (w 0x9601d821b0012 0x8041a5403b86de 0x1fe2d986230bae 0x165c046c1c10b79) (w 0x3de1f28294811f 0xd20acc3df0529 0xbc4087848f0406 0x14ba01ac0250076)))) (q (q (q (w 0x123c054810f83c6 0xf9c19780090916 0xd04178837504f2 0xd601a8025070a) (w 0x123c02082890531 0xd428883570916 0xe1401d82f104f2 0x185a01ac487004a)) (q (w 0xa2054c5f10742 0xec08641a380ba 0x94086c2f1052a 0xdd42c041a9806a) (w 0x6a407b82790916 0x120401a802505e2 0x124c17b857c806b 0xf6c3f5853d0152))) (q (q (w 0xd5c1018279052a 0x122c247804104e2 0xec01282f106ea 0xe14086403b806a) (w 0x1f6a01dc0250076 0x24243848f021e 0xf840ac828f0682 0xbc401a803b07be)) (q (w 0xaec30b4025804a 0x76c31c403b8c1e 0x2a614f82768083 0x3de11d82390051) (w 0x436222817502cd 0x10d431f818f0b1d 0x63c2cc410f849e 0x1d0c2c6410f821e))))) (q (q (q (q (w 0x43c2d885af0b4a 0x15a42a5866b089a 0x106a087c7350ae2 0x60c0f841598a36) (w 0x6fc2de41a98402 0x11cc0eac5ad0373 0x86e1cd85f28407 0x170a11cc0590015)) (q (w 0x2a11dc5d50c7e 0x32c3844243853e 0x43e247810e849f 0x1df40f683350739) (w 0x1b8437183ff087e 0x139c20587c30e12 0x1c2a0f6c6930cf2 0x11cc2ac80df0376))) (q (q (w 0x151c2b585870dce 0x15cc21a848f03da 0x1ef42d7410f821e 0x15cc08781ed8b32) (w 0x63c276410f8c02 0x63e2ac82fd013e 0x151c2c387210575 0x542934255886a)) (q (w 0xb7c099808b0262 0x1c2437086e30cb2 0x1a4c33c84e70f86 0x16541d985aa802b) (w 0x95415d84a1069e 0x102c00a85470b0e 0xccc2b982b3086a 0x174a00ac57303da)))) (q (q (q (w 0x15ac34b8553091e 0x16c42cd81c308e6 0x561f9810f002a 0x152c335818f0575) (w 0x15c42b480e301ca 0x70c23986950846 0x18642d084c50b6a 0x5624080150c22)) (q (w 0x7bc070826d0ca9 0x9bc14d40e1831a 0x13ba087c2fd06a2 0x14ac114810f01c2) (w 0x38c01084eb0a3e 0x27c17e84e701ca 0x15ac21a84230d2a 0x15642b8854b0576))) (q (q (w 0x38623985690cd6 0x38e34986790ec5 0x1c242fb870f09f9 0x1b9c15d8105069e) (w 0x7bc20041318726 0x43c14d84e104da 0x13ac28f852b0452 0x27e17e809f0042)) (q (w 0xa6c167851b0a51 0x52c32a840d04da 0x27e17e834f013e 0xb7c19d808b0701) (w 0x103c06486e10dc6 0xda434986790c0e 0x15042a6809e8193 0xaec2ac81310a76)))))) (q (q (q (q (q (w 0xda406485470b0e 0x70421a85730566 0x14fc3848606813f 0x12841108589020a) (w 0x384240809f086a 0x151204fc5730566 0x156409982df0116 0x1b8437182bb029a)) (q (w 0x152c3358709081e 0x15c42b486930cf2 0xd5c2ca40c98ad6 0x151c15d8297069e) (w 0x32423981bb01c6 0x38624083930b42 0x22c17d852d082d 0x1b8c32c82df0266))) (q (q (w 0x14fc3608709081e 0x161c27386790b12 0x12042d0408b8942 0x162437c82bb0116) (w 0x10d404f80e10942 0x17fc00a83f306d2 0x8241bf40158c02 0x10642928778813f)) (q (w 0xeea070c6790d26 0x122c00a410585c6 0x1c3c10140158c0a 0x17fc0648600821f) (w 0x541f4828a8193 0x18b408787d68263 0x6c225839307d2 0x43e1c9801507d2)))) (q (q (q (w 0xd0c01a82f3084d 0x122c064810f0706 0x171201ac6070262 0x18fc06f821d0362) (w 0x151c2c386e70946 0x123c2eb81d901c6 0x32630784350c46 0x128c17e8159059d)) (q (w 0x1544335803b07fa 0x15f42bf85770df2 0x1fc388827f04f6 0x3242d9848f0bae) (w 0x122c30b840b086a 0x183c2f18623075e 0x541f48369006a 0x12840458244806b))) (q (q (w 0x128201dc5df086a 0xadc15d407f8e9a 0x14fc37c8601081e 0x122c01d807f0b12) (w 0xda400a83e9006a 0x137200ac6070bfe 0x16b201ac673039a 0x171201dc5cf0306)) (q (w 0xd610e821f006a 0x44200ac4810029 0x13ba03fc1d901aa 0x22e34986970672) (w 0x32620f82170939 0x133a087c1830abd 0x1822090c12101a6 0x2d43484015802a))))) (q (q (q (q (w 0x4c625d849d04ca 0x1e7a081c1030c05 0x1e8c3df40e781ce 0x1fba099c62d05b6) (w 0x50c1c14015802a 0x5600a86088287 0x520a5c7390e75 0x43200ac4870902)) (q (w 0x794131410d846e 0x4861068120829b 0x56622282370961 0x4a20c6c17704b5) (w 0x2b403b418f83b2 0xb7c08240a38146 0x12f435f8014820b 0x181c3f88103002a))) (q (q (w 0x170c3f4823a8207 0x186a0f6c6150b3a 0x17fa0f7c4550856 0x14fc26341038206) (w 0x7b622a81ec8407 0x11ec081c4810205 0x40e0818478841b 0x8320e5c1cb08f1)) (q (w 0x1f62106c1e9097a 0x83408181dd03ce 0x12d423d4103890e 0x43e0878506841b) (w 0x7b43064197832e 0xba421241ed8c42 0x40e24081028443 0x19f2015c02b0239)))) (q (q (q (w 0x12dc0ac422983ca 0x32625d80c882b3 0x7ba11dc1830c6d 0x5dc03f41ef8786) (w 0x246107809080ff 0x1aba0f7c45303dd 0x55407f420f863e 0x6d2122c119022a)) (q (w 0xfe430042558d3e 0xc8a136c6030bba 0x9be16582c905d6 0x5cc138c0ed022d) (w 0x75c12a874682e7 0x3fc08b425580c2 0x9ee3ba827684e7 0x1572081c48f0205))) (q (q (w 0xf3a13fc3eb03d6 0x182214ac3d30cbe 0x1e741b042998e8a 0x56c0af83d08537) (w 0xc3c18983ce82bf 0xade36b8028855b 0x148215cc2ed0645 0x9423c42bb83c6)) (q (w 0x78c0a181e30c5a 0x512012c2db009e 0x42e0bb825b0216 0x4620a1c04f0349) (w 0x19ea0a2c17901aa 0x1c8a129c25304ae 0x440b942bd83ca 0xf6c00a417383a6)))))))) (q (q (q (q (q (q (q (w 0x984038825c8583 0xad41a9853a80e3 0x9b613685e484c3 0x18042d6846f0b2d) (w 0x49609c81248587 0xb3e11480bb01fd 0x53216fc0bf01f1 0x6f42b5414d8166)) (q (w 0x10b432741bd88e6 0x7ac299810285d3 0x7ae0f5853285ef 0x1e217dc3270bf9) (w 0x14602881e30126 0x13bc26f80a10701 0x1b8c08281930412 0x33433c83b10dc2))) (q (q (w 0x24e3498709018a 0x33638e80f105a5 0x3c6158800700c9 0x19406880e90229) (w 0x8c07841058016 0x72078c0ff004e 0xbac0c9c2130f42 0x153c16582c9016a)) (q (w 0x96a0f1c1e50022 0x8c0b881170d3e 0x6bc07f42b1804e 0x6be158811704b6) (w 0x3be0778171022d 0x636109818d0039 0x12c16582c905d6 0x2cc005854f0542)))) (q (q (q (w 0x443c38057015a 0x19202bc3e303ca 0x11418386a30d42 0xa415281e30596) (w 0x441f180ef00ae 0x5dc0d7405783ca 0x1ee41438213003a 0x41415186ea815b)) (q (w 0x2406886c70052 0x1940b88270835f 0xb2414e829f0052 0x19c0d787b9015a) (w 0x4402780450096 0x90a032c05703ca 0x34407680f100b6 0x440b88229022e))) (q (q (w 0x2b60f1805703ca 0x16412280d506e1 0xc0c08282cd000a 0x2b401482a3053a) (w 0x153c0f180b50d06 0x15c0f2801100ca 0x1d94341862a80b3 0x16602c80b300be)) (q (w 0x196315820d01e5 0x2b6068821503bd 0x63a076c72500b1 0x13c1a482db05e2) (w 0xd5a076c0ed01e3 0xa40798105874a 0x1ee4068818f81ce 0x153c025818d050e))))) (q (q (q (q (w 0x17c1f481e50022 0x4cc02c812700ae 0x18bc00541af81da 0x3fc03f801c83c7) (w 0x9c0f18009050e 0x2c06880e683c7 0x78c0148193050e 0x440d78067016a)) (q (w 0x18402d805703ca 0x6720d7c0ed00be 0xa8c163831b0426 0x2c06880e70052) (w 0x12c033818c83c7 0x2d40c9418d83ca 0x1e940f2818d0a9e 0x6bc0f1829f058e))) (q (q (w 0x17c02d81e50022 0xc0416b418d81da 0x64e38a827705ca 0x79402580b50a9d) (w 0x1fc0ae80fe835f 0xa1c109801d01aa 0x2414f8193058e 0x1641f580150022)) (q (w 0x3b4030813300ae 0x49c0c74193835e 0x64c00581e301a2 0xfa40f280110842) (w 0x3b4099805f00b6 0x49e0c6805900ae 0x8dc01482a30209 0x63e2468240820b)))) (q (q (q (w 0x2c14382d10151 0x44403f80d1003a 0x4140c7817102c2 0x6bc03081e50022) (w 0x49c076805f00b6 0xa1c00e40a9831a 0xc1407f82c700fe 0x18400883ab004e)) (q (w 0x2c14f847d00be 0x6bc054805b015a 0x1641f5801501da 0x2c14f835700ae) (w 0x3b402d80a9015a 0xb1c1f4827a80af 0x8a202cc2870592 0x7406a81770e4a))) (q (q (w 0x2b4005835d00b2 0x1d4022804f035e 0x1fe00881e500ae 0x85403884b90c55) (w 0xa740148171053e 0x13c056800b0166 0x440f28075008a 0x18aa038c057057a)) (q (w 0xa7c038869f04fe 0x2cc14e802902e2 0x13c056800b057a 0x440f28075008a) (w 0xeb2038c07f00ae 0xa7403fc3a9090e 0x3540ef40a9853e 0x1c40548059003a)))))) (q (q (q (q (q (w 0x6bc10a80ad0016 0x440f28075008a 0x16602b82bd0166 0xa2038c35b00fd) (w 0x1c2054c0d101ce 0x90c02b82bd0166 0x1d4022807f0152 0xaf4059801103ca)) (q (w 0xe94315407180ae 0xfa41f183eb01e6 0x1d402780710e5e 0x16402b801103ca) (w 0x1d4027862a80e3 0x1fe02b801103ca 0x94c12c81e104e5 0x1fc1f584310e3e))) (q (q (w 0xaf405981e50022 0x8a203fc02700ae 0xc6c00e80d502ee 0x441f182a50596) (w 0x15c362807f035e 0x90c1ae407f80e2 0x7418f8064815b 0x6dc0a9824501aa)) (q (w 0x2b400582a10052 0x1c403f80b30152 0x1140d7804f00b2 0xaf400881e500ea) (w 0x2b4027872500ae 0xaf4059807f0152 0x79403a804500e2 0x7202cc0570022)))) (q (q (q (w 0xb2413782eb028a 0xa2032c72502a6 0x440f283e301de 0x1fc02b82bd0166) (w 0x2a4056805900ca 0x114059807100fe 0x1d40d782bd009e 0x15e02b81e50022)) (q (w 0x79400882cf022d 0x8a407580da80b3 0x15c0be81e50f4e 0x28c08540658022) (w 0x1940a08139027e 0x1e9c11480290166 0x440f280ef02fa 0x1c625c869880cb))) (q (q (w 0xa3a03fc7770c0d 0xdc00e40a38712 0x175435585d0806f 0x2b60af82de8153) (w 0xe3a06ac48d0c01 0x18d420940db802e 0xbc41c740e78926 0x144012862d05b6)) (q (w 0x1d5402f8798804b 0x12e401240518cc6 0x3b63cb825a804b 0xab414a80af06b5) (w 0x133418b8704815f 0x41609b811281ff 0x42e0e080e50ed1 0xa2088c72f04dd))))) (q (q (q (q (w 0x85412f4113847e 0x145c085412783b6 0x2ec07c41378e86 0x17c15b879c81f3) (w 0x1b0c1ab835900b6 0x4fe0e4874680b7 0xda072c0e50d0d 0xde0ec872d0426)) (q (w 0xdc17982f50685 0xbcc14d8276828b 0x34400584250442 0x1b440ce80450282) (w 0x5140ec8057042a 0x19d404a813081a3 0x7640be84bb0d22 0x11fc0684131842a))) (q (q (w 0x2bc1ab40d18262 0x33c0828048815f 0x16f42b785ce8093 0x4c615c8152820b) (w 0x69a0a2c4830b9d 0x5fa0a9c18905b2 0x55e12f826502ae 0x5560b1815508bd)) (q (w 0x3220afc2fb0bd9 0x5e00d8017071a 0x180a0b8c33306c1 0x39a0bfc601080e) (w 0x3ca073c2810822 0x9e421b418d897a 0x64e1cf8356831f 0x69e2ff874d0c11)))) (q (q (q (w 0x1c620d7c2f707e1 0x9520e0c79d06aa 0x18c4155870f0162 0x77c03181c083bf) (w 0x18e0eb870f0c62 0x7060c080cb0dd9 0x1a620b2c04f02c9 0x97a012c013004a)) (q (w 0x1404141d7843a 0x1e0038082800b 0x2a022c0450015 0x6bc00a400b808e) (w 0xd626a8034808f 0x22a041c1cd0199 0x662045c46908da 0x1ea066c187007e))) (q (q (w 0x73412e407b81c2 0x22c0a441af846a 0xaec012408b818a 0x272062c1eb004b) (w 0xf8c00a41df8302 0x1ad421c83c483c3 0xe4053800683c7 0x1c0538004800f)) (q (w 0x2fc09286bc800b 0x6c400281f902b6 0x2440e2822b0d4a 0x5ec00e40078416) (w 0x24614683488073 0xc82053c40b0c01 0x119c22840bf85da 0xc74165412588be))))))) (q (q (q (q (q (q (w 0x6ce22481b282b7 0x5cc39780a50051 0x296008870f0dea 0x173a0b9c00b00e9) (w 0x72416e42218912 0x10c000802a8393 0x8d61f186d88057 0x16f430482990c7d)) (q (w 0x159c31f80a8847f 0x15c42b4854b0cd6 0x7be0f786128153 0x832121c7070531) (w 0x12342e7420d83ba 0x68e1cb81a2848b 0xb1c16682a70029 0x94e1bd8684802b))) (q (q (w 0x180a12ac01f00f9 0x966157867905f2 0x1c44137c485014d 0x2dc11d42718cf2) (w 0x6a2050c36b0142 0x284264412d825a 0x125c38884e50306 0x2e2050c6790402)) (q (w 0x26c0d486bb04aa 0xcdc01f84ef00fa 0x125c38884e50306 0xddc33c809f0402) (w 0x13cc27f802b023a 0x52426584e309ee 0xb8c272818304d2 0x80424b80890e22)))) (q (q (q (w 0x1a5c100819b0cf2 0x19e438880a707ee 0x9a4265402b8306 0x125c38882e309e6) (w 0xb402186790402 0x125c044802b066e 0x60c100819b0cf2 0x28426f402b8d2e)) (q (w 0x80424b82e306f6 0xac33c8711026a 0xcb41958002805b 0xee408e84ef09fe) (w 0x4d427286790dc6 0x7c04d812c8007 0x1b8c08e803300fa 0x132c27b84e50306))) (q (q (w 0x125c17184e309fe 0x19e438881350402 0x88c03e401f8056 0x405b81f103ea) (w 0xee4277802d003e 0x13940c184cb09ee 0x125c171802b026a 0x7e33c87110402)) (q (w 0x6e43a380030bdd 0x8ec0dd821d016e 0x7c04281ff03e6 0x8040c18711092e) (w 0xac27286970cf2 0xc12c86048007 0xf5a001c2710c12 0x9d43a8401f888e))))) (q (q (q (q (w 0x10f4245840305ce 0xb610a87ce8057 0xce0bb80e90101 0xfe0be81e50f1d) (w 0x1f6059878d0579 0x2ba040c3e90d4d 0x1b3a042c3e3054e 0xa2044c05d0f32)) (q (w 0x244109409b82b2 0x18fa048c04f0f7e 0x15c2cb40a18852 0x244315408d811a) (w 0xf5c1f7409188e2 0x3b205bc313015f 0x7ba05cc0270462 0x11cc0f680a908aa))) (q (q (w 0xeac1ab8297054e 0x1e5c058825a8153 0x2e405480230ee6 0x76c241847f033a) (w 0x11f410a85bd011a 0xd62011c0570122 0x2cc048847d0756 0x8c0ed86d100ce)) (q (w 0x3e405b872e8153 0x2a401382a30d8a 0x1b440ce806f00ce 0x24402b81db08e2) (w 0xeaa011c023042a 0x19c16383590546 0x162a054c0b300de 0x2a409380d90e2e)))) (q (q (q (w 0x107418f849d05e2 0x12ec00b819f0082 0x4cc0ed847d0046 0x5e24082150122) (w 0x1452011c68b0275 0x18241ad85cf00a6 0x123c01182a7090e 0x2442de808d0726)) (q (w 0x3ca011c4870c12 0x24400b8487054e 0x106048802306ae 0x2a61ae8067033d) (w 0x67c05bc06706b5 0xd6a05cc1db0426 0x2e418f82cb00da 0x1a5430440b98582))) (q (q (w 0x121c12b82ef0852 0xb9c30540ed833e 0xe4c1ac806d002a 0x2340ed831f01da) (w 0x11c4160848f016a 0x244151802902ea 0x3b60ed81290166 0x84c00e80d30339)) (q (w 0x1184050844c81f3 0xc7c00a82f30916 0x152c335856701f2 0x11423985710ad2) (w 0xa40ba80ed00de 0xa5c153829f0546 0x104160848f0172 0x15c0ed80b50166)))))) (q (q (q (w 0x121c04885bd011a 0x4bc1fd401588e2 0x13fc277871b03ee 0x1540108031005e) (w 0x1d040a7809d05fe 0x62431f856f043e 0x3942c8402189ca 0x402a402f8ba2)) (q (w 0x87c010809d05fe 0xbc0c4863f0ade 0x152c33586410ace 0x11cc2b585710ad2) (w 0xb2c034835a8003 0x121c1a68001052e 0xbe18f84710582 0x11cc0d086610ad5))) (w 0x76c13c848b0ae6 0x31811a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,42207654280948625786498301526639312951),(1,229256563482677),(2,119857237680279),(3,1053962172122980533),(5,117111008805013),(10,8080579227877591228537),(11,1139521218858623097),(15,1058472919313989790),(16,8458710684609197477786517288443938),(17,72543777411133456470417529),(18,1121523315103932584),(21,72846488553457669969060010),(22,139100503318692),(23,22016433296117636810624769874541956859556656513079),(24,569518614176377254226450088057),(25,6789226072976022331528),(26,626470505186066960744297521211),(27,117111680049321),(28,132504842805404),(29,12483723315),(31,132504641413286),(34,106664775925909),(35,1080992019110387912),(36,8560068465856640999560),(40,132506655056073),(42,51509836397080758508655971241354838034),(43,13490364585),(44,70126183945245990998884521),(45,1085495069049077975),(46,1499295),(49,136904701567159),(50,8892375605648972914857),(53,104465886920853),(56,16980582581),(61,69293758047160790948467864244087668764),(62,905330189072089247),(63,138553096568925),(64,9445818464107209760937),(65,127558852468905),(66,127008023060649),(68,1085495069048905911),(69,1878047777616207907),(70,905323592807292985),(71,100066833408057),(72,117661234536569),(73,1878069771271569461),(77,1148550411030479006),(79,1711436583582212125),(81,9335047913926093742274),(82,8892375596852544200873),(83,15704498285),(84,67103315980379706965270689),(86,8560329681782189654183),(87,74962256325247207124304038),(91,118210788860053),(95,121510062309576),(98,136904701550773),(99,120960573808661),(100,139104395952301),(102,11363577186163292930067),(104,1139541013356257449),(106,1532010),(108,9445818463005819003055),(109,1135028616763637933),(110,139654084739197),(112,229256563843149),(113,1878102211830980715),(115,37783101241495719929880617),(119,8560329682881969725576),(120,14295670953),(121,139654890127590),(123,113262516986039),(127,4077254595697632827685315170549852),(129,16711991515),(130,1720477324451766366),(131,752757008528485587979675664392),(133,93696437038120666986373161),(134,1148550407876067494),(135,1391666166430654517),(136,8855482113103171731592),(137,1148531167496429742),(144,77682376290324982141395107),(146,5192925804921273150664215358734510),(152,594281345041017867529325453448),(153,1745077),(155,38387859366772102945759273),(159,118210252169397),(161,959370087072440484),(162,2072634),(165,38387453497865138430500917),(166,1153025970024030367),(168,13909417057456738754619),(169,29621708125842119395303462),(170,9445818463007429484711),(171,77380107739269544325480608),(172,140203907596463),(173,8892375592454497812616),(174,8707723493685574607012),(175,1144034166347645011),(178,117110270763172),(182,6166585459806601243530703592038436),(184,14362935381),(185,7859186774893921484936),(191,16108044397),(198,1157564759124418790),(199,887278953164529758),(201,120410953343174),(203,242661032893111665791353634836),(209,1040444776372437175),(211,139653682085999),(214,6752323574330410852500),(215,9445881487010645278889),(217,113262047191190),(219,100617059377302),(220,100063678767157),(222,8855491066420986871864),(224,3984938117768413618217),(228,117110606323893),(229,136904768413877),(234,100067638714425),(235,1153024871049199679),(239,115463853326510728799494175),(240,1117020815391006889),(241,14094924830806597451855),(245,16711999657),(254,8855482102657811251336),(257,231454446247972),(262,140204444549301),(263,77380587593332631518388400),(265,13691756725),(269,1080981572541161584),(272,2089018),(274,623996742056138889707432247420),(275,1630372891680661546),(276,1044945626281091236),(280,1144028117624897718),(281,1116992771199557683),(282,69822882502625414641688712),(284,106664910143639),(287,14094456518576549838907),(289,136905305702511),(290,1925178),(292,17114800309),(293,127008559980710),(294,118210520432791),(295,1603350194001715241),(297,4612231004014105788445),(304,59318990067184335194146815802289307686),(308,208915598319661),(309,132506654728361),(310,1603413424444440776),(311,17113784429),(318,3136257265096450080786),(321,26106159122),(325,14228717689),(328,4464553455988146249764),(332,139654084771951),(343,2040049),(346,486442641329258546),(350,110512261300374),(352,1117025214377189577),(353,1603410122285318257),(362,13577366650333441122352),(365,14765695157),(372,1630372891680661578),(388,12617949332),(392,1076486768202145989),(396,4612172461069388365874),(402,139650057699387),(431,986406529182982294),(434,14362935417),(444,1769983379275210796),(446,136905372786872),(449,121510733455532),(451,1085494517682479270),(453,139103053717676),(467,140202699579566),(473,544994935116832809),(474,544994384287301682),(475,1612349146919657510),(483,824258248886730900),(484,102266796671027),(485,15237262836703349227542),(516,9445818463006825767088),(529,544996034964029478),(536,136902688039081),(537,1607854893543809118),(541,1148550411634417830),(548,13825990839),(550,886441843551989962457528729658),(570,140754200355017),(608,213859441066002),(609,563016481458847800),(611,195720318345252),(613,220457182003228),(616,3481897),(617,3547445),(618,2072825),(620,3285257),(621,213310356422684),(625,222656205258780),(631,229254751731762),(634,136355146301539),(636,2924841),(641,3285297),(644,20737630264),(645,1044945627757707433),(646,1040432681274646678),(647,127558851878951),(656,136904701452472),(664,14021128846211247677481),(666,3449173),(671,3449189),(672,3481957),(676,1603340847884443689),(677,3481959),(678,3383659),(679,905324691513933972),(681,11363757331797856657449),(682,14429937847),(684,1720444883825385534),(687,227055728476210),(689,1720444882751307807),(690,128658296414319),(695,1720444882952609847),(697,15705358435),(698,1711499815500619836),(700,127006143865001),(706,122060220735683),(786,195728774144068),(788,14362288213),(789,16644751572),(790,14295793845),(792,14430027959),(793,544989436484976690),(797,126038375449184045097173028),(798,14228717637),(800,3383607),(801,13909124285543915864086),(802,7010609525906457469077),(803,1720444884026613847),(805,216059135492124),(813,136904701288617),(821,3383679),(823,16980582584),(824,4464364296557258113044),(825,16980213949),(827,140200014946454),(828,3416445),(831,1603350194404778020),(832,1080961228892078247),(834,563016480049299512),(836,16712081639),(839,16712081609),(840,139104396091548),(841,3416421),(843,3416373),(844,17181909173),(845,14093884488296753127486),(846,17114800312),(847,113262516822174),(852,196819494158374),(857,3137893),(859,11363446581224343371796),(860,1035941177416278213),(863,2097401),(865,1085495069049020623),(866,999917328669417622),(869,23958855736),(870,116561924366499),(883,1612358492768493606),(885,8560244123836442230920),(887,195720318378020),(891,881506398875245757379910189092),(894,1711436585461571669),(895,1612350796187099206),(896,74962256302719313584382120),(897,563016481123303480),(899,2089209),(902,4685981961960171487302),(903,14899929271),(907,14429970591),(911,140754200109225),(915,1153024871049330845),(919,1044957722989633672),(920,139652608213087),(923,229255087276082),(926,206716306628649),(927,38386272807148185243189276),(928,11437553315291949621270),(933,127008023060663),(935,2072682),(937,16711999689),(939,9150639029325103300719),(941,208915598368813),(942,132506654793897),(943,94569275646117),(947,118209782390950),(949,140200014946470),(951,1044948926493917320),(953,14899929247),(955,119860995530845),(956,195720318345284),(961,38387453497865138430525490),(962,314470019054511214022663528498),(970,102816686727334),(991,14295728309),(1003,16644751560),(1005,139650460450984),(1008,210023767326782),(1013,138554573144173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2438390,get4 s2438390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2438390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb14020c2970001 0x23402b802f0062 0x121c048834d0b7a 0x14418f84710582) (w 0x1ca017c48f0122 0x2018c045049a 0x82c1ab8297054e 0xbc25f802302ae)) (q (w 0x23402b81db0036 0x121c048834d0b7a 0xbe00a801708e2 0xa5c153848f0001) (w 0xd342de808d00ae 0x1822022c4870122 0x152c2b5844d0042 0x15a4320866b0ae2))) (q (q (w 0x17c1af402188e6 0x11cc0c5864280df 0x122c1ad802100a6 0x1440ba825b043a) (w 0x23402b83570046 0xa4247834d0b7a 0x121c022806f0326 0x5401782130122)) (q (w 0x75c252401583b6 0x862388609097e 0x8e12f845d04b5 0x84011821d0fc1) (w 0x5bc34080ae8043 0x97c12d80230956 0xe4c01083a7046e 0x19ac1ab81db08e2)))) (q (q (q (w 0x23402b84730ad2 0x12fa011c0170122 0x9940ae823708b6 0x740b780d304b6) (w 0x1e402f804b0052 0xa8c15f803100ee 0x76c2388023053e 0x59a011c0170122)) (q (w 0xa4090811f01fa 0xd3414b82a30002 0xd6a017c45907b6 0x692018c1f9000a) (w 0x57c2774045816e 0x1132037c1890ade 0x100c2b9806f0062 0xeac18580450272))) (q (q (w 0x116401780a90726 0x15c0ed845b04a2 0x5405980b50b7a 0x19ac2b8854b0ad6) (w 0x24409984730ad2 0xbe0bd83db011a 0x2a402281410811 0x8b4020406f8546)) (q (w 0x1bc1d580290152 0xf6c0bd802f04ba 0x16f4046805703b6 0x2cc00a8091069a) (w 0x10638080a8805f 0x874022813d04b9 0xe4c1d584a50546 0xbc30484bf0082))))) (q (q (q (q (w 0x11c423985690cd6 0x244046805703b6 0xbe0598015002e 0x8dc022c4a904b9) (w 0x740ed83a702de 0xa8c04d406f816a 0xbc03783570082 0x8c05a80b3003a)) (q (w 0x24402b81db08e2 0xb34034819e8047 0xa40ac82930646 0x1dcc2c283590546) (w 0xbe09981db06ae 0xd5416286cd01ad 0x740258073034a 0x96c25b816f0646))) (q (q (w 0x4cc02b81db04be 0x1061d38237074a 0x1b61ad806d0221 0x2d400e816f0089) (w 0xbc1d382370082 0xe425f402f83b6 0x1cc12f825b0096 0xeac1aa80b30162)) (q (w 0x5d425f403983b6 0xa4116825f04b6 0x76c000835900be 0x692020c471069a) (w 0xd64033824d01a6 0xe402080b5003a 0xa5c153829f0546 0x23402b81db08e2)))) (q (q (q (w 0x8c01780170b7a 0x24201cc091002a 0xc22020c03906ae 0x17c1d5872f00d2) (w 0x24400a8023005e 0xe4048835b0082 0x8943f587028047 0xa411681f8805f)) (q (w 0xa5c15382a30002 0xd643b98357000a 0xd342de808d00ae 0x8c00c80150122) (w 0xa40ac802e800b 0x1dcc15382a3090a 0x15c238800506ae 0x5c00a807f011a))) (q (q (w 0x1605e80910266 0x4242ce867f0b41 0x1a4c26881690bfe 0x15ac2b8825b001a) (w 0xfbc239806d0222 0x12bc1d5400d88e2 0xd6c12583d700be 0x4340064019854e)) (q (w 0x1baa006c3a7046e 0xd6c03380690042 0x3423985690cd6 0x2ac0fc400d8726) (w 0x600083ab045e 0xe9c0868485005d 0x3414b82a30002 0x2ec00283090032)))))) (q (q (q (q (q (w 0x76c2388009017a 0xd342de808d00ae 0x4cc00b801500fe 0x15c06b80c30122) (w 0x76c0ce80230036 0x1fc34286068003 0x5c00a800103f6 0x175a000c133011a)) (q (w 0x8f408940058466 0x12741c480368013 0x36a006c21501a2 0xc6c16640158036) (w 0x4f408b4017851a 0x8e40b94019822a 0x1dbc144801901d2 0x440e98017003a))) (q (q (w 0x1d40198238802f 0x32c338402183a6 0xbe152815a8047 0x153a019c09106c9) (w 0x46201bc04d012a 0x49201cc3e902f2 0x11f423f84bb02aa 0x131c24580a68083)) (q (w 0xa5c35485470d26 0xf2a022c5ff0a16 0x14ec2de81b900a6 0xd041df802100ea) (w 0x5402282790512 0x17fc1d780410c0e 0x5dc31580330b5a 0x504061803f01be)))) (q (q (q (w 0x11c41f480110072 0xbc032402186ca 0xd9400883e90042 0x1a4c20186248043) (w 0xb2c2898301060e 0xa402982a50356 0x6040df807d00ea 0x37c13c82890682)) (q (w 0x16f409c80cf0282 0x3bc114801903fa 0x6c00883e3046a 0x16200cc60302ee) (w 0x440988027002e 0x6040df8632802f 0x6ba00dc5ff075e 0x52c0a240278966))) (q (q (w 0x9c3048731085e 0x180c0bb80330b5a 0x17bc2fd8329075e 0x6c2de4027842e) (w 0x17ec00a8329004e 0x642ff801703c2 0x16b42f781770042 0x11c431580370066)) (q (w 0x644101401786ca 0x104424983190afa 0x180c2ff83af0986 0xca416683e907c6) (w 0x17ec303828d05da 0x5c1c1838b003a 0x16b42f7862b006e 0x11c41b280110066))))) (q (q (q (q (w 0x63a00bc1e506ea 0x11f41a186090e62 0x11c4315847f0c02 0x120400b80c90c06) (w 0x3fc1bc85008033 0xb5414b814702d6 0x151c2ab86ff076e 0x180c2ff85650126)) (q (w 0xec42cb83e907c6 0x6fc130401b8c02 0x17fc2de87790302 0x8606f80eb01d2) (w 0x1240f0801b0bf5 0x180405383b10042 0x6e095859708e2 0xc07485870209))) (q (q (w 0x173c30487310182 0x122c24684850246 0xa2400580cf0036 0x181c1a3834304f2) (w 0xcc2d686290032 0x17bc2cb80170022 0x461b284710c56 0x1342cb8017068d)) (q (w 0x441b2828d003a 0x5c1a184710c56 0x46238862b0b2e 0xa4200bc47f0c0d) (w 0x18ac1a280cb04f2 0x4423880330b5a 0xf6c056843a8033 0x6c19282448037)))) (q (q (q (w 0x4042ff86010066 0xac04483650022 0x15ac34983c1080a 0x17fc30083db08e6) (w 0x32c00c83af0762 0x18ac1b2834504f2 0xcc2d680110386 0x3dc3ed401988e2)) (q (w 0x3d403583870876 0x862ac80d48037 0x1ac06f86e701a9 0xc942e78021043a) (w 0x19ac2b8854b0c12 0x6c2ff84730ad2 0x440e183650202 0x1224010c0330b5a))) (q (q (w 0x9c01d8736804f 0x8424385fb0652 0x6c2ff84730ad6 0x70c2f783650202) (w 0x6e01985ad0022 0x604010c1c30045 0xcc2d6801b0b7a 0x64005803d0022)) (q (w 0x912005c4710c56 0x660e185090aa6 0x106408384f90779 0x140c26c84cb001e) (w 0x10c27884f30506 0x6640ca8087040e 0x181a007c0cb0386 0x4401985ad0032))))))) (q (q (q (q (q (q (w 0xca41da401988fe 0x6e0e183850bf6 0x157c269832d001d 0xec4127853b0a86) (w 0x64300801b0c0e 0xd9415986290c56 0x11c401985ad0bde 0x3e00584530022)) (q (w 0x134428284d702d9 0x10642b884e30c96 0x1c0c2398209040e 0xd9415986070d0a) (w 0x16b406584530386 0xec24180110066 0x2c1ba8033001e 0xb8429182848017))) (q (q (w 0x1a4c1d983bf0982 0x15ac2358185030e 0x32c0e184730042 0x99c1448349007a) (w 0xacc314862b0016 0xcc2d6801106ca 0x104400b400b88e2 0xb0c065846b077a)) (q (w 0xcc2d681c30d96 0x2c30180110202 0x1b2c23f82c2801f 0x70c00586030202) (w 0x5e01985ad0022 0x841e08375018d 0x5c30384110986 0x18ac06586cb001e)))) (q (q (q (w 0x11c401985ad0386 0x2e00586030022 0x67a007c1db0285 0x4600e8213012e) (w 0x1a7a00bc0bb01f5 0x6618781b50162 0x18c41c982970e19 0xa0c1df401b8e1e)) (q (w 0x157c1b682e8803b 0x120c30340218a9a 0x39c0f585968047 0x177424885ad01e6) (w 0x9e24f837708a6 0x4c0d2825700f1 0xf432d86990186 0x18f4208833f0782))) (q (q (w 0x114c199849101e6 0x77424f8377064e 0x1bf42be85350a7e 0x8fc2e74013804e) (w 0x17ec031848f004f 0x124424f801301e6 0x9b429d866b0c06 0x1a74304402b8666)) (q (w 0x5c415781e90056 0x1822017c48b0057 0xbc2fd8013090a 0x4e157802b0c06) (w 0x1d4c009402b8d1e 0x15242188596805f 0x882019c5ad0a7e 0xcc2be84990402))))) (q (q (q (q (w 0x180c20880130b5a 0x1ddc0e580338056 0x1c7c2cb40378666 0x83425a85ad0382) (w 0xebc19380370b7a 0x40c2ff80f30bf6 0x10440098491005e 0x16f2017c02b0c06)) (q (w 0x10442d680330382 0x3cc1f585970c06 0xebc3bb802b0922 0x40c2fd83270bfe) (w 0xccc009802f07be 0x124412480f28067 0x4c01783df0056 0x123405340138066))) (q (q (w 0xbe0f287268057 0x722003c48d000d 0x1554005403383f6 0xe61518028806f) (w 0x2403083a50d89 0x4c2f24009827e 0x10624180138c0e 0xd1a021c433049d)) (q (w 0x7ec0b480310c8a 0x115c2f7811b06ea 0x191c11384930aea 0x19ac2a6857f0aae) (w 0xb0c29d85410d26 0x11e41e686030c02 0x1e541be848d0486 0x1c2bc81d10456)))) (q (q (q (w 0x17ec30480410056 0x122401182af01ba 0x8429d4007891e 0x17ea010c0430762) (w 0x940204023891e 0x604010402583d6 0x180c2d685970586 0x182424186070c02)) (q (w 0x940f580070b7a 0x1a240118489091a 0xabc241848901e6 0x8624585fa800f) (w 0x17ea011c47d0c11 0x121c2fd40258902 0x1a7433780f28057 0x1f6a018c68f03d2))) (q (q (w 0x148425a81e703ba 0x1774003803108ea 0x13540c686be8063 0x1c1c3044041893e) (w 0xc3c0d940418082 0x10e03086310e1e 0x1c2e781eb0649 0x4a003c7070082)) (q (w 0x314009c00700e2 0xb6c0094041800e 0xbc40084045800e 0x4600381dd008a) (w 0x4c038801505b5 0x443164015800e 0x11c0038013002a 0xc415984790082)))))) (q (q (q (q (q (w 0x1e157800703ba 0x1c30740118c56 0x5600385b28027 0x1712018c0070be9) (w 0x1c3024041800e 0x11e00387d6808b 0x12024c00709e9 0x1c3ab4005800e)) (q (w 0x7140e68324800f 0x184286404b8362 0xf8c041404d83a6 0x1961f1806480c7) (w 0x222034c3e90149 0xe7c2fd406b87b6 0x1be1b483aa80db 0x1c63b38161027d))) (q (q (w 0x1c3a039c183032d 0x6603086310032 0x173c024832902a5 0x1e1203ac0310082) (w 0x70c2cb4077800a 0x164220806480f3 0xfc1f4817d02c6 0xbe10c802e807f)) (q (w 0x11202cc05f0579 0x12ec017405f83aa 0x202017c17d0d22 0x2cc02c403f807e) (w 0x127405f80d880b3 0x12ec12382310482 0x10403b85ce80cb 0xd24051834680ef)))) (q (q (q (w 0x14ec28386f680fb 0x20610a87be80ff 0x10a03fc55f00fd 0x120c0134083839e) (w 0x11fc23985690cd6 0x1acc377408780be 0x30c300817f004e 0x21c10a8483001e)) (q (w 0x21c000828b08fe 0x1640db8038801f 0x17fa013c0610c62 0x165c005804d0036) (w 0x5fc2d683b10766 0x11fc00786010532 0xe622481a28037 0x5e03880170ecd))) (q (q (w 0xa2c02b800b0e96 0x85400781c9005a 0x11f430486030036 0x53200dc045001f) (w 0x1b0c014805b0162 0x5f425d83dd04d6 0x9c01f40298036 0xb41458044805b)) (q (w 0xfe00d84bb005e 0x19c231831106b5 0x126c1a1834705d6 0x12ec12e82630ce6) (w 0x1ae424d8342809b 0x1bc032835704ca 0x120c23e84bb0462 0x640268717004a))))) (q (q (q (q (w 0xbc0f2802d009a 0xa401f817d0976 0xa600880198036 0x11c01a83e9041d) (w 0x173c0be84bb0f06 0x941ca83290906 0x11fc00380190062 0x540c180078036)) (q (w 0x11fc024875d0102 0x5600d84830b9e 0x1d2003c3c3000d 0x3402f80770a1e) (w 0x87c003801307ba 0xe5400a8041000a 0x120c01285cf0652 0x12400c80310976))) (q (q (w 0x16014801b08fe 0x8c00280190015 0x20c0058044800b 0x32c1d8807e800f) (w 0x17940c0874f064e 0x142cb85bd0b5a 0x36012800700be 0x15435b8331021d)) (q (w 0x1f42538099007a 0xaa4155839300de 0x1a6c029835b06b2 0x144c2c380510e82) (w 0xec409b863b0bfe 0x18042e780cb043e 0x165c2de85ad0c12 0x11fc23e805f000a)))) (q (q (q (w 0x3424183c9004a 0x2c1a68007001e 0x41454005808a 0x1140038005001b) (w 0x1c0408004800f 0x136c13e801c800b 0x9a404f8531019a 0x1a4c33c86970116)) (q (w 0x1e065873d0ad6 0xad4100833d00e5 0x4e0038596801f 0x16b400880850c0e) (w 0x77c03d4015800a 0x9a404f81e30b7a 0x152c335864100d2 0x15c42b485970cf2))) (q (q (w 0x182423980070ad6 0x141d786070022 0x173c01d800e800f 0x12142448327014e) (w 0x17fc1d780070056 0x142d680150c0e 0x1a400840078bca 0x1c02f85ad00f2)) (q (w 0x1e2003c0450516 0x181a007c05f00c6 0x2140094015800a 0x542d680110516) (w 0xddc26186028027 0x4c007828a8033 0x3ca007c5e50b5a 0x1600280190056)))))))) (q (q (q (q (q (w 0x1e414580270021 0x16b400a800500be 0x1142f28007001e 0x1ec39f8562800b) (w 0x1d6c1d781e301c2 0x81412940078cf2 0x15c42a5856b000e 0x3e23985690cd6)) (q (w 0xccc04980d50b9d 0x14239856b0006 0xe02280150b5a 0xc02f81bb0085) (w 0xddc2f240038016 0xc02240058926 0x17fc00386088007 0x15a41bd854b0cd6))) (q (q (w 0x11cc342856b0ae2 0x4e02b8002800f 0x8400180e30c01 0x6e00181c70033) (w 0x6c2e78033000d 0x1e00184730ad6 0x1c001801702c9 0x37c10e804a800f)) (q (w 0x15a433584230946 0x1c00a401788e6 0x11cc00c856a800f 0x17fa00cc00303b2) (w 0x173c00c8609001e 0x165c08585bc8033 0x11cc2b486410bfe 0x5400c85cf0c12)))) (q (q (q (w 0x840d34007800e 0x173c2ff8017001e 0x32007c0150c12 0x2c001800f000e) (w 0x3e0998002800f 0x5e00180e30ba5 0xa2a004c0090005 0x4e0098019801e)) (q (w 0xc02781ad078d 0x6c13780048037 0xac000876b0cee 0x15ac33c80190006) (w 0x54009800708e6 0xc000806b000b 0x1d7c00f81bc800f 0x1efc0b281fb0422))) (q (q (w 0xe4152805d00ae 0x172a009c00303b6 0x1c0c1bb85ed02a2 0x11cc010821b0822) (w 0x6e00280070e96 0x4200ec06d0e1d 0xe400e80070026 0xc000800503b6)) (q (w 0x17b40a885e88023 0x1c0c2b58377002e 0x6c053801108e6 0x1400081db0026) (w 0x2a002c003000e 0xc00280010012 0x1600a800f0516 0x23c00180f10019))))) (w 0x1600580050106 0xc00280370001 0x450032 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h76 h96 h112 h114 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1587 96)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2438390 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1488,(R Z2726 u61 61),(R (R Z4142 u48 48) u112 112)⟩,⟨(R Z627 u69 69),(R u50 Z1707 50),(R u125 (R u121 Z3137 121) 125),(R Z627 u69 69)⟩,⟨Z951,(R u71 Z1988 71),Z3546,Z951⟩,⟨(R u57 Z1220 57),(R Z2351 u48 48),Z3879,(R u57 Z1220 57)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1549,(R Z2800 u114 114),Z4164⟩,⟨(R u71 Z714 71),Z1775,(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z714 71)⟩,⟨Z1035,(R (R Z2059 u72 72) u112 112),Z3613,Z1035⟩,⟨(R (R Z1319 u89 89) u122 122),Z2420,Z4046,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z440,Z1586,Z2838,Z440⟩,⟨(R (R Z840 u89 89) u113 113),Z1837,Z3317,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1102 70),Z2161,Z3780,(R u70 Z1102 70)⟩,⟨Z1384,(R (R (R u50 Z2567 50) u52 52) u58 58),Z4072,Z1384⟩⟩,⟨⟨(R u76 Z510 76),(R u96 Z1637 96),Z2908,(R u76 Z510 76)⟩,⟨Z902,(R u6 Z1924 6),Z3376,Z902⟩,⟨(R u71 Z1153 71),(R u44 Z2225 44),Z3835,(R u71 Z1153 71)⟩,⟨Z1416,Z2682,Z4109,Z1416⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1500,Z2755,(R (R Z4146 u48 48) u112 112)⟩,⟨(R u6 Z651 6),Z1721,(R u125 (R u121 Z3144 121) 125),(R u6 Z651 6)⟩,⟨(R Z977 u52 52),(R u71 Z1997 71),Z3564,(R Z977 u52 52)⟩,⟨(R u57 Z1229 57),Z2372,Z3883,(R u57 Z1229 57)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1555 u32 32),Z2806,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z726 71),Z1786,(R u125 Z3240 125),(R u71 Z726 71)⟩,⟨(R Z1056 u69 69),(R u57 Z2076 57),Z3644,(R Z1056 u69 69)⟩,⟨(R Z1345 u59 59),(R Z2430 u112 112),Z4052,(R Z1345 u59 59)⟩⟩,⟨⟨Z457,(R u96 Z1617 96),Z2845,Z457⟩,⟨(R u50 Z858 50),(R Z1849 u108 108),Z3321,(R u50 Z858 50)⟩,⟨(R u7 Z1118 7),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3787,(R u7 Z1118 7)⟩,⟨(R u76 Z1404 76),(R (R Z2618 u52 52) u59 59),Z4076,(R u76 Z1404 76)⟩⟩,⟨⟨(R u76 Z555 76),(R u1 Z1644 1),(R u57 Z2926 57),(R u76 Z555 76)⟩,⟨Z926,(R u70 Z1941 70),Z3384,Z926⟩,⟨Z1163,Z2276,Z3858,Z1163⟩,⟨(R u96 (R u76 Z1420 76) 96),Z2692,Z4119,(R u96 (R u76 Z1420 76) 96)⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),(R u96 Z1518 96),(R u50 Z2764 50),Z4156⟩,⟨(R u70 Z670 70),(R (R Z1743 u66 66) u114 114),Z3158,(R u70 Z670 70)⟩,⟨Z998,(R u71 Z2003 71),Z3572,Z998⟩,⟨Z1271,(R Z2381 u112 112),Z4034,Z1271⟩⟩,⟨⟨(R u1 Z383 1),(R u96 Z1565 96),Z2814,(R u1 Z383 1)⟩,⟨(R u71 Z732 71),(R Z1798 u67 67),(R Z3262 u123 123),(R u71 Z732 71)⟩,⟨(R u6 Z1067 6),(R u57 Z2083 57),Z3689,(R u6 Z1067 6)⟩,⟨(R (R Z1370 u89 89) u123 123),(R u57 (R u50 Z2493 50) 57),Z4058,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z466,(R u96 Z1623 96),Z2858,Z466⟩,⟨Z873,Z1884,Z3335,Z873⟩,⟨(R u7 Z1130 7),Z2181,Z3806,(R u7 Z1130 7)⟩,⟨(R u96 Z1408 96),(R (R Z2642 u113 113) u123 123),Z4084,(R u96 Z1408 96)⟩⟩,⟨⟨(R u76 Z565 76),(R u65 Z1670 65),Z3052,(R u76 Z565 76)⟩,⟨Z933,(R u70 Z1949 70),Z3412,Z933⟩,⟨(R u96 Z1194 96),(R u125 Z2318 125),Z3862,(R u96 Z1194 96)⟩,⟨(R Z1450 u61 61),(R Z2696 u114 114),Z4127,(R Z1450 u61 61)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z1523 96),(R u50 Z2770 50),Z4160⟩,⟨Z686,Z1754,(R (R Z3183 u58 58) u61 61),Z686⟩,⟨Z1003,(R (R Z2033 u8 8) u48 48),Z3589,Z1003⟩,⟨(R Z1293 u58 58),Z2398,Z4042,(R Z1293 u58 58)⟩⟩,⟨⟨(R u65 Z405 65),Z1571,Z2823,(R u65 Z405 65)⟩,⟨(R u1 Z811 1),(R u44 Z1804 44),(R u96 Z3303 96),(R u1 Z811 1)⟩,⟨(R u70 Z1089 70),Z2126,Z3756,(R u70 Z1089 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R u50 Z2548 50),Z4063,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u76 Z503 76),(R u96 Z1633 96),Z2890,(R u76 Z503 76)⟩,⟨(R (R Z895 u66 66) u114 114),(R u6 Z1912 6),Z3355,(R (R Z895 u66 66) u114 114)⟩,⟨(R u71 Z1146 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3828,(R u71 Z1146 71)⟩,⟨(R u96 Z1412 96),Z2678,Z4088,(R u96 Z1412 96)⟩⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z1693,(R (R (R Z3102 u108 108) u122 122) u123 123),(R (R u76 Z579 76) u108 108)⟩,⟨(R Z945 u67 67),(R u7 Z1968 7),Z3509,(R Z945 u67 67)⟩,⟨Z1202,Z2337,Z3874,Z1202⟩,⟨(R Z1475 u89 89),Z2707,Z4131,(R Z1475 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1490,(R Z2749 u113 113),(R (R Z4143 u48 48) u112 112)⟩,⟨(R Z628 u69 69),(R u50 Z1710 50),(R u125 (R u121 Z3138 121) 125),(R Z628 u69 69)⟩,⟨Z952,(R u71 Z1991 71),Z3548,Z952⟩,⟨(R u57 Z1223 57),Z2360,Z3880,(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 Z311 71),Z1550,(R Z2801 u114 114),Z4165⟩,⟨(R u71 Z720 71),Z1777,(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z720 71)⟩,⟨Z1037,(R (R Z2061 u72 72) u112 112),Z3632,Z1037⟩,⟨(R (R Z1320 u89 89) u122 122),Z2421,Z4047,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R (R Z443 u2 2) u12 12),(R u96 Z1614 96),Z2839,(R (R Z443 u2 2) u12 12)⟩,⟨Z845,Z1841,Z3318,Z845⟩,⟨(R u70 Z1103 70),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3783,(R u70 Z1103 70)⟩,⟨Z1390,Z2594,Z4073,Z1390⟩⟩,⟨⟨Z516,(R u96 Z1638 96),Z2909,Z516⟩,⟨Z905,(R u6 Z1925 6),Z3378,Z905⟩,⟨(R u71 Z1155 71),(R u44 Z2226 44),Z3837,(R u71 Z1155 71)⟩,⟨(R u76 Z1417 76),Z2683,Z4110,(R u76 Z1417 76)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u96 Z1508 96),(R u50 Z2758 50),Z4153⟩,⟨(R u6 Z653 6),Z1724,(R u125 (R u121 Z3148 121) 125),(R u6 Z653 6)⟩,⟨Z979,(R u71 Z1999 71),Z3566,Z979⟩,⟨(R u57 Z1231 57),Z2374,Z3884,(R u57 Z1231 57)⟩⟩,⟨⟨(R u1 Z373 1),(R u96 Z1561 96),Z2807,(R u1 Z373 1)⟩,⟨(R u71 Z727 71),Z1789,Z3245,(R u71 Z727 71)⟩,⟨Z1057,(R u57 Z2078 57),Z3645,Z1057⟩,⟨(R Z1346 u59 59),(R Z2432 u112 112),Z4053,(R Z1346 u59 59)⟩⟩,⟨⟨(R u76 Z459 76),(R u96 Z1618 96),Z2853,(R u76 Z459 76)⟩,⟨(R u50 Z860 50),(R Z1850 u108 108),Z3325,(R u50 Z860 50)⟩,⟨(R u7 Z1124 7),(R (R Z2168 u105 105) u122 122),Z3789,(R u7 Z1124 7)⟩,⟨Z1405,Z2627,Z4079,Z1405⟩⟩,⟨⟨(R u76 Z556 76),(R u1 Z1647 1),(R u57 Z2927 57),(R u76 Z556 76)⟩,⟨Z928,(R u70 Z1944 70),Z3385,Z928⟩,⟨(R (R Z1184 u8 8) u32 32),Z2283,Z3859,(R (R Z1184 u8 8) u32 32)⟩,⟨(R u76 Z1421 76),Z2693,Z4121,(R u76 Z1421 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u96 Z1519 96),(R u50 Z2765 50),Z4157⟩,⟨(R u70 Z673 70),(R (R Z1744 u66 66) u114 114),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z673 70)⟩,⟨Z1000,(R u71 Z2004 71),Z3574,Z1000⟩,⟨Z1274,Z2382,Z4037,Z1274⟩⟩,⟨⟨(R u1 Z386 1),(R u96 Z1566 96),Z2815,(R u1 Z386 1)⟩,⟨(R u96 (R u76 Z771 76) 96),Z1799,(R u96 Z3294 96),(R u96 (R u76 Z771 76) 96)⟩,⟨(R u6 Z1074 6),Z2117,Z3696,(R u6 Z1074 6)⟩,⟨(R (R Z1371 u89 89) u123 123),(R u57 (R u50 Z2496 50) 57),Z4060,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z474,(R u96 Z1626 96),Z2859,Z474⟩,⟨Z876,(R Z1900 u69 69),Z3339,Z876⟩,⟨(R u71 Z1139 71),Z2185,Z3823,(R u71 Z1139 71)⟩,⟨(R u76 Z1409 76),(R (R Z2644 u113 113) u123 123),Z4085,(R u76 Z1409 76)⟩⟩,⟨⟨(R (R u76 Z576 76) u108 108),(R u65 Z1673 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R u76 Z576 76) u108 108)⟩,⟨Z937,(R u70 Z1950 70),Z3417,Z937⟩,⟨Z1196,(R Z2324 u105 105),Z3866,Z1196⟩,⟨(R Z1451 u61 61),(R Z2697 u114 114),Z4128,(R Z1451 u61 61)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1532,(R u50 Z2771 50),Z4161⟩,⟨(R u7 Z700 7),(R Z1768 u3 3),(R u125 Z3194 125),(R u7 Z700 7)⟩,⟨Z1004,Z2038,Z3591,Z1004⟩,⟨(R Z1294 u58 58),Z2399,Z4043,(R Z1294 u58 58)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1572,Z2824,(R (R Z417 u89 89) u105 105)⟩,⟨(R u65 Z821 65),(R u44 Z1810 44),(R u96 Z3305 96),(R u65 Z821 65)⟩,⟨(R u70 Z1091 70),(R u44 Z2128 44),Z3775,(R u70 Z1091 70)⟩,⟨Z1375,(R (R (R u50 Z2562 50) u52 52) u58 58),Z4066,Z1375⟩⟩,⟨⟨(R u76 Z504 76),(R u96 Z1634 96),Z2896,(R u76 Z504 76)⟩,⟨(R (R Z896 u66 66) u114 114),(R u6 Z1918 6),Z3372,(R (R Z896 u66 66) u114 114)⟩,⟨(R u71 Z1148 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3829,(R u71 Z1148 71)⟩,⟨(R u96 (R u76 Z1413 76) 96),Z2679,Z4089,(R u96 (R u76 Z1413 76) 96)⟩⟩,⟨⟨Z580,(R u50 Z1696 50),(R (R Z3103 u108 108) u123 123),Z580⟩,⟨(R Z947 u67 67),(R u7 Z1971 7),Z3512,(R Z947 u67 67)⟩,⟨(R u96 Z1204 96),Z2339,Z3875,(R u96 Z1204 96)⟩,⟨Z1481,Z2713,(R (R Z4132 u48 48) u112 112),Z1481⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1491,Z2753,(R (R Z4144 u48 48) u112 112)⟩,⟨(R u6 Z642 6),(R Z1715 u2 2),(R u125 (R u121 Z3142 121) 125),(R u6 Z642 6)⟩,⟨Z953,(R u71 Z1993 71),Z3550,Z953⟩,⟨(R u57 Z1225 57),Z2361,Z3881,(R u57 Z1225 57)⟩⟩,⟨⟨(R u71 Z312 71),Z1552,(R Z2802 u114 114),Z4166⟩,⟨(R u71 Z721 71),Z1778,(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z721 71)⟩,⟨(R Z1053 u69 69),(R u57 Z2067 57),Z3633,(R Z1053 u69 69)⟩,⟨(R Z1321 u122 122),Z2425,Z4048,(R Z1321 u122 122)⟩⟩,⟨⟨(R u76 Z450 76),(R u96 Z1615 96),Z2841,(R u76 Z450 76)⟩,⟨(R u50 Z854 50),(R Z1846 u108 108),Z3319,(R u50 Z854 50)⟩,⟨Z1105,(R (R Z2165 u105 105) u108 108),Z3784,Z1105⟩,⟨(R u96 Z1402 96),(R (R Z2615 u52 52) u59 59),Z4074,(R u96 Z1402 96)⟩⟩,⟨⟨(R Z526 u67 67),(R u96 Z1639 96),Z2910,(R Z526 u67 67)⟩,⟨Z907,(R u70 Z1935 70),Z3380,Z907⟩,⟨(R u71 Z1156 71),(R u44 Z2231 44),Z3839,(R u71 Z1156 71)⟩,⟨(R u96 (R u76 Z1418 76) 96),Z2690,(R (R Z4115 u48 48) u112 112),(R u96 (R u76 Z1418 76) 96)⟩⟩⟩,⟨⟨⟨Z141,Z1512,(R u50 Z2759 50),Z4154⟩,⟨(R u70 Z661 70),Z1730,(R u125 (R u121 Z3149 121) 125),(R u70 Z661 70)⟩,⟨Z986,(R u71 Z2000 71),Z3568,Z986⟩,⟨(R u57 Z1235 57),(R Z2377 u112 112),Z4032,(R u57 Z1235 57)⟩⟩,⟨⟨(R u1 Z377 1),(R u96 Z1562 96),Z2808,(R u1 Z377 1)⟩,⟨(R u71 Z729 71),(R Z1794 u67 67),Z3247,(R u71 Z729 71)⟩,⟨(R u6 Z1063 6),(R u57 Z2080 57),Z3661,(R u6 Z1063 6)⟩,⟨Z1356,(R Z2433 u112 112),(R (R Z4055 u48 48) u112 112),Z1356⟩⟩,⟨⟨(R u76 Z460 76),(R u96 Z1620 96),Z2854,(R u76 Z460 76)⟩,⟨(R u50 Z863 50),(R Z1851 u108 108),Z3331,(R u50 Z863 50)⟩,⟨(R u7 Z1127 7),Z2170,Z3801,(R u7 Z1127 7)⟩,⟨(R u96 Z1406 96),Z2630,Z4080,(R u96 Z1406 96)⟩⟩,⟨⟨(R u76 Z558 76),(R u1 Z1653 1),(R u57 Z2928 57),(R u76 Z558 76)⟩,⟨Z929,(R u70 Z1946 70),Z3386,Z929⟩,⟨(R (R Z1187 u8 8) u32 32),Z2287,Z3860,(R (R Z1187 u8 8) u32 32)⟩,⟨Z1433,(R Z2694 u114 114),Z4122,Z1433⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u96 Z1520 96),Z2767,Z4158⟩,⟨(R u70 Z674 70),(R (R Z1745 u66 66) u114 114),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z674 70)⟩,⟨Z1001,Z2005,Z3575,Z1001⟩,⟨(R Z1291 u58 58),Z2394,Z4038,(R Z1291 u58 58)⟩⟩,⟨⟨(R u65 Z396 65),(R u96 Z1567 96),Z2817,(R u65 Z396 65)⟩,⟨(R u96 (R u76 Z777 76) 96),Z1800,(R u96 Z3297 96),(R u96 (R u76 Z777 76) 96)⟩,⟨(R u6 Z1076 6),Z2122,Z3710,(R u6 Z1076 6)⟩,⟨(R (R Z1372 u89 89) u123 123),(R u57 (R u50 Z2497 50) 57),Z4061,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z496 u3 3) u12 12),(R u96 Z1627 96),(R (R Z2880 u52 52) u64 64),(R (R Z496 u3 3) u12 12)⟩,⟨Z882,(R Z1901 u69 69),Z3341,Z882⟩,⟨(R u71 Z1142 71),Z2214,Z3826,(R u71 Z1142 71)⟩,⟨Z1410,(R Z2645 u123 123),Z4086,Z1410⟩⟩,⟨⟨(R (R u76 Z577 76) u108 108),(R u65 Z1679 65),(R (R (R Z3099 u108 108) u122 122) u123 123),(R (R u76 Z577 76) u108 108)⟩,⟨Z939,(R u70 Z1951 70),Z3425,Z939⟩,⟨(R u96 Z1198 96),Z2329,Z3868,(R u96 Z1198 96)⟩,⟨(R Z1453 u61 61),(R Z2699 u114 114),Z4129,(R Z1453 u61 61)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1534,Z2793,Z4162⟩,⟨(R u7 Z704 7),Z1773,(R Z3210 u122 122),(R u7 Z704 7)⟩,⟨(R Z1027 u5 5),Z2043,Z3610,(R Z1027 u5 5)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2401,Z4044,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z421,Z1578,Z2833,Z421⟩,⟨(R u65 Z824 65),Z1828,(R u96 Z3308 96),(R u65 Z824 65)⟩,⟨(R u70 Z1095 70),(R u44 Z2132 44),Z3776,(R u70 Z1095 70)⟩,⟨Z1377,(R (R (R u50 Z2563 50) u52 52) u58 58),(R (R Z4069 u48 48) u112 112),Z1377⟩⟩,⟨⟨(R u76 Z506 76),(R u96 Z1635 96),Z2903,(R u76 Z506 76)⟩,⟨(R (R Z897 u66 66) u114 114),(R u6 Z1920 6),Z3373,(R (R Z897 u66 66) u114 114)⟩,⟨(R u71 Z1150 71),(R (R Z2221 u108 108) u123 123),Z3830,(R u71 Z1150 71)⟩,⟨(R u96 Z1414 96),Z2680,(R (R Z4105 u48 48) u112 112),(R u96 Z1414 96)⟩⟩,⟨⟨(R Z602 u5 5),(R u50 Z1701 50),(R u125 (R u121 Z3132 121) 125),(R Z602 u5 5)⟩,⟨(R Z948 u67 67),(R u7 Z1976 7),Z3519,(R Z948 u67 67)⟩,⟨(R u96 Z1207 96),Z2346,Z3876,(R u96 Z1207 96)⟩,⟨Z1486,(R Z2721 u61 61),Z4139,Z1486⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1499,(R u50 Z2754 50),(R (R Z4145 u48 48) u112 112)⟩,⟨(R u6 Z650 6),Z1720,(R u125 (R u121 Z3143 121) 125),(R u6 Z650 6)⟩,⟨(R Z975 u52 52),(R u71 Z1994 71),Z3563,(R Z975 u52 52)⟩,⟨(R u57 Z1226 57),Z2362,Z3882,(R u57 Z1226 57)⟩⟩,⟨⟨(R u71 Z313 71),Z1553,(R Z2804 u114 114),Z4167⟩,⟨(R u71 Z723 71),Z1780,(R (R Z3237 u59 59) u61 61),(R u71 Z723 71)⟩,⟨(R Z1054 u69 69),(R u57 Z2070 57),Z3641,(R Z1054 u69 69)⟩,⟨(R Z1344 u59 59),Z2427,Z4049,(R Z1344 u59 59)⟩⟩,⟨⟨(R u76 Z451 76),(R u96 Z1616 96),Z2844,(R u76 Z451 76)⟩,⟨Z856,(R Z1847 u108 108),Z3320,Z856⟩,⟨(R u7 Z1116 7),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3786,(R u7 Z1116 7)⟩,⟨Z1403,(R (R Z2616 u52 52) u59 59),Z4075,Z1403⟩⟩,⟨⟨(R u76 Z554 76),Z1640,Z2911,(R u76 Z554 76)⟩,⟨Z925,(R u70 Z1938 70),Z3382,Z925⟩,⟨Z1158,(R u44 Z2237 44),Z3854,Z1158⟩,⟨(R u96 Z1419 96),Z2691,Z4118,(R u96 Z1419 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z1513,(R u50 Z2760 50),Z4155⟩,⟨(R u70 Z664 70),(R (R Z1742 u66 66) u114 114),(R u125 (R u121 Z3150 121) 125),(R u70 Z664 70)⟩,⟨Z992,(R u71 Z2002 71),Z3570,Z992⟩,⟨Z1269,(R Z2379 u112 112),Z4033,Z1269⟩⟩,⟨⟨(R u1 Z379 1),(R u96 Z1563 96),Z2811,(R u1 Z379 1)⟩,⟨(R u71 Z730 71),(R Z1795 u67 67),(R u125 Z3251 125),(R u71 Z730 71)⟩,⟨(R u6 Z1065 6),(R u57 Z2081 57),Z3663,(R u6 Z1065 6)⟩,⟨Z1365,(R u57 (R u50 Z2490 50) 57),Z4057,Z1365⟩⟩,⟨⟨(R u76 Z463 76),(R u96 Z1622 96),Z2856,(R u76 Z463 76)⟩,⟨Z872,(R Z1874 u5 5),Z3333,Z872⟩,⟨(R u7 Z1129 7),(R u44 Z2175 44),Z3803,(R u7 Z1129 7)⟩,⟨(R u96 (R u76 Z1407 76) 96),(R (R Z2641 u113 113) u123 123),(R (R Z4082 u48 48) u112 112),(R u96 (R u76 Z1407 76) 96)⟩⟩,⟨⟨(R u76 Z564 76),(R u1 Z1655 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u76 Z564 76)⟩,⟨Z931,(R u70 Z1947 70),Z3388,Z931⟩,⟨(R u96 Z1191 96),(R u125 Z2305 125),Z3861,(R u96 Z1191 96)⟩,⟨Z1439,(R Z2695 u114 114),(R (R Z4124 u48 48) u112 112),Z1439⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z1522 96),Z2768,Z4159⟩,⟨(R u70 Z677 70),Z1746,(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z677 70)⟩,⟨Z1002,Z2011,Z3577,Z1002⟩,⟨(R Z1292 u58 58),Z2396,(R (R Z4040 u48 48) u112 112),(R Z1292 u58 58)⟩⟩,⟨⟨(R u65 Z399 65),(R u96 Z1569 96),Z2820,(R u65 Z399 65)⟩,⟨(R u1 Z798 1),(R u44 Z1801 44),(R u96 Z3299 96),(R u1 Z798 1)⟩,⟨(R u70 Z1086 70),Z2124,Z3746,(R u70 Z1086 70)⟩,⟨(R Z1373 u123 123),(R u57 Z2499 57),Z4062,(R Z1373 u123 123)⟩⟩,⟨⟨(R u76 Z501 76),(R u96 Z1629 96),(R (R Z2881 u52 52) u64 64),(R u76 Z501 76)⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1902 u69 69),Z3352,(R (R Z894 u66 66) u114 114)⟩,⟨(R u71 Z1144 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3827,(R u71 Z1144 71)⟩,⟨(R u76 Z1411 76),(R (R Z2646 u113 113) u123 123),Z4087,(R u76 Z1411 76)⟩⟩,⟨⟨(R (R u76 Z578 76) u108 108),(R (R Z1687 u105 105) u113 113),(R (R (R Z3101 u108 108) u122 122) u123 123),(R (R u76 Z578 76) u108 108)⟩,⟨Z942,(R u7 Z1967 7),Z3446,Z942⟩,⟨(R u96 Z1200 96),Z2335,Z3873,(R u96 Z1200 96)⟩,⟨(R Z1454 u61 61),Z2700,Z4130,(R Z1454 u61 61)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1547,Z2794,Z4163⟩,⟨(R u7 Z706 7),Z1774,Z3211,(R u7 Z706 7)⟩,⟨Z1032,Z2049,Z3611,Z1032⟩,⟨(R (R Z1318 u89 89) u122 122),Z2419,Z4045,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z431,Z1579,Z2837,Z431⟩,⟨(R u65 Z830 65),Z1835,(R Z3311 u112 112),(R u65 Z830 65)⟩,⟨(R u70 Z1100 70),(R Z2142 u58 58),Z3778,(R u70 Z1100 70)⟩,⟨Z1379,(R (R (R u50 Z2565 50) u52 52) u58 58),Z4071,Z1379⟩⟩,⟨⟨(R u76 Z507 76),(R u96 Z1636 96),Z2907,(R u76 Z507 76)⟩,⟨Z898,(R u6 Z1923 6),Z3375,Z898⟩,⟨(R u71 Z1152 71),(R (R Z2222 u105 105) u123 123),Z3833,(R u71 Z1152 71)⟩,⟨(R u76 Z1415 76),Z2681,Z4108,(R u76 Z1415 76)⟩⟩,⟨⟨Z619,(R u50 Z1705 50),(R u125 (R u121 Z3136 121) 125),Z619⟩,⟨(R Z950 u67 67),(R u7 Z1978 7),Z3524,(R Z950 u67 67)⟩,⟨(R Z1212 u72 72),Z2348,Z3877,(R Z1212 u72 72)⟩,⟨Z1487,(R Z2722 u61 61),(R (R Z4141 u48 48) u112 112),Z1487⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
