import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 109962437656616) (lf 141841429446674) (lf 141841429446674)) (lf 12819226791) (lf 7315497035) (lf 140203907735759)) (node (node (lf 84122774184073) (lf 126458467762266) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023577) (lf 14295793812) (lf 25636626542)) (node (lf 10625612834976808796184) (lf 9298023808194401632412) (lf 15101288607) (lf 3227927)) (node (lf 97318121808009) (lf 5033746499) (lf 136905372803241) (lf 3359079))) (node (node (node (lf 13691617436) (lf 126456051843126) (lf 13691617436) (lf 13691617436)) (lf 132503030849709) (lf 8707854109071898132676) (lf 13577312604388730732592)) (node (node (lf 120409073885339) (lf 2064508) (lf 120409073885339) (lf 120409073885339)) (lf 16711622825) (lf 1558296054712647754) (lf 141304358904033)) (node (lf 3422904355) (lf 106115691405487) (lf 1585320401323098144) (lf 3359031)) (node (lf 96218878664867) (lf 116561655931074) (lf 130307900137643) (lf 3457393))) (node (node (node (lf 46730922074131) (lf 139650460008506) (lf 46730922074131) (lf 46730922074131)) (lf 3959840787) (lf 62127843434569) (lf 679987)) (node (node (lf 6241361941) (lf 139654889193596) (lf 6241361941) (lf 6241361941)) (lf 105016045559963) (lf 53332555767885) (lf 9482770506746634698944)) (node (lf 56627600613411) (lf 9371810785588751548590) (lf 128658297077922) (lf 3522881)) (node (lf 4094042157) (lf 44535120453701) (lf 132507057873069) (lf 3219847))) (node (node (node (lf 87421443301523) (lf 128656283091016) (lf 87421443301523) (lf 87421443301523)) (lf 101717107859607) (lf 1008921229322191048) (lf 68726792364093)) (node (lf 4228112411) (lf 12953559227) (lf 123709890928845) (lf 3178765)) (node (lf 127005875364007) (lf 106115691421873) (lf 62129454243913) (lf 3375445)) (node (lf 1433647) (lf 1044949476249747592) (lf 62129856897071) (lf 100065759117336)))) (node (node (node (node (lf 13020446866) (lf 126455112319016) (lf 13020446866) (lf 13020446866)) (lf 1450033) (lf 6241755205) (lf 140203773452495)) (node (node (lf 88520954912905) (lf 139652607492186) (lf 88520954912905) (lf 88520954912905)) (lf 12416639129) (lf 1622166) (lf 210015244632126)) (node (lf 123708011454623) (lf 35738356244511) (lf 17114603727) (lf 3195163)) (node (lf 6789194545579406164104) (lf 1614019) (lf 1117024664621465768) (lf 3539303))) (node (node (node (lf 1695903) (lf 138550679928886) (lf 1695903) (lf 1695903)) (lf 106114751766697) (lf 5302214727) (lf 141303419347177)) (node (node (lf 120409073868947) (lf 136354877866086) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184537) (lf 14832853195) (lf 141304224751841)) (node (lf 11476983971) (lf 106115691372703) (lf 17248821469) (lf 3506487)) (node (lf 129204227498147) (lf 1468216364308684866) (lf 1071986469458493610) (lf 3391859))) (node (node (node (lf 117108257235091) (lf 123158187999296) (lf 117108257235091) (lf 117108257235091)) (lf 12617973924) (lf 62128917192777) (lf 206716307046488)) (node (lf 12684861595) (lf 855787295844155546) (lf 68725987057693) (lf 3187075)) (node (lf 56628003266595) (lf 9371806279240076607646) (lf 1612349146718330950) (lf 3227973)) (node (lf 7315365933) (lf 99135754527527676485877828) (lf 139104396091565) (lf 3441021))) (node (node (node (lf 10671562903) (lf 139651399532616) (lf 10671562903) (lf 10671562903)) (lf 101167352037526) (lf 5704933443) (lf 1711436585126035516)) (node (lf 1319071) (lf 12685107373) (lf 139103322218653) (lf 3293453)) (node (lf 1035927981531652258) (lf 141300197744801) (lf 57731273269289) (lf 3359067)) (node (lf 7449485359) (lf 58829979639883) (lf 61030076833871) (lf 116558433779736)))) (node (node (node (node (lf 11275534473) (lf 138549740404776) (lf 11275534473) (lf 11275534473)) (lf 62125695672361) (lf 14832738507) (lf 9372026984762365821102)) (node (node (lf 828750302635278472) (lf 131956428636256) (lf 828750302635278472) (lf 828750302635278472)) (lf 136902151184567) (lf 66526426865737) (lf 17114718399)) (node (lf 123708011454617) (lf 69823350956063) (lf 1794207) (lf 3211559)) (node (lf 8560118009301034123400) (lf 46734143692867) (lf 1925227) (lf 3195245))) (node (node (node (lf 1543675923) (lf 116560715481146) (lf 1543675923) (lf 1543675923)) (lf 864788446912544936) (lf 14027448519) (lf 141303419347121)) (node (node (lf 981886983818403986) (lf 136355146301546) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064487963) (lf 53332555817045) (lf 141304224555201)) (node (lf 160531650748450) (lf 105015911309487) (lf 123709890896033) (lf 3277117)) (node (lf 129205167022243) (lf 127007083520195) (lf 68726792478797) (lf 3375481))) (node (node (node (lf 10537345173) (lf 131954281152576) (lf 10537345173) (lf 10537345173)) (lf 103366442385556) (lf 132505178595533) (lf 1693419987324829752)) (node (lf 14832378013) (lf 35738222026797) (lf 123709890977997) (lf 3326211)) (node (lf 96218610196643) (lf 35738356228129) (lf 15638257863) (lf 3457353)) (node (lf 15906218155) (lf 114912455614601) (lf 1135037413930401964) (lf 3359103))) (node (node (node (lf 12282224791) (lf 126458065109076) (lf 12282224791) (lf 12282224791)) (lf 35737953558569) (lf 12544200349672429731908) (lf 141304224522429)) (node (lf 12819095703) (lf 139100906021021) (lf 8265136760400524181660) (lf 3244303)) (node (lf 89464347826474012186542088) (lf 7121298999747529801888) (lf 66527500509225) (lf 3318163)) (node (lf 7449600047) (lf 129206509478091) (lf 69826438291503) (lf 128653061865496)))) (node (node (node (node (lf 147339658756124) (lf 109963377180726) (lf 147339658756124) (lf 147339658756124)) (lf 11216124826914795126824) (lf 15906513101) (lf 62129856946257)) (node (node (lf 50031738740763) (lf 1884262) (lf 50031738740763) (lf 50031738740763)) (lf 12953526441) (lf 53332287234073) (lf 141304359002337)) (node (lf 1008911880453079192) (lf 69823216672815) (lf 1144037465285836958) (lf 3326251)) (node (lf 58827831877675) (lf 117111478853827) (lf 1630363545496281162) (lf 3309935))) (node (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 1695943) (lf 8892402629997261095088)) (node (node (lf 4093878299) (lf 138554572243056) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051498) (lf 68725718605909) (lf 141303419248833)) (node (lf 11611218085) (lf 140200551866527) (lf 1892547) (lf 3408193)) (node (lf 1417261) (lf 15503777987) (lf 13429734148749316948012) (lf 3473785))) (node (node (node (lf 954848893111279762) (lf 116561655005256) (lf 954848893111279762) (lf 954848893111279762)) (lf 11437233557518980268054) (lf 123709085556937) (lf 17181909176)) (node (lf 8117414157133615939732) (lf 68723570860061) (lf 139103053766869) (lf 3514795)) (node (lf 127005338443943) (lf 11806208975238779568160) (lf 131407143297191) (lf 3342667)) (node (lf 12684992677) (lf 1044949476249747652) (lf 69826572574827) (lf 3473791))) (node (node (node (lf 84628054252196339615170568) (lf 138552693194836) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279136297) (lf 12544200349672429617172) (lf 140754468700348)) (node (lf 53328528793625) (lf 139101174472877) (lf 9298167940976408625308) (lf 3195157)) (node (lf 92919941079177) (lf 9445602264933327044768) (lf 136904835915977) (lf 3473761)) (node (lf 16040468655) (lf 1053955576194228418) (lf 132507192090799) (lf 139648178307096))))) (node (node (node (node (node (lf 1335443) (lf 116559507521576) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 5436448837) (lf 140203907735727)) (node (node (lf 101715094462613) (lf 131956025983066) (lf 101715094462613) (lf 101715094462613)) (lf 66524279021593) (lf 120960574849172) (lf 210015244632126)) (node (lf 10625756950164884652056) (lf 1564735) (lf 1843407) (lf 3277079)) (node (lf 128104447385737) (lf 5570650179) (lf 132506789159081) (lf 3408231))) (node (node (node (lf 647199) (lf 128655075131446) (lf 647199) (lf 647199)) (lf 106114751783081) (lf 1695823) (lf 141303419363561)) (node (node (lf 102815008776339) (lf 2080894) (lf 102815008776339) (lf 102815008776339)) (lf 16711622809) (lf 1558296054712647706) (lf 141304358904001)) (node (lf 11208532131) (lf 106115691405471) (lf 1585320401323032608) (lf 3408183)) (node (lf 102816082665643) (lf 116561924366530) (lf 16040943819) (lf 3482023))) (node (node (node (lf 46731190542357) (lf 109964048269376) (lf 46731190542357) (lf 46731190542357)) (lf 12685090981) (lf 62128917192783) (lf 24830951474)) (node (lf 6241624093) (lf 105015911211163) (lf 68725987057749) (lf 9482770504547611443392)) (node (lf 30239724216359) (lf 9371810785588751548574) (lf 1892455) (lf 3547567)) (node (lf 7315267629) (lf 48933166964805) (lf 139104127639757) (lf 3375485))) (node (node (node (lf 100615582834835) (lf 131954818023496) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 1080978823360118984) (lf 208915598770268)) (node (lf 10805829787) (lf 106115557187757) (lf 139103322218709) (lf 3195149)) (node (lf 819750800968704162) (lf 106115691421857) (lf 62129454243881) (lf 3391829)) (node (lf 3288719403) (lf 1044949476249731208) (lf 69826572574799) (lf 102264782405656)))) (node (node (node (node (lf 40134926082057) (lf 128654135607336) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688749) (lf 7315497029) (lf 140203773452463)) (node (node (lf 720660063086346376) (lf 1835104) (lf 720660063086346376) (lf 720660063086346376)) (lf 16711622839) (lf 53332287332425) (lf 210015244632126)) (node (lf 106113677893785) (lf 69823350956091) (lf 17114603679) (lf 3277083)) (node (lf 8560118009301034123428) (lf 1630403) (lf 1080992019110232232) (lf 3359083))) (node (node (node (lf 1695919) (lf 139650191573046) (lf 1695919) (lf 1695919)) (lf 132503030833321) (lf 7449731147) (lf 132507057856721)) (node (node (lf 837756402579759250) (lf 138553901154406) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 14832853147) (lf 141304224751809)) (node (lf 1368227) (lf 140200686117047) (lf 17248821457) (lf 3522871)) (node (lf 129205167038635) (lf 1468229558850871362) (lf 1941613) (lf 3424627))) (node (node (node (lf 10537312403) (lf 1572928) (lf 10537312403) (lf 10537312403)) (lf 12617973908) (lf 12396644407632502292552) (lf 206716307046456)) (node (lf 14832345243) (lf 103366643761306) (lf 68725718556749) (lf 3195139)) (node (lf 56628540137507) (lf 1581121) (lf 1612349146718330918) (lf 3342661)) (node (lf 11879686315) (lf 99135754527527676485877768) (lf 1135039063399416012) (lf 3473789))) (node (node (node (lf 12282175639) (lf 119860995244116) (lf 12282175639) (lf 12282175639)) (lf 855785096552431766) (lf 5704933395) (lf 1711436585126035516)) (node (lf 10671579287) (lf 12685107357) (lf 139103053717709) (lf 3326221)) (node (lf 1384489) (lf 106115557171361) (lf 66528037642313) (lf 3391835)) (node (lf 3154468903) (lf 58829979607107) (lf 69826438324303) (lf 123155503644696)))) (node (node (node (node (lf 13423018121) (lf 139649252048936) (lf 13423018121) (lf 13423018121)) (lf 62126769446957) (lf 15906480331) (lf 9372026984762097385646)) (node (node (lf 828750302635262088) (lf 136354475212896) (lf 828750302635262088) (lf 828750302635262088)) (lf 101717107875993) (lf 48933972287513) (lf 140754603065534)) (node (lf 864779649745649816) (lf 69823216705591) (lf 17114554575) (lf 3424553)) (node (lf 8560118009301034107016) (lf 46734412161093) (lf 61030211084363) (lf 3309933))) (node (node (node (lf 1812111379) (lf 123157785346106) (lf 1812111379) (lf 1812111379)) (lf 1080961229026328744) (lf 1712335) (lf 141303419314353)) (node (node (lf 1286173) (lf 138554169589866) (lf 1286173) (lf 1286173)) (lf 33539064422427) (lf 53332555817037) (lf 141303956250849)) (node (lf 95119098552483) (lf 105015911309471) (lf 141302345474209) (lf 3277119)) (node (lf 837765199746654370) (lf 13893181639) (lf 68726792478765) (lf 3408249))) (node (node (node (lf 117108525703317) (lf 136352327729216) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 123709085573321) (lf 141303956185273)) (node (lf 12684861589) (lf 35738222026781) (lf 139103322218715) (lf 3416479)) (node (lf 100616656707747) (lf 35738222010417) (lf 15638257831) (lf 3162443)) (node (lf 11879686309) (lf 128106595147913) (lf 1135039063399170220) (lf 3383707))) (node (node (node (lf 819742003801809042) (lf 128657088397396) (lf 819742003801809042) (lf 819742003801809042)) (lf 35737953558553) (lf 12544200349672429731860) (lf 139104127525053)) (node (lf 1302679) (lf 12953559213) (lf 9298167940976811344028) (lf 3260687)) (node (lf 89464347826477860678582280) (lf 9445602264933595545776) (lf 136905372803303) (lf 3375457)) (node (lf 11879702699) (lf 129207314784459) (lf 110620845065368920025317422) (lf 131951596797976)))) (node (node (node (node (lf 1417373) (lf 116560447045686) (lf 1417373) (lf 1417373)) (lf 11216124835161333678124) (lf 14832738501) (lf 13577312605488510992464)) (node (node (lf 50031738707987) (lf 1917034) (lf 50031738707987) (lf 50031738707987)) (lf 12953526425) (lf 66526963769369) (lf 141304359002305)) (node (lf 1335331) (lf 69823216672799) (lf 1843297) (lf 3178801)) (node (lf 58827831894059) (lf 117111747289283) (lf 1630363545496281130) (lf 3375473))) (node (node (node (lf 10403111059) (lf 131953878499386) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 1958095) (lf 9445818464107209818288)) (node (node (lf 4093911069) (lf 139654083887216) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051482) (lf 51133398294557) (lf 9482770506747171700960)) (node (lf 94569275629730) (lf 140200551833775) (lf 1892515) (lf 3440961)) (node (lf 3288703019) (lf 15503843527) (lf 13429788191944845393964) (lf 3506553))) (node (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 11437260579666835849238) (lf 132505178579145) (lf 16712007864)) (node (lf 1302559) (lf 68723839311917) (lf 121510733455517) (lf 3547567)) (node (lf 127005875314855) (lf 11806208975238511067168) (lf 1071984270166769830) (lf 3178833)) (node (lf 15906218149) (lf 936859236700815496) (lf 62129856929839) (lf 3506559))) (node (node (node (lf 84628054252200188107210760) (lf 139652204838996) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279136281) (lf 121510330671253) (lf 1153060608667254972)) (node (lf 53330676293663) (lf 139101174472861) (lf 1843419) (lf 3227925)) (node (lf 128104447402149) (lf 9445602263833815416992) (lf 136904835915945) (lf 3490145)) (node (lf 11745452199) (lf 1679437) (lf 140203907735783) (lf 100066832859176))))) (node (node (node (node (node (lf 1597587) (lf 123156577386536) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 6241787981) (lf 140203773485263)) (node (node (lf 88520954929289) (lf 136354072559706) (lf 88520954929289) (lf 88520954929289)) (lf 12953526455) (lf 120960574849172) (lf 25636626494)) (node (lf 106113677910169) (lf 35738356244535) (lf 2089185) (lf 3424537)) (node (lf 128104984289417) (lf 13356277955) (lf 136904835670185) (lf 3424615))) (node (node (node (lf 148439304618014) (lf 131953610063926) (lf 148439304618014) (lf 148439304618014)) (lf 132503030849705) (lf 5436465227) (lf 132507192074449)) (node (node (lf 120407194820755) (lf 128658296356966) (lf 120407194820755) (lf 120407194820755)) (lf 106115288604825) (lf 1558296054712582170) (lf 141304358772929)) (node (lf 11476967587) (lf 140200686117051) (lf 1585320401054597152) (lf 3424567)) (node (lf 129204361732267) (lf 1630279) (lf 16040943787) (lf 3506545))) (node (node (node (lf 1243008891927830546) (lf 116561118134336) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 12685090965) (lf 53331750395977) (lf 2039929)) (node (lf 10805813403) (lf 104466222637226) (lf 53332555767837) (lf 9482761497348356702400)) (node (lf 56628003282983) (lf 9371810785588751483038) (lf 61029942616103) (lf 3178821)) (node (lf 4094009381) (lf 48933703852103) (lf 139104127639725) (lf 3391869))) (node (node (node (lf 10268893331) (lf 136352864600136) (lf 10268893331) (lf 10268893331)) (lf 104465954168998) (lf 1080987069898670284) (lf 208915598770236)) (node (lf 10805829783) (lf 106115557187741) (lf 123709890928797) (lf 3244301)) (node (lf 1035923583082487970) (lf 141300197744829) (lf 66527500755017) (lf 3424597)) (node (lf 3288719399) (lf 1663051) (lf 69826572574767) (lf 105563317338136)))) (node (node (node (node (lf 145138219417609) (lf 131952670539816) (lf 145138219417609) (lf 145138219417609)) (lf 62126769446959) (lf 14027432139) (lf 9372026984762366017742)) (node (node (lf 828750302635278484) (lf 126458870415456) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115288719529) (lf 66526963769429) (lf 17249067247)) (node (lf 123705863938201) (lf 69823350956087) (lf 1794255) (lf 3178785)) (node (lf 8560081976655523119240) (lf 1663171) (lf 1117020816129196200) (lf 3391851))) (node (node (node (lf 13825851550) (lf 105565599039546) (lf 13825851550) (lf 13825851550)) (lf 132504104607917) (lf 7449731143) (lf 132507057856689)) (node (node (lf 981871590655615122) (lf 139653412798566) (lf 981871590655615122) (lf 981871590655615122)) (lf 9150449853405433495704) (lf 120960977551514) (lf 141304224686305)) (node (lf 1400995) (lf 140200686117039) (lf 15101206689) (lf 3359035)) (node (lf 102816082649251) (lf 113812943986883) (lf 68727060930667) (lf 3506547))) (node (node (node (lf 117108525670547) (lf 126456722931776) (lf 117108525670547) (lf 117108525670547)) (lf 12349374612) (lf 12396716465226540220488) (lf 206716306915384)) (node (lf 10805813397) (lf 104466155389082) (lf 68725718556701) (lf 3219847)) (node (lf 10847144907794660253730) (lf 35738356260921) (lf 1612345848116068390) (lf 3211591)) (node (lf 11611234469) (lf 99135754527527676485861384) (lf 1135039063399415980) (lf 3506557))) (node (node (node (lf 10671546515) (lf 123159530176596) (lf 10671546515) (lf 10671546515)) (lf 104465886920854) (lf 6107586627) (lf 141304224653533)) (node (lf 12819095707) (lf 16980091067) (lf 139103053717661) (lf 3162383)) (node (lf 31339370061863) (lf 141300197728441) (lf 66528037642281) (lf 3440987)) (node (lf 4228243499) (lf 12175256455500821782594) (lf 69826438324271) (lf 1245208)))) (node (node (node (node (lf 13423149193) (lf 102266795671606) (lf 13423149193) (lf 13423149193)) (lf 62126769446953) (lf 14027432133) (lf 9372022478413690945710)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 66526426865689) (lf 141304359002361)) (node (lf 1008894837821505688) (lf 69823216705583) (lf 2089167) (lf 3457321)) (node (lf 1400875) (lf 1459208065542299714) (lf 61030211084331) (lf 3342701))) (node (node (node (lf 3422724115) (lf 1523770) (lf 3422724115) (lf 3422724115)) (lf 1080969475564880044) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 2214830107) (lf 139653681234026) (lf 2214830107) (lf 2214830107)) (lf 34638576115739) (lf 68725987057755) (lf 141303956250817)) (node (lf 11342749859) (lf 140200551866551) (lf 1153045214430625952) (lf 3350935)) (node (lf 1053937981860438178) (lf 127007486189767) (lf 68727060930637) (lf 3424633))) (node (node (node (lf 14295441557) (lf 138551351017536) (lf 14295441557) (lf 14295441557)) (lf 11437260579666835947558) (lf 132505178595529) (lf 17181909224)) (node (lf 14832345237) (lf 68723839311931) (lf 123709890977949) (lf 3449251)) (node (lf 127004935774371) (lf 35737953509409) (lf 128108608413863) (lf 3195211)) (node (lf 12685025453) (lf 128107132035269) (lf 1957999) (lf 3408255))) (node (node (node (lf 1253401) (lf 131955623329876) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 12544182333624451366932) (lf 140754468831452)) (node (lf 1564831) (lf 12953559197) (lf 9298167940976811278492) (lf 3293455)) (node (lf 89464347826477860678565896) (lf 9445602264933595545760) (lf 132506789404873) (lf 3408225)) (node (lf 11879702695) (lf 129207314800843) (lf 140203907735787) (lf 136349643374616)))) (node (node (node (node (lf 1679517) (lf 123157516910646) (lf 1679517) (lf 1679517)) (lf 97318524526761) (lf 15906480325) (lf 13577312605488510992432)) (node (node (lf 10404224882845128286226) (lf 1966192) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711688377) (lf 66526426767385) (lf 141304358969585)) (node (lf 2617548835) (lf 96111964126363120197550110) (lf 53332555800657) (lf 3211569)) (node (lf 58827831861283) (lf 117111747322053) (lf 1630362445917274154) (lf 3408241))) (node (node (node (lf 84672462880915) (lf 136351925076026) (lf 84672462880915) (lf 84672462880915)) (lf 3691405331) (lf 1712209) (lf 9445818464106941382832)) (node (node (lf 6241394717) (lf 138555109113976) (lf 6241394717) (lf 6241394717)) (lf 11584834533905444192282) (lf 68725718605901) (lf 9482770506747171700928)) (node (lf 1368103) (lf 140200551833759) (lf 1925315) (lf 3473729)) (node (lf 4094009387) (lf 1035941177416278210) (lf 139104396091627) (lf 3539321))) (node (node (node (lf 30238650343447) (lf 1638472) (lf 30238650343447) (lf 30238650343447)) (lf 11437260579116744491030) (lf 132506252353741) (lf 140754200363192)) (node (lf 2214846491) (lf 68723839311901) (lf 139103053766861) (lf 3383707)) (node (lf 100617059360931) (lf 11806208974138999439392) (lf 1908841) (lf 3211601)) (node (lf 15906349229) (lf 8560226109437932765320) (lf 69826572574823) (lf 3539327))) (node (node (node (lf 84628054252200188107194376) (lf 123159932829786) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953443865) (lf 14765695172) (lf 139104060407996)) (node (lf 53330676293661) (lf 16980091053) (lf 15101288655) (lf 3277077)) (node (lf 101716705222823) (lf 1597507) (lf 128108608430249) (lf 3514795)) (node (lf 12819226795) (lf 5167996997) (lf 132507192058063) (lf 102265856147496))))) (node (node (node (node (node (lf 1597603) (lf 1376296) (lf 1597603) (lf 1597603)) (lf 8781505959783715651750) (lf 7315529805) (lf 140203773485231)) (node (node (lf 101715094462601) (lf 138553095848026) (lf 101715094462601) (lf 101715094462601)) (lf 12416639145) (lf 1630359) (lf 210015244632126)) (node (lf 123705863954585) (lf 35738356244527) (lf 1843359) (lf 3490073)) (node (lf 128105521160329) (lf 13624713411) (lf 1117024664621465800) (lf 3457383))) (node (node (node (lf 1433759) (lf 136351656640566) (lf 1433759) (lf 1433759)) (lf 132504104607919) (lf 7449747535) (lf 141303419363537)) (node (node (lf 120409073901723) (lf 131956831289446) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184553) (lf 12765561280206010400794) (lf 141304224751857)) (node (lf 1351843) (lf 106115691372719) (lf 12986944727638820388896) (lf 3473719)) (node (lf 102815948431523) (lf 56630151028807) (lf 15772246187) (lf 3359091))) (node (node (node (lf 10268876947) (lf 119859653066816) (lf 10268876947) (lf 10268876947)) (lf 12684927125) (lf 62128917192781) (lf 66527500640313)) (node (lf 10537361557) (lf 104466222637210) (lf 68725987057741) (lf 3162371)) (node (lf 56628540153895) (lf 9371810785588483047582) (lf 61029808136231) (lf 3195205)) (node (lf 7315234853) (lf 57729796874309) (lf 139104396091597) (lf 3416479))) (node (node (node (lf 100615985504407) (lf 138551887888456) (lf 100615985504407) (lf 100615985504407)) (lf 104465954168982) (lf 6107603027) (lf 208915598639164)) (node (lf 12819112095) (lf 139101174472891) (lf 139103322218701) (lf 3260685)) (node (lf 1035927981128999074) (lf 141300197744825) (lf 66527500754985) (lf 3490133)) (node (lf 4228259887) (lf 58829979623499) (lf 69826438324327) (lf 109961363914776)))) (node (node (node (node (lf 110512261243017) (lf 136350717116456) (lf 110512261243017) (lf 110512261243017)) (lf 35737416605737) (lf 13758980293) (lf 9372026984762366017710)) (node (node (lf 828746454143238280) (lf 128657893703776) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288719513) (lf 53332287332377) (lf 17249067199)) (node (lf 123708011454621) (lf 69823350956079) (lf 2089179) (lf 3195173)) (node (lf 8560118005452542083208) (lf 1613893) (lf 1117024664621220008) (lf 3457387))) (node (node (node (lf 1204243) (lf 109963645616186) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 14027448523) (lf 141303419347153)) (node (node (lf 981886983952629915) (lf 131957099724906) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 1810525) (lf 141304224686273)) (node (lf 1351717) (lf 140200686117023) (lf 17248821409) (lf 3391803)) (node (lf 129205167055019) (lf 13490512067) (lf 62129722712109) (lf 3252619))) (node (node (node (lf 14295408787) (lf 128655746220096) (lf 14295408787) (lf 14295408787)) (lf 12617810068) (lf 114912858317001) (lf 1693419987324829752)) (node (lf 12684894365) (lf 1548349) (lf 123709890978005) (lf 3227907)) (node (lf 10847144912193109418018) (lf 35738356260897) (lf 1612349146650951718) (lf 3424585)) (node (lf 12684992683) (lf 128106595147973) (lf 1080994218401956012) (lf 3539325))) (node (node (node (lf 12282159251) (lf 1736788) (lf 12282159251) (lf 12282159251)) (lf 1515577) (lf 1744981) (lf 141304224653501)) (node (lf 1302683) (lf 139100906021037) (lf 9298167940976811344076) (lf 3211535)) (node (lf 89464347826477860678582308) (lf 141300197728433) (lf 62129453998121) (lf 3490139)) (node (lf 7449468967) (lf 12175328513094859710530) (lf 69826438291535) (lf 126454038577176)))) (node (node (node (node (lf 630813) (lf 105565330604086) (lf 630813) (lf 630813)) (lf 11215908654132681343016) (lf 14832771277) (lf 1974385)) (node (node (lf 50031738724379) (lf 139653010145376) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 66526963769417) (lf 141304359002353)) (node (lf 1008911880453079196) (lf 69823216705567) (lf 2089119) (lf 3195179)) (node (lf 58827026571307) (lf 112713432342723) (lf 59930564976683) (lf 3285391))) (node (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 1080969475564863656) (lf 1695947) (lf 9445818464107210014896)) (node (node (lf 1946378261) (lf 136355548954736) (lf 1946378261) (lf 1946378261)) (lf 32439015923739) (lf 53332555816989) (lf 141303956119745)) (node (lf 11611185315) (lf 140200551866543) (lf 1925351) (lf 3375425)) (node (lf 1053944578930204834) (lf 15503794375) (lf 68727060930605) (lf 3449251))) (node (node (node (lf 14295474325) (lf 139650862661696) (lf 14295474325) (lf 14295474325)) (lf 11437260579666835947542) (lf 132506252353743) (lf 140754200363192)) (node (lf 14832607389) (lf 68723570860077) (lf 121510733455565) (lf 3482023)) (node (lf 100617059377319) (lf 11806208975238779568176) (lf 16040911047) (lf 3260747)) (node (lf 15906250925) (lf 128106595131529) (lf 62129856929895) (lf 3441023))) (node (node (node (lf 84628054252200188107210772) (lf 136353669906516) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772715033) (lf 12544200348022960848916) (lf 140754468831420)) (node (lf 1318945) (lf 16980123837) (lf 9298154428528259072156) (lf 3178773)) (node (lf 97318121824421) (lf 9445602264933595480224) (lf 132506789404841) (lf 3440993)) (node (lf 12819243183) (lf 981897982156300482) (lf 132507192090831) (lf 138548666662936)))) (node (node (node (node (lf 1679533) (lf 1490998) (lf 1679533) (lf 1679533)) (lf 106114751783085) (lf 15906611405) (lf 13577312605488242360368)) (node (node (lf 102814874558611) (lf 2031736) (lf 102814874558611) (lf 102814874558611)) (lf 12416524441) (lf 1794139) (lf 141304358969537)) (node (lf 2886000675) (lf 106115691405495) (lf 1585320401323098192) (lf 3326257)) (node (lf 10994520702001000833058) (lf 112163609419970) (lf 15906726059) (lf 3441009))) (node (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 53331750412361) (lf 9445818463007429755056)) (node (node (lf 4093878293) (lf 139654620758136) (lf 4093878293) (lf 4093878293)) (lf 105016045559979) (lf 68725718605853) (lf 9482770506747171569856)) (node (lf 30239321546787) (lf 7084410014100092207262) (lf 1925283) (lf 3506497)) (node (lf 3288703013) (lf 1646665) (lf 132507057873101) (lf 3187075))) (node (node (node (lf 1252017190694215698) (lf 126457259802696) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 105015777091735) (lf 132506252353737) (lf 2072701)) (node (lf 4228128799) (lf 11658630518499585654812) (lf 139103053766813) (lf 3227913)) (node (lf 127005875298467) (lf 106115691421881) (lf 66528037642343) (lf 3342673)) (node (lf 8707709976289488486564) (lf 1044945627757707400) (lf 62129856897103) (lf 92369177608216))) (node (node (node (lf 88520954929301) (lf 1785946) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023593) (lf 14765695124) (lf 2089087)) (node (lf 53330676293657) (lf 16980091037) (lf 17114603739) (lf 3162391)) (node (lf 101716168335497) (lf 5033730115) (lf 136905372803273) (lf 3539297)) (node (lf 16040452267) (lf 6241755211) (lf 132507192058031) (lf 105564391079976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2272461c0c70041 0x231644f88990abe 0x21d2463c26f0491 0x1fea464c8710abe) (w 0x233640b88cb84fe 0x1202467c55f0c91 0x4d412648d180aa 0x157c32548d38012)) (q (w 0x235e035848891ab 0x1f2246cc2930121 0x9246dc6630daa 0xc4c34148dd8dde) (w 0x238617082c691bf 0x238e2e285c30041 0x23963a987bf0eb5 0x1ec4473c7d30e41))) (q (q (w 0x1b82475c25511d3 0x400c86c70f7e 0x23be29f800891db 0x152a363c6c70001) (w 0x1b3437148f18bae 0x1b8e37786cd8032 0x181630386050059 0x1bbe17882ef0041)) (q (w 0x82479c2f111c5 0x144c01648f589ba 0x23de0a382548a27 0x11ca47cc0f5058d) (w 0x1e8c3c348fb807e 0x152c47fc72711fb 0xcdc016490184aa 0x104c33a49038672)))) (q (q (q (w 0x241e20984ac920b 0xb23c5c7d30f15 0x78c0cf49098bfa 0x2416208890483c7) (w 0x1e02485c2f30041 0xbdc33b490d8fa6 0x9a2488c69b121f 0x1ad432b49138516)) (q (w 0x1edc3eb4915853a 0x1b5c3dc8650922f 0x246e1d284889233 0x122248cc9190e29) (w 0xa4432c491d876e 0x1cb636e872c923f 0x199a490c3a70a91 0x1edc3cf4923896a))) (q (q (w 0x1f4c3e849258f6a 0x1a0c494c7b1124f 0x24b62ee86511257 0x1d8a497c2a10cb5) (w 0x1aac32c49318f8e 0x1d9e36c87669267 0x193249ac28704d1 0xbe401049379252)) (q (w 0x145c301802c9273 0x24f63d9864c9277 0x1a0a49fc7630da6 0xdea4a0c6dd0fa2) (w 0x24640b84943845e 0x251614282669233 0x2382369c6d30f05 0x1adc32a4947864a))))) (q (q (q (q (w 0x252e3e387c49293 0x253e333894d8f66 0x1a4a4a8c4eb0ce9 0xa9c32b49538bf6) (w 0xe6c23e49558af6 0x1b5e36b871492af 0x99a38ac2d50ccd 0x23f42a549598516)) (q (w 0xbb4163495b8f72 0x257e117837892bb 0x1b7636e87d10d09 0x19344b0c9290d09) (w 0x1c263e0870892c7 0xd1a4b2c5150059 0x1614497496781ea 0x1ed43db873a92d3))) (q (q (w 0x25b6167835892d7 0x1cda4b7c6d50f69 0x11f2390c7210fa6 0x179c2a74971873a) (w 0x25d62bf865492e7 0x24aa48bc9170d05 0x1c1a495c8d50bba 0x25de3dd87078efa)) (q (w 0x19624bcc5c90041 0x109c340497b853a 0x19624bec525084f 0x17ac345497f8516) (w 0x26062b986548d17 0xb236ac6d50eed 0x24ec34949838402 0x261e4938772930b)))) (q (q (q (w 0xcd416349898d02 0x263618f82669317 0x25e24c7c32b1289 0x8041a249918b8e) (w 0x1edc389499381ea 0x26562f786808e27 0xb324cbc2f70cf1 0xa2c32d49998152)) (q (w 0x26761c283bc9337 0x1d8e3b187c70ee9 0xdc24cfc4490a49 0x9224d0c299045e) (w 0x88c1b849a385c2 0x269e2e38020934b 0x257a4d4c2991285 0xbf44d349ab8532))) (q (q (w 0x1e5c39949a785fe 0xc76012831d0de6 0x1a12399c21502e9 0x249c3e149ad861a) (w 0x9a24d8c663135f 0xa8c32c49b3827a 0x26de1868682936b 0x2424dcc9310f65)) (q (w 0x1e8c3a849bb8a5e 0x26f64b786488ea3 0x5440c749bf8fae 0x19324e1c1351383) (w 0x107c4bc49c584ea 0x17fc484497981a2 0x271e17b824a9213 0x272615281110121)))))) (q (q (q (q (q (w 0xdda47ac4df11e9 0x1f24e5c0e501e2 0xbe447a49cd8016 0x19e24e7c6750cee) (w 0x23d401089d185f6 0x274e4e785c90b8e 0x201a4eac5ff0c79 0x275e44e885d0ade)) (q (w 0xb24ecc41b0745 0xa3413249db80e2 0x24e617d893893bb 0xa344efc15b0321) (w 0x278e167837a93c3 0x19dc4f2c4ed1321 0x171c4a849e78cf2 0x254635789e71272))) (q (q (w 0x98609182610499 0x27a61c3840f0745 0x1a1a3a9c7bf0ea5 0xf9c47646878616) (w 0x25c04d89eb87d6 0x6640ce84a30942 0x1bd43b8879893db 0x11ca2f9c0250be6)) (q (w 0x1b1a37ac7bb0ece 0xc0c16246c78d92 0x1e6646d87b48d93 0x152a370c6e10031) (w 0x179c4db48db827a 0x1b8e371802493df 0x1f0436549f181fa 0x27ce00087110d97)))) (q (q (q (w 0x245e12a89170e49 0x152a4fac5ab0cf9 0x112431049f78bce 0x27ee224861a93f3) (w 0x1d024fec5e70a91 0x1d061ac86db8db6 0x267a4ffc6970ce9 0xa8432b4a0181fe)) (q (w 0x281618186849407 0x1872503c5d90d01 0x3fc2904a09842a 0x283610a81729417) (w 0x1ed2507c2cf0ccd 0x193429086d58daa 0xf723dac28101fe 0x1502508c38b0712))) (q (q (w 0x1e92509c003000a 0x193236cc9f90db2 0x2423d2c4950502 0xa3c0484a1580d6) (w 0x24fc2394a1780d6 0x1f6c3b38470927f 0x28663db87848ecf 0x1edc3924a1b8fae)) (q (w 0x95450ec7d70e4b 0x1ea250fc30d135a 0x51c321854b0da6 0x122c224851e8da7) (w 0x288e0a3854a9443 0x233a512c48f1415 0x15e41f04a27891a 0x1b543244a29876e))))) (q (q (q (q (w 0x28b624686489457 0xab22d2c5a50599 0x126c3da4a2f80aa 0x1b6636c877a8f6b) (w 0x147a48dc05b1235 0x15ac5158449092e 0x175c2a44a2b892e 0x28ce1db85889463)) (q (w 0x1dd251ac2970121 0x14843338a379296 0x1e663cc864a9473 0x198c51dc9af0d01) (w 0x28fe4d78666947b 0x1e6a520c0550125 0x1f463e88a438fa6 0x24343e14a458c36))) (q (q (w 0x291e2d68662921b 0x19423bdc77d0ef5 0x1b5607f85210daa 0x18ea524c9870a41) (w 0x1bc40124a4b8baa 0x19244dc84708de3 0x1e863d187a0949b 0x1942527c9290c95)) (q (w 0x25343254a51893a 0x29562ee854894a7 0x1a1252bca1b0d01 0x24a43404a59949e) (w 0xdc252ec64914b7 0x1d0c3954a5f854a 0x1d0e027824a8e57 0x25ea3a7c7b70e9d)))) (q (q (q (w 0x1a7c32c4a618d6a 0x1c163db870494c7 0xfe23b2c7b70ec9 0x1efc37643f9870e) (w 0x299628b802c8ddb 0x19d2533c32d0059 0x18ae3158461082e 0x1182534c33b0059)) (q (w 0x29ae31b863d0b8e 0x18f249dc6011275 0x1a4a536c2250c06 0x2602537c603066e) (w 0x14545324a718d3a 0xf9c16886e294e7 0x152c04c82b90856 0x1e1c25189ed0942))) (q (q (w 0x1e8c233872f0ed6 0x1c9c257886f0f8e 0x226c33c89e70e46 0x16f44d380b304aa) (w 0x264411c8271028e 0x226441a88070c76 0x18ac43f884b103e 0xf0428f462b8aba)) (q (w 0x1ea432143c38786 0x1ea63e384670f0f 0xc0c2878a710c55 0xcec19681e11206) (w 0x141428a897514d6 0x29cc0fb86030d3a 0x7dc2828a6b0b02 0x1a744ba8a730c06))))))) (q (q (q (q (q (q (w 0x145434e89850a2a 0x26162c08a028c57 0x27b611c830504a9 0x10642304a6b84e2) (w 0xca4033826694eb 0x924069805894ef 0x16b430d4a79849a 0x29ee22485d70ac2)) (q (w 0xd1253ec69d0ca9 0x3a408b4a7f81ea 0xf4c2444a81819a 0x1ac5408a838122) (w 0x13a40104a81852e 0x13ac0104a8589ce 0x2c42d4a8789da 0x1e403b80ff100a))) (q (q (w 0x291652288de9513 0x132433380bb0a41 0xd02545c7c90eee 0x173a1a0c343004e) (w 0x9b21a1c01d0036 0xc2c40b4a8d82be 0x8e418982ba951f 0x1edc3c2854a9523)) (q (w 0x2a4e0ad82648f0b 0x172e2e5801f0b99 0x19942e6c94b0f39 0x18f254bc61d152b) (w 0x45254cc6b908be 0x2a6e1bc8373019e 0x4523c0ca430f01 0x21ca071c0e3018a)))) (q (q (q (w 0xebc2444a438b5a 0x2a7e0d882c4953b 0x1972550c5e70d01 0x52c2a54aa38b0a) (w 0x2a9e074802c954b 0xb12554c0e90229 0x1f143324aab839a 0x3c1f147c58f8e)) (q (w 0x2abe25a8662955b 0xb12558c7d10c39 0xb9c33b4ab38252 0x1d743e08746956b) (w 0x1d760d782c48e8f 0x23a4c7af0e91 0x2a5430d46cb8d96 0x2ade25a886a952b))) (q (q (w 0x2255cc5ad0cc9 0x1dc437440a38146 0xc6c34246e98032 0x7c40f782548ee3) (w 0x2af607b85269577 0x9255fc1d10369 0x6ac16246ed8dda 0x16fc2e080209583)) (q (w 0x2b160d580209587 0x25e633b89790cf1 0x2b1e2fc85f70059 0x1eca564c0ef058d) (w 0x3141ba47c58f8a 0x1e363e3878c9597 0x12b2566c1090059 0x249c50345a18b42))))) (q (q (q (q (w 0x2b365668374959f 0x1932568c00f0125 0x1f143264ad392de 0x2b5e1db83d895ab) (w 0x14923c7c7a30f1d 0x3c1f047a3930e 0x18dc21a863e930f 0x2b6e219863c95b3)) (q (w 0x1a0a56ec5bd0ced 0x48c0b44adf8fa2 0x2b8e22783da95c3 0xfe2572c00f0121) (w 0x6ec0f143f9881e 0x78e14e89a28377 0x29da55ac6ab1569 0x1abc4e94a77851e))) (q (q (w 0x1b3e367800093a7 0x62000c6d10001 0x1b9400c46d18dce 0x6637580188dcb) (w 0x190a012c6f30049 0x1eac32146e78f4e 0x190e3d686428dd7 0x1da2379c77d0edd)) (q (w 0x1f4c37347698fa6 0x1cbe3e3872e8dcf 0x1e1a3b5c7c70ed5 0x1edc375476f8f8e) (w 0x1bfe3df86fe8dd7 0x1c3a37cc7c10df1 0x1f0438b470f8f82 0x1d563e087548e2f)))) (q (q (q (w 0x1b7a3bec7c10f21 0x1ebc37d46df8f5e 0x1c063d787008df7 0x1d5a367c7af0d9d) (w 0x1e5c36847578f2e 0x963cb80248da3 0x1c7a38cc7350e31 0x1cd4000471f8e6a)) (q (w 0x6639a80188003 0xd5a39ac55f1259 0x9c40a382550e42 0xd723c3c239060a) (w 0xd5a3c8c0ff04fa 0x196a3cbc30504e2 0x76409d47a78af2 0x13c3d5c24d0496))) (q (q (w 0x1ebe2b6864a8f5b 0x99a3d6c0030f59 0x35423e47b780de 0x13d423e47bf8902) (w 0x12d443f47c18f7e 0x1fb23e9c88b0f8f 0x12b2496c88b0936 0x16b444d4ae78156)) (q (w 0x9f413887e095d3 0x1fec13987de95d7 0x49c1244aeb95d6 0x2bbe2b6889e95db) (w 0xf6a578c39907b5 0x12644324af3873a 0x1f9a57ac8930fea 0x1faa57bc85b0936)))))) (q (q (q (q (q (w 0x2bd457b8497093a 0x2bde189868495eb 0x2052574cae91139 0x2257cc82d135a) (w 0x2bf629d8afb8a72 0x166257fc0ef0155 0x281c4114b018bae 0x2a3a581caf7104a)) (q (w 0x205a547c68515ee 0x2be2582c30b0626 0x29ec3f34af9951e 0x22583c7f30fde) (w 0x2c0ba4b098a76 0x125c4004b0b8506 0xe1c2564b0d900a 0x9ec13c87de961f))) (q (q (w 0x1fec14187e09623 0xbd41254b119622 0x110c3714b1380ae 0xb541ab4b15888e) (w 0xe2c2444b17860a 0x10e41f04b198012 0x221258ec4331637 0x122258fc893096a)) (q (w 0x16a2590c481070a 0x8e412a41a5834a 0x2c9657b881e9647 0xfba593c30b1095) (w 0x1f52594c8dd0eaa 0x1bc2595caf70ede 0xbec47147018e02 0x196217dc6750cf2)))) (q (q (q (w 0x43a54b2d8552 0x8543c34001872a 0x238c49c8676965f 0x2cc617d84ed09d6) (w 0x23b2599c5790ca9 0xa5c32c4b358136 0x2ce62b98656966f 0x2cee18b83150dc5)) (q (w 0x95a59ec7d50d01 0x1b6c3ee4b3f8626 0x17744c48a209683 0x2d163bd851e9687) (w 0x11244304b478f76 0x51c4fb4b49915e 0x2d3610a87909697 0x5d40b9811d029d))) (q (q (w 0x2d3e0358266829f 0x111428f4b51851e 0x192a259c4b3088b 0x11b43b74b5394b6) (w 0x2c07f807a88db 0x2d5e2b8885c96ab 0x2d6622485d90c35 0x238a3cac0190f29)) (q (w 0x2d6e33b867909da 0x2d7622484990a3d 0x11125afca210fe5 0x11ac3634b618982) (w 0x17744484b6388d2 0x176446f4b65911a 0x2da626c847e96cf 0x19da5b5c43707f1))))) (q (q (q (q (w 0x1bec3784b6d91c6 0x226c503889c96df 0xf3600583cc96e3 0x21424e8c4df13a1) (w 0x226a5b9c84f0bb2 0x21325bac89d0bb2 0x12343264b778bba 0x2dee213851e96f3)) (q (w 0x95c55d870100bd 0x2aee1d780088e03 0xb25bec3bb0059 0x1ac48e4b7f8a1a) (w 0x215c182882a9703 0x274447189ce9707 0x2e16193802c93a3 0x1f543424b878a1a))) (q (q (w 0x2e2e2f3888e9713 0x23a5c6c6dd0f85 0x1e4c2dc4b8f80d6 0x8b431f4b918dd2) (w 0x111626384449727 0x2e563e6877b0a41 0x404386c6ed0e19 0x2e5e06880928203)) (q (w 0xd6255bc4c3156d 0x2e6e16a8b9981fe 0x192a5cec40d08c1 0x23ae2b3814711d6) (w 0x2dec16b84070dc5 0xc5c33386630a3e 0x225cfc685062a 0x126c3264ba1814a)))) (q (q (q (w 0x2e961858b9a9747 0xf2a59fc239167d 0xb2213c427085a 0x14445bf442d8872) (w 0x2ea6471867c974f 0x51c32588e91645 0x57413248e98ace 0x15c400584269757)) (q (w 0x14942028520884f 0x14845bd8100880b 0x2eb607784ac8203 0x128a5d7c3990011) (w 0x2225bc4b7012e 0xc9c5be4bb18772 0xe141e7839e9767 0x2ede355884a976b))) (q (q (w 0x1a125dcc43108c9 0x1da43b94bbb8616 0x28d60358a34977b 0x22745dfc5dd1131) (w 0x2f0e257847e9783 0x18725e2c55d0cb5 0x196a108c2110b6e 0x252c3914bc78afe)) (q (w 0x40e38681029793 0x11c2386c03100bd 0x102c30d4bcb88ce 0x1b6c3bf4bcd888e) (w 0x1b7e36f86e4979f 0x2f4607b877b0a45 0xe7a5ccc30b1731 0x152a5e9c387081e)))))))) (q (q (q (q (q (q (q (w 0xca45c241418282 0x9f407f835a970b 0x5c40df821a97ab 0x1bc0044bd782e6) (w 0xb5c2db866497b3 0xb45d5800897b7 0x132416c866697bb 0x131c2da866297bf)) (q (w 0x2f865ed8bdf0dc2 0x196a5f1c27d1749 0x44450b4be58ae6 0x112c00c875e97cf) (w 0x2db417c8a8497d3 0x138c23f42f985f6 0x2fb6066853497d7 0xc545f7c5e50d05))) (q (q (w 0x2fce281802c97e3 0x13a417c4bf58a0e 0x133c23f42f985f6 0x19541ea846297ef) (w 0x121429a8433082a 0xd5a5fcc6a909c6 0x1da42504bfb841a 0x12fc59d4bfd8f86)) (q (w 0xecc0164bff897a 0x7d40ea82329803 0x1adc48f4c0386ea 0x301e35b8b2c980b) (w 0x18ea604c11106e9 0x119c2514c0b845a 0x303e4c88676981b 0x2672608c45d0a69)))) (q (q (q (w 0x192a609c4890872 0x192c44f4c158ae2 0x842168af2982f 0x306600783de885b) (w 0x1ca60dcb131215 0x1a7c5964c1d81d6 0x308614d89a2983f 0xb12611c28b04c9)) (q (w 0x34c5fc4c25866a 0x3a40894bf9819e 0x106429a836b184f 0x19e40ee8bf90042) (w 0x187a1b5c4e30cea 0x2afa5fcc2150ada 0x30a616382cb03fa 0x47e0f5811f033d))) (q (q (w 0xb320cfc2d5165d 0x820f5c2c7039e 0x107433a4b2f883a 0xbbc1788a870042) (w 0xbf417f80209857 0x7400d85d0985b 0x30c602a824a985f 0x2f3c1ac4c338546)) (q (w 0x30de21b84ac986b 0x196a61cc6e70f85 0x1d8c2904c3b8b0a 0xf7c5dc83e28ec7) (w 0x23c07281169773 0x8543cb40e58126 0x30f62ee8a968f2f 0x45a61fc2ab0cb1))))) (q (q (q (q (w 0x1adc4bd4c4180d2 0x95618682549887 0x81a622c6b10cf1 0x1a02623c1590446) (w 0x119c2394c498bc6 0x313618b86849897 0x1b4a0fcc1f90465 0xb8416246d38bae)) (q (w 0x19241e28548989f 0x256c3d74c518c36 0x2b523d7c14704f2 0x1b9c3d8495b859e) (w 0x1b4439882de98a7 0x1cc64a68b7885bf 0xb1a62ac4cb0cc5 0x1a142518303012a))) (q (q (w 0xc6c02e825698af 0xc6e2f586ec80bb 0x1a0a62cc57b0cb5 0xcdc1664c5b8bb2) (w 0x8141a34c5d835e 0x3636f800c98bf 0x25b236fc1af0599 0x6fc1ab496d8db6)) (q (w 0x5364f9814c98c3 0x8544f9c4490c3d 0x3196359898098c7 0x319e23384b908e5) (w 0x199a634c6a71301 0xbb41274c6b8972 0x31be1c888ec98db 0x592638c94b0e71)))) (q (q (q (w 0x1ac4c64c738402 0x7dc11a4c75851e 0x37e06f8684846b 0x26ca63bc4570c69) (w 0x82431c49b380b6 0x179c3414c79887a 0x19762c0865c98f7 0x11d263ec07104cd)) (q (w 0xc7c54944759372 0x1ac417c49b9851a 0x31fe34c867485f3 0x92c12782a10275) (w 0x320e06580ac9903 0x6ca642c0d10229 0x3240554c87839a 0x2b4e569873a9913))) (q (q (w 0x1922645c40f07ed 0x10741cf4c8d98a6 0x35c06582c8991f 0x324610986e28593) (w 0x131607e84c50a41 0x1d5e1f787570e15 0x324e02780570159 0x14d264ac40b1721)) (q (w 0x18fa64bc45f0d72 0x3cc0394c99845e 0x1a4a64ec91d1937 0x32863058c9f865a) (w 0x2ec3714ca38d36 0x111428f8521087e 0x238c17f8678887f 0x19d41788990994b)))))) (q (q (q (q (q (w 0x8844ea4ca78cf2 0x3cc2948503005a 0x2764272891d0042 0x117c56b85390836) (w 0xdc23f49d58aea 0x275448e853b0012 0x7d431c49d58a72 0x2fd42ff8ca98ab6)) (q (w 0x14e44ea83a3083a 0x117c2ba83b715ae 0x32ae0328b0893ab 0x32be48e8cad8a72) (w 0x32c620f80d70041 0x32ce15082a30021 0x199c2da82d90dc1 0x15ec4974cb58cc6))) (q (q (w 0x79e0f38bee996f 0x32e617482eb0041 0x1402c4cbb8492 0x9a46398266997b) (w 0x21045a58838997f 0xbb41624cc1902a 0x331611786369987 0xdc2663c2d51029)) (q (w 0x4a4062813b02ee 0x94413282c5058e 0x5de00d831f050a 0xc7c0bb80c711c1) (w 0x332602a847e82ef 0x323a5f7c31917dd 0xe241cf4c8f8712 0x1e744a58a469997)))) (q (q (q (w 0x12b2666ca7b0986 0xe241d14ccf8152 0x334e07f8a4899a3 0x164c3404cd5935a) (w 0x2a41654cd78942 0x336e34c867899b3 0x265a66ec1c306ad 0xe2c1de4cdf8d5e)) (q (w 0x3e607c852099c3 0x338e126803714f1 0x1992672c56b0c91 0x9f43994ce785aa) (w 0x33a62b787338016 0x1872675c5f10d05 0x3242676c5b70426 0x9d412d4c91841a))) (q (q (w 0x132c1c9847099df 0xb74266866699e3 0x33d605e835899e7 0x26b267bc5bd0ce9) (w 0x33ee25a8cf99362 0xd723c2c1470f09 0x198a1aec1c30392 0x28fc3414cfd8986)) (q (w 0x340619589dc99ff 0xe8a681c3a307c5 0x48c53c4d05800e 0x342634d89969a0f) (w 0x1e1a683c0031a0d 0xc94349478785aa 0xa7c02a8ad09a17 0x343e0a982649a1b))))) (q (q (q (q (w 0x19f2688c055049d 0x49409d4d1385da 0x345e63887969a2b 0x5ba68cc69f0ca9) (w 0x9320b7c1c50382 0x1e5a68dc055053e 0x15bc5ac4d1d85aa 0x130c398866296b3)) (q (w 0x338c0018cbe8e63 0xa241344d1f94f2 0xcd41324d2180d6 0x349625a851e9a47) (w 0x27c2693c0df087d 0xd5429249f181f6 0x34a625a871486ab 0x1c4c03d89b302e1))) (q (q (w 0xfc125407b8e0a 0xc4c5914d2b859e 0xa1419582649a5b 0x34c617386789a5f) (w 0x10c61ef843107c5 0x321a60ec03b1839 0x15c45854c87824a 0x2d862458b609617)) (q (w 0x1eba36ac2810da9 0x7427947af8ace 0xac30744ef89de 0x126c36a44f38c1a) (w 0x183e2b186d28c1b 0xb2369cab70cc5 0x3c0c846d58406 0x34d600781929a67)))) (q (q (q (w 0x64269bc33d14d1 0x333444d4d3983ee 0xf8420a83a29a77 0x181c3494d3d87be) (w 0x5926a0c33b1a7f 0x350e14a82cd0252 0x464066800f011d 0x55c1324d45822e)) (q (w 0x10bc20684649a8f 0x352e0d682c49a93 0x2adc43684b910f9 0x9cc1828b9a90fb) (w 0x353601d80aa956f 0x17ca61ccc390cc5 0x1a0425081f10856 0x353e49387690d0a))) (q (q (w 0x63a6a8c9af1775 0x55c4ee4d5382aa 0x43c561863a93bb 0x26bc4d64d558a5a) (w 0xc4c11c825c9aaf 0x10be2178b9c9ab3 0x299a036c06d0011 0x160c31f4a67865e)) (q (w 0xb6c10983568c7f 0x356e11c87a8973b 0x34ca6aecd450121 0x3d40164d338b06) (w 0xb2a6b0c2051abf 0x12e43314d638142 0x44e06681129acb 0x9b26a6c0eb1a99))))))) (q (q (q (q (q (q (w 0x1ad432e4d6780de 0x15a42a6465d854e 0x1aac4e84d69828e 0x3296652867493a3) (w 0x137426f8c2d16d9 0x6ca6b5cca510fe 0x35b62d4853f03fa 0x1eaa6b7c4d70959)) (q (w 0xc489828b006e 0x138427280209ae3 0x2b2607a8ac89ae7 0x186a6bac03700e5) (w 0x145469b4d778b9a 0x92a6bdc6931af3 0x9426bec0510536 0xc026bfc1dd03b6))) (q (q (w 0x360e0ec8d8181ae 0x306e618824d1836 0x21426c2c6b312e9 0x33926c3c8bb061a) (w 0x107c2414ce58922 0x76c1274d89883a 0x363661686771b17 0x23526c7c0551835)) (q (w 0x34423f48d598a6 0x135c0104d9180aa 0x16f42d44d9389b6 0x28561498a149b2b) (w 0x17f46cbc3b50ab5 0x2840104d998aea 0x366e16282c70356 0xb2c16280ed1905)))) (q (q (q (w 0x36760e482de9907 0x367e44984b11109 0x368640385671131 0xb126d1c04908fd) (w 0x8407682ef034e 0x4fc12a4da5815a 0x31826d3c2710476 0x72466e4c61838a)) (q (w 0x36a618f826499bb 0x36ae1248a2f049d 0x1b8a6d6c2ef150d 0xb8c0104daf87ce) (w 0x3b405642e585ca 0x182c3494db18596 0x36d607b8d0c9b67 0x32d2285c50b0059))) (q (q (w 0xc5c5ed8bff0dda 0x249c5f889611892 0xc5e3d987b11296 0x2f6e33c89a70ce9) (w 0x2f525f8c1350491 0x252c4914bff842a 0x32d64a587149893 0x27da6dbc6ab1661)) (q (w 0x30b252bc5e714ae 0x36e633b867509d6 0x36e26ddc57f14f9 0x14d24f3c9e7134e) (w 0x9ec40b4c27984e 0x9d43f04dbd8502 0x196a6decdbd0fca 0x336a6dfc585052a))))) (q (q (q (q (w 0xbbc5604cdb89c6 0x25d635a89749b83 0x2cba6e1c7d70d09 0x2cbe23f847d01a6) (w 0x4f40a38d21103d 0x242e17a890a9b8b 0x371e319862903bd 0x222a6e4c4b9094d)) (q (w 0x37365168dcb89f6 0xd241f0817b1841 0x260c10083b308a6 0x3c4e4806917ce) (w 0xebc1cb83da88a7 0x4d4010800908b2 0x356441a4dcf8272 0x4f4229837105c2))) (q (q (w 0x207c02d867f0312 0x2b440288dcf17ce 0x3c4e480650222 0x114c1118bf288a7) (w 0x114e00789c900d2 0x3484083815717e5 0x212c13a881f142a 0x114e137800f08a6)) (q (w 0x29dc5f3c5031305 0x212c53bcd21169e 0x201c13c827f103e 0x1244445885d08a6) (w 0x192c3248a2d04de 0x35660ad826888a7 0xc6a6e7c0510495 0x4b40d9431b8bda)))) (q (q (q (w 0x32c16341b38b52 0x17b620f81d70042 0x34401081d10589 0x107c35585ed06ee) (w 0x155e2ab848881a3 0x19422f6c13b04a1 0x182c016496b92d6 0xcec1324dd18c12)) (q (w 0x11fa6eac1611ba7 0x15f42ad4dd79ae6 0x376e0e982329bb3 0x2466141800b1231) (w 0x2c328897700f1 0x252c55740798506 0x16400d813a92ef 0x351a53cca791bbb))) (q (q (w 0x35402c4ddf850e 0x2e6c62487389bc3 0x25ac5ff4c4985aa 0x2c524b5c49b0ada) (w 0xa1c6ac4de385a6 0x379e167824a9bcb 0x2a4a6f4c215152d 0x75c1184deb850e)) (q (w 0x5d26f6c63d0c6a 0x35820bacc61041e 0x1d8c239420f8876 0x31860fb863a8ec7) (w 0x24746b0c06f15f9 0x37c618f82c69bdf 0x118a6f9c28d1ab1 0x1dec2924df58a06)))))) (q (q (q (q (q (w 0x2ece1948bb29bef 0xb26fcc0ff112d 0x1f9a6fdc3310666 0x2bf26fec4950922) (w 0x18246cb4dff9ace 0x38060968abe9b2f 0x365a701c2230311 0x14a423e4d978afa)) (q (w 0x29cc0ab826a9c0b 0xcf619e802c9c0f 0x9ae035828f04d5 0x35ec28a860b14c9) (w 0xb40b08d669c13 0x37fe0b08dfe9acf 0x1454704868f14ca 0x2d5e5ab88069c13))) (q (q (w 0xb3456481cf0369 0x1a5c4f341cf81de 0x382e06480ae93cf 0x2cd26ecc3b71bb1) (w 0x3fc0064b35812e 0x4e4128400d81fa 0x106c5438c2d1c1b 0x383e468805508fe)) (q (w 0x242a708c2410dcd 0x4d46a94e138836 0x844858dce9aa7 0x30dc1fc84ac9b9f) (w 0xbf42e486769c2b 0x8bc2bb81908b93 0x386619383789c2f 0x386e20a841b0a69)))) (q (q (q (w 0x225a608c6b91821 0x358a70ec48d09f6 0x101c6ce4d639972 0xbc617880209c3f) (w 0x208c4108a7b1039 0x222a53dc819104a 0xa7c02c4e218986 0x1b0a711c249049e)) (q (w 0x389633e867505ce 0x22624dfc9bf0d09 0x22ba713c89b14ae 0x38a645d88a714ae) (w 0x2fc2715c2a10491 0x1afc31d4e2d8542 0x179c44c42318462 0x38c63418e2f9136))) (q (q (w 0x21ba719c29b1861 0xa141244e219c42 0x1eba71bc90b1c6b 0x11d432447af8bae) (w 0x22cc52b88aa88eb 0x31c0554e399182 0x15c09b80209c77 0x1a144514e379c6e)) (q (w 0x38fe35c863a9c7b 0x3d400e800315cd 0x390600383a313d2 0x31ec721ca1b1695) (w 0x201c44c889b103e 0x391e2c288a31c8b 0x1a143eb896f1b99 0x373644f886f1146))))) (q (q (q (q (w 0x192a724c3030aba 0xcdc7244e4b9b7a 0x14ec72380f5005a 0x3d401683370662) (w 0xc0c2ae83a10a7e 0x3906720850d000e 0xc70a8e3b08fd 0x391e29f80271c82)) (q (w 0x2f8a724cae91141 0x1fb463d8e4d9682 0x212c44d888b100e 0x394636086589c9f) (w 0x212a729c32704be 0x391c0164e55842a 0x392a723c50d01ea 0x227c66488a312c2))) (q (q (w 0xcdc19083030aba 0x143407a802d0662 0x2bb272bce471c82 0x10541cf4e598ca6) (w 0x77a72dc57f0c76 0xe740108e5d826e 0x396472d8e2d0b16 0x81472b853b000e)) (q (w 0xb0405081f703fa 0x390407a802d1c2a 0x390629f8e470a1a 0x391e1e783850741) (w 0x395e00e801f0601 0x3966430849110e5 0x199272dc48d1115 0xe240044e5f95d2)))) (q (q (q (w 0x391c244803b1cc3 0x2bf2731c9e9095a 0x38ea732c4890076 0x39047314e3b8072) (w 0x399e14287aa9cc7 0x1a143eb896f182d 0x2a47304c179146 0x39ae0a388f09cd3)) (q (w 0x11fa736c0a90011 0x38540768e6f9c76 0x10542304e719cc6 0xa7c1254e7387aa) (w 0x22cc2f388aa9ceb 0x39367268bba9cef 0x228c403888b0fda 0x122273cc8351096))) (q (q (w 0x39ee1e7839917b2 0x11fc73ec04f0011 0x3a0635a891e9cff 0x1224741c0370011) (w 0x2272743c3991d0b 0x226c403888b16b2 0x3852744c7a110ba 0x39a67388e411cd2)) (q (w 0x22ea738c02b067d 0x9a2745c8b50b5a 0x242c1274e8d99c6 0x207473588049d1f) (w 0x3a46448888d111e 0x3a4e41b85dd1075 0x330641b8cc10ff9 0x22ec4568ccd112d))))))))) (q (q (q (q (q (q (q (q (w 0x22d4460887b10d2 0x21cc55c8874999b 0x204255cc6670986 0x22cc41488ab1696) (w 0x11fc01b84889d2b 0xb421b8cce9d2f 0x286e50d8c7a9d33 0x3a6e10281a51ad9)) (q (w 0x10ec668801f1ad9 0x27a407a8e9b005a 0x3a7e4938af69d3b 0x9ec3f64ea19146) (w 0x25bc3258ea3903e 0x3a943eb8e3c9d4b 0x241e78e969d4b 0x3a7474d838917a6))) (q (q (w 0x30da753ce411cd2 0x3a7407a802d1cde 0xb261bcea71cd2 0xb0c2564e6f87ea) (w 0x15e43094e9d8b52 0x83c74e46138afe 0x3a9e13a864a841f 0x368c23f8d750911)) (q (w 0x398474e8bd3079e 0x39a472082050662 0x368e73180f5186e 0x39045d78bd3041d) (w 0x30dc6d18e991cd2 0x93a107ce6301ea 0x198c4504baf9972 0x38c44514c379296)))) (q (q (q (w 0x368e33187c3124e 0xc0c6d14e419c92 0x198c5c688a29b47 0x22847248da29cc3) (w 0x390672088a09b47 0x3342731c6ab1659 0x30da734c20f0836 0x34744034c379c92)) (q (w 0x3a7601583489d33 0x22754c2850495 0x4dc0044eab807a 0x25fa757c03d1d5b) (w 0x3ab41284eb18d82 0x3ace48587ad1d5b 0x1afc630c20518c1 0x15d46654eb5868a))) (q (q (w 0x60c0498ea49d6f 0x302c1b283691b8e 0xb45c3820503fa 0x3ad46c9847b0b1a) (w 0x305c137889f1ce6 0x106c07a850d1d6e 0x83c73484d9099e 0x2e1e2ae83030a1e)) (q (w 0x2e1c1cc85831d65 0x157475a8c1704de 0x364c23d841b0606 0x133c73984d90a1e) (w 0x3d4286820f1cd2 0x392473088a0970f 0x12bc1818b871cc3 0x143c1078e6909b2))))) (q (q (q (q (w 0x2e1c2bf8cca970f 0x92a739c20f0836 0x394c1a0829d1216 0x1434244802d1ce6) (w 0x11ec267841b176a 0x83c2878e6909b2 0xb25c3cb8701ea 0x3d4254850d1d36)) (q (w 0x212a5c3cb87041e 0x2042729c8350e2a 0x20a445588bd11d2 0xa2412648e9907e) (w 0x25ae140896a9cd3 0x3a72739c2870499 0x35c1274e9d8052 0x9e44754ea581aa))) (q (q (w 0x3ace4ec820e91d7 0xb2a737ce6f0b51 0x73409b8eb59cda 0xccc5bf4eb7975e) (w 0x1afc6308eb992ce 0x3acc26c84cf170e 0x106c1cf83d50a1e 0xb8c75b4ebb841e)) (q (w 0x11ec5c3841b1d76 0x3ade1078eb31b26 0x162418185371cc1 0x143c25784d91d6e) (w 0x2dfa730c20f1d66 0xe7a75bc3230642 0x12a40d24ebb8b06 0x39046c98eb9040a)))) (q (q (q (w 0x3ae626c84af0606 0x39040d5853f1d69 0xb8c26c84af0606 0xe7c2be8eb91b26) (w 0x106c7308ebb170e 0x39061078eb30a1e 0x144e19b83390a25 0x2072730c48d1009)) (q (w 0x3902759c819092e 0x7dc0ef4e418712 0x15fc1cf4eb583fa 0x15e42898da29d73) (w 0x12bc1d1839f09b2 0x106c7208eb9170e 0x10ec3094da3841e 0x144c25485a9040a))) (q (q (w 0xe8c1cf8d930356 0x83c20d8e41170e 0x92a107c3891b46 0x179c4574513853a) (w 0x17644524613914e 0x212a309c6130bba 0x2e1e41a881f060a 0x215413c830511d1)) (q (w 0x20fc45e88111052 0x368e26789d891d3 0x2762720c2270c75 0xc2c4274ebd89b2) (w 0x2c9c41a4ebf9072 0x3b060db8206964f 0x207c761c3131069 0x3b1e5888c171d8b)))))) (q (q (q (q (q (w 0x1fd41898277182d 0x3b1c41e880f104e 0x38bc3404c179146 0x1a12764c7b1124e) (w 0x1ec44938ec59d8a 0x1fd424788769d97 0x1a12766c92d1126 0x1ec44938ecf964e)) (q (w 0x16342a9826c9da3 0x93c14d8e569da7 0x4ec7698c170f5a 0x3b4e001801f0aba) (w 0x15dc28683bd0911 0x2bfc6a680391da6 0xe7c1d0801d1ade 0x35342444ed397a6))) (q (q (w 0xe8c4f484ad003a 0x192a76bc9d91dab 0x3b6e1378ed99d92 0x144476ec7b717b9) (w 0x3b6c44f4edf8a1a 0x23a76dc8a31dbe 0x3534325803904de 0x12b444f8ecb15fe)) (q (w 0xe8c4f488a3003a 0x306a76fcc1713b2 0x192c664805504de 0xe74451889f1d96) (w 0x160c76d8c171dbe 0x157476983d70aea 0x38fa60bc50f041e 0xb260dc5ff044e)))) (q (q (q (w 0xe45b44ed3844e 0xe84256801d15fe 0x3af45e98edb873e 0x3bc71d4edf982e) (w 0x3b8e70a8b691dc3 0x7457f85751425 0x3b8c1d189e9095a 0x305e60b8ebd1dbe)) (q (w 0x3b7e41a8a91103d 0x22772c3131035 0xe8c23f804d809a 0x14dc2c64ee7803a) (w 0x3bae77084ac9dd3 0x1224776c06f11dd 0x3bc602788ee9ddf 0x3bba779c04d0041))) (q (q (w 0x3bd660b8ee9079e 0x59c0108221040d 0x14fc2d38ee7005a 0xe7423f8eeb07ea) (w 0x3bd41e7820f1daa 0x2b1c60b8ee90aea 0x14041184ee7982e 0x8c601383a3003e)) (q (w 0x8c477acef108fd 0x305c77483d50a1e 0x168c5d642319dce 0x8c660b8ee70462) (w 0xe842d1ceeb08fd 0x3bde75d8583081e 0x88473742318462 0x1afc563863b0396))))) (q (q (q (q (w 0x294079803c9cdf 0x39bc052c53f0012 0x364c6d1839f07aa 0x8c420d89d908f6) (w 0x3b9a118c50f182e 0x3bd44f443d59dee 0xf5660b83d5175a 0x3a3a737c109192d)) (q (w 0x12a40d285a9190e 0x106c4ec8d9308f6 0xdcc14d8c84990f 0x321c3118ee786ee) (w 0x8b46d18c17041e 0x106c48589d91b26 0xf544ec847b014a 0x3b52052cc170462))) (q (q (w 0xc3440a42319d7a 0xe7461643d5905a 0x29475e867d0462 0x8c660b8ee9079e) (w 0x3b6a60bceeb16d1 0x8c475d8583081e 0x11fa052c0a51d7a 0x3b1a118ce151dc2)) (q (w 0x1224004806f00ca 0x227c45185890a76 0x163c1e7850f0aba 0x284c57f4c87814a) (w 0x27a400e857d095a 0xde257fc3a30742 0x9bc5548dbd0446 0x3b1e09c82489d77)))) (q (q (q (w 0x2cf257fc23115fd 0xe7c2be8613186e 0x2bfc257841b1146 0x2bfe0528c870a1e) (w 0x2bfc05285370b11 0x321e30381a4967b 0x228a76ac53f1d09 0xf40328ebb16a6)) (q (w 0x6940048e7b0baa 0x364c25484ab0a7e 0x157476a847f09b6 0xb41e78ed7041e) (w 0x2bdc4104e7b8a1a 0x2bdc41d4ebb906e 0x3b6e75d85dd104a 0x143c44f86bb1cf5))) (q (q (w 0x2bfc59e85370b0e 0x2eec41a4aff814a 0x2bfe2888afe967b 0x39ee41a88df103d) (w 0x13ec57f4ee19146 0x3ba6261888c95ff 0x19d433e82f70d85 0x143c57f8ebd014a)) (q (w 0x2bfe15687aa814b 0x292581cb031069 0x8e440f40a589f6 0x3be618288449def) (w 0x209a77dc53f1d05 0xa1c5ee4efd8472 0x395672a88069dff 0x30623a80c11499))))))) (q (q (q (q (q (q (w 0x209277ccef91035 0x38a780c851060a 0x3c0e1b98377054a 0x3c1644788f11119) (w 0x186a565c0c91595 0x9220e1c61f0386 0x2ddc4284f07850e 0x3c2676d868096ef)) (q (w 0x3c2e41b830b1099 0x20fc41984c31061 0x2e0e5c188409e1b 0x93a787c03b0011) (w 0x1872788c2cf007e 0x179c7854f138b5a 0x9b275fc6851d7e 0x199a78ac2650106))) (q (q (w 0x24c44a584791e22 0x387426186490f66 0x3876460887b112e 0x213c4058be30fe1) (w 0x3c4641c88b3111e 0x3c5e5dd8b770d01 0xb278ccb410d0d 0x51c5354f1b80ce)) (q (w 0x3c762ee868694d7 0x1626a8cd510e29 0x3c7e12782490546 0x2242774cee91155) (w 0x21c2790c8b90986 0x1e7430e4ee99dd2 0x213418288209e47 0x218473588009e4b)))) (q (q (q (w 0x93409387aa9e4f 0x1c52795c28b1e53 0x106c2d14bc99792 0x3cbe5e9839f1e5b) (w 0x204c42b819f1055 0x67e42088ad1176 0x38541fc80291c75 0x49c09d43f99dd6)) (q (w 0x207c1898e449e63 0x391c76b4f33906a 0x368c47783f89c8f 0x23be7238bf7009e) (w 0x23025fbc16104c9 0xf3c76a419f833e 0x11fc1fc8e4708fe 0x26d473c43cf9c8e))) (q (q (w 0x2942c288a10d82 0x364a1fcc50f11de 0x1eb41e7847b1d5a 0x2942c2829d1216) (w 0x3cbc1fc8e47073a 0x2f4c79643cf9c8e 0x391c1e7857f1d72 0x14ec3d543cf814a)) (q (w 0x16147758f2887f3 0x103c33a86530742 0x3af4052867d185a 0x30b42078c17079e) (w 0x2961e78ebd0cfa 0x22fa1e7c27f16a5 0x175c6f448ef9c3a 0x215c45a8e8b182f))))) (q (q (q (q (w 0x230445688bb1026 0xa2c0798bdc9b47 0x2a5c6c34bdd92b2 0xb3c309881f1b9a) (w 0x82411188ef1dfe 0x6b40a88207058a 0x2eb428688a1005a 0x4d4724850f09e6)) (q (w 0x15742c480090a7e 0x83c4f48ccf071e 0x23be27d80a51a26 0x201c4258e2f079d) (w 0xb1417088a3113e 0x2eb4286802d035a 0x160c004853f0a1e 0x27a4667855d11de))) (q (q (w 0xf3e05283a1041e 0x2944f48ccf1611 0x252c72f43cf879e 0x152c450878311df) (w 0x184c44c8207027a 0xb3c1708da3046e 0x13f401681ad058a 0x1404004853f09e6)) (q (w 0x13ce6678d1309fe 0x175c10a8c371e45 0x201c425889b1c42 0x392444c88a1113a) (w 0xb140928f1e89ff 0x368c17084fe9b47 0x15e427980090a7e 0x7c1e7857f0b0a)))) (q (q (q (w 0x15741d183a1003a 0x83c4f48ccf1a26 0x221d0c9d9014a 0x32e401082c5034e) (w 0x161c279c39d079f 0x13c02b84f289ff 0xb14122818889e7 0xb40d68151044a)) (q (w 0x2eb427f850d026a 0x103c1ce80130b1a 0x11fc02b804f079e 0x2941d0820f1992) (w 0xe8423f804f0012 0x13fe186884a879f 0xf3c4ecc04f1611 0x207a1e7c3a108fe))) (q (q (w 0xb8471944ff89fe 0x212c1868e44975b 0x30742444da3903e 0x35bc28683bd17ba) (w 0x83c2798bd3073e 0x13c66480a5079e 0x13c58483a108fe 0x2eba1e7c3a108fe)) (q (w 0x364c279ccb91556 0xe841e7841b08f6 0x166a052c0a5041e 0x3c8443a420f8f1a) (w 0x213418688208743 0x2aae6c38824879f 0x228a5eec6131475 0x17645584d6f9b46)))))) (q (q (q (q (q (w 0xc344274ab1940e 0x1a8c7204d879046 0x184c3404dcd8c06 0x39060a882069c3b) (w 0x201a722c69d14dd 0x208a723c81f1446 0x18ea411c84f135a 0x199a73cc4330876)) (q (w 0x12444374e8b9c42 0x9e43ff4ead90ba 0x216a466c8cd04ea 0x55c1034eb98922) (w 0x3b564d6881e9d7b 0x1ec44938ed79096 0x209c18688529dff 0x208c5038aaa9e43))) (q (q (w 0x3afc3404f238d0a 0x216424b886c9d7f 0x3cb613c881a9e53 0x3cbe117828d06e1) (w 0x208e34085e71045 0x217443784930fd9 0x3cde4a58e8a9e6b 0x3cca79cc6810faa)) (q (w 0xdda79dc8a30aba 0x7cc1b94f3d844e 0x3c8c4514f3f858a 0x17662ec889c9e83) (w 0x3d0e40e84c31035 0x32027a2c43b0c21 0x2ac71d8c890036 0x2961c480a48157)))) (q (q (q (w 0x3aca644c94f0c91 0x273a586cb0d04f2 0x106c66549cf8d56 0x20940a38e289c77) (w 0x394a714c80d114e 0x206a759c7d51296 0x21627a3c803028e 0x2e0a7a4c86d0892)) (q (w 0x3a243e54b05960a 0xb2c0fe81b49d13 0x2d2c40e4f4b858e 0x3ae27a6c805111e) (w 0x86a75ccf29091a 0x364a10dc6ed0e36 0x6e46934f2983d6 0x12bc6c986670a42))) (q (q (w 0x349e342868103e2 0x3cf27a7c4cf08f9 0xa6c6e74f3d8642 0x26c64d886829b9f) (w 0x219c42c84c310b5 0x3c8679088be9ea3 0xf3a7a9c6130d05 0x1a143408aab0bba)) (q (w 0x3d562ee89b69557 0x227abc4cf1991 0xb546f4406380c6 0x3d663c787d89bd3) (w 0x3d6e41d88df1049 0x22bc4478b490c35 0x3d7e02784829ebb 0x1f7a7b0c44910d1))))) (q (q (q (q (w 0x99a7b1c27f0502 0x127442c4f65970a 0x19ea7b3cdfd0fd2 0x179c5a94f698d5a) (w 0x1cac3dc84529ed7 0x27da229c78911fa 0xa0c3f684531b8a 0x292229c86f1ed6)) (q (w 0x38cc468890b083a 0x9fc141884b0fda 0x179c2ae845316a6 0x199a229c899100e) (w 0x130c5458b9f1b3a 0x3452395c48d19fa 0x37c2924789839a 0x1b343af88dd089a))) (q (q (w 0x114c44d4d158032 0x134c3568cf688a7 0xb7467a866699ef 0x1ef436d87b31296) (w 0xfcc268842099eb 0x2e1476e4f6b8b7e 0x3b7614283b3075e 0x3daa03bc05b00ed)) (q (w 0x34527b5c5bf014a 0x147c0e485f1080e 0x33f43338681132a 0x2a2c4a589270ef6) (w 0x1ecc3d887bb12de 0x222c7108a2d091a 0x157443788a109f6 0x34562c683bf0c2e)))) (q (q (q (w 0xbc27b6cc2d0cf9 0x1082178cd9b1b82 0x16f41f9845b09ba 0xc0c1788b269edf) (w 0x19f2178c68513a6 0xbc27b8c6ef0b7a 0x222c51687b1124e 0x2947b7886f19ee)) (q (w 0x16342ae8d150b7a 0x22178c89908a6 0x135c21040498092 0x16fc1f9845b073a) (w 0x33de0528f4e8843 0x11fa68accb91b35 0x3dbe6c98d9b80ae 0x2e9441a8a051a29))) (q (q (w 0x222c45084211096 0x249c40387ed0506 0x19243de86db0f62 0x2942c688d1125a) (w 0x157422982f119ee 0x240d48e5c9a2b 0x364c027822d0a7a 0x1084485847d0902)) (q (w 0xbc4052858d1a2a 0x13647b64d1588a6 0x114c17884211a2a 0x3dbc56144218b1a) (w 0x114c17884210b82 0xc84191802c85e3 0x14440d7802c8843 0x114e054850d059a)))))))) (q (q (q (q (q (q (q (w 0x77a178c2f1113d 0xba411581ab0272 0x358e6b180209a2b 0x210a72ec3030599) (w 0x2132417c82f0e2a 0xdea7b7c8370e2a 0x38fa7b9c2a50222 0x14c60848531158e)) (q (w 0x6a609981a903bd 0x3dd642184911089 0x34527bbc2e91d8d 0x114c0044d158b82) (w 0xc0c29f8f798a7a 0x19243d889270d0a 0x217443784911ef7 0x3df617885830aba))) (q (q (w 0xa6417986b906e5 0x3dae22e8f6a9eff 0xa6435c890b06e5 0x8ac7bf4f81845e) (w 0x3dae7b58f809eff 0x3dac4458b610e55 0x1a145dd8303164e 0x25bc4a589270ef6)) (q (w 0x19243d987b10f76 0x217443788350922 0x3df417885830aba 0x14f4004472b9142) (w 0x1cae395889e9ed7 0xfcc4858aa91341 0x332424180571dd6 0x222c24b8f7a9efb)))) (q (q (q (w 0xbc42c1885d09f6 0x2947be4f7b8aba 0x2cec16b86650b56 0xc0c7bd8835164e) (w 0x1a144ca84451a4e 0x252c493877b1516 0x1ecc3d887bb12de 0x13ec44584970c92)) (q (w 0x157444c885d1142 0x227c39582f10b06 0x192424b8dca888b 0x217434087d712de) (w 0xbc42c1855d1c5e 0x111644f84450e57 0x22693c9d31095 0xa347bdcd0f0f6e))) (q (q (w 0x349e5dd8d269efb 0x12ac17781ab0595 0x14fc7b54f8391ea 0x3dc41f98ccf1f0b) (w 0x249c6934f719f06 0x3ae4693c6490f62 0x349a7c1c4d309b2 0x3e0c23e886f0922)) (q (w 0x157442e8f71106a 0x16f405282f10b06 0x1922178c89f088a 0xbc43954445892e) (w 0x4e40c442f1913e 0xc02c472b8532 0xb9419083769a4f 0x3e0e0d182c49ee3))))) (q (q (q (q (w 0x17e611385f91aa9 0x371a0fec1fd058d 0x1b1a6aac1a7026e 0x228a6e3cb631c22) (w 0x1c543fb42f185e2 0x92a708c7e30fca 0x20fa067c0cd019e 0x3c7645c88551e3a)) (q (w 0x21bc2ee8a5b144d 0x227c44c889d1116 0x2e3a513c4fb05e2 0x1fb440f8055001e) (w 0x2d4c137828104ea 0x227444c884b0bba 0x161c2c4855d144e 0x380a2c3c2f1113e))) (q (q (w 0x12543f64a2782a2 0x38ca701c649171f 0x384e4688cc91c26 0x22647c3c5dd14b5) (w 0x21ba178c2f1113a 0x1924516892d1c26 0x161c44f855d05e2 0x364a178c4fb1116)) (q (w 0xbc445145879afe 0x1434288898285e3 0x24a7c4cd21169e 0x358a7c5c0510216) (w 0x5a22d0c0a10b42 0xdca6b1c1fb0252 0x3e3647a866d0452 0x3e3e26e86ef0ced)))) (q (q (q (w 0x3e4600481ab19b1 0x2a82479c8f30cf1 0x3e563d88f93924e 0x227cbc0470011) (w 0x38847294f9980ca 0x219c7a8882e9f37 0x3e767cd88a0905f 0x201c4258a6b103d)) (q (w 0x3e764a58f9c9f3f 0x20d2178c50f05e1 0x1a4a7d0c84b19ce 0x12ac7944fa38676) (w 0x3e9653588269e53 0x22a26aac2e91aa9 0x8a41b84fa59f4a 0x39c07880909f4f))) (q (q (w 0x20d416a884a9f53 0x3eb609c8f069f57 0x22627d7c8f50ce2 0xa47384fb18a92) (w 0x223c07f87f09ce3 0x2094535880c9f67 0x21ea7dac8a710a2 0x228a7dbc8730bce)) (q (w 0x8e441a4fb99c5e 0x3b9677288309f77 0x3a0a7dec00500e5 0x14fc7958cbf0a7a) (w 0x1c845354fbf8516 0x4bc01f824c8e43 0x200c6f488449f83 0x35de6bb86629f87)))))) (q (q (q (q (q (w 0x3d6a7e2ce830f55 0x22bc40688251c86 0x184c2eb88b49c87 0x3f1e14e8a629eb7) (w 0x228a7e4cbd9197d 0x107c2e94fcb8bba 0x3f2e7e5889c9f9b 0x3f3e45c85dd1181)) (q (w 0x19e2521ca431f85 0x23d45ed49a7934e 0x25fa7e1c6a70b92 0x184c7214fd18d52) (w 0x3f4e0ed82489c87 0xa7417b899711ea 0x32fa7eac9cf0d56 0x15a44034fd780de))) (q (q (w 0x2e6e1398b9a9fb3 0x23ee32088fb0495 0x1627edc2ab0cb5 0x25027eec039018e) (w 0x2e6c40d49418606 0x2ada5cdc8451df2 0x2ffa7efc7cf0db6 0xa2c32b47218e42)) (q (w 0x3f86023824a8caf 0x3f8e43185631001 0x3f8c2b485611019 0x1c546388ba49fc7) (w 0x3f9634a8654974b 0x390e45d8e43114d 0x196a7f3c48f0fd9 0x104c2e74fe98546)))) (q (q (q (w 0x3fae35486548827 0x23727f6c30f19d5 0x5242a545df8bbe 0x3ec29041498bc2) (w 0x34d61528d349fdf 0x1b8446e81490d8d 0x77465841498d9a 0xe1e1c38c8a8d8f)) (q (w 0x11f2645c285138d 0xabc5824cb189b2 0x2df60b08b7c960b 0x3d6a597c1dd165d) (w 0x8a43954f5b8a86 0x3e261448f888e57 0x13ca53bc28914ed 0x14bc2fc44f3803e))) (q (q (w 0x17e600f8d8c8a5f 0x73a068c67301a1 0x127448c41cf804e 0x1e62b880788ce7) (w 0x3cfa48ccee31961 0x1b1c7c64d8d8642 0x2c66d280b09dc7 0x826d2c67f1e45)) (q (w 0x127421345a18b42 0x17245428bda884f 0xbac0bb46ad8d5a 0xbae3638b2e82ef) (w 0x3722597c6171eb5 0xa7c7074dc988ce 0x39ae2b18e6a9c1f 0x2ad26bec2f51af9))))) (q (q (q (q (w 0x3d40e740d181a2 0x19ce2b88672839f 0x246203cc49d00f1 0xc7eb491989b2) (w 0xdae354836a956b 0x261a058c0030161 0x1064232498788be 0x3cfe2eb88729e47)) (q (w 0x34fa534ca690d25 0x29d431b4d3f865a 0x3fc5ca4a758c7a 0x1dbc50788fa972b) (w 0x2a8a47dc9311296 0x1a546524a0f8542 0x269e4d389fe9547 0xdd24ffc2391655))) (q (q (w 0x9b2595c37b03ee 0x303a6a1c2671a86 0x329c26e84df0dde 0x16147ed4c0f8d4e) (w 0x3d6e7c78674994f 0x6d2106c20d0c39 0x15844f941eb83d6 0x840508f4a93e7)) (q (w 0x3f344834f8d9972 0x170c2d049078ba6 0xbb47c888f51a26 0x3e3e56483468b43) (w 0x3e4642b80ff0ff1 0x228c40385631b45 0xb2a7e6c899113a 0x34ec42e4fd7848e)))) (q (q (q (w 0x227444c888b1142 0x3fc619a8d0e9a77 0x228444d8563182d 0x305e44c884b100e) (w 0x295a7f9c69d1309 0xc8c6424f479e8e 0x33842444ff586f6 0x9a27fbc06b0a1a)) (q (w 0x14346fd4ff99306 0x16a27fdc297169e 0x32e417483f3120e 0xb462f81af19b2) (w 0x2a428685111bf6 0x14f42d0800908a6 0x3c9c42f44538a7e 0x2a846c349079442))) (q (q (w 0x361e7a983cf1ea6 0x1e343d085991eb9 0x184c6c387d50fb2 0x6ec090825c9e4f) (w 0xfb43ac8719023e 0x187430d8213084a 0x166c40f830d113a 0x1c943c687a11eba)) (q (w 0x3c9c3eb87d50fb2 0x344c1fd85ab1b0e 0xdf402d88f51f1a 0x38ac0048b190272) (w 0x184c42582ed15da 0x15742c28ff71146 0xabc24f82ab0cb6 0x3fec7e6412188a6))))))) (q (q (q (q (q (q (w 0x27f2090c4530242 0xcc46a341bb9436 0xdf614a8ba704bb 0x201c50387d118c5) (w 0x222c44e889b10ba 0x184c1f6c84b13ae 0x157409e8e2687f7 0x1c66198865b04ca)) (q (w 0x27f61ef83891a79 0x351e58c812b04d9 0x3c8c1ed841d19a1 0x1c644fe86531eb6) (w 0x2e9c286801107f6 0xcc46a384871146 0x484229837d174e 0x1c662ae8fb087f7))) (q (q (w 0x361c3eb8a19125e 0xe947e688a30c26 0xfec28880730912 0x1492090c4530242) (w 0xfee4478fb31692 0x4862298a130241 0x3ac25a4cd3b10dd 0x1b045074d3b8242)) (q (w 0x3f3422981211692 0x241a090c4531a76 0x114e7148e950986 0x229c404856f10bd) (w 0x14f45ec49079fc6 0x2e9c0ab853f126a 0xe3425649359f7e 0x3a3409a85410156)))) (q (q (q (w 0x1224037806b1f5e 0x1f5c50c8549074a 0x157430988991c3a 0x196c32c81571146) (w 0x48449a8511174e 0x162c32d40ab852a 0x377249ac28b071b 0x347c55a8f2b024e)) (q (w 0x3ac40558f890516 0x70c3ca85ba8157 0x11245b084c5148a 0x1dec40f885d0916) (w 0x2a3c3ec87db0f42 0x16442ae85dd106a 0x212c44c886f113a 0x16ee32f88a31116))) (q (q (w 0x122c224835513e5 0x1c9441a8b3f10ba 0x1f6c3bd87d90f42 0x22743098d870fae) (w 0x16c437888b1096 0x286438c83a50912 0x207c30987d71132 0x196c2dd88a31b0e)) (q (w 0xd5609080ab0556 0x39ec07f84490f45 0x123c2ddc84b10ba 0x1c6644e85dd0fda) (w 0x1f6c24584491bed 0x229c42f87ef01fe 0x1c6638c884d1d76 0x3fc57b84990f45))))) (q (q (q (q (w 0x206c7a488591062 0x1c6442288750fd2 0x4841aa80ab1146 0xfec42743559116) (w 0x1fa4139881a87f7 0x16ec3f64719908a 0x16ee44c8fcb113a 0x16ea3cac6c11369)) (q (w 0x1f544a5882f0916 0x1e54437888b1556 0x228c1aa81210156 0x2a3c1ea868886ab) (w 0xd523cacedb0b77 0x162c7f4435592d2 0x3dc54147a386aa 0x85459f835b00b6))) (q (q (w 0x2024410883704e2 0x20d2417c84d1e16 0x1c944178a459f3e 0x1e543ee86db0fae) (w 0x2a0e7da883a905f 0x1c94151865b105e 0x2ac09087950fae 0x1e8e45187a306aa)) (q (w 0x3c2c4048bff0fdd 0x1192417c88d109a 0x2a3e1f083df082a 0x1b6c5418a45105d) (w 0x1e543eb87dd0e4a 0xd5405587a30242 0x204c39087f88f2b 0x22b442b88bb1056)))) (q (q (q (w 0x222c3ca88411706 0x48405583550f46 0x122c24c87e88157 0x216424787e68243) (w 0x1d2c1ca41218242 0xf3c34243558032 0x1e5649387219046 0x2a723d1ce8b0f86)) (q (w 0x24ba417c00900e6 0x2a0e0558a458b02 0x2a7600480650911 0x3f5a5b0c5691695) (w 0x347c79587891fba 0x1eaa68fcffb0516 0x35bc29f853d1f2e 0x347c151865b0aba))) (q (q (w 0x48466a4d3b9506 0x216c7a888190fce 0x1fec66a87de9a8f 0x19041e1847099ab) (w 0x28643bd82551ad2 0x1f5c3ed87650e4a 0x335440f89ad028e 0x222c57581210986)) (q (w 0x48466986849adf 0x22341e787ef1dd2 0x351e4258d471ade 0x6bc3ee896d19b1) (w 0x2407f830d135a 0x1fa440d8719005a 0x228c6a3886d108a 0x14f428685111142)))))) (q (q (q (q (q (w 0x347c0558c0f0a7e 0x286a4b6cd3b1506 0x20a42b48a23061a 0x20444338e771166) (w 0x1f82433c8ab10aa 0x3fc7d987ef16c2 0x4842618cd50a42 0x20142b48f4c9167)) (q (w 0x2d8440d4a1b911a 0x22cc43888731006 0x1dec425885d1436 0x1c843eb87db1432) (w 0x34ec5418d1f10ce 0x228c0558c0f12da 0x22ce2bf899a90cf 0xb2a4b6c8670156))) (q (q (w 0xf412281fd83fa 0x2a42888487005a 0x7f250dc53f0012 0x228a541cf1f0142) (w 0x49c54182cf0f46 0x22842a08511005a 0xecc1d78a1b1426 0x196c4b68cb313fa)) (q (w 0x2ac433857f181e 0x219e2c08fda8f47 0x25b60558a451f7d 0x228a541cf9d0fa9) (w 0x25b45418b619d7e 0x25b60558fc30f46 0x1e8c4518a8315f1 0x2ae4b680ab1f86)))) (q (q (q (w 0x21544088a6b1051 0x130c72947a3907e 0x25b60a387fe907f 0x2a0e11281570321) (w 0x1ac14b8ff9169d 0x1aac0688d30981f 0x1fc452b87ee81a3 0x1dec28f848f0ff2)) (q (w 0x38e455c84c30f9a 0x27f41ed855d087a 0x1ad45a4888b10de 0xb3416780e306f2) (w 0xe2c0fa81fb058a 0x240b2853d0712 0x99409e87b70256 0x3441488b4f0022))) (q (q (w 0xdf6055831f06fa 0x23d477182291fe9 0x273c1738d31165a 0x3de255cc2a70d56) (w 0x143429f802d0642 0x2d2466ac0ab0a22 0x2ae41538c3b0cba 0x3adc0684ab98156)) (q (w 0x3d1c4394cd98156 0x3a5453d845310e2 0x28643d0877b1d22 0x38743eb87d90fb6) (w 0x228a229c907199a 0xb142ea82cf1e72 0x89c0d6812b040e 0x2c6253dc02d0642))))) (q (q (q (q (w 0x14344508a7b1426 0x2cb42888a1300e6 0x336466a84530d6a 0x114e1be80ab1572) (w 0x38e253dcfb710e1 0x22ac4088829028e 0x2f765ee8662999b 0x20ac3e48b2f0f09)) (q (w 0x2f7433188ad1026 0x1e167148ccd0986 0xdb41548d4b105d 0x1e142ae86550cb6) (w 0x3924509802d0642 0x2ac4ba886f1116 0x335466c8ab906fa 0xdb6288850d08a6))) (q (q (w 0xdf600e801b0ba5 0xc9c3db8bab1ed5 0xc9c54d4453805a 0x114a2e9c02d044e) (w 0x2ac288850d0522 0xef429f8a9c905f 0x3d8445d4a138a7a 0x249c3bd8f090a3e)) (q (w 0x284a54dc7c30f9a 0x8146b64a138a1a 0x2aa4010837107e6 0x92c124804b0272) (w 0x199c33182cf0b56 0x2445084c31536 0x88c29f888b0a7a 0x17bc1e183a8953b)))) (q (q (q (w 0x2d8c0a58aa50a9a 0x102c36686e10e9a 0x1d9450c877b08f2 0x27fc3eb87db08d2) (w 0x52e2618f09103e 0x20d416c82d71146 0x2a6c44c86670cc6 0x1eac01f88a10986)) (q (w 0x284c0908a9d120e 0xb4445829d0a7e 0xdb4288850d10de 0x298405589d1105e) (w 0xb5c0a543c38156 0x199c331883505b2 0x3c243ea894b1132 0x52e437888b0986))) (q (q (w 0x28643f78a550fe5 0x3c240a587d7091e 0x3a1402383a51146 0x14f43d58009007e) (w 0x196c2ae88a10a7e 0x222c14e8c3b08a6 0x27441e1897510de 0xdb4288850d0156)) (q (w 0x2ac7ea8b488297 0xa442e943c38296 0x1ad459685110a1a 0x2452229c0ab0786) (w 0xf0c32e84531e76 0xf0e0a5836d0156 0x2b9a229cfd50155 0x35242328417003a)))))))))) (q (q (q (q (q (q (w 0x2eac00483af07b6 0x3e2455a83270022 0x196c2ae80a50f0a 0x39242e5829d1876) (w 0x114c437802d1116 0x2ac0a583c312ea 0x2ae1b685110a1a 0x52e7248c171139)) (q (w 0x1952055c50f0155 0x3341bd436d8b16 0xf0e3598654819b 0x26bc33244538b02) (w 0x3f6444c454d8d0a 0x19760ca82068ba7 0x22822e9c5d310b9 0x158c50447858d52))) (q (q (w 0x27460f982c4905f 0x972055c4fb0155 0x17644514a13852a 0x1aac4aa45d99136) (w 0x16647ac868292ab 0x1846102861094ab 0x1e9a54dc1a70595 0x249c7a042a98552)) (q (w 0xb32552c7c3153b 0x2a9433241eb83d6 0x2b3c44d4aa59142 0x2ae67448e8a956b) (w 0x1a02573c1cb0369 0x9c0f54a3f947e 0x7fc4cc8008965f 0x7ec4cc4b499e8a)))) (q (q (q (w 0xb42ad80091333 0x18442ad4b499692 0x14e42868b491306 0x2d2605585370a76) (w 0xfb645185d907d9 0xf601e82450cb5 0xb4054848703fa 0x14e45a484390012)) (q (w 0x333a5a4c0ab0a76 0x1aa426986ef120a 0x24147248aa4920b 0x7f40558537059e) (w 0x2ac57e80a9005a 0x35c457e490589fa 0x2d242a9857b120a 0xd1c0f545538156))) (q (q (w 0x15ec29b83ec920b 0x2d242a980ab0af2 0x228c55c88a087db 0x7f406882cf1c92) (w 0x2bf4054802d0642 0x2d242bd85790a1a 0x13ec1f680ab0a6e 0x196c043801081a3)) (q (w 0x21e1db89fd0912 0x266201ec4870079 0x7f401e855b1306 0x2a4482802b0bfe) (w 0x15cc29b853b15fa 0x15cc48a80d10156 0x359a01ec0ab01a2 0x143457e802d0662))))) (q (q (q (q (w 0x2cba01ec03d0156 0x14dc01e80a701ea 0x45a01ec0ab0a76 0xa8c3d340a9819e) (w 0x45e287803c81a3 0x2921f6ca790f55 0xa847bb4553991e 0x2344052865a8bff)) (q (w 0x15415185870546 0x2f4c2d145879992 0x260c69c45a388fa 0x2a5219fce71067e) (w 0x1e0441749998bae 0x1eb63d68afc8f03 0x1fb253cc69d1671 0x7341654a9581fe))) (q (q (w 0x2bf2552cbaf05d2 0x3f41ac4ab9809e 0x2ce60ac855a965f 0x207a52fc10514bd) (w 0x2d8e4038b4984f2 0x19e260bc56b10b9 0x23bc3d94c2b9856 0x333602a825091df)) (q (w 0x2262648c0fb1921 0x159442e4cd58bae 0x8ac09c819299b3 0x11242eb861a9a3f) (w 0x1c3e38788dc9a73 0x34ee2af856510c5 0x99a0c6c1390319 0x1a6c5984d478512)))) (q (q (q (w 0x1024201851e9a93 0x3db46168d8a8813 0x359e19b8f829a97 0x362a572c2a515c9) (w 0x1e444254d6f8d8e 0x222c3f688071caa 0x35c61678791913a 0x2a0a6c3c2251d79)) (q (w 0x9b26eec293001e 0x81a6fbc33b02ba 0x62a714c33b02ba 0x8842c181510266) (w 0x38e60fd82c48267 0xbc251bca371ca5 0x6d46124e718aea 0x39ee6d0864a9cef))) (q (q (w 0x229a742c4550059 0x34ee69d885f0ad6 0x197259cc57d1671 0xa2c6ea465d8412) (w 0x3a364a68f9a9d13 0x1b8a74accd91131 0xb4458a4ebb85b6 0x345e16a8d16962b)) (q (w 0x2242465c2751195 0x212a75ec88d0abe 0x3b8e40f8edb84ea 0x20fc4454ee98c9a) (w 0x3c2e2578472907f 0x227a791ce5b10dd 0x3c9e44e8c17982e 0x2274577caef100d)))))) (q (q (q (q (q (w 0x3cee07f87e69e73 0x15b62b5856d1001 0x351a6cbc15b1b2d 0x16bc30e4d4780ce) (w 0x7340da4f418426 0x3d1e74686489e8b 0x3d36425827f100d 0x1c52570cae11a69)) (q (w 0x3a9478f4f519fbe 0x290e52188789eb3 0x3e8a501c57b1405 0x1c7c3af4f618c06) (w 0x31527b5c44b042e 0xa0c3f24c558b6a 0x365c69b4f6d8ffe 0x16cc3724d979bd6))) (q (q (w 0x2d40814f798b62 0x9cc3fa40b581ba 0x40e521887481bb 0x290e4258de9100d) (w 0x1364615cc2b1961 0x37a6450850f0d86 0x26de7538929136d 0x3a9a7cec8b1109e)) (q (w 0x1f5c44f884b12de 0x207c2ec8f9d140e 0xe645844f9d9146 0x2c2460b8f9c9613) (w 0x143c7028b6b199e 0x22842678c2b099e 0x2282267c89d1bd2 0xb2a267c4cf1232)))) (q (q (q (w 0x12ac47a86c703a2 0x12ac17686788957 0x12ae28786c31eb6 0x1f5c13a896f16f1) (w 0x212c40f886f1613 0x227c2ec8ee11116 0x133c27d850f0956 0x143c45144ab9142)) (q (w 0x30ae4948a2c899f 0x37a628788c51f39 0x21444128613136d 0x23142878de91176) (w 0x1ec2255c89f0956 0x268a55ac64b156a 0x389420e88c303b6 0x32c45b489191c2a))) (q (q (w 0x2ad413784d90a1e 0x2da2255c4ab099e 0xedc23e853b1d0e 0x227426c84ab182e) (w 0x21bc6158a068957 0x2466267889b1116 0x3c28683b7151d 0x25bc326827b0fda)) (q (w 0x21bc503848d0fae 0x228c44d881f1116 0x24642ae8c1715de 0x12ae255889d0a1e) (w 0x25bc3248cc91259 0x133c44d8a070fae 0x2ad644e84d9118a 0x246655a88c51231))))) (q (q (w 0x224443a8c2b1541 0x246445d88af114e 0x13ec25588c5156a 0x12ae44f88a10a1e) (w 0x246675e848d1191 0x8255ac7251b85 0x92c65d805703b6 0x139e2738c2c95df)) (w 0x2da635486770cea 0x24a444c4671111 0x305e02b82a31b22 0x30ae01a80bf11d9)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2804229396314603143186),(6,29319255323512129057988617),(12,224855228514332),(18,220457316237342),(30,1144051209248342203),(36,959373384130699413),(38,959373384130732181),(46,93696436745360302324047897),(49,873798943896707223),(54,106663500832919),(59,84630378686081858195890196),(60,4464440851152175808532),(61,573066081850701901132260924682485511692296),(67,9187523510828728393896),(81,873801142920011931),(82,129758010237125),(84,1008911881996607646),(85,136904634491092),(88,9335034398176925941915),(90,3542126168214151061528),(96,36573843362473366077866013),(102,77378373745326615895974037),(103,12349350045),(104,136904701452441),(110,9150269673678358126647),(111,210015244001311),(113,123156108107928),(114,67706930276891641863372936),(124,12986944727638819987481),(128,520009945263114716310368441630136337661976),(129,41875550224949744935675603260174663739),(137,864779649745617045),(139,136903896236219),(143,1342104577746755623),(144,954873082366664793),(153,72845197051657589330616483),(160,13208364209916566904867),(164,487303126885849979620981401390401326383122),(165,76171182126845788119433276),(166,30830043577578349324943378),(167,49187399129987718734583328971937882120),(183,89464347849000257130405926),(186,6491103965106261146749767719919624),(187,106115422937245),(198,8560081978854747717768),(207,5152356033651359663286203113078910),(210,8781713157803979694253),(212,71335294173751263377039523),(217,71939794188730202393526444),(221,4685954937063872184382),(225,13577312605488242360365),(231,128655411134623),(241,136902151200932),(243,1720444884227596335),(245,8633932013241286017178),(252,1080995314088116392),(254,103366643802266),(262,111225344864161882050142255),(263,1878061525001658410),(264,111225787599531549472956457),(269,33852800929542432855785502),(280,8634067138824910708922),(282,1080969476504428716),(298,93696436785893249061896230),(302,842274297670394025),(304,824250551969702036),(309,869299193969426585),(340,1121523314298724505),(356,995399983804268701),(367,2804193363119000879132),(370,112163139592379),(373,15906545853),(376,136355080093915),(380,139103993340097),(381,1153060608600146113),(395,13909417057456738754619),(397,1751970081485447198),(398,23576414949485369715179550),(414,1148531167496429742),(415,4705994454755344028537684944470152),(416,1144019871287689398),(417,131957302050973),(426,2804229396314603225116),(430,11806407135271382786080),(437,76473745650161622579617944),(438,9445854494003337691304),(446,138554573168797),(451,119860593516741),(454,9187559539075186098344),(464,9298240000219713241181),(481,136905372795105),(486,812120101089506725772176728089),(487,8486367065098930667583),(490,7084387493899240202298),(502,7822248241954135670930),(508,127005942415508),(509,7140002462434670461387701423521880),(514,1585320401054572576),(516,1585320401054572613),(521,1080994218401947820),(528,113262651236539),(531,7748692595648568696181492071866393),(534,527425328294566796359118323848),(535,123159329726664),(536,1044948926493917320),(543,58488567355924931028741167144065400862),(546,1693419987324903497),(553,136905372737705),(566,229254281846834),(570,36573843362473366077866004),(597,9150666053128065302652),(601,12986944727089064550473),(603,12765583798204147130397),(610,12986944725439595683869),(615,1794174),(627,139103322218685),(631,1135030266232520916),(633,104466155413652),(639,105565331120191),(645,140202833723566),(649,136902151209108),(663,8892389113148447514785),(664,596758434229893701691321483425),(678,572025879401054268),(681,128107803115717),(683,16040910998),(694,900812292571930729),(707,136903896244377),(720,9335110967619009077410),(721,990912328840577210),(722,1076489516310028442),(733,14094177265709348806766),(740,140754468872365),(741,138554573168874),(742,3121521),(745,126457260343401),(748,139654084771951),(751,14462756321575989264414),(758,6936804528615503184020),(761,33854018603831621241389086),(764,140754468315284),(767,136901748433065),(770,140203773485214),(774,4464580493531446517785),(775,34156102471260893316792361),(776,9372026984762365821119),(777,1080992568865448047),(789,140204713124081),(799,77380144848943669944123561),(801,28723265586),(811,140754200363191),(814,8781505959233354866731),(825,4464440851153048338457),(835,1720444884026400827),(837,1720444883825188926),(854,16980517089),(867,15906611389),(868,103366643761215),(869,216058464321554),(870,216059135492124),(871,218257487577106),(872,220457182003228),(873,14020507397294648033377),(874,131405465313438),(875,3481897),(876,106691873031597623897301040),(877,3547457),(878,27717001278),(879,1058450378587496602),(880,213310356422684),(881,2878034374362090684444),(882,217708402933788),(883,27716632626),(884,222656205258780),(885,28253503538),(886,213860246470686),(887,139101912670395),(888,217708537167902),(889,3514715),(890,13909259411126936551444),(892,3219733),(893,3252501),(895,3186967),(896,51509836377268881955445993092006739986),(898,3449113),(899,3514649),(900,3219739),(902,1252017190694215701),(903,161083688337438),(905,3449129),(906,1711436584052072507),(907,3219755),(908,7822284278447064383545),(911,3350833),(912,14094366441083625717887),(914,3449143),(917,869289847181066376),(918,3383611),(919,3416379),(920,4612231013362437890104),(921,732894659248600801855731433497),(922,38387859393793702656196664),(928,15975173135897138233376),(929,117110606332051),(931,2761029),(932,3252549),(935,3449161),(936,3481929),(937,3187019),(938,3219787),(939,10441334570166161858626),(942,1058450378654703791),(945,29319845722927822000095252),(946,3449173),(947,14130620340011451170884),(948,3383643),(949,3416411),(951,27985068082),(952,210015244181535),(957,3514721),(958,3219821),(960,108505261770028966339944489),(962,141303956119676),(963,37782732185002760940683305),(964,11476992165),(965,3383659),(966,3416427),(967,3481963),(968,96722921015237595484061756),(970,15238064573653617918079),(971,96718234826097957422948393),(972,4612231013362907709496),(976,3481969),(977,767598993767958985977455673447),(978,1693419986049572889),(979,136904701452472),(980,229254281994290),(981,101166345371796),(982,127007888703656),(983,4464621031426389106729),(986,544988887400325145),(987,104465954168979),(991,14295793821),(992,9298167939327208292548),(994,207266331328572),(995,119855156830301),(1000,3137905),(1001,123159933067357),(1041,14094366420192233250919),(1047,111225344864161881983033385),(1055,14020534407901389758549),(1075,136905372278937),(1086,1008926177526521949),(1092,1144034160575946835),(1113,136905372541111),(1121,112161730027669),(1122,136355549855849),(1123,12617809977),(1124,8855473099851233566804),(1125,819747499278868537),(1126,864791195288543289),(1127,1693419987928932440),(1128,14295793817),(1129,873799494122242194),(1130,4464621029225956573234),(1131,13289054361),(1132,6752269527285920612488),(1133,1612380483202383975),(1134,215509513912350),(1135,1720444884026351671),(1136,106115624296602),(1137,139104127639708),(1138,2761035),(1139,3383607),(1140,623996741687014832859635843196),(1141,4464575970687882510377),(1142,2804202360970796040210),(1143,1697989016618508348),(1144,13208377722364784074790),(1145,9445872506752915439803),(1146,139103053766828),(1147,93695551328666912121307177),(1148,103366643671194),(1149,126037305659644753440579666),(1150,3481959),(1151,2941239),(1152,272378244514402173987431268390),(1153,140201558532283),(1154,5152311453301249089187822940962970),(1155,1080990367829262441),(1156,132507192058014),(1157,13691789501),(1158,3121511),(1159,140754468831425),(1160,140204713017537),(1161,136901479940246),(1162,136905372795073),(1163,38387453335714659312222246),(1164,72544035688074529760682073),(1165,581655),(1166,15503794326),(1167,140754200043703),(1168,13208364209916567216201),(1169,1711436584387829820),(1170,3088753),(1171,3383679),(1172,3137913),(1173,4686017992406457630776),(1174,123155503849561),(1175,16712007849),(1176,3416405),(1177,139104932602040),(1178,9187559539075186090152),(1179,210564597612600),(1180,139101912703165),(1181,17114734831),(1182,228706539470904),(1183,36573400640615597048528916),(1184,227061969969262),(1185,77380144655277889710006432),(1186,106115624263830),(1187,140200686084250),(1188,136904768757953),(1189,3416445),(1190,3121529),(1191,207266331197500),(1192,139104395894977),(1193,1153061708514517182),(1194,1139547610426122409),(1195,120960574922947),(1196,136901949841558),(1197,6973432276343333781560),(1198,139100973129882),(1199,77380144655278989221634208),(1200,25301082174),(1201,572023679035621432),(1202,17114185886),(1203,1144019871287656622),(1204,16711753897),(1205,36574175444388093037453337),(1206,7084306385671010312231),(1207,3449209),(1208,120960574922953),(1209,13208440772759499882534),(1210,136905372541121),(1211,1878069771338784859),(1212,1153060609002537121),(1213,17181909185),(1214,115465402853035462605004832),(1215,17181909175),(1216,140754200436967),(1217,113262516822174),(1218,140754200436905),(1219,72846340934452039373889689),(1220,23690469486),(1221,1148521271623344282),(1222,869297544769233046),(1223,140200686051478),(1224,139104396091548),(1225,1144019871287689383),(1226,210015244574799),(1227,140754468700353),(1228,309519165960727844261875810364),(1229,16712007863),(1230,1035941177416278213),(1231,12987016787981637328928),(1232,8892199942722308874400),(1233,106115422945444),(1234,58337681405931764070031520),(1235,1153061709319905500),(1236,9445818439364976648352),(1237,9445818439365110866080),(1238,210015244263479),(1239,3137917),(1240,4686036005156035461182),(1241,101167350997015),(1242,17181909145),(1243,4686017990757257322551),(1244,1040437629345521833),(1245,9482639864968206532744),(1246,231455318671448),(1247,572023680109576254),(1248,70124486727690471777525896),(1249,8560118008751278284936),(1250,1693419986250899511),(1251,139101174431892),(1252,8301904120816382165128),(1253,9445602263833278406807),(1254,693273021061321334668216442900),(1255,1139547610761879745),(1256,855787295844212911),(1257,139104395944129),(1258,132506655137993),(1259,131954818482281),(1260,127007888785557),(1261,113261980008599),(1262,869299193969500329),(1263,70126220762173494508462216),(1264,70126220802705891154796680),(1265,9445602261634255159357),(1266,1139543212782493909),(1267,140204713058517),(1268,14228742341),(1269,32342123319906909152313362),(1270,11437274092115052650534),(1271,14093884488297558319159),(1272,29319329160039565072105505),(1273,111225344864159132801376304),(1274,139102986403949),(1275,13208440772759567261734),(1276,111225344855152483302449200),(1277,111225344864161882050404425),(1278,1044951675273003144),(1279,69824491774007),(1280,106389641527145572998848537),(1281,140754200354985),(1282,25637150847),(1283,210015244656747),(1284,111225344864161882050142249),(1285,12986944727638820266009),(1286,732894659248564768110910160904),(1287,140754200109225),(1288,1044949476249723016),(1289,1121499123834806441),(1290,824251651280019592),(1291,869295344135118984),(1292,3449191),(1293,71032472504114686463533241),(1294,3137847),(1295,4685765759488022167590),(1296,12987016787981905862729),(1297,13208364209916567019561),(1298,12986944727638618939417),(1299,58337459986447837324140680),(1300,1121523314768552072),(1301,544997683829112905),(1302,1693419987324903509),(1303,74961259993875254596665493),(1304,13208377722364784074822),(1305,9150666052577101668520),(1306,1121496923267866760),(1307,1589876234061324380),(1308,4612122918174683791392),(1309,25569517678),(1310,572025879535648860),(1311,572025879535517756),(1312,959367886438342792),(1313,475419754582204825652270268475),(1314,16712081577),(1315,1711436585461702748),(1316,1724931989771583520),(1317,9445818463005818880111),(1318,36573843380489414056230980),(1319,210564597743672),(1320,13872496536163998695449),(1321,209465086115896),(1322,4685968450062046019646),(1323,572015983528304678),(1324,572023680109363256),(1325,25301082222),(1326,572023680512360536),(1327,58337681405927365620785305),(1328,16712081601),(1329,140204444229816),(1330,17114448046),(1331,140201558548671),(1332,9445881514499979534494),(1333,11437445232199628939305),(1334,77380661380308926557708457),(1335,1153061708514156719),(1336,140204444623079),(1337,2089134),(1338,633898146676441619514552549552),(1339,123708011634841),(1340,1148554810352263352),(1341,9371999958215322099796),(1342,140204444623080),(1343,1144019871287689390),(1344,616564567758158603161569534101),(1345,72846340749794557503545480),(1346,139103322218668),(1347,139103053717676),(1348,46527523607450067371303857415751122964),(1349,1891580569482625053),(1350,1040435979809480854),(1351,72544109475047531433476232),(1352,11585127268431583174682),(1353,1040435979876753577),(1354,83569393803297),(1355,37783101322573159686701104),(1356,72846562326919315621159088),(1357,846779545894019226),(1358,15238154651146542121142),(1359,1058450378654703779),(1360,210015244607591),(1361,1148557009912422620),(1362,918837139931873428),(1363,13825851553),(1364,123156108116120),(1365,115461787800176897929166975),(1366,8560226109437798326425),(1367,1711436585126076507),(1368,4685981960860928376880),(1369,855787295844130979),(1370,20871897150),(1371,96718677692073663307112473),(1372,15503892629),(1373,110514274582674),(1374,12987232960764019671120),(1375,1067481766225600674),(1376,1058450378654703789),(1377,132507057873052),(1378,1058458075168858268),(1379,132507192090782),(1380,12617998495),(1381,9445602264933326889115),(1382,633893309792395881202069209262),(1383,227057674887275),(1384,7416419872882147139732),(1385,176479737151544),(1386,4612231013361833705528),(1387,1044962121103253700),(1388,9445818463007429746864),(1389,9445818464106941374640),(1390,1153060609002922172),(1391,202868419051582),(1392,38552277329681633377334761016601665689),(1393,7637875394953573073032),(1394,7416460405278793474198),(1395,1053939631262097570),(1396,131957099831405),(1397,819747501359243321),(1398,12617973923),(1399,8744716069821761413304),(1400,7859249834636969795720),(1401,7859249836836194402440),(1402,1117015866313211993),(1403,210015244214327),(1404,1720480623255535743),(1405,15503474834),(1406,1892498),(1407,74960485185578815330648212),(1408,13355951675504417628234),(1409,14094393464880010543231),(1410,1144019870682701883),(1411,7464521014883285708631071437627416),(1412,14130750949348447100983),(1413,89464975092337560468619289),(1414,67707225415796216883257401),(1415,990912327766794394),(1416,819747501359702073),(1417,117110941876381),(1418,2292152470063406320357208804802588),(1419,96718677547955176495046704),(1420,10872864914),(1421,1044949476652425352),(1422,127557242003592),(1423,9150593986731625611357),(1424,117111075815572),(1425,11437260581316170539046),(1426,210018935758907),(1427,105565599555647),(1428,32039412254177979615526942),(1429,9445602263833815408800),(1430,140754200043673),(1431,96717644530288698296041501),(1432,1153060608600088769),(1433,140754200355017),(1434,27505866598602031528951835),(1435,140754199961753),(1436,8781690621113876734121),(1437,38386272807148185243189276),(1438,210019204194369),(1439,11437553315291949621270),(1440,3137857),(1441,38387564200849228763406409),(1442,1932097572630626384),(1443,1697910392007360592),(1444,100063678767145),(1445,108203546810446375008264233),(1446,96718234970215894344867865),(1447,104465954168985),(1448,106115624263833),(1449,572023680512360504),(1450,5679314875989150631399929084583958),(1451,109962438058089),(1452,911162256478263255050549272617),(1453,1153060608600088764),(1454,12987016787981905764377),(1455,871582328814331689434264182808),(1456,14094456515277746602170),(1457,100066833408057),(1458,8855473106448706035808),(1459,14093884491596361588791),(1460,139104932954337),(1461,15705137349),(1462,1153060608599883932),(1463,152287595315230),(1464,210022828949631),(1465,8855491103255029473344),(1466,131957099847791),(1467,8855473088856519991360),(1468,1693419986855043128),(1469,115465402853035462873514063),(1470,1040440927611838622),(1471,14698266782),(1472,127007083389081),(1473,9371810782839703584831),(1474,113262651236535),(1475,105565600006207),(1476,27918327870),(1477,8634085102639039438944),(1478,25569517630),(1479,83571004612693),(1480,4132561623149539852316),(1481,77380144848956864553558189),(1482,14056855883913974259737),(1483,8154289629232989634696),(1484,792320012116377257676477235225),(1485,6490896017780346056247993675767833),(1486,96718677764131257546375213),(1487,63478344985927296229721283263839297564),(1488,986394981894971547),(1489,1693419986854805529),(1490,314474552489432264189546004505),(1491,1794222),(1492,1139539913106489500),(1493,855785096552505507),(1494,117110941900953),(1495,112162736734356),(1496,127006948999314),(1497,1040440928283123895),(1498,128106796474565),(1499,141304224751680),(1500,72544109475046431921832072),(1501,210015244263483),(1502,2892123),(1503,126452360945775),(1504,131956831412335),(1505,14295400541),(1506,16711614569),(1507,136905372541112),(1508,1400688209763508283),(1509,12544200351321898524740),(1510,111225344864159682557222981),(1511,2892097),(1512,1932132757338292304),(1513,13624737989),(1514,96717644530288697490612249),(1515,50516667710399487297460786918454509576),(1516,106664910143639),(1517,140754468872412),(1518,72544183289001988225597532),(1519,1711436584387567645),(1520,14316384837784073674811),(1521,792320013149539043741066928153),(1522,136905372786872),(1523,123707877286046),(1524,29017208394613598349262876),(1525,139103322153108),(1526,9445746396615687774357),(1527,1720444884227645487),(1528,103366442426531),(1529,15100919966),(1530,1843374),(1531,1040435979876753583),(1532,111225640025578958186094633),(1533,96718234826099057001693231),(1534,1715922041670615114),(1535,96718234970215894479085593),(1536,110514274680990),(1537,5192891128091365998975964708921504),(1538,136904298733751),(1539,136904298733721),(1540,77379554359468630784540825),(1541,77380144857966262831554733),(1542,1558296054712672282),(1543,1121509569195131033),(1544,8892344074404200194208),(1545,126457260581014),(1546,1693419985244192809),(1547,1121513415740956808),(1548,8560194582591139291289),(1549,72846488535439421625344175),(1550,100065961246871),(1551,140204444229785),(1552,106115422781593),(1553,136901949841574),(1554,1148521271623344298),(1555,77379554481075716596400280),(1556,8744810636617775857818),(1557,22972025817643301749407765),(1558,16980213949),(1559,138554371817629),(1560,117110606332057),(1561,136903493386393),(1562,13023694084103609974816),(1563,1878139599186640988),(1564,563009333223899186),(1565,136902688047273),(1566,314474553079800153585719148592),(1567,140754199847065),(1568,8265006124671490531479),(1569,16711950529),(1570,1139534415548391612),(1571,71939609532131683140452521),(1572,309514329630070912962005499929),(1573,12544200351321898524692),(1574,210015244214303),(1575,106115624296618),(1576,62481180615026832145030179779934740553),(1577,25300713522),(1578,1711436585461522509),(1579,945890769034245210116815806546),(1580,136904701313193),(1581,1720444884228071486),(1582,1148547110146531482),(1583,9372022455321329320094),(1584,9445818463005819003055),(1585,911158025127196119508502192169),(1586,136905372786913),(1587,12544348970109601751060),(1588,139104932995303),(1589,1711436583985127484),(1590,139100771614868),(1591,210472778962622732014591377426),(1592,3121473),(1593,1035932928931324066),(1594,106115422937241),(1595,77380144857966264442429647),(1596,8892402629997260054577),(1597,1720444883825385534),(1598,104465954168991),(1599,1148557009039925468),(1600,1121499672852316308),(1601,8154442768665032343698),(1602,1008927823371681944),(1603,9408902456310104449197),(1604,4612231011163079114812),(1605,139101174423700),(1606,544992735422726194),(1607,15906439365),(1608,279803768207655981692475416604),(1609,981901827359596693),(1610,4132561623149070090268),(1611,8892344074403931758752),(1612,77380144848956864553558185),(1613,100065759912082),(1614,1040442027056234642),(1615,1153061708312879279),(1616,1153061707843117231),(1617,1148557008704118959),(1618,140754468823260),(1619,136902687924377),(1620,596759038729728527849284485295),(1621,127006613381271),(1622,15503401111),(1623,15503794329),(1624,139102919499972),(1625,16711622793),(1626,1878069770264780859),(1627,16711999657),(1628,13691756731),(1630,954870333856481429),(1631,8486331036854419472534),(1632,7261731582377901772452075353735226),(1633,139100973129898),(1634,77380144857966264442167465),(1635,6863008519275973943350),(1636,14765695129),(1637,13691846853),(1638,959370087072301209),(1639,990912328102273171),(1640,14228750533),(1641,14130642860208812466201),(1642,126451421405291),(1643,945890766783391141358199332946),(1644,109959283810407),(1645,1148557008301629628),(1646,11806407135271785529389),(1647,139104395952321),(1648,126457663258823),(1649,954864287079399575),(1650,1693419987928784969),(1651,1711436585125814331),(1652,89464679944441726964629529),(1653,1720444883556614191),(1654,111225787599531549473120301),(1655,93696215424967663082061846),(1656,102763306749625409194270793),(1657,1711436583582310429),(1658,13909408017268712341533),(1659,1062977620265361621),(1660,4686036004055449870391),(1661,38388006945224995862224951),(1662,1711436585126076501),(1663,4686036005154961473596),(1664,1148524020133863590),(1665,70125519893996631152410760),(1666,116561924366499),(1667,954864287280816280),(1668,140204712886465),(1669,1153061708312879291),(1670,959377232891216025),(1671,855785096552456355),(1672,117110606168217),(1673,139104060407995),(1674,1085496715363328169),(1675,115154796513254352259309609),(1676,140204444549313),(1677,117109331099801),(1678,96718677764131257345040425),(1679,8892375579808234807432),(1680,12282282137),(1681,1148520721666203814),(1682,12987070831177367224400),(1683,954852741670437013),(1684,14020088499305101926459),(1685,12348530709),(1686,11437553315291949621286),(1687,140200686051494),(1688,1153060607593291963),(1689,72845197051658138817970329),(1690,70125113998057619821199513),(1691,140201558532279),(1692,911158025053422657862850322505),(1693,1080990367828877417),(1694,8560244123836442230920),(1695,1153061708111552687),(1696,1153061708111470767),(1697,616563659809352239834249511062),(1698,554657893206664477826278998166),(1699,104465886863513),(1700,1148557008972718273),(1701,1139531665695416468),(1702,102265051635863),(1703,8376949636931952490051028109639710),(1704,572025878327337019),(1705,8560329682881567023240),(1706,9482711949502561231011),(1707,209465488449591),(1708,1040432681274646678),(1709,1878051078097297463),(1710,4543757461148995402351227949990024),(1711,13825990830),(1712,15503646871),(1713,126456052408487),(1714,1711436585126027349),(1715,1148521271623278765),(1716,13208332667674530603049),(1717,140754468823130),(1718,71939794188730202729169068),(1719,130306960367764),(1720,96722921015237596893479064),(1721,123709890928812),(1722,819742003801809045),(1723,37783101322573159686963280),(1724,17114325175),(1725,140754603065527),(1726,12953297049),(1727,130304477339796),(1728,9298154414233064259756),(1729,9298154414233064259749),(1730,136905372737737),(1731,72846562137745039782396073),(1732,130306423758996),(1733,130304745775252),(1734,9445602263834016809135),(1735,76170481055981100928008345),(1736,117108794171545),(1737,121510733455532),(1738,9335137999664885350570),(1739,1148544912062865577),(1740,1085494517682479270),(1741,14765695133),(1742,4021732516828828614684),(1743,9150593986731289845845),(1744,126455112474729),(1745,70730646814520908402647144),(1746,14094393464880413196415),(1747,11437553318590417281059),(1748,869297544769233062),(1749,74961259993876903864107172),(1750,1139532216055341243),(1751,264946674347497482404600463388),(1752,65893504672012992762839186),(1753,1153061707843092655),(1754,959377232891158561),(1755,1139547610694721729),(1756,140754468831445),(1757,140204444623049),(1758,864791194214801465),(1759,136902688039081),(1760,1139539911093215405),(1762,84119552073767),(1763,15238762551872810606626),(1764,12765709898993914953754),(1765,1794144),(1766,9408924974858399916207),(1767,112163139453081),(1768,140203773452446),(1769,1148519072331587750),(1770,1148544910922014895),(1771,123709353722004),(1772,1071983718397452454),(1773,1080961229026295973),(1774,72846340826355751168843929),(1775,104465886994601),(1776,995412076083191954),(1777,2292152470063406320357208804917278),(1778,127005875314838),(1779,12349243453),(1781,127006345191593),(1782,633898146676441610717519790248),(1783,15503794359),(1784,869298094726373530),(1785,1040437629076971670),(1786,1080987619654467784),(1787,1148518522038804630),(1788,9371954865034578108441),(1789,113262516986039),(1790,900803496478711893),(1791,127006345191599),(1792,130307832791211),(1793,1693437030896042069),(1794,141302345408708),(1795,9408695262688423780502),(1796,17114652855),(1797,981888635099136155),(1798,846777896626626708),(1799,139102516486297),(1800,114857250887196314448920600),(1801,14295769241),(1802,1053963273782206618),(1803,72846303896839356083912840),(1804,77378373727311667630825632),(1805,1153045213423902880),(1806,1720507014756221055),(1807,4021755034826965467164),(1808,123159530414173),(1809,7822266256902535217298),(1810,628950013665729859171968057531),(1811,1053968765165568038),(1812,77077802474867196211576995),(1813,136901815509156),(1814,136901815509155),(1815,128658296529007),(1816,1720503715952058430),(1817,117110941909145),(1818,106115490046116),(1819,7859231815839406907541),(1820,855787295844196519),(1821,14832697541),(1822,25637666878),(1823,72846562344933714600403120),(1824,71938096822548198619160739),(1825,5152326321277028057713864044576872),(1826,1148554810351902895),(1827,13208688504274579947623),(1828,138554573144173),(1829,13872816334623797616744),(1830,38388006895667805627424793),(1831,38884462611879762835003384970858709051),(1832,76776087826070365852401848),(1833,1711473424000327772),(1834,105564391481393),(1835,1135019818925662394),(1836,8634031099576356520025),(1837,123153423212629),(1838,102815746965567),(1839,1711499815500619836),(1840,8264898016285704233000),(1841,139104932602009),(1842,15503769755),(1843,869295344672063636),(1844,100616321048724),(1845,13208377722364716572713),(1846,986394983572717723),(1847,8892344074403931758751),(1848,1117025214377189577),(1849,100616656683156),(1850,103365435662484),(1851,631420149132809441467375648930),(1852,1153054011597381808),(1853,1693479915003781176),(1854,117111008805013),(1855,120960574832802),(1856,136905372475575),(1857,106663500767381),(1858,1085482422651699358),(1860,1148554809680781487),(1861,1711491017931202620),(1862,13909853954454651879549),(1863,112163139387540),(1864,7261696920056801952941164018335840),(1865,8855473085557985108026),(1866,126457259958377),(1867,120960574865555),(1868,96720264238191180576677943),(1869,8707921659766834151599),(1870,1144028117624897718),(1871,227057674444855),(1872,227066197270583),(1873,100065759666233),(1874,14832402589),(1875,1693419987324641335),(1876,106115490046100),(1877,873787398487720084),(1878,116561655308377),(1879,7158115914054886408340),(1880,76776087826070365852401847),(1881,1724984222882439260),(1882,8707723493685574607012),(1883,120409476817083),(1884,1008922878186299481),(1885,309508586679025420711510655004),(1886,8855473106448303333472),(1887,14094366441083625750655),(1888,4827792899038322532088157576675490),(1889,102263104725047),(1890,210019204644991),(1891,103366442459305),(1892,207273647194239),(1893,207270425575551),(1894,1117015867118518361),(1895,210019607330943),(1896,207270828261503),(1897,1085480772847411358),(1898,210018935758913),(1899,210019607298175),(1900,8634112124237474758712),(1901,105561236906039),(1902,905332939461943454),(1903,11585393047884370771994),(1904,1720514708115996782),(1905,105565331071033),(1906,7822257256847622438975),(1907,633893008114343299756062015646),(1908,1693459025222377560),(1909,990912328102264981),(1910,129205636882583),(1911,129205905408183),(1912,129206912041109),(1913,7859231816388424515733),(1914,129207381958850),(1915,12214296627),(1916,7822284278442500808763),(1917,129205636620437),(1918,1116992771199557683),(1919,207270828228735),(1920,8855301946572114747451),(1921,633893007081312119729128022171),(1922,886435798775290874986805067814),(1923,103366375317668),(1924,14094393462680987287679),(1925,12544781314024360525844),(1926,9298167936026860560442),(1927,106663500800151),(1928,53174231578040400452942991209448595562),(1929,111225787599531549674766384),(1930,855784545655660693),(1931,14094393462681389490235),(1932,1445725306756800571),(1933,927842140230459543),(1934,945862361195968200433082531943),(1935,9187433415193459392658),(1936,9372062987717371166783),(1937,123159530381401),(1938,8486367065097252626491),(1939,136355549610089),(1940,995415928467865787),(1941,136901479956628),(1942,7822239208911122407465),(1943,72844901930781155238682784),(1944,11544101029),(1945,70730646787499310638424168),(1946,116561655562329),(1947,1878124204143910972),(1948,136355549347945),(1949,7379382229958327279649),(1950,77380144655277889911382176),(1951,8634031051746929598548),(1952,111225344864161332294328365),(1953,8265096208206829166646),(1954,1053937981793280162),(1955,554661217752677401063823573080),(1956,8265096218101628436561),(1957,8633923006041897058458),(1958,105564391546937),(1959,123709756711108),(1960,37782510945674365168443417),(1961,14094393464882962882622),(1962,14093884491596093202487),(1963,123709756711065),(1964,9187473960785855938706),(1966,7464521016093097188125774514569320),(1967,120960574849171),(1968,1153061708514123951),(1969,756688308402659385),(1970,927847638459932822),(1971,954873082366861401),(1972,9335137998564702781628),(1973,15952379017738504635861429220750491688),(1974,7084306412612870471737),(1975,114856439230457069416792156),(1976,77378779596215884910551200),(1977,77379554359467530467483801),(1978,7822320312739561152576),(1979,102816686645417),(1980,1783494179231195164),(1981,873802793664045225),(1982,873804443334140073),(1983,8892344059559786422441),(1984,8892344065607301841065),(1985,855787295844196525),(1986,1925266),(1987,207266465587303),(1988,14698340505),(1989,869295893689606280),(1990,8634062626977201094818),(1991,76773873955544152533287086),(1992,9371810764144247578657),(1993,227057674838119),(1994,207266465538151),(1995,106663500783765),(1996,106663500783767),(1997,14020534418896909189245),(1999,11437846116895210397755),(2000,1711473424000327788),(2001,1153061708312797359),(2002,767597786244073872459924201513),(2003,58337681405931763935813792),(2004,860288694569083016),(2005,105565599539261),(2006,103366375350441),(2012,139653682085999),(2013,12482699315),(2014,878301993499820183),(2015,1121525515268055208),(2016,12348334101),(2017,139104932995291),(2018,873799494055248023),(2019,17114800321),(2020,8486376073401455673506),(2021,139654083764327),(2022,76775645036653102706901160),(2023,9372081028500267327591),(2024,139104932864183),(2025,130304745865389),(2029,136904768299161),(2030,116558635663509),(2032,103366442295443),(2034,140204713124072),(2035,83569393999957),(2036,16712007833),(2037,139104932921569),(2038,1720444883556638767),(2039,12986944727638820266015),(2040,9408681751889541669027),(2041,140204444623017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63a65dc87d1141 0xb26e1c13502a6 0x383401049c39386 0x42c20a8de99216) (w 0x3c56883e107be 0x260c1b84e87854a 0xac01382230322 0xdc413181689eb7)) (q (w 0x199a131cf5b0322 0x113c1ee487d90fa 0x88c0c843dd876a 0x3e9c0104f5b82b2) (w 0xf7c20a8f9d9216 0x2b441d8805107c2 0x18407881050012 0x15f4152800f1aa6))) (q (q (w 0x3a1c02a89fc80c3 0x3d6c030802d076a 0x186152800f0afa 0x242c010822904c5) (w 0x34f2131ce83072e 0x4d44e0802d0766 0xebc1ef49c1800e 0x1fc4e08e8304c6)) (q (w 0xa94007805500a2 0x19455d426380c2 0x3a1c1118d35026a 0x1a41318e871802) (w 0x4d417b8e2284c7 0x300677b8c3893fb 0x221c4418dc717c1 0x1ec423384690f92)))) (q (q (q (w 0xb8423a8835137a 0x222c1ba848d145a 0x21bc44f85030d76 0x4d4513802d0a2a) (w 0x3e741cb8e830236 0x3c568803f00a2 0xbc42c1855d054a 0xe3c2c2806100d2)) (q (w 0x8208dce1304c6 0x1c1cb81690e56 0x289a234c02b11a6 0x37a41cb8009026a) (w 0x1fc0858469005a 0x184152800f0236 0x46e034806b00ca 0xf6c227890b0491))) (q (q (w 0x4d4513802d0766 0x1fc7ce44698012 0x37a2443c2a500a2 0xa944438ad10216) (w 0x252c43e88a0910f 0xe84291889091a7 0x234c3ba879d0c36 0x5ec16782070baa)) (q (w 0x3dc03f824d0496 0x266443943a18aba 0x22c2291c87110ea 0x22de45b88a911e2) (w 0x22dc5168f051121 0x1f2450c896f0a46 0x62409e88a110fa 0x2b441b882cf048e))))) (q (q (q (q (w 0x238472481b70742 0x2b401682230a7a 0x7400f8459089e 0xebc1ed843d110e) (w 0x3c08d8469000e 0xbc42c1855d054a 0x184709806900ca 0x373a08dc2630b0a)) (q (w 0xcb4395851908b2 0xf6c219802d1306 0x1614178800f0712 0xebc034806104c6) (w 0x11a60858ad08743 0x30da291c2a500a2 0x222c51687b31976 0xb4437889f0a06))) (q (q (w 0xe840048135144e 0x160c2ae82a5001e 0x384c034806505e2 0x46c131858500c2) (w 0x221e196896490fb 0x84004839715c5 0xb8416581ab0362 0x234e01683490766)) (q (w 0x62409a83a10011 0x221c46982230402 0x2b403582a5001e 0x98c2c282f10a46) (w 0x21f4034806500c2 0x107c278411b8236 0x342433b85050743 0x8243ec2f70d36)))) (q (q (q (w 0x5a41ed872b072e 0x3dca0b4c02b0866 0xb428c82230d62 0x1a4035800f02d2) (w 0x241d7887d05ee 0x148c08d806513fa 0x98c2c282f11c26 0x289c016406180c2)) (q (w 0x184244411b826a 0x23c023811b1576 0x2b94082800f054a 0x119c43f411b80c2) (w 0x21bc445848d08ea 0xbc41ed838f113e 0x10cc2ae857d0b0a 0x272408d8b1d0872))) (q (q (w 0xa940478055007e 0x642030c061001e 0x46e152800f15c2 0x12120b4c5d91dc1) (w 0x19c46168263873a 0x36e21c7cc3300aa 0xbbc54244758d8e 0x52291c6770cea)) (q (w 0x1a3c703487d87a6 0x216c24987ea910f 0x12c444548d38242 0x21da478c86f10fe) (w 0x1a9c32a49999b3e 0x14275839e937b 0x3cc6ba807308fe 0x27f615086589393)))))) (q (q (q (q (q (w 0x343c513c02b14fd 0x29468980090a32 0x8253fc41d0736 0x29fc6168abb9d8e) (w 0x1c4354847f00ae 0x194c2bd8c1300de 0x27f434a86ab0b0a 0x2a1c3388ec694ff)) (q (w 0x304c4e48a7f15a3 0x15ec4fe86530b0a 0x29fc568847c94ff 0x194e70789fd0ca6) (w 0xb1a53fc0f31ae9 0x27242444ad18dde 0x2b864938af89393 0x194c49747378e6e))) (q (q (w 0x1464d8b208ca7 0x11fc240841b073e 0x2b9605c8d9c95c7 0x2c8633186670802) (w 0x2f8665c839d11a1 0x35d2619c1571a01 0x2676609899d0052 0x211261bc2d50cd1)) (q (w 0x21ba42ac8550972 0x319c4504c9b8972 0x2e0c58283d49a03 0xb140768c5e87ab) (w 0x331c4144b838596 0x31944454cc7902e 0x130c5cd87e89a6b 0x1ce416a8f369737)))) (q (q (q (w 0x22842618b9b108a 0x34d46328fe91e1a 0x2e6e2b98915022e 0x1fe26a9cd511095) (w 0x354c42b882b1ea2 0x45c5cd88a1106a 0x34d42b989151fd2 0x292652489ac9737)) (q (w 0x207c43780ff091e 0x3fa43f68c651976 0x15cc48a884b0ae6 0x2e6e69a8b9b1146) (w 0x269c65d4c6998d2 0x269e257850f0d3a 0x269c5cd8fc311e1 0x1c9459f49a798ca))) (q (q (w 0x276423f4d358fae 0x269c6cfc5391aa7 0x3d0c41449a7895e 0x1eac01b83ec9b73) (w 0x1eae2b9899a87db 0x9f454449a7934e 0x2a2642488050fd6 0x1c1403d8fc100f9)) (q (w 0x1ee00585210eee 0x212c3f68b951ca5 0x371e7598af8972b 0x2e3633f83d51719) (w 0x269c2b989151ca5 0x12645244b8d971a 0x1fb442e881f01fe 0x2f9414582a31096))))) (q (q (q (q (w 0x222c2b98915134e 0x3ca45c649a798ca 0x3cc74b89830a32 0x327422a86270ab6) (w 0x245451483b7123a 0x32cc1518c650ae6 0x19fc5cd89a71302 0x189e5f2828b0cbe)) (q (w 0x21fa48ac01b09e9 0x269e45189818a1e 0x189e3138a711145 0x3324524c41b09e9) (w 0x2e3660b858711a2 0x28341e5854713e5 0x1de4389874f0f42 0x2c07f85270eee))) (q (q (w 0x151e10a85610892 0x30324f9cb450fb5 0xd43b74b458066 0x1b4437e8467008a) (w 0x11c40e480bf0816 0x24c42338c6b0cc6 0xa647bb4b9b9296 0x32ce4a7864a993b)) (q (w 0x373e2ee8a5b119d 0xb2c0fe859f1c01 0x380665c8baf1186 0x2a2703cd611bc9) (w 0xa8c51a8b4f01ce 0x24c3558c40946b 0x305c02a8b8d011e 0xa2c6344c418546)))) (q (q (q (w 0xb3c6354c6997ca 0x25140af83ec9c47 0x11ca743c29d1846 0x2d642d786cd0086) (w 0xeac3a6875507de 0x12841c983910852 0x1dac3d083cd0796 0x1dd43bc87650e9e)) (q (w 0x11240058b5d0eee 0x217445187ed100e 0x280c30b89d70a86 0x119c4da8b330242) (w 0x130c46043ab8962 0x9d45bc43cd90f6 0x1944e080088b5f 0x196007829f00d2))) (q (q (w 0x27064c8805717d5 0x2d66240841b08fd 0x143460e81fd0059 0x1b0274bc4890a22) (w 0x3ace32c865b0b02 0xf6a56ec6af15b9 0x4340454ec788be 0x160c54c410d80a6)) (q (w 0x160c1f04ee1845e 0x139c33b4f0588be 0x34b263fc69918fe 0x11c279bc279028e) (w 0x126429344098812 0x34fc5394f5181fe 0x315a7adc69f1a7f 0x2a3a62bc9270ed2))))))) (q (q (q (q (q (q (w 0x36c46614a8f963a 0x3e761818b4e9b63 0x3d2a6d8c2ed1b61 0x2c6429e8069015a) (w 0x14461881170012 0x734151824b008e 0x45c0288db1024a 0x92c02382491862)) (q (w 0x3202023c2ed0546 0x847ac80d5024a 0x107c64181d1150e 0x2c6617686770cf2) (w 0x3e9e00d80d51901 0x8461480390bf1 0x107c0018fa716da 0x3ebe17686770cf2))) (q (q (w 0x143c7d8c4d90079 0xbb433c8faf1632 0x3e9c02c8c809633 0x3d667ac8125039a) (w 0x2414585391f99 0x6ac0e681a70492 0x320c7ac8a870bfe 0x1aac02382ed1f62)) (q (w 0x320e58c86a70d2a 0x2bbc1458afd1f99 0xbb400f85c50bfe 0x2c6435386950d56) (w 0x217a577cc831a26 0x1fbc453888d1402 0x3d6620e847c9403 0x173a7d3cd9b11c5)))) (q (q (q (w 0x344c3538fa71eb2 0x2bbe5778c831632 0x38027d3c1db1e61 0x3e9c78f801d0036) (w 0x320c68982ed0542 0x167c1654e0195de 0x92c02c8fdd0686 0x320c6898aef1c02)) (q (w 0x2c64353804705da 0xe42798c8080b3 0x16400182ed12ba 0x3d7c2d08b6a95df) (w 0x1a5401e8fb1199e 0x16400280031632 0x320e145824a8b43 0x146236ec6dd0ee5))) (q (q (w 0x3d479583470056 0x1aac354804f0ca6 0x1642d08b190d2a 0x13c46a54ccf95de) (w 0xbb4640801f0036 0x1640018b190d52 0x13c46894e018b42 0x1d8a78fc01f03a2)) (q (w 0x12bc07f848f08ce 0x1fbc438888d1102 0x3d2c47185371a26 0x3f7402582cb1e3e) (w 0x2edc6678e01007e 0x2c64354804705da 0x1d8e02c85a10006 0xb2c7a5801b1e3d))))) (q (q (q (q (w 0x5ec4974bb785da 0xa2c4898fbf0492 0xc7ee8bb70a86 0x16843b18e01006e) (w 0x11c58c86a900b2 0x3f740fe8f8f05da 0x1aac02382ed1c02 0x11e5778b190d2a)) (q (w 0x11a02cc02b068d 0xa744994047999e 0x24ce79f88748ec7 0x2bbe33c84e916d9) (w 0x2c6622484b51aed 0x1a124afc2a512bd 0x24720f8c68103e2 0x3a46a24bb780d2))) (q (q (w 0x3a6007806b142a 0x3cda50ac7690f85 0x1925a5cb4b11fe 0x119c61c4065875e) (w 0x2fb65f68c269873 0x10fa667c00f1e09 0x335a6a2c77103e2 0x1ec449387b30ed6)) (q (w 0x38061448b4e99af 0x8ca782c93715ed 0x2ce40164f1f8396 0x3cde28a8517076e) (w 0x228279fc6a51941 0xdda7c7c88b172a 0x2aea7d7c2e50646 0x3ec614c8b131216)))) (q (q (q (w 0x924027813515f5 0x62a57dc2990496 0x2bf27d9c577045e 0x3ec420e841f1ebe) (w 0x3ed6751864c9ebf 0x123c6254fb7925a 0x1fd44cc888510ee 0x1d944b78fb71126)) (q (w 0x3bac6f981690fae 0x14e461484131d06 0x92401f8fdd03b6 0x1a6c4aa8f5f138e) (w 0x2bb433686b10d5e 0x221629b82f70532 0x20aa4aac96f1f6d 0x5a24ccc7f904f6))) (q (q (w 0x265a6f9c7b1124e 0x12c0ed8021083e 0xbdc14c89c70492 0x37841254fc1910a) (w 0xbdc7af8299132e 0x271a442cfc1110a 0x378629c853b1f2e 0x260a7e0c06b1bc9)) (q (w 0x3c9c3244fc381ea 0xa646f088849fab 0x378619182c4910b 0x21927ebc4b910fd) (w 0x3d9c3fa88770926 0x4ea7b3c3b710cb 0x5e41264fd983b6 0x34f42ad801102fe)))))) (q (q (q (q (q (w 0x27fa7efc5751212 0x21fc40f8fe388ce 0xb3441a88a310de 0x3744016861103fe) (w 0x5fc308cdd90876 0x3f7c01d806f19c6 0x34f40088537006e 0x3d9c432848901e6)) (q (w 0x5e4308417f800a 0x34f429b801102fe 0xdc7ef803b00de 0x219424480f3000a) (w 0x397c46041799ece 0xd7c47082f71606 0xb3c7e28537055a 0xc0c71e417f8912))) (q (q (w 0x14ac296837706bf 0xe8c1ed843308ca 0xab409d801f03a6 0x3f7c0018fc5049e) (w 0x440798005006e 0x249c0bf848900de 0x192c3d987b11296 0xdc7ef803b0006)) (q (w 0x2c442ae80f3000a 0x15f47b3848900de 0x2bf444f886502f2 0xde76684fb0a0a) (w 0x11fa01dce550c3d 0xf62037c05709ca 0x5fe1d881798732 0xe8e25a8bfd155d)))) (q (q (q (w 0xc562f883150d05 0x31ba1d8c1b10595 0x11c467880430082 0x1396233849318ce) (w 0x2102067c0cf0229 0x215c415881314d6 0x11247a84611915a 0x23063038a7290cb)) (q (w 0x2c0e28a8db314c9 0x1d5a5fec3430ced 0x3b41a34757884a 0x2172637c2cb058a) (w 0x1f6c3bd8ce39442 0x2d0c44e4d3d913a 0x128a5a1c85d1132 0x33c43318c6b15ca))) (q (q (w 0x1d944a5876b1142 0x119c24587770eea 0x3746510889c95cb 0x3404695cd2b18d5) (w 0x1ddc3ba87651296 0x32942738aee9bb3 0x14c06b847e89cf 0x1b7e19886de9ecf)) (q (w 0x3f7e65c824516b1 0x3fd63498a6f1abd 0xb460e84390911 0x3784165831f0642) (w 0x78c1708789058a 0x31c28680ac83c7 0x3b44b24ff78072 0x259616282cb18de))))) (q (q (q (q (w 0x357c0148515068d 0x14f40048039058e 0x25943c481b1049e 0xb20d8c1e30516) (w 0xb1416580ed1fee 0x6c4124824b0f12 0x7f401c8f848363 0x7c1fb81a483c7)) (q (w 0x4ec7ec853d1436 0x92c015853f0912 0x81460e81e3049e 0x6bc0fe82c50662) (w 0xa402c41a58362 0x6c67eb8cfe80b3 0x2d3c0f1c9931a41 0x1b024c9c29712cb))) (q (q (w 0x286e32d86590afe 0x21926b0cd611ab1 0x15ec7ed4c35986a 0x318c3e886869f0b) (w 0x3fde06a85129faf 0xdd41bd81f70465 0x3fee2d5859a9ff3 0x142a631c56f18c5)) (q (w 0x12c004450b8a12 0x144144824a8097 0x18b4066824a9ffb 0x2eea066c2f71322) (w 0x210a316c85119a6 0x15bc7eb4f3b9e76 0x2e5e0288b969fff 0x350628a8d4114c9)))) (q (q (q (w 0x1c3a4f9c9f31775 0x369c0ba81310286 0x1c9436d873302e6 0x2c3eb87dd0e26) (w 0x2bbc3638b688263 0x3fdc5b64175994a 0xbee35582f705f6 0x19da387c2ff17f9)) (q (w 0x2a3a1d0c6790742 0x15e41db89690022 0x2bbe2128be88e67 0x2da617b86b10cf5) (w 0x2db607f82731869 0x2f5236cc6d910c9 0x2d061858bbb1682 0xc1c18482d11bc5))) (q (q (w 0x2f562718f688613 0x38625f4c1110a69 0x27441194bfd844e 0x27440e582c493a3) (w 0xdbc31a49d186e2 0xcb41bc436f8c72 0x3d842854c35844e 0x44435c837a9b4f)) (q (w 0x4f44898ed69bc7 0x1e6c389892702e6 0x226c2ec8f130f3e 0x228c425889d042a) (w 0x212c13e800b0a6e 0x1104098479f8fda 0x1d3c11c83cb00ba 0x11c3eb88350e4a)))))))) (q (q (q (q (q (q (q (w 0x85440f8ed7061a 0x1fb4425827d0016 0x17642e8f3512fe 0x44c23e8e1b1769) (w 0x141c02e8beb09c6 0x1aa4451889d074a 0x2174282879f1142 0x12242c789d70b16)) (q (w 0xe40638db080bb 0x44e1768c6d0596 0x4c610181f50c6d 0x21ea220c2a10495) (w 0x3d4349458f9112 0x21fc233886e8e9f 0x1c943eb89ac8f3f 0x2ed6772887a9113))) (q (q (w 0x27240798d750901 0x22247cf49c98912 0x226441a884b103e 0x2224353897e9113) (w 0x26f42b985811146 0x19da315c62b008e 0x1a9c14e82f7019a 0x391a066c9bd0c56)) (q (w 0x1962315c8991f72 0x36ba1b5c0cd06d6 0xb6c61e46a787d2 0x17440348898b6e) (w 0x26f678e88aa80bb 0x8c261ecfb90d01 0x8c665884d90b42 0x265a2d0c6db0f21)))) (q (q (q (w 0x2e643f049978d56 0x222c39786db1522 0x36943ea87dd1096 0xb3c27d88a3106a) (w 0x9bc25680951e56 0x7742098eeb07f2 0xf450186750cf2 0x8c4055850f132e)) (q (w 0x3f5c4034413819a 0x212c44585d91733 0x20d4451885d13ae 0x2ac3998cb1913a) (w 0x143c118803d019a 0x32dc4cb84130d52 0x21a209c2310156 0x21e11880ab0af2))) (q (q (w 0x1cce11880d10155 0x222c2ec8b9910b9 0x20d44eb889d1096 0x32c2267c03d099e) (w 0x3340558f850e66 0x8c401e84131cc6 0x1aa44da403d8a1e 0x2bf201ec413007a)) (q (w 0x8c405582fd1fc2 0x104e151803d11ea 0xdec1b980e71909 0x24e40eb829d0e67) (w 0x134c47a89cf0d56 0x133c209803d09ba 0x21c01e84d30a1e 0x38aa043c0cd0462))))) (q (q (q (q (w 0x23d417e80870272 0x32dc055403d807a 0x8c6484855a810f 0x2282209c74315f9) (w 0xa9c36044cf807a 0x229a3a1c6550cb6 0x21747ae89fb1542 0x21a249cce490c26)) (q (w 0x22d445d88ad1a72 0x1f0c3d089271272 0x11f425786630f96 0x3d3c4458e49099e) (w 0x1614052850f007a 0xf42e5892f0aba 0x225a043ccb7010e 0x114c04344cf9716))) (q (q (w 0x133e267888c916b 0x230a45dc05501c9 0x11f423f8e15073a 0x21c2c548c39b26) (w 0x1d0e32987429273 0x1edc5d884871519 0x1edc07a8c0e8f6f 0x1ede14b88d70776)) (q (w 0x332462085331481 0xc941ba45338546 0x273e17f824a932f 0x30c2520ca1d11ed) (w 0x12d451e4a8d97c2 0x2bf60358c12947b 0x26d25c5c0551cd1 0x82299c0150a66)))) (q (q (q (w 0x5451a4b99982e 0x9a40958cbe9763 0x1904246847297c3 0x13c0e68db0981f) (w 0x13e06a8a8709b2 0xdd21e6c3cd112d 0x28744de4c858606 0x2d023d1c8ab0f46)) (q (w 0x1fbc426888d042a 0x26f645388371012 0x1fa44228c4910d9 0x21ae43c886b1062) (w 0x21447808c491105 0x22e4448883b0fe6 0x1ffc13b88168fe7 0x312243ccaeb0fca))) (q (q (w 0x28244214883860a 0x1a7c48f4a1d93f6 0x2bae2e689f8923f 0x234e09088d310d9) (w 0x211e42384671089 0x2d063f38b5f0fd5 0x2d7e3408f171d25 0x3fba46cc00f11b1)) (q (w 0x9f42a34cb18962 0x20c449981028a8f 0xc039410390e2 0xe00180ac80e7) (w 0x22002c0050159 0xe4004402f805e 0x2604f80088073 0x2d2a04fc497133d)))))) (q (q (q (q (q (w 0x24e417840ad8ace 0x24ce3228fd490e3 0xeaa49cc67f1555 0x94c39b43ab88de) (w 0x267e32f814a8e6f 0x3a0a5a5c6950d25 0x3a269cc5390a76 0x2e6c6334d938526)) (q (w 0x37c2904b9b9262 0x179418786829b5f 0x3856021893e9b63 0x8c1f74e19899a) (w 0x128c2508b45013a 0x1d1c2264b4588ce 0x14ac5474747872a 0x2ccc5148579076e))) (q (q (w 0x28a64b480110a57 0x386e690815717e9 0x38ae088828f06f1 0x118a731c147122d) (w 0x161c05544638866 0x3a4e14a8eb29cd3 0x11d65ad84751949 0x37d2772c5631445)) (q (w 0x11f40378c27082a 0x3442994df59886 0x441538c589e03 0x2ccc1db86b7151e) (w 0x3c5e3548b3298b3 0x257a78ecf3f0a15 0x1a1279fc1110d72 0x17bc4904f4f8622)))) (q (q (q (w 0x3f5620d839e9ed3 0x147c290840713e1 0x27c609b824e880f 0x127ebcdcd0a15) (w 0xa7f0cf0f01d6 0x2384075cfe101d6 0x5dc142831f131a 0x1a8c2fd8d0a9fc3)) (q (w 0x3fbe22a86349a17 0x1a8c2fd84330c69 0x400611680209fef 0x242c1ba8373021e) (w 0x9dc3f650038d72 0x3a0440f5005900e 0x227c7249005200f 0x212c40387ed0506))) (q (q (w 0x401640387ed04fa 0x26d472486b31469 0x207c804cbc7002a 0x212c13f8271113e) (w 0x40141378e49100e 0x40365c28e00a017 0x3924596c6b51659 0x1202807d00b200a)) (q (w 0xd841245011873a 0x31cc091900d1cf2 0x9221b0cd211c02 0x31cc091836106ca) (w 0x39242d58e011a42 0x207c805900504de 0x201c807889f04f2 0x1ac5d9848886c3))))) (q (q (q (q (w 0x9e440f900b06c2 0x4014403900f113e 0x227c13c881f1c02 0xd868028807201e) (w 0x1b8a5d9c4b51115 0x401644d8c738b66 0x3562805c5eb1135 0x5547cc500f80d6)) (q (w 0x1a448485390ab6 0x1fb42ae8ae90912 0x32ae1dc8caaa027 0x92c17083651d81) (w 0x9d44258f970272 0x3e140c58637113e 0xb429d8159044a 0x2ba42bb85ab1212))) (q (q (w 0x232760c81f04de 0x9d44258f97020a 0x403c40f8fdb113e 0x1fb465583b904de) (w 0x1222807cae90aee 0x38845a34cad995a 0x105424b88d10c9a 0x1ae421e84611116)) (q (w 0x16ac2ab8cc50c72 0x217465583bb045e 0x2ba42bb8cad076e 0x253e4a7864c8aaf) (w 0x24f625c8b9b1279 0x10fa2abc5570fd9 0x78420386670046 0x21fc445802d096a)))) (q (q (q (w 0x228c28785050a2e 0x252c493877b1dae 0x19343d987b10f76 0x8e425889b0b66) (w 0x12431b852908fd 0x2424016853b044a 0x125c437888b0a0e 0x16ac2ab80230922)) (q (w 0xedc42e83b90776 0x227a011c7ed195a 0x8e3f680231fb6 0x212c21fc1351f65) (w 0x227c807827502aa 0x8c7ed826f1d82 0xeec1dc8fc1103e 0x1dba011c7ed195a))) (q (q (w 0x14ec5ec45578476 0x2cfc41a43b98772 0xb411386369957 0x140c2838cad9212) (w 0x14e45ec50158d72 0x16ac80a8ae8a02f 0x242463b8caca02b 0x2f146d14c778d72)) (q (w 0x227c5748b2d113e 0x228c34e89b4965b 0x2cb644f8ae9165a 0x228a5e2c4b91735) (w 0xa8c59650199b76 0x1ad432c4b2d913e 0x402235ac29715d2 0x197c14b86b5148a))))))) (q (q (q (q (q (q (w 0x219c59646b595d2 0x1ad63228ae90d6a 0x2cb635a8be515d1 0x2f962ae8c991b41) (w 0x197c1b08da11965 0x18dc56c86149933 0x148406f900495b3 0x249c3bd8a8b03e2)) (q (w 0x19243d887bb12de 0x222c42e84b5092e 0x18e471f855d0b06 0x37e574822f0b56) (w 0x2a0c59c83d10c71 0x3c4016890903ee 0x36642ba8a931ab2 0x37bc42e4a8382b6))) (q (q (w 0x406e3d58ae8a013 0x2972288c51110fd 0x125c6f288070ae2 0x242403885d52012) (w 0x17ec451901b113e 0x8c403501b95d2 0x406c283888a8047 0x401280dcae91212)) (q (w 0x405c244501d83e2 0x2d543f650178a76 0x40125aac05b00d6 0x145471e501fa016) (w 0x125c4b15021805a 0x258c3d5889e92c7 0x8a811d00915d2 0x192c60a849d0aba)))) (q (q (q (w 0x1a143eb896f0c9a 0x408c4458c65113e 0x2ba4243826904de 0x228c0b083032012) (w 0xeec6af90170676 0x258460a4d5fa02e 0x2df41dc826ca047 0xf2a1dccd5f202e)) (q (w 0x1274005817318f2 0x38043f64b7d8ae2 0x1ee436b875116fa 0x2ba42d5889f182a) (w 0x9b409e826704de 0x402457487ab00e2 0x201c2aa83a52036 0xee4038826d02b6))) (q (q (w 0x226a1dcd0171abe 0x4447b84b7d8b62 0x109c2f587ed1072 0x1d441138af716a6) (w 0x192c3d889270f72 0xee440f8ae90d72 0x15742ba885d100e 0x117432f857706c2)) (q (w 0x109e57485ab1836 0x84179852d06ed 0x117421390050166 0x2df42d586b91836) (w 0x109e574822703c2 0x401260dd00b16a5 0x222c24b8c1b1516 0x15d442e8b7d084e))))) (q (q (q (q (w 0x1574325896f03c2 0x197c574857706c2 0x192c3d889270ee2 0xd842ae83b9103e) (w 0x109e574865f0aee 0x125c25a8b470c95 0x21fc21e85051116 0x15742d5850f1b9a)) (q (w 0x217432f857706c2 0x228a60dcae90aea 0x228a213cc1b084e 0x109c181832d14b2) (w 0x2ba42bb83610aba 0xc0c52c44278cbe 0x2cd416c82ba94b3 0x2c8c0a1813f18e6))) (q (q (w 0x1ec4397846d11ce 0x4fe2d982390f66 0xaf433085970949 0x1cbc3b580990576) (w 0x108c32587b3027e 0x143c197887f005a 0xc0c5be8a591146 0x226c40f88350472)) (q (w 0x197c1b084270772 0x15745748577100e 0x4fc6858e3c827f 0x192c3d889270606) (w 0x2ba42bb865f06c2 0x1dc480e413f8aba 0x1454451414396fa 0xee440f8a8b0286)))) (q (q (q (w 0x108c3d8892712de 0x15d442e864b092e 0x1574574857706c2 0xaf6281888b0cbe) (w 0xe0c21585931651 0x32cc05c84a50946 0x2d4c80f832f897e 0x1ecc3b58b7d03e2)) (q (w 0xd8432587b1124e 0x21fc2ae8ae90aee 0xaf401680db0cbe 0x145c4514383884e) (w 0x109c15e802d0706 0x14e429d8e6c857b 0x2bdc41a88e10707 0xaf428788a3027e))) (q (q (w 0xd8432587b1124e 0x207c2ae8ae90aee 0x12b209fc65f0772 0xdbc22d842f082e) (w 0x24241c182c705ca 0x16ac574813f18ee 0x3a1431c42bd9d6e 0xdbe484822f1672)) (q (w 0xdbc1b08ab51645 0x24241db855b027a 0x197c40f88a30626 0x4fc28782bd106a) (w 0xdbe1dc85ab15d2 0xc4c40383612045 0x197c1dc881f106a 0x109e1dc8ec48707)))))) (q (q (q (q (q (w 0x404a217c50f1146 0x3edc13d8ec10776 0x1f5c4b786490c9a 0x217424b8383085e) (w 0x228c15e853906de 0x222c1dc881f0a1e 0x16ac574813f18ee 0x10f475c8d24857b)) (q (w 0x1fb431c80611c66 0x197c1b0827b045e 0xdbe4458ae90b56 0x2cfc42e805b1239) (w 0x199c167836f12c6 0x1f6c392894b0ef6 0xc4c57b87d70faa 0xaf443f84b51212))) (q (q (w 0x2ba409f8c771116 0xdbe1dc881f0b56 0xe0e3518ff71959 0x10be3f68caf10b9) (w 0x21ba2c9c49b092e 0x34cc5d6885d15ca 0xd8413d81590fda 0x1ddc4b7864d04de)) (q (w 0x89c31c843d1a4a 0x12d41a583b9103e 0xdbc41a82bd10fe 0x164c32f83831146) (w 0x16ac09f8c771116 0x37a1b7cae91212 0x156c29d81630866 0x21fc1dc8b7d0776)))) (q (q (q (w 0x4fc1c188a3057a 0x108c57489090b56 0x50a06fc36f005a 0x249c3bd8a8b16f6) (w 0x12d43d887bb12de 0x23445cd886e8287 0x118469284150eea 0x1fb431c8061087a)) (q (w 0x19341b0827b045e 0x2ba42d584b50286 0x4fc32f83b9103e 0x164c28d80df0052) (w 0x58e0138ba68287 0x50e06f81430a21 0xd8421e8b470c99 0x21fc6628635096a))) (q (q (w 0x50c451850f0d46 0x2ba42d5865f0b26 0x40544454143827e 0x40520a1c13f0286) (w 0x156421f413f827e 0xd8413d9013201e 0x207c326864904de 0x2ba40a180df0772)) (q (w 0x228c2ea8a5b0cbe 0x50e57481430bf6 0x125c3f68bb710b9 0x4fc44581430936) (w 0x26b445140df81be 0x1ec44938517027f 0x37c2c9884b138a 0x269a0a1c3b9103e))))) (q (q (q (q (w 0x252c7298427096a 0x27143d889270f66 0x207c06f884b0b26 0x109425242bd8772) (w 0x7840fe9005012a 0x3ec1a7902116fa 0x249c3b5851f0a42 0x50c3dd877b0f62)) (q (w 0x252c33382dd059e 0xee440f89c50f66 0x212c2c9887f096a 0x4fc15e850f01be) (w 0x164c4e287b1124e 0x37c42583b9103e 0x4fe4d6884a81f7 0x50e1dc881f01be))) (q (q (w 0xb215ecf5710fd 0xedc28389091952 0x3054011436f88be 0x271413a8ae9093a) (w 0xee440f8ea70aba 0xdba011c0df1096 0x1574011885d0a06 0x50c3eb896f1d4e)) (q (w 0x212c40f8ae90b56 0x37c1dc80fb1116 0x1f7405e87408047 0x2f616e868319fe) (w 0x228c06fc5051115 0x3fd2011c0fb0046 0x227a07dc69d0866 0x8e57480230c4e)))) (q (q (q (w 0x180c22f858d0c6d 0x1bec7bc41439b9a 0x2fc01a80451136 0x31ac2338c67191a) (w 0x1ecc4a5893110fe 0x12440118e950c92 0xd84197436f90ba 0x3842158ee1200a)) (q (w 0x7c460684a10baa 0x249c3b486810d0a 0x12e45be8ae90cbe 0x250c1b0432f88ce) (w 0x31ac32582cf04de 0x228c19787c30f62 0x21fc1b7845f1fae 0x1ae42d5865f09f6))) (q (q (w 0xdbe088807515d2 0x10d410286910c29 0x36845f2895f198a 0x16ac1b783838aba) (w 0x44457486b90046 0x318422e890a86df 0x39e47b980f5005a 0x1ae4088822f12be)) (q (w 0x4321dcc5ab15d2 0x89c010802d01e6 0x163400a8637045a 0x1ae422e845f08ae) (w 0xeee6058d72821b 0x2d4c2ea810d0a6a 0x197c45183b906c2 0xe0c1b7886f0c8a))))))))) (q (q (q (q (q (q (q (q (w 0x2ba401186b90222 0x257c0a1410d8b56 0x4342858227065a 0x1ae432280230b56) (w 0x2582086c11115d2 0x3a5452881438626 0x117c172885d106a 0x228c0118ae908ba)) (q (w 0x22621b7c10d0fda 0x117c31f43838046 0x109e2ea8b528773 0x2ba435c85ab0c6e) (w 0x36c37144359146 0x115c010802d0166 0x18d206dc1c708ba 0x5cc0a280db084e))) (q (q (w 0x82411682271616 0xefc005858d086a 0x1ae43228b7d0b56 0x201c08687ed15d2) (w 0x1ec449389950dae 0x192c3dc88a30706 0x8c6d0865f06c2 0x1ae411783b881b7)) (q (w 0xa341b7881e828b 0x14b41bb837904de 0x2ba435c85ab1c7e 0xc0c34085d501b6) (w 0x141449388a30d0a 0xe0c66c86490f62 0x217408687ed093a 0x217428280db045e)))) (q (q (q (w 0x43c21640db95d2 0x21bc6b985351cde 0x89c178887f065e 0x175471f86351816) (w 0x4432288a30d02 0x192c3d88927021a 0x2f9432f814506c2 0x8c35c80db08be)) (q (w 0x117c7eb85ab15d2 0x36e57485ab01b6 0x2ba42d58dcd14e5 0x1eec5e88376821b) (w 0xd8464c864b059e 0x180c31b855d0b06 0x10cc5338a73044e 0x8c2d5810d087a))) (q (q (w 0x21fc25a8ae90d46 0x36c445865f0a1e 0x71e0308fb6821b 0x1ec44938aa11135) (w 0x4344518383065f 0x377458e8aa686df 0x384c3f64377942e 0x1924516849b10de)) (q (w 0xdbe06d888b06de 0x18e21bbc00f06ed 0x15742d584550876 0x2ba40118da1045e) (w 0x377c4ed43b986de 0xa341dc8b851eca 0xee6011836f1b42 0x109e1d783991831))))) (q (q (q (q (w 0x71a216c049011d 0xdbc6d080db0772 0x228c44d8f950046 0xe0a086c383021a) (w 0x19243d889271542 0x16320e3c89b092e 0x10f431a863b045e 0x1a8c43f84b50a3e)) (q (w 0x8c57485ab0a1e 0x19243dd877b0c8a 0x36c445885d092e 0xdbe1c1810d19b2) (w 0x222c42e81c71145 0xe0c0868cd901b6 0x36c49d836e81b7 0x8c35a40db95d2))) (q (q (w 0x36c530889e821b 0x246c12d40db95d2 0x201c1b081471ad2 0x207c50c87250706) (w 0x197c28788a309fe 0x71e5748a4501b6 0x1fb407f84991399 0x212c240803f1f12)) (q (w 0xd84403888b0e0a 0x2ac3eb81c71d26 0x197c06d850f0046 0x1fb424c8b5486df) (w 0xd841b78afd1826 0x197c4458e93100e 0x143c1df80db1096 0x1f5c0e387050046)))) (q (q (q (w 0xdbe67b83c2838f 0x3b542d580a51335 0x228c06d884b038e 0x8c055836f0a1e) (w 0xe0a1dcc5ab15d2 0x36c28788a31046 0x2ba42d5836f038e 0x14820e3c0230156)) (q (w 0x2c03e87050eee 0x3e243f680ff0932 0xd84257803f038e 0x291423e8481100e) (w 0x2ac1b7888b0772 0x8c57485ab0cbe 0x1ea03ec0db1096 0x12d43f680ff0932))) (q (q (w 0x542e9888b146a 0x2914359880706c2 0x8c574828b12fe 0x21fc1df80db1096) (w 0x29ca03dc65f00fa 0x8c6d141c79c8a 0x312406f436f81b6 0x228c0e38835060a)) (q (w 0x1f443f8ae906de 0x207c06d884b04e6 0x8c1df85d300f6 0x304a03dc10d0fda) (w 0x1f623f847d14fe 0x1ee5748a4500f5 0xa043f68afd11a1 0xefc06d884b0046)))))) (q (q (q (q (q (w 0x30c21b7c07b113e 0x3a5476c43b98512 0x1ec44f83bf0046 0x10f625a80de886b) (w 0x130c230cdcb10fd 0x3a5425a860c8a5b 0x1ec44f83bf0046 0x23422acc0db1096)) (q (w 0x21bc2c9ccc91c76 0x1ecc2ac87ed1736 0x3a5424b84b50c92 0xefc011807b113e) (w 0x156606f850f10fe 0x21bc390836f0869 0x252c5be900519e6 0x1ee447e8f690f66))) (q (q (w 0x3fb41df80231d2a 0x156445187b1124e 0x36c425807b113e 0xc4471844358706) (w 0x19243d88927086a 0x227c74a80db1096 0x228c1df802300f6 0x249c7a745978ab2)) (q (w 0x36c42587b1086a 0x207a21ac5591146 0x10d43258ea706de 0x3a542cb849110de) (w 0x8c1df807b113e 0x332203dc0db1096 0x364468f80e51ae6 0x1fb4686800f00aa)))) (q (q (q (w 0xd84140858306df 0x2ba432f864b04de 0x36c425807b10ba 0x5e61d78178886b) (w 0x8946ef82050c71 0x117c2838503005a 0xb3c5c18834840b 0x18e41ab8b1703fe)) (q (w 0x16ac0f082250432 0x157433f8ae90c2e 0x1f7436d85671b42 0x1b3438e881f13de) (w 0x38bc32384ff017a 0x16cc06d884b0046 0x2fcc1c18b7d1136 0x1ec42e8ae908be))) (q (q (w 0x2ba42d582050a0e 0x36842ae807b10ba 0xa7c69940bd8046 0x2ba42d582250262) (w 0xd6a098c07b10ba 0x4c456c82091b6a 0x13fc4f787dd0db6 0x8c57485ab103e)) (q (w 0x212c03d885d0706 0x24b46c9867f01b6 0x36c32f80bd0d7e 0x19fc322807b10ba) (w 0x8c44d8da10aba 0xdba05ec4350c8e 0x2f4326826f0502 0x2ba421a855d1b42))))) (q (q (q (q (w 0x212c03d885d0046 0x18c04740bd81b6 0x261c1f183851f2e 0x3a40078dc308be) (w 0x15746d0826f103e 0x2ba4324864d138a 0x1fb403d885d0046 0x212c05e886f0f4a)) (q (w 0x41c4e140e981b6 0x19404780911f2e 0x1961d783b3001e 0x212c3d287ed130e) (w 0x3a4246888b01b6 0x1ec42e8ae910de 0x1e943f6829f017a 0x2f443780db1096))) (q (q (w 0x3a61b08e7a817b 0x197c07485830179 0x1ec42e802315d2 0x22ea05ec383065e) (w 0x29b42854107853e 0x81622f86a10263 0x812098c45f0261 0x2ba403d885d0b06)) (q (w 0x212a102c0bd1146 0x21fc25a80db0f6a 0x86605e88a30a1e 0x115403183ad07c1) (w 0x370c6a3802d04ce 0xa7c00785831bba 0xd6e22a8b1a865f 0x160c19f8337005a)))) (q (q (q (w 0x21740078fa915d2 0x8643f6829f00f6 0x2f445182051116 0xd6c19e433f81b6) (w 0x2ba42c1833f1bba 0x1fb403d885d001e 0x228c102888b0432 0x2a34437433d817a)) (q (w 0x1ecc4a58b9b1ca6 0xcf4197881f138a 0x2ba410c87ed053e 0x36c425807b10ba) (w 0x21fc102888b096a 0xcbe05e88a30a1e 0x34cc0a88f991ab9 0xa7c1128027001e))) (q (q (w 0x1fb4437842714e6 0x222c197849b091a 0x36c5748583040a 0x2f4451807b10ba) (w 0x106c06584f4840b 0x29cc66488d103fa 0x12d464c8e53059e 0x228c287887f0a36)) (q (w 0x3a43d9894b017a 0x197c01180db040a 0x180c6308692844b 0x217422f85ab0a16) (w 0x89444586a100f6 0x89605e88a315d2 0x894437848d01bd 0x21ba06fc0bd1146))))))) (q (q (q (q (q (q (w 0x1fb406f8bc5044a 0x2f4451850f10fe 0x81432f80e90f66 0x141445140df8046) (w 0x37c10c888b017a 0x37e1bf8394817b 0x2ba405e88b3113d 0x25ca074c07b10ba)) (q (w 0x1c9450c825b1236 0x51c44d8c7b0fae 0x13fc1398969100e 0x212c1c180e9103e) (w 0x227c03d885d01b6 0x2f444f9019017a 0x1ee03d885d15d2 0x227c03d810d0fd9))) (q (q (w 0x266c7e6407b817a 0x142a05ec3c3125e 0x12e427240db9b66 0x4362c5865681d3) (w 0x816284874f14d1 0x3aa10cc5e10bbd 0x16c4dd4225818e 0x2c5c39d8725167e)) (q (w 0x227472a88a1103e 0x1edc2bd88350d52 0x207c1388806865f 0x15ec00a832f067b) (w 0xa8c603884b0f6e 0x14144518fe9136a 0xb545df81b0865f 0x227442587850616)))) (q (q (q (w 0x26d443780ab180e 0x14144518835065e 0xcfe29e8f96865f 0xb3c5968e2d1cea) (w 0x3f2c25c81b11362 0xc343c2889910fe 0x386c40f88a31096 0x301c282858b10de)) (q (w 0x45c7f489b50546 0x14dc59641b1865e 0x21fc25c8d570cc6 0xa8c425881f10de) (w 0x1edc1978c07022e 0x141445088a30362 0x33220d8c9b50d52 0x6c64da81b10a52))) (q (q (w 0x121c1de857b00b9 0x310c0d883850a06 0x2764240405d9c0a 0x354c29c84e1073e) (w 0x267423f432f8a72 0x32d45c4435b88fa 0xf540cf87a31096 0x310c05e419f906a)) (q (w 0x32e40d240bd8a0a 0x12bc270819f017a 0x266c497832f06b6 0x310c0d8850500ba) (w 0xe6c5ec405d8d52 0x62409c81350042 0x2f60ab8ddf03ee 0x266c05e8d390b15))))) (q (q (q (q (w 0xb423f8d750516 0x140c28385291c0a 0x6c4009805d0912 0xe7c240405d80de) (w 0x12242838d751f7a 0xa84270858b0aa2 0x195432c8df512fe 0x23da02ec1b100ba)) (q (w 0x25bc72540bd91fe 0xcdc539419f8fae 0x26cc339432f8d26 0x8e4731407980f2) (w 0xdbe2f18b5286b7 0xc6e7a7831b0d01 0xe0e1df84911265 0x75411981f91f45))) (q (q (w 0xa3c0888e2b06ea 0x15f44ef41d58656 0x29e05388f883f3 0x7f425684370059) (w 0x12c75540a7814e 0xfc1678c828467 0x12242838fbc8657 0xeb60358be0870b)) (q (w 0x3caa1decfcf1155 0x143c2ec44359572 0x226c2bc8cd489cb 0x175c44d44ff913a) (w 0x151a284c89d1132 0x305c45d45478932 0x27e442e45598546 0x156436987cb0f42)))) (q (q (q (w 0x21722cbc215002a 0x8542cb87ed0db2 0x392445087c71096 0x2bac5234597900e) (w 0x212c10a88a110ba 0x174c3e388a08ba7 0x157444e888b100e 0x1424724857b09fe)) (q (w 0x14142ec45d39136 0x1dec5ae45d38ba6 0x222c25a8a470f9a 0x175e44e887f0a0a) (w 0x17642eb8c1f0fd9 0x228427f885d0ba6 0x35ea272c4e51136 0x17542ec84e50d2a))) (q (q (w 0x35d42a8848889ff 0x22742ca89f88ba7 0x1dec44582b907f6 0x1cf439f872f0f42) (w 0x165646983570e72 0xb3c2ca8e551139 0x174c4e485f91902 0x15e418185050aba)) (q (w 0x15ec4da8879106a 0x13fc3a785510a76 0x29cc6518695065e 0x13942ea85d91696) (w 0x20d427f884b1dee 0x29cc6518695065e 0x217427285d50bb2 0x30da272c5090af2)))))) (q (q (q (q (q (w 0x176227fcd1d18e2 0x12022cac4e51fca 0x38ec24045d39faa 0x275c2cb45d788fe) (w 0x22742848a291116 0x141428785950546 0x1fb22cac2a10bb2 0x165432d459790ca)) (q (w 0xe9474b459589ca 0x195434f85d8874b 0x92a272c4e50b2a 0x16b455745959cfa) (w 0x17e66fd82c48bbf 0x11fa30ac1091f5d 0xcac633463f8092 0x20c609432b98d6))) (q (q (w 0x21345bb835a8c8f 0x35921adc7ff102e 0x1adc5994657935e 0x1a4614e865a8cc3) (w 0xbec1d0c70f0741 0x2cd217dc2f70d56 0x84423b8b2106fe 0x50462a84a30942)) (q (w 0x252c3b587a1007e 0x1f6428987651432 0x1a0416787d70faa 0x201c3cf85dd147e) (w 0x2ac1a5887f1132 0x21bc65d88a1113a 0x15742bc80ab05f6 0x50662188a30d22)))) (q (q (q (w 0x222430f8aef0941 0x39543cf84b90ac6 0x315443f8899100e 0x1dac3d088a119e6) (w 0x1a043ea87d91296 0x212c437889d177e 0x5041df88a30156 0x34451442118a36)) (q (w 0x2ccc05542118422 0xbee0a082110d82 0x1fb4555848f19a5 0x25fc425886f1116) (w 0xbec65d8b33136a 0x50445182110d82 0x2fdc78d82668283 0x1b3c1bf84a08423))) (q (q (w 0x23cc33a42fb8dca 0x19d46d68b5a8ceb 0x1a4629e839e8ceb 0x15ac22246b58902) (w 0x24740798072888b 0x110e221851e8d6f 0x1b6641582791025 0x39f238ec2d51965)) (q (w 0x4e4126873d8a7a 0x1d0620084a08e7f 0x13de00f801b09ed 0x378c1bc86c718c1) (w 0x1d3e11386b90222 0x32ca3c2c6b11661 0x164403d479f897e 0x1ba637487930b72))))) (q (q (q (q (w 0x29223c9cd3515ed 0x33242c384811ece 0xaae15580551862 0x161e0108d7312e1) (w 0x21ea3d1c2991345 0x11f23e3c897091a 0x159c32547dd8732 0x22ee17b8e349167)) (q (w 0x15468d81391bad 0x1ae461a850a91a7 0x107c5258cfe8a17 0xa9460448f3895e) (w 0x8bc1528d3291f3 0x246e2c1813091ff 0x31ba49dc4e11821 0x250e01380290bf2))) (q (q (w 0xb1c54f853d0145 0xe0452a495f8672 0x92a1c0c5e70376 0x258e1438de51a72) (w 0x25ce1708d8d14e5 0x31624c3cf6114e5 0x752154c5790552 0x35820eac6a51b4e)) (q (w 0x1e24636499d851a 0x15ac4fd49a79986 0x26ce0308806935f 0x325a4ddcd3907f1) (w 0x1d3c5fa49c38222 0x242c59549d988be 0x2fa42818459005a 0x277e088829b0a0e)))) (q (q (q (w 0x3fe24f7c4f71ff1 0x27e633b837b03ae 0x27e24d9cb491365 0x18414d81110d5a) (w 0x7cc1b84a1785ee 0x285a51ac321058a 0x2a2c0804a178d62 0x35f45d4410183e2)) (q (w 0xb844cb4a4785ee 0x7ce0f98f1e932f 0x140018f970bd9 0x2b2c1b98105045a) (w 0xb844a38325132e 0x265e351850f0536 0x3cc24fcc2f713f1 0x92402884f1003e))) (q (q (w 0xbdc14d867d138e 0x922524c0611c26 0x18414d82f71f4e 0x3a6c1b84a499492) (w 0x28d447a84a9043e 0x12ac5d38a4711c6 0x274c17b865f0536 0x12a426f8a468953)) (q (w 0x274c32f86450956 0xebc5768f968953 0x1fc48e82f1151e 0x274c25489c70112) (w 0xa6c32282f71492 0x12a61708d8c85e3 0x25bc32589190c99 0xedc2548f090fae)))))))) (q (q (q (q (q (q (w 0x228c70989b30536 0x12ae17886450d76 0x122441a805b0f25 0x12ac254850f1146) (w 0x1aec40f89b30536 0x2e9c28782f10c8a 0x116c0448a108953 0x6b47c685ed1cda)) (q (w 0x7f416281a3035e 0xb84030829b0642 0x27a477544ab974e 0xf7a2f6c08907be) (w 0x2146a68f99161e 0x17b412881370912 0xa6c48584f90042 0x12221efc10b1c26))) (q (q (w 0x116c1f084f9810a 0xf7e73884ab07be 0x36843258ea10f61 0x18428785ed906a) (w 0x12ac3c9c81f1366 0xf7c1db86451ce2 0xf7e17886450952 0x1e4a254c0610bd9)) (q (w 0x28d45d344ab995e 0x12ae14d84ab05c2 0x1e4e7cb8f990119 0x1a121efc3df0955) (w 0x191445186bb190a 0xdd431983708957 0xd7e255835f0c67 0x14406c8e650b11)))) (q (q (q (w 0xdc4319821f0042 0x19141af8a73065a 0x1ec449384ef0536 0x384c4d980610c96) (w 0xd7e2ae83df05e2 0x3ad419686290d75 0x87c09b837106f6 0x1a4028802d0042)) (q (w 0xf4c3c980910126 0x19141af83af0766 0x81a049c2f10536 0xb46aa81a302ce) (w 0x188c2ba83b30bda 0x94403f848886bf 0x2bdc2c7876e80ff 0xb1466044ab8472))) (q (q (w 0x1fc0e685a90956 0x188c1af8519086e 0x18414d862906d2 0x1ecc1ef8105103e) (w 0x1ec449387b911fa 0x26cc709855d0c96 0x39e21afc22d0aea 0xda61d9807f03b6)) (q (w 0xda401683210bd9 0x15d4116835f06e6 0x207c4d980610536 0x74c1b9435f820a) (w 0x1a141d9830300fe 0xd7c45186bb0a32 0x191432587b1124e 0xf7c17889b30536))))) (q (q (q (q (w 0x9621afc1050aba 0x81c470813d1f76 0x12240e6805b01d6 0x87c14d810b00fe) (w 0x192c3d888e71466 0xcb41b986a30d1a 0xa6c3228a73043e 0x42c010855d00c2)) (q (w 0x24c085802106be 0x1fe1ef881f1366 0xf64049cd050275 0x1440468251090e) (w 0x1a8c10f84650042 0x18414d837506e2 0x29cc19685151c26 0x12240428a8e84b3))) (q (q (w 0xd7e7578250810b 0x2bc1af80891a05 0x2141d784871ace 0x87c1b986a308ca) (w 0xcb412c810b0042 0xa6c28a8a730a2e 0x400435d40859c26 0x2341ba837100a2)) (q (w 0x1464243810501ea 0xbc432283b30536 0x2261ef807f010a 0x3ac1b882cb1d39) (w 0xf7c00d81d3039a 0x944049829b04a2 0x2c74219808107b2 0x18414d80690a32)))) (q (q (q (w 0xf7c03f80851c26 0x20604484890112 0x41428c84f91639 0x1fc04280890102) (w 0xa6c576407f87be 0x414034808c8103 0x184040813a810b 0xa6c124807f003e)) (q (w 0x252c33388a080ff 0x32ec6d0864b0f66 0xf7c03f82cf195e 0x384c4d9806105e2) (w 0x1fc28284a880ff 0x277a040c9b3103e 0x384c030829b13de 0x325a044ca170222))) (q (q (w 0x1b22046c11113b2 0x3874342802d035e 0x1ec449385070a06 0x1846d088a30c96) (w 0xb8404486a51366 0x1fc14d808d0102 0x122203fc07f09f6 0xa6c03083b71376)) (q (w 0x14ec036407f80fe 0x37cc32740818a72 0x2364aa87c88113 0x143c17b869b0741) (w 0x239c57c86108127 0x160c1ec421f924e 0xbc677e883c84b3 0x21721afc8cb0e39)))))) (q (q (q (q (w 0x3ab432643698922 0x8c33187c912de 0x22942b088608047 0x33445043df9eba) (w 0x6fc10d44a9913a 0x91c1228192837f 0x4063bb81008437 0x12ae2ee898916b9)) (q (w 0x1b82107c20f0f39 0x83227cc5b30b62 0x194444f458f8bc2 0x1ec33145b192de) (w 0x17866d087988b67 0x19222f6c33303d5 0x6345ab46119b42 0x32e40fe418d8aba))) (q (q (w 0x18ce09a87a28c47 0x26922f6c5ed0059 0xa36015828d170a 0x23f430e81e513ed) (w 0x3c4a0f2c5dd0f42 0x316c0f381ed041e 0x7962ee81e50fb2 0xd4c0b683c51ed5)) (q (w 0x187430d851d037a 0x27dc32486650b36 0x25bc4a5878d0f42 0x1f641ff84291432) (w 0x24ac52a87d70faa 0x177434189b10376 0x166a0f3c55f03ca 0x1e3410b8665037a)))) (q (q (q (w 0xc443ea816d1296 0x1a045a98a571562 0x1d6c3af86ed0e3e 0x79c2af81e50bba) (w 0xffc28e844a82db 0x19243318b010c36 0x25bc4a5878d0f42 0x157c3eb87d50fb2)) (q (w 0x5b62ee816d140e 0x1e342a484291601 0x1a043eb87d51432 0x1e8462841e58bba) (w 0x1f5c3ec8a1912de 0x17740b68a070abe 0x4ea0b6c55f03ca 0x24b450541e7800e))) (q (q (w 0x22420f6c88b0fda 0x83e42d88050ade 0x85e421856f10a1 0x19ec543822d0e65) (w 0x85c3ff43119322 0xd4e75a8f82842f 0x2a1a1e2c2f71889 0x38320efc67d03be)) (w 0x4d473943ff853e 0x112e00f89148853 0xffa28ec147143d 0x152602a8a870ce2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2804229396314603143186),(1,981874339568910491),(2,981891931754954907),(4,873801142919995547),(6,29319255323512129057988617),(12,224855228514332),(17,579425761673960989393551065144),(18,220457316237342),(23,13020446739),(27,1117019715409215577),(28,106663500800149),(29,111228259710937055728828496),(30,139104932937947),(35,16980582587),(36,959373384130699413),(37,106663500816533),(38,959373384130732181),(39,9335047913925221064853),(44,1144028117692047542),(46,1121528263711826120),(48,110513871986841),(49,873798943896707223),(50,574472188128094590635978596505),(54,106663500832919),(55,15101239453),(57,819744752983539863),(59,84630378686081858195890196),(60,455617247277708161600534552596),(61,15704498285),(62,8486493182935826874520),(63,905329640188616825),(64,15503450263),(66,869295893823824020),(67,1121528264315855017),(68,5152326321275404726187439694741560),(70,1715994615545528441),(73,77078356133926475384127681),(79,12987052825575353294880),(81,873801142920011931),(82,129758010237125),(83,990912327162749082),(84,1008911881996607646),(85,136904634491092),(86,38387859366772102945759273),(88,9335034398176925941915),(90,3542126168214151061528),(94,108504892618946119511457833),(96,36573843362473366077866013),(102,16980582641),(103,1008907482406568088),(104,136904701452441),(109,1153061707843379390),(110,9150269673678358126647),(111,1459208065743650885),(113,123156108107928),(114,67706930276891641863372936),(116,841837009003611811611706408985),(117,119857237680279),(124,12986944727638819987481),(125,9408961006406211346619),(128,69792217973651230754984095348974403608),(129,41875550224955185839841760216636784724),(131,67707705076178681710452872),(134,77380440014875342367285416),(137,1139530565042913444),(139,136903896236219),(141,4706088541220902511881684694409369),(143,1342104577746755623),(144,954873082366664793),(152,77380661380308927698772137),(153,72845197051657589330616483),(159,210019606847543),(160,76776087826070365047169192),(161,207266465144887),(162,8892393616748611903657),(164,487303126885849979620981401390401326383122),(165,76171182126845788119433276),(166,30830043577578349324943378),(167,49187399129987718734583328971937882120),(177,1794207),(180,14094456518576549871798),(182,38388007003780588252258407),(183,89464347849000257130405926),(186,1153060609539793121),(187,106115422937245),(188,1044952225498603715),(191,8560329698827103183043),(198,60452785013859408625475689),(207,14131070751655731339368),(210,9187536997986432516248),(212,71335294173751263377039523),(216,1121528263711719577),(217,71939794188730202393526444),(221,4685954937063872184382),(223,33852800929542432855728158),(225,13577312605488242360365),(227,140204444623035),(231,128655411134623),(234,9408852893623184064665),(239,76473265913198172744007844),(241,9371810785588751556761),(242,38387564223372725263851599),(243,107213927809189),(245,8633932013241286017178),(246,12987516717779059966017),(248,25636626479),(249,131953275003048),(252,69822882502625414641688712),(254,103366643802266),(258,1153061708313141431),(262,111225344864161882050142255),(263,8855446071659553693792),(264,8523323608043005337753),(267,8855337980870450290752),(268,1765473183786131486),(269,8560140527299170836616),(271,124830962857133386635853992),(274,119857170538645),(280,8892375605648435757214),(281,873787398689079446),(282,1080969476504428716),(298,93696436785893249061896230),(300,8892267502764704694441),(302,842274297670394025),(304,824250551969702036),(305,990909029768831124),(309,869299193969426585),(326,7121289989798891954336),(340,1121528264114380993),(341,9298280532616427151513),(350,123709353566298),(356,995399983804268701),(367,2804193363119000879132),(370,112163139592379),(373,15906545853),(376,1116994974384062515),(380,139103993340097),(381,57490977024711020390225840203643453458),(388,34155733437290882011734075),(392,42540427911501838446173069813501624472),(394,1720444883556589615),(395,13909417057456738754619),(397,1752110270291730497),(398,23576414949485369715179550),(405,940937197738859028567934304341),(407,140754603065531),(414,100066832949305),(415,129203489153173),(416,1144019871287689398),(417,131957302050973),(425,8707709982336936681636),(426,2804229396314603225116),(429,39881505303180303480368211972537671736),(430,11806407135271382786080),(431,450660953796533245651697803323),(432,1135035760232996921),(436,109959283679317),(437,9445872513349314060440),(438,9445854494003337691304),(439,4686017992406524878904),(443,72846340826361249263853721),(446,138554573168797),(448,38387379751426739206119486),(449,1693485409407508553),(450,1013418780897231000),(451,119860593516741),(454,9187559539075186098344),(455,9482766001495927759001),(464,633901773527696446896975020220),(465,4612172460519565443146),(466,8080520683831281516615),(469,633902076091179172051142008917),(470,1035929081647267993),(472,1058449279075770522),(476,117110606323865),(477,5192893617573557325527650999599297),(478,9372081028507380973679),(481,136905372795105),(482,139103322210497),(486,9372081019710080008285),(487,8486367065098930667583),(490,1144019870952112191),(494,70126220865768382243831944),(495,61149356163836466439704809020683288682),(502,7822248241954135670935),(508,127005942415508),(509,7140002462434670461387701423521880),(511,846771849044107412),(514,1585320401054572576),(515,7139678080733797925053333030420524),(516,871612549930657686858421125197),(521,127007888736440),(528,113262651236539),(531,8560248627435868070041),(532,100616656674964),(534,64382458059931005006037128),(535,15502737432),(536,1044948926493917320),(538,1121523315103948968),(542,140196121911387),(543,72846303896839356083912867),(544,136901815509140),(545,12987016787981905887311),(546,1693419987928883273),(549,1135030266232520877),(553,136905372737705),(560,786522),(561,131955422757064),(564,60755643707602818621972628),(566,229254281846834),(570,140754468823253),(596,16711123056),(597,38387564200849228763308057),(601,12986944727089064550473),(603,12765583798204147130397),(610,12986944725439595683869),(615,9371999958216127406176),(626,136905305702511),(627,140754468823265),(631,1135030266232520916),(633,104466155413652),(635,1135028616763703469),(636,1747465382212231196),(639,309519165960660268824035516457),(644,131957100691567),(645,9408924968810079256736),(648,1302618),(649,136902151209108),(654,38387195094808426260611113),(657,1153060608667295931),(661,1121528264114380936),(662,68725718597717),(663,8892389113148447514785),(664,596758434229893701691321483425),(665,1121513418626760857),(675,279805582297433740430358683673),(676,9482765986102764707993),(678,572025879401054268),(681,128107803115717),(683,229253677768739),(684,9187487472134762209416),(694,900812292571930729),(707,1013427027637010588),(711,111225344855152483705036847),(713,14295826585),(714,959373385875783842),(715,106391080445245865459261505),(720,130875075419350869669511228),(721,990912328840577210),(722,1076489516310028442),(727,13872496532316513378359),(728,1896151789544865848),(729,208922913775708),(733,14094177265709348806766),(740,140754468872365),(741,138554573168874),(742,3121521),(745,995412629060599956),(747,14295826580),(748,139654084771951),(751,14020088508102268952667),(752,69519433296866425078251576),(758,70729761348287922366070938),(761,33854018603831621241389086),(764,927844889882189994),(767,136901748433065),(770,140203773485214),(774,4464580493531446517785),(775,34156102471260893316792361),(776,1693479915003781208),(777,1080992568865448047),(778,77379554409009875885883551),(785,112162736824474),(787,136905372786813),(789,108208232855467524445503592),(790,4868253712239013768109636104708121),(793,106115422822563),(799,990909029030314137),(801,28723265586),(803,8486403102146179571861),(809,139104932765865),(811,1724947384008138837),(814,8781505959233354866731),(816,1121523315909402817),(825,4464440851153048338457),(826,1153060608600088763),(835,1720444884026400827),(837,1720444883825188926),(840,129206308110533),(851,32342123319908009335046172),(854,16980517089),(858,1058463024112271508),(859,1040442027056324760),(867,15906611389),(869,216058464321554),(870,216059135492124),(871,218257487577106),(872,220457182003228),(873,14020507397294648033377),(874,131405465313438),(875,3481897),(876,9371765736944067092537),(877,3547457),(878,23690469438),(879,1058448729051619482),(880,213310356422684),(881,2878034374362090684444),(882,217708402933788),(883,27716632626),(884,4612190481514137747484),(885,28253503538),(886,213860246470686),(887,139101912670395),(888,217708537167902),(889,3514715),(890,13909259411126936551444),(892,3219733),(893,3252501),(895,3186967),(896,51509836377268881955445993092006739986),(898,3449113),(899,3514649),(900,3219739),(902,1252017190694215701),(903,1153060608935805085),(905,3449129),(906,1711436584052072507),(907,3219755),(908,7822284278447064383545),(910,37783396443447942565027896),(912,14094366441083625717887),(914,3449143),(917,869289847181066376),(918,3383611),(919,3416379),(920,4612231013362437890104),(922,38387859393793702656196664),(923,1445761045985484855),(926,129206911778965),(927,8670929082530800148642),(928,12765637841950035558477),(929,76775977105069128902418601),(931,33852911673072115048292418),(932,3252549),(935,596755109167304350809791520921),(936,3481929),(937,3187019),(938,3219787),(939,10441334571815429300290),(942,1058450378654703791),(945,16980582593),(946,3449173),(947,14130620340011451170884),(948,3383643),(949,3416411),(951,27985068082),(952,210015244181535),(957,3514721),(958,3219821),(960,108505261770028966339944489),(962,1139539913442238657),(963,37782732185002760940683305),(964,11476992165),(965,3383659),(966,3416427),(967,3481963),(968,96722921015237595484061756),(969,873799493652578457),(970,15238064573653617918079),(971,96718234826097957422948393),(972,4612231013362907709496),(975,37783396443447392473645085),(976,3481969),(978,1693419986049572889),(979,136904701452472),(980,229254281994290),(981,136905372786871),(982,127007888703656),(983,4464621031426389106729),(986,544988887400325145),(987,136904701304985),(991,14295793821),(992,9298167939327208292548),(994,207266331328572),(995,9371954912317672464473),(1000,3137905),(1001,123159933067357),(1006,120960574890179),(1017,41875550200192757538778524084886962232),(1041,14094366420192233250919),(1047,111225344864161881983033385),(1055,14020534407901389758549),(1059,981901279884894272),(1066,9298113881829974696000),(1074,106389641527147772022104089),(1075,136905372278937),(1077,41875225666782005251897739189076607032),(1080,8855491125801930940616),(1084,864791195288797241),(1086,128106460676233),(1089,309514329630070911312536723481),(1090,1139541013356355753),(1091,9482774972959041069206),(1092,314474553079782138634903617581),(1113,1693419987257458729),(1114,1121524965176991913),(1115,886440030384639507981885308966),(1117,139101174423716),(1120,17114718443),(1121,1053962723623772332),(1122,136355549855849),(1123,12617809977),(1124,8855473099851233566804),(1126,864791195288543289),(1127,1693419987928932440),(1128,14295793817),(1129,123709353697433),(1130,4464621029225956573234),(1131,13289054361),(1132,7416415369282519769238),(1133,1612380483202383975),(1134,215509513912350),(1135,1720444884026351671),(1136,106115624296602),(1137,139104127639708),(1138,2761035),(1139,3383607),(1140,623996741687014832859635843196),(1141,4464575970687882510377),(1142,2804202360970796040210),(1143,1697989016618508348),(1144,123159933780061),(1145,42540184473064157056209813021739434044),(1147,93695551328666912121307177),(1148,77379554359468630784417945),(1149,126037305659644753440579666),(1150,3481959),(1151,8892235973167320187033),(1152,272378244514402173987431268390),(1153,140201558532283),(1154,5152311453301249089187822940962970),(1155,1080990367829262441),(1156,132507192058014),(1157,13691789501),(1158,3121511),(1159,140754468831425),(1160,140204713017537),(1161,136901479940246),(1163,38387453335714659312222246),(1165,9445881516150522192041),(1166,15503794326),(1167,140204444229815),(1168,13208364209916567216201),(1169,1711436584387829820),(1170,3088753),(1171,3383679),(1172,3137913),(1173,4686017992406457630776),(1174,123155503849561),(1175,16712007849),(1176,3416405),(1177,1693485414709403736),(1178,9187559539075186090152),(1179,210564597612600),(1180,14094393462681389940863),(1181,8892344070555909496992),(1182,37783396384898949728108568),(1183,36573400640615597048528916),(1184,227061969969262),(1185,9371810783939551117471),(1186,106115624263830),(1187,140200686084250),(1188,136904768757953),(1189,3416445),(1190,3121529),(1191,4612231004565740683320),(1192,139104395894977),(1193,1153061708514517182),(1195,120960574922947),(1196,136901949841558),(1197,6973432276343333781560),(1198,139100973129882),(1199,1148547110213738655),(1200,25301082174),(1201,127006210973865),(1202,9371810782839838269593),(1203,1144019871287656622),(1204,16711753897),(1205,36574175444388093037453337),(1206,7084306385671010312231),(1207,3449209),(1208,120960574922953),(1209,1153061705292931256),(1210,136905372541121),(1211,1878069771338784859),(1212,1153060609002537121),(1213,17181909185),(1214,115465402853035462605004832),(1215,17181909175),(1216,2089050),(1217,113262516822174),(1218,140754200436905),(1219,140754603090103),(1221,1148521271623344282),(1222,869297544769233046),(1223,140200686051478),(1224,139104396091548),(1225,9372067491317267488921),(1226,210015244574799),(1227,9408924951217490428057),(1228,9371765728147974070329),(1229,16712007863),(1230,127006546518185),(1231,72544183289037725239320636),(1232,8892199942722308874400),(1233,106115422945444),(1235,1139515171880108180),(1236,9445818439364976648352),(1237,9445818439365110866080),(1238,210015244263479),(1239,111225640025578960065405001),(1240,4686036005156035461182),(1242,17181909145),(1243,4686017990757257322551),(1244,1040437629345521833),(1246,4868347825001402462579232026386534),(1247,572023680109576254),(1248,1139543212782526677),(1249,8892344074403931758745),(1250,1693419986250899511),(1251,139101174431892),(1252,9335011877982114857112),(1253,9445602263833278406807),(1254,693273021061321334668216442900),(1255,139100570230932),(1256,594269556538388465365521072288),(1258,132506655137993),(1259,131954818482281),(1261,113261980008599),(1262,869299193969500329),(1264,70126220802705891154796680),(1265,9445602261634255159357),(1266,1139543212782493909),(1267,140204713058517),(1269,32342123319906909152313362),(1270,11437274092115052650534),(1272,103365704179860),(1273,38386973855494325548884027),(1274,139102986403949),(1276,77380587588807590004719776),(1277,111225344864161882050404425),(1278,17181909161),(1279,69824491774007),(1280,7140002461225744641751078660669505),(1281,140754200354985),(1282,25637150847),(1283,210015244656747),(1284,111225344864161882050142249),(1286,732894659248564768110910160904),(1287,140754200109225),(1288,1044949476249723016),(1289,1121499123834806441),(1290,3121499),(1292,3449191),(1293,76776087826061568215875768),(1294,7464421968192137669240746486276137),(1296,12987016787981905862729),(1297,13208364209916567019561),(1298,12986944727638618939417),(1299,1144028117692047546),(1300,1121528264114380952),(1301,544997683829112905),(1302,1693419987324903509),(1303,74961259993875254596665493),(1304,13208377722364784074822),(1307,1589876234061324380),(1308,4612122918174683791392),(1309,25569517678),(1310,4686036005156035502171),(1311,572025879535517756),(1312,115758447536633894559694889),(1313,475419754582204825652270268475),(1314,16712081577),(1318,36573843380489414056230980),(1319,210564597743672),(1321,209465086115896),(1325,25301082222),(1326,572023680512360536),(1327,58337681405927365620785305),(1328,16712081601),(1329,140204444229816),(1330,17114448046),(1333,11437445232199628939305),(1335,1153061708514156719),(1336,140204444623079),(1337,2089134),(1338,633898146676441619514552549552),(1339,123708011634841),(1340,1148554810352263352),(1341,9371999958215322099796),(1342,140204444623080),(1344,616564567758158603161569534101),(1345,72846488535426225875116201),(1346,139103322218668),(1347,139103053717676),(1348,46527523607457323878092432146369265684),(1349,1891580569482625053),(1351,8855482113652927545480),(1352,11585127268431583174682),(1353,1040435979876753577),(1354,83569393803297),(1355,37783101322573159686701104),(1356,72846562326919315621159088),(1357,846779545894019226),(1358,15238154651146542121142),(1359,1058450378654703779),(1360,210015244607591),(1361,1148557009912422620),(1362,918837139931873428),(1364,123156108116120),(1366,8560226109437798326425),(1367,1711436585126076507),(1369,855787295844130979),(1371,96718677692073663307112473),(1372,15503892629),(1373,918837690426007708),(1374,12987232960764019671120),(1375,1067481766225600674),(1376,1058450378654703789),(1377,132507057873052),(1378,1058458075168858268),(1379,132507192090782),(1380,12617998495),(1382,633893309792395881202069209262),(1383,227057674887275),(1384,1139522868662984858),(1385,176479737151544),(1386,4612231013361833705528),(1387,1044962121103253700),(1389,9445818464106941374640),(1390,1139543212648046780),(1391,202868419051582),(1392,1860092211704021119),(1393,959376684007751828),(1395,1053939631262097570),(1398,12617973923),(1400,7859249834636969795720),(1401,7859249836836194402440),(1402,1117015866313211993),(1403,210015244214327),(1404,1720480623255535743),(1405,1040448624864493737),(1407,74960485185578815330648212),(1408,13355951675504417628234),(1409,140754603008190),(1410,1144019870682701883),(1411,7464521014883285708631071437627416),(1412,14130750949348447100983),(1413,89464975092337560468619289),(1414,67707225415796216883257401),(1416,819747501359702073),(1417,117110941876381),(1418,2292152470063406320357208804802588),(1419,96718677547955176495046704),(1420,309519166034519324155938824265),(1423,9150593986731625611357),(1426,210018935758907),(1427,105565599555647),(1428,32039412254177979615526942),(1431,96717644530288698296041501),(1432,1153060608600088769),(1433,140754200355017),(1435,140754199961753),(1436,8781690621113876734121),(1437,38386272807148185243189276),(1438,210019204194369),(1440,871582331471126739795877470232),(1441,72544035579941407848890453),(1442,3858478138927570456902195939769119543335813141),(1445,1148557009912447166),(1446,96718234970215894344867865),(1447,104465954168985),(1448,106115624263833),(1449,572023680512360504),(1451,109962438058089),(1452,14295867540),(1455,14094393462681389973631),(1456,14094456515277746602170),(1457,100066833408057),(1458,8855473106448706035808),(1459,14093884491596361588791),(1460,1139540463198109889),(1461,15705137349),(1462,2292152473388247490218667104722969),(1463,152287595315230),(1464,210022828949631),(1465,8855491103255029473344),(1466,131957099847791),(1468,1693419986855043128),(1469,115465402853035462873514063),(1471,14698266782),(1472,127007083389081),(1473,76775607953990680858509482),(1474,113262651236535),(1475,105565600006207),(1476,27918327870),(1477,117110270623897),(1478,9298280532616427020424),(1479,83571004612693),(1480,4132561623149539852316),(1481,77380144848956864553558189),(1482,58035302214913489686462552),(1483,995396683255980168),(1484,9187437927589716631688),(1486,96718677764131257546375213),(1487,63478344985927296229721283263839297564),(1488,986394981894971547),(1489,1693419986854805529),(1490,314474552489432264189546004505),(1491,1794222),(1492,1139539913106489500),(1493,855785096552505507),(1494,117110941900953),(1495,112162736734356),(1496,75263897313181178877247641),(1497,123153691680859),(1498,9371900854832250650687),(1500,72544109475046431921832072),(1501,210015244263483),(1502,2892123),(1504,131956831412335),(1505,14295400541),(1506,15385147557460872699928),(1507,136905372541112),(1508,1400688209763508283),(1509,12544200351321898524740),(1510,111225344864159682557222981),(1511,2892097),(1513,13624737989),(1514,9335137998564702724284),(1515,50516667710399487297460786918454509576),(1516,106664910143639),(1517,140754468872412),(1518,72544183289001988225597532),(1519,1711436584387567645),(1520,1035929081647267990),(1521,792320013149539043741066928153),(1523,123707877286046),(1525,139103322153108),(1526,77379554481075716596367509),(1527,1720444884227645487),(1528,103366442426531),(1529,15100919966),(1530,1843374),(1532,111225640025578958186094633),(1533,96718234826099057001693231),(1534,77380144655275690619691168),(1535,96718234970215894479085593),(1536,6715177852163500687419),(1537,5192891128091365998975964708921504),(1538,136904298733751),(1542,1558296054712672282),(1543,102763159216209064656003092),(1544,8892344074404200194208),(1545,126457260581014),(1550,100065961246871),(1551,140204444229785),(1552,106115422781593),(1553,136901949841574),(1554,1148521271623344298),(1555,77379554481075716596400280),(1556,8744810636617775857818),(1557,22972025817643301749407765),(1558,16980213949),(1559,138554371817629),(1560,117110606332057),(1561,1148524020133912745),(1563,14020088505352482988091),(1564,4612172457770786398258),(1565,136902688047273),(1566,1720514711337615487),(1567,140754199847065),(1568,9482747973353522536584),(1569,16711950529),(1571,71939609532131683140452521),(1572,309514329630070912962005499929),(1573,12544200351321898524692),(1574,210015244214303),(1575,106115624296618),(1577,25300713522),(1578,1711436585461522509),(1579,124828527693225132561227858),(1581,1720444884228071486),(1582,1148547110146531482),(1583,9372022455321329320094),(1584,9445818463005819003055),(1585,111225344864155832655814697),(1586,136905372786913),(1587,12544348970109601751060),(1588,1144051210724892884),(1589,1711436583985127484),(1590,139100771614868),(1591,76773873942032803559751850),(1594,106115422937241),(1595,72846488539946320928448670),(1597,1720444883825385534),(1598,104465954168991),(1599,140204713017569),(1600,1121499672852316308),(1601,136901815623828),(1603,9408902456310104449197),(1604,4612231011163079114812),(1605,139101174423700),(1607,15906439365),(1608,279803768207655981692475416604),(1609,981901827359596693),(1610,4132561623149070090268),(1613,116556621914203),(1614,106115422855337),(1615,1153061708312879279),(1616,1153061707843117231),(1618,140754468823260),(1619,136902687924377),(1621,11437819065053359824918),(1623,15503794329),(1624,106389051204313617334280223),(1625,4612231011163078885432),(1627,16711999657),(1628,13691756731),(1629,1135030266031145053),(1630,954870333856481429),(1631,8486331036854419472534),(1633,139100973129898),(1634,77380144857966264442167465),(1635,9298023806544864845878),(1636,14765695129),(1637,13691846853),(1638,959370087072301209),(1639,8892344063958369771673),(1640,14228750533),(1643,113945944462624711372398674),(1644,109959283810407),(1645,1148557008301629628),(1646,11806407135271785529389),(1647,139104395952321),(1648,126457663258823),(1649,12987408609945915719765),(1650,1693419987928784969),(1651,1711436585125814331),(1652,89464679944441726964629529),(1653,1720444883556614191),(1654,111225787599531549473120301),(1655,93696215424967663082061846),(1656,102763306749625409194270793),(1657,1711436583582310429),(1658,13909408017268712341533),(1659,1062977620265361621),(1660,4686036004055449870391),(1661,38388006945224995862224951),(1662,1711436585126076501),(1664,12544920927262277804052),(1667,954864287280816280),(1668,140204712886465),(1669,1148550411634352315),(1671,855785096552456355),(1672,117110606168217),(1673,139104060407995),(1674,1085496715363328169),(1675,115154796513254352259309609),(1676,140204444549313),(1677,117109331099801),(1679,8892375579808234807432),(1680,12282282137),(1681,1148520721666203814),(1683,954852741670437013),(1684,14020088499305101926459),(1685,14020354227076279738389),(1686,11437553315291949621286),(1687,140200686051494),(1688,1153060607593291963),(1691,140201558532279),(1692,15503384725),(1693,1080990367828877417),(1694,14131286934329758548053),(1695,140754603040961),(1696,140754603040951),(1697,616563659809352239834249511062),(1698,520009945263184042463873379497643377877036),(1700,1148557008972718273),(1701,1139531665695416468),(1703,8376949636931952490051028109639710),(1704,572025878327337019),(1708,1040432681274646678),(1709,1878051078097297463),(1713,126456052408487),(1714,1711436585126027349),(1715,1148521271623278765),(1717,140754468823130),(1718,71939794188730202729169068),(1719,130306960367764),(1720,96722921015237596893479064),(1721,123709890928812),(1722,819742003801809045),(1723,37783101322573159686963280),(1724,17114325175),(1727,130304477339796),(1728,9298154414233064259756),(1729,9298154414233064259749),(1730,136905372737737),(1731,72846562137745039782396073),(1732,130306423758996),(1733,130304745775252),(1734,9445602263834016809135),(1735,76170481055981100928008345),(1736,117108794171545),(1737,8265046674112379166873),(1738,9335137999664885350570),(1739,1148544912062865577),(1740,1085494517682479270),(1741,14765695133),(1742,4021732516828828614684),(1743,15503950037),(1744,126455112474729),(1745,70730646814520908402647144),(1746,14094393464880413196415),(1748,869297544769233062),(1749,74961259993876903864107172),(1751,115465402853035462873514015),(1752,1720444884227727407),(1755,1139547610694721729),(1756,9298167936026592124982),(1757,140204444623049),(1758,864791194214801465),(1759,136902688039081),(1760,1139539911093215405),(1762,84119552073767),(1763,7084387493899240710236),(1764,12765709898993914953754),(1767,572023680713678936),(1768,12987588745134581915721),(1769,1148519072331587750),(1770,1148544910922014895),(1771,123709353722004),(1772,106697001568735231302369365),(1773,1080961229026295973),(1774,72846340826355751168843929),(1775,104465886994601),(1776,869298094726267039),(1777,72846082535912671599263897),(1778,127005875314838),(1779,12349243453),(1780,7527140877967991996564),(1781,127006345191593),(1782,633898146676441610717519790248),(1783,15503794359),(1784,869298094726373530),(1785,13909989077839454355638),(1787,1148518522038804630),(1788,9371954865034578108441),(1789,113262516986039),(1790,900803496478711893),(1791,127006345191599),(1792,12752183449),(1793,1693437030896042069),(1795,15503646889),(1796,17114652855),(1797,981888635099136155),(1799,139102516486297),(1800,114857250887196314448920600),(1801,14295769241),(1802,299609298047922971021548953625),(1803,72846303896839356083912840),(1804,309521583074398219282258567193),(1805,123707340431513),(1806,1720507014756221055),(1807,4021755034826965467164),(1808,123159530414173),(1809,1711471770638966869),(1810,628950013665729859171968057531),(1811,1053968765165568038),(1812,77077802474867196211576995),(1813,77379554359468630448930969),(1814,136901815509155),(1815,128658296529007),(1817,117110941909145),(1818,106115490046116),(1819,7859231815839406907541),(1820,855787295844196519),(1823,72846562344933714600403120),(1824,71938096822548198619160739),(1825,5152326321277028057713864044576872),(1826,1148554810351902895),(1827,13208688504274579947623),(1828,138554573144173),(1829,13872816334623797616744),(1830,38388006895667805627424793),(1831,38884462611879762835003384970858709051),(1832,76776087826070365852401848),(1833,1711473424000327772),(1834,105564391481393),(1835,1135019818925662394),(1836,8634031099576356520025),(1837,123153423212629),(1838,102815746965567),(1839,1711499815500619836),(1840,8264898016285704233000),(1843,869295344672063636),(1844,136904634491033),(1845,13208377722364716572713),(1846,986394983572717723),(1847,8892344074403931758751),(1849,100616656683156),(1850,103365435662484),(1851,631420149132809441467375648930),(1852,1153054011597381808),(1853,1693479915003781176),(1854,117111008805013),(1855,120960574832802),(1856,136905372475575),(1857,106663500767381),(1859,616563962852490908181422473368),(1860,1148554809680781487),(1861,1711491017931202620),(1862,13909853954454651879549),(1863,112163139387540),(1864,7261696920056801952941164018335840),(1865,76776087826061567611822249),(1866,126457259958377),(1868,96720264238191180576677943),(1869,8707921659766834151599),(1870,1144028117624897718),(1871,227057674444855),(1873,100065759666233),(1874,14832402589),(1875,1693419987324641335),(1876,106115490046100),(1877,873787398487720084),(1878,116561655308377),(1880,76776087826070365852401847),(1881,76776087826061567611830441),(1883,120409476817083),(1884,1008922878186299481),(1885,309508586679025420711510655004),(1886,8855473106448303333472),(1887,14094366441083625750655),(1889,102263104725047),(1890,210019204644991),(1891,8892344063958369992840),(1892,207273647194239),(1893,207270425575551),(1894,1117015867118518361),(1895,210019607330943),(1896,207270828261503),(1897,1085480772847411358),(1898,210018935758913),(1899,210019607298175),(1900,8634112124237474758712),(1901,105561236906039),(1902,905332939461943454),(1903,11585393047884370771994),(1904,8892402623947866644649),(1905,105565331071033),(1906,13208377724013984014377),(1907,633893008114343299756062015646),(1908,1693459025222377560),(1910,129205636882583),(1911,129205905408183),(1912,129206912041109),(1913,7859231816388424515733),(1914,129207381958850),(1916,7822284278442500808763),(1917,129205636620437),(1919,207270828228735),(1920,1121523315103826073),(1921,633893007081312119729128022171),(1922,4686017978659609444407),(1923,103366375317668),(1924,14094393462680987287679),(1925,12544781314024360525844),(1926,9298167936026860560442),(1927,106663500800151),(1928,53174231578040400452942991209448595562),(1930,855784545655660693),(1931,1139547610426384585),(1932,1445725306756800571),(1934,140203236532417),(1936,9372062987717371166783),(1937,123159530381401),(1938,8486367065097252626491),(1939,136355549610089),(1940,995415928467865787),(1942,7822239208911122407465),(1943,72844901930781155238682784),(1945,70730646787499310638424168),(1946,116561655562329),(1947,1148548762366976169),(1948,136355549347945),(1949,7379562404181669642273),(1950,77380144655277889911382176),(1951,8892344059559786389657),(1952,111225344864161332294328365),(1953,8265096208206829166646),(1954,1053937981793280162),(1955,554661217752677401063823573080),(1956,8265096218101628436561),(1957,8633923006041897058458),(1958,105564391546937),(1959,210015244263455),(1960,106389051208812818109833241),(1961,14094393464882962882622),(1962,14093884491596093202487),(1964,130306893586637),(1965,140204444573889),(1966,7464521016093097188125774514569320),(1967,1067480119575584937),(1969,756688308402659385),(1970,927847638459932822),(1974,7084306412612870471737),(1975,114856439230457069416792156),(1978,7822320312739561152576),(1979,102816686645417),(1981,873802793664045225),(1982,873804443334140073),(1983,8892344059559786422441),(1984,8892344065607301841065),(1986,136904701190297),(1987,207266465587303),(1989,869295893689606280),(1991,76170591641860053123432536),(1992,9371810764144247578657),(1993,227057674838119),(1995,106663500783765),(1996,106663500783767),(1997,14020534418896909189245),(1998,101167351930943),(1999,11437846116895210397755),(2000,1711473424000327788),(2002,767597786244073872459924201513),(2005,105565599539261),(2006,103366375350441),(2007,77378779596215884910428319),(2008,117111680147625),(2009,72846303896839356083912868),(2010,1693453525650972760),(2011,1693476617408675961),(2012,139653682085999),(2014,878301993499820183),(2015,1121525515268055208),(2016,127005875314841),(2017,13825990823),(2018,873799494055248023),(2019,17114800321),(2020,8486376073401455673506),(2021,139654083764327),(2022,76775645036653102706901160),(2024,139104932864183),(2025,130304745865389),(2028,130303403532450),(2029,136904768299161),(2030,116558635663509),(2031,117110673465529),(2032,119859720970423),(2033,572007186159853623),(2035,83569393999957),(2036,16712007833),(2037,139104932921569),(2038,1720444883556638767),(2039,77380144857966264442282185),(2040,9408681751889541669027),(2041,140204444623017),(2042,9445881516151394648251),(2045,1630433364618862634),(2046,103366375219353),(2047,314470926191611288615056269353),(2049,8892344065607301841080),(2051,136905372475446),(2054,113262651170969),(2056,117111747322004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39aa1c7c38f1369 0xc2c45140bd817a 0xe741eb8b988abf 0x304a2b7c2a30cb6) (w 0x11fc23e803f00ee 0x19160798c1280ef 0x25fa33dcf930f35 0x14fc39e46c98d66)) (q (w 0x2024726884c8e3f 0x1cce455888d0fde 0x2640cd81990d4d 0x27045ea4097812e) (w 0x1a9e13b88f68337 0x3bea06ac0d5139d 0x11f423f8c130712 0x178e2f188dc8eb7))) (q (q (w 0x115c22e86150059 0x1a7c4b946159c7e 0xd7456a475f853a 0x1774772479d85b6) (w 0xe7422783e28f47 0x63c0e9819087c7 0x54c031842c831f 0x842188399031e)) (q (w 0xf8e007829307c6 0x392033c06711b1 0x64411181f71e2a 0xa4c1f1802d02ae) (w 0x11541f040e5801e 0x2e5c0834191876a 0x3aaa083c00f053e 0x11a2045c08b018a)))) (q (q (q (w 0x2c454d40c5854a 0x13ac54384d90dde 0xbdc442867c8163 0x14e02980c48447) (w 0x3160248f99011d 0xed66db89511e4d 0x29a1f0cdcf1131 0x29e26c8ba90142)) (q (w 0x15c7d88367134d 0x2cc447185c31626 0xd9c02789c687c7 0x2a1c0d58dc10226) (w 0x254405383e31c4a 0x35243c28b311b6e 0x51c33940a785ee 0x22b43fc88131056))) (q (q (w 0x1f5a089c8bf10d2 0x9bc0898f090b62 0x3a3c64589c7025e 0x38cc7d88af50e7a) (w 0xed43c28db712a2 0x13ac6a480a70a7e 0x3332089c2f70cfa 0x323c24143678536)) (q (w 0x44c33688e300ae 0x27ec40041139662 0x2ae424043b5943a 0xf8e2bc81170aa6) (w 0x224440287811d21 0xce4002442d911a 0x92c16280c70072 0x8944ac40c79e96))))) (q (q (q (q (w 0x320c41a83351316 0x3aa112c2cf05aa 0xce40f544318192 0x14fc024444f804e) (w 0x13d2024c5d70a7a 0x6bc16485a90822 0x1f02234c50f066e 0x1c7c24045b19996)) (q (w 0x143c3ad85b10836 0x162a2d8ce490a0a 0x19ce32c8655054e 0x3f123adc69d12a5) (w 0x5923c0c0731f7a 0x14f43c941238246 0x2a628b80a90a7e 0x9a23c2c3f70b51))) (q (q (w 0x3ec23c9c4391f86 0x2dfa3e0c47d09ae 0xbac1be8115051a 0x3a4c3e080a50c8a) (w 0x38e40b2428d8e86 0x3cc3c042eb8256 0x7c446e437d8912 0x1b0459946459e9e)) (q (w 0x8e405e42a98552 0x214440b884d0ffe 0x5d479940bd909e 0x16142ae88a3008e) (w 0x141478b86a91fd6 0x6c22c2c8a11fa2 0x6644764743819a 0x166c11f83eb07ce)))) (q (q (q (w 0x6663c586e70b32 0x1baa3c0c0471141 0x237c3eb886f08ce 0x139445188350472) (w 0x5d401e887f019a 0x3f4440f85050d52 0x2fb420a846282eb 0x1e041b58174882b)) (q (w 0x228435485850e86 0xbec11d864282eb 0x119c557835d0816 0x10425880ff04e6) (w 0x2f3c5ff435d8086 0x21943bd864286d7 0x217411c84b108ce 0xc1462484a888c7))) (q (q (w 0x3fea231c46304e6 0x1a543678677033a 0x10440588a30dca 0x318c4d683910726) (w 0x1e84493847108e6 0xb4416987650f1a 0x1dd43bc8773059e 0x119c4328b6d0eee)) (q (w 0x185c27283050962 0x13942d6842c833b 0x22444028563111e 0x11bc634442d911a) (w 0x25a432f846f0282 0x11bc32f81408b0b 0x190c2bf8fe88c87 0x252c71181a48d53)))))) (q (q (q (q (q (w 0x26b467d87d500f6 0x130c530884b172a 0x1aa440f87ed091e 0x11bc055887f1146) (w 0x222c4b485850c86 0x148407f8bc48b0b 0x21745108b908c87 0x128c20080b90d53)) (q (w 0x1dec3b584670942 0x199c33181c90fb6 0x1f544a585b30b22 0x45c72947438986) (w 0x1d0c43f477988de 0x130c3ea894b0ef2 0x1d0c76b88a28e87 0x3b123a1c5851116))) (q (q (w 0x1de623788a3022e 0x1f6c3bd8c691ba1 0x222c261885d0ef2 0x1de623780ab0b0a) (w 0x1e2e2728a3b0b65 0x35123e0c4c31a79 0x217440f848b1bb2 0x197c33386630392)) (q (w 0x3b0a409c8a30986 0x288404a881911c2 0x1f343b4877b0946 0xc0c44e88130f86) (w 0xa7463487c10d0a 0x228c233846f0986 0x1de443f87430b0a 0x72433347439116)))) (q (q (q (w 0xe8c37985b90f9a 0x1d543be83ef0942 0x265423888dd0722 0x217444c848b19e2) (w 0x1dc40f884670c2e 0x228c3408e2f0b22 0xb1a2dcc88b0986 0x16e45e04755859e)) (q (w 0x1d522dcc8a30d02 0x1f242518667012a 0x16e43b087650ed2 0x1a1457b8303106a) (w 0x222c45184670986 0x2e40e486a88b73 0x128425184010b22 0x1dec33185b30cce))) (q (q (w 0x1f543ed894b0ed6 0x222c23384c30b72 0x1de443f8743103e 0x2dc04e40b98b0a) (w 0x2814743409d8066 0xaa44bf87c10d82 0x197c2378e070f6e 0x2de05c888b1146)) (q (w 0x100632f81411269 0x2dc2008c3b1685 0x228c23784c30516 0xc7205bc0b91116) (w 0x128425180e10856 0x1da4342868103e2 0x286c42140e1924e 0x92c01f84730916))))) (q (q (q (q (w 0x1f0c33382cf0516 0x130c070831d8ec2 0x119c05c82530cbe 0xc72070c88b1146) (w 0x2e4445865f0986 0x128c15a86e6863b 0xc7449387690d0a 0x228c261846701c2)) (q (w 0x31a405540e19116 0x11bc070887f063b 0x11bc18e40e1816e 0xcc022431d816e) (w 0x11cc2518a25098a 0x1f343b287690ef6 0xce23387c90f86 0x1f543ed877b0c85))) (q (q (w 0x130c47d44018986 0x1bec01944c588ce 0x2dec1a786f118d6 0x3d3c26287750a42) (w 0x130c200868503e2 0x286c5d887e68067 0xcc245848f1d26 0x38418e887f0516)) (q (w 0x2e432f88a31116 0xce05b80b91d02 0x122205bc5ad1631 0x329c540808f10fa) (w 0xa5c32d8c1f00d6 0x221c5d8408f8066 0x1ac14b8b37011e 0x2172047c033183e)))) (q (q (q (w 0x3efc4cf40b99632 0x308a070c84b044a 0xfc739817b1af2 0x31ac3e4876508e6) (w 0x119c44584c3044a 0x196c019850f10fe 0x4844258935052a 0x247c047888b08de)) (q (w 0x36fc070408f8066 0xcc48f850f011e 0x23c34e897e811f 0x894425408f8066) (w 0x3a2453940e18a1e 0x23c704803282f7 0x89603d83b4811f 0x227214bca431139))) (q (q (w 0x1574112431d8172 0x15ec27285b30b9a 0xcc34789b4844b 0x275c03d80b8869f) (w 0x222c019850f10fe 0x14dc7ed861709ca 0x89629b82248173 0x130c4da869f0172)) (q (w 0x2e644586170066 0xcc05c875b1139 0x2a3a05cccaf069e 0x15e459983b70d3a) (w 0x22743d083b4869f 0x1ec4eb85b30f96 0x222c261853709ca 0x2e4008834f14e2))))))) (q (q (q (q (q (q (w 0x2dc42740b98066 0x29ca05bc843042e 0xcc05c869f1942 0xdfc1aa40b9996e) (w 0x1ffa10bcc550942 0x30021a7c7df1106 0x119c44584c300f6 0x20d4047850f10fe)) (q (w 0x212a1aac033038e 0x1a4c18187ed1892 0xd547ad85f510f2 0x222c0e389b5106a) (w 0x1a74047850f10fe 0x212a1aac0331fe6 0x16dc2cd43b5952a 0x641f785db032e))) (q (q (w 0x1d143a587530dda 0x2640cbc37f072a 0x11c425084a3096e 0x1f0c3b2878f0ed2) (w 0x111c41f87c90f96 0x28dc510851f0886 0x143c43f84670986 0x3f1c41a888b0066)) (q (w 0x1e1c40343958066 0x329c4258899103e 0x100410c885e8803 0x1b4410582d7152e) (w 0x1bdc37e86f90dda 0x130c0cb8477008a 0x3f1c05c808f08ce 0x1f2c3c787c90eca)))) (q (q (q (w 0x21fc445846f0da6 0x3fa42ae80330a1e 0x10942158d76832f 0x1140f48b6e8417) (w 0x111c23b8d770c42 0x65c261820b07fa 0x122c7f4855d0416 0x1d941d18395091e)) (q (w 0x12dc3e587a10f92 0x1da425180990136 0x130c23786d30f86 0x21fc41a84671116) (w 0x1f7a04cc0330a1e 0x1f843f2896909fe 0x130c23780990242 0x222c2478835011e))) (q (q (w 0x26601983951f8e 0x1d2402280df08ed 0x26c36886e50dfa 0x1da425084a3096e) (w 0x119c3e487c30eca 0x2642db85b51ca6 0xe54245848f1f8e 0x143c43f84c3106a)) (q (w 0x212a04cc88b0066 0x37e04c80330ebe 0x2a632f80a90295 0x9243c4868f0589) (w 0x217465380a9059e 0xcc3af83550172 0x2a615189b50132 0x197c2458dd91441))))) (q (q (q (q (w 0x21fc15180a90986 0x1fb444580330a1e 0x1fec2a388188153 0xfc1ae84411042) (w 0x1b6c167847308e2 0x28e43b2894b0ed6 0x1ddc3ba877f0ef6 0x119c2618a2501fe)) (q (w 0x2e4047850f10fe 0x222c054848f0066 0x264019875f1096 0xb6c10b8470811f) (w 0x1d944a5876b05ba 0x3fc3bb87751472 0x23c1df80df144a 0x119c26180a9091e))) (q (q (w 0x222c019850f10fe 0x23e2d087ce8067 0xce01983551139 0xcc28289690281) (w 0xcc6c2865f08de 0x2a60d28e528133 0x1b205ccc430065 0x81c670802d070a)) (q (w 0xd04613862508ae 0xb2c00d81d309ee 0x141412187890276 0x59c32c83c30156) (w 0x26d460e8c65130a 0x397206fc6b312fe 0x249c10f8685035e 0x15041678c6b0f86)))) (q (q (q (w 0x9c6ba8fbd049e 0x228c60e80df17ea 0x26d44c280990cbe 0x2e423780ab10fe) (w 0x319428286b312fe 0x140c67040df8066 0x141c03941418912 0x2644bf814101be)) (q (w 0xcc35989b518ca 0x24c44a5832a80e7 0xc6018825681bf 0x1c442f2830d029d) (w 0x1b2c4448ced173a 0x33a4506811d01d2 0x201c72a827d0016 0x2274425885d13ae))) (q (q (w 0x1ec4eb829681d3 0x92c7418140823b 0x16cc167853f0a7a 0x2ac43f84b918d6) (w 0x506019809908de 0x15840a5c2131111 0x2e444c82fb1096 0x8f411d8043113a)) (q (w 0x1da46808cf108e2 0x1f243e187650dd6 0x26442e87ed0926 0x21fc25c84671146) (w 0x197c40f846f0156 0x53e019850500e6 0xb3c14e82a10151 0x53c63585b30282)))))) (q (q (q (q (q (w 0x11bc055887f0972 0x244c7e588da8153 0x14f41258e831132 0x31ac2d982cf0a7e) (w 0x12e4019850500e6 0x21fc06f87830516 0x5220a0c46f0156 0xe440a589951e9e)) (q (w 0x227405c88991096 0x33c423880430082 0x5043e487651a02 0x1f543c184b908ce) (w 0x2ac43f80a901be 0x21743f6849308de 0x228c03980990cbe 0x275a020c0330a0a))) (q (q (w 0x264020855d125e 0x32dc074404180e6 0x21743f680b90722 0x14e4017809908e2) (w 0x1d9425c84670a76 0x1f2c3d087c90e26 0x1ec6b287cf0db6 0x228c03980410a6e)) (q (w 0x11bc79a80330a0a 0x310c08e402f8132 0x1414451807316ea 0x45c41a8537116a) (w 0x104017887f08de 0xfe2017c0330132 0x10629d85391f2e 0xcc03981b1005d)))) (q (q (q (w 0xce437802f8132 0x10e7a789950dd9 0x1a0a039cdbf00b9 0x1f6470e40999f96) (w 0x18c41ba40a991fa 0x2e1480140b986e2 0x37e142845d08ae 0x1dec3d889271b5d)) (q (w 0x1ae44e840e98f76 0xa24170831f06ea 0x72464a41178222 0x5067b18f6c823b) (w 0x52628a8a6f14c9 0x19da0a5c7090139 0x16f421b85a9057e 0xce419b802d0c02))) (q (q (w 0x199c5cf8e1e829f 0x1f5c545851f0cc6 0x3bd20cbc7770f92 0x12d451541a5895e) (w 0x1dbc12081988363 0x331407389088333 0x39e11783731352 0x4064b780e90201)) (q (w 0x11f423f839d1de5 0x22b4287888083a7 0x84e05f82de8417 0x378a10bca7700fd) (w 0x4140334219845e 0x3322029c05301ca 0x3960308067820e 0x3222083c0e31e5d))))) (q (q (q (q (w 0x38ca11dc48d0986 0x90e088893b1216 0xdcc5c28f591cf1 0x11fa12bcfb1045e) (w 0x255c73f4247848e 0x95c1b18d0f052f 0x3ec427086b91822 0x375c17983fe84af)) (q (w 0x141c6ba42f380aa 0xdca17dc91d08fe 0x316a195c22f0532 0x10c416643418606) (w 0x19721aec5f906ab 0x27b458b82b9027a 0x339a15cc23905aa 0xc1415c436380f6))) (q (q (w 0x1ec447387b30e5e 0x39fa15cc7bd0db6 0x1f740e943858fba 0xe4624e89cc83a7) (w 0x113a184c3091699 0x13b4058439581de 0xe8e14282648163 0x33a1fcc2f715b9)) (q (w 0x38044a2837100e2 0x11f465d40cf850a 0x180c64f43fd895e 0x4ea200c6a314e6) (w 0xb84127824b0532 0xc6618c8cea8863 0x17d434b814f0d25 0x110602a8e74829f)))) (q (q (q (w 0x3ff44c580eb04cd 0x3802223c289066a 0x2b4c55b444f9af2 0x3ff455d446f8936) (w 0x11ac3804477985a 0x11ae246893f181e 0x1bb438681ef04b5 0xd401841ef8dfe)) (q (w 0x11405f8b2e8063 0xd60f786f70062 0x11654584050dc1 0x2fe1348d07197d) (w 0x22820f7c5db0419 0x2654322420d8066 0x101629e8fc884b7 0x1ca245c0470419))) (q (q (w 0x3efc03d40738d92 0x19ec7df889a891f 0x1cc403848f1412 0x266c7e5889d0aba) (w 0x228c42588990d92 0x172039c48b180a 0x1cc632828b0f4e 0x3f8472840738916)) (q (w 0x1cc32f828b0f56 0x228c25a878a891f 0xb0475544939116 0x14f477885d6896f) (w 0x197c1458a1b0916 0x1f5461e44c580e6 0x21fc451807b12ee 0x1cc24784c51116)))))))) (q (q (q (q (q (q (q (w 0x13de29e8eec898b 0x12d427b807b17b9 0x1cc43f88a31116 0x1314148898d091e) (w 0x1ce2628253200e 0x12a444c8563100d 0x1ce03987808523 0x308c09483551565)) (q (w 0xa094c073066a 0x2acc6a180c901de 0x14ec094826d1bee 0x2562094c073066a) (w 0x11f21aac073066a 0x4a41aa8bd90712 0x14dc0da43558916 0x3ac13681fb02ca))) (q (q (w 0xcd4612898b0196 0x59429b81ea891f 0x256407582cd03f6 0x112c24780d71846) (w 0xd5403983350a0a 0x359c01641658252 0x19d421d839505de 0x59434a8b4b150e)) (q (w 0xcd424583550252 0x13dc133412980e6 0x1cc19a8129052a 0x6c0648e7682cb) (w 0x99c0b281eb01d6 0x4a414a8a131fe2 0x21c2039c073066a 0x1cc32d85810af6)))) (q (q (q (w 0x3ca2075cdbf052a 0x1cc0b18b7f0662 0x196c2a9847d0916 0xbaa094c0730916) (w 0x286c18f8da905ca 0x15fc00f85cb19ee 0x4a43d3865b1186 0x1cc01e848b0a1e)) (q (w 0x2dfa075c28b01d6 0x14f429f8e6d0dbe 0x1ce039816301d6 0x32e4208840f0905) (w 0x317a075c5a70596 0x362465c41298c0a 0x32020b1c2cb0b52 0x4a40b181ab057e))) (q (q (w 0x3bc475580f101d6 0x3ae29e80730a7e 0x3ac1708ef10a25 0x1a5433a40eb8a7a) (w 0x2d6428184f482c7 0xe46db842108fe 0x14fc29e8e6d0012 0x1044241416581d6)) (q (w 0x820f5c3f7070e 0x7ac2d48d891b16 0x2407681290582 0x14f429f8e6d0072) (w 0x59403980eb0586 0xfc46c485a8852b 0xa5402c850509ea 0x4a423f80091cda))))) (q (q (q (q (w 0xe403980ed02ca 0x3ac161853f0a7a 0x13ac02c8784852b 0x11fc14a816311c6) (w 0xe400481650252 0x3b429e853f1cda 0x3ae03980eb0586 0xb2407584f30041)) (q (w 0x16a20b1c0eb08fe 0x58c0b2c41f0822 0xe4166416388fe 0x3ac29f81630a7a) (w 0xe45ac802082c7 0x14fc29e81ab0012 0x3bc45ac429582c6 0xb1c06b80210a7a))) (q (q (w 0x3ac0b181ab052a 0x18fc0e9807c81af 0x1cc29e853701ae 0x35e29f81630356) (w 0x2b020b1c41f1eb1 0xe214ac0eb05d2 0x845ac85a50a7a 0x14fc06b80eb052a)) (q (w 0x14f400485a4852b 0x35c075853f052a 0x2114258884881af 0xa56460832e81d7) (w 0x35e02380d70419 0x156a15fc9770fa9 0x29e431e843902fa 0x39147fa80fb1bda)))) (q (q (q (w 0x3ee2b985fb0d3a 0x147c29084491e75 0xb0655c8ae282fb 0x32dc2458f011451) (w 0x122c78082c101f6 0x25da07dccb700e6 0x36943ea82c380f6 0x1cc31388a301ae)) (q (w 0xb2602380fb1142 0x16b41868adf1411 0x22444248805041e 0xf8c32a420f911e) (w 0x2ccc10782c910fe 0x228c31384e50d82 0x32dc06b881f01f6 0x3ee02388a100e6))) (q (q (w 0x3ec170829d0825 0x14ac02e40fb8916 0x319465b8f010022 0x228207dc0fb0916) (w 0x2434735420f8926 0x25a402e42c98bbe 0x83a175c45305cb 0x38b4063420f81ae)) (q (w 0x324a063c2a101ae 0xd6418182cd01de 0x9cc07f80c7059e 0x3d742cd8b07032a) (w 0x24bc4258ae30aba 0x1cc40f89690bfe 0x228410784e500f6 0x291406b808710fe)))))) (q (q (q (q (q (w 0x122c32980fb05d6 0x1b6c3e5878f0f42 0x21fc03d8aaf0f9e 0x228452280d7010e) (w 0xbac155848b0ca6 0xbac445848b0ca6 0x298c10740c78916 0x21c43f80c7054e)) (q (w 0x122c32982eb148a 0x3adc79440c781ae 0x65607d807300fa 0xb8c0d184210589) (w 0x654461850d174e 0x83c43f8bad01ae 0x2a451141958ebe 0x228c2ae88071132))) (q (q (w 0x207c0ca85051292 0x139406380fb00e6 0x2284017886f01ae 0x1cc7e64047808e) (w 0x3ec063804701ae 0x1cc2828fcc8153 0x11c06380fb01ae 0x1cc2168848832b)) (q (w 0x22620d1c0fb01ae 0x226c44e88070592 0x2a4287887f0346 0x31c07d8073103e) (w 0x1e040ca804701ae 0x153a054ca61008f 0x11fc50c8245074a 0x12bc3eb82a30fa6)))) (q (q (q (w 0x26c4341865b0786 0x2264186855d028e 0x212c7dc8da3100e 0x228c03d848b0152) (w 0x11c06681c71142 0x35c039881f018e 0x4947a2404781f6 0x2a67e3884a80e7)) (q (w 0x21fc53582c30e45 0x31e02388350a1e 0x35e2c58d191095 0x31c06b8a611095) (w 0x1ec33540c782d6 0x29ac16a87231296 0x1d403e84af0152 0x2a6023883504a6))) (q (q (w 0x31c05485330fd5 0xdb2054c16b0a0a 0x5ac06680c78d2a 0x2b8a054c0a91142) (w 0x2a4024c0490e3e 0x160440340a984a6 0x27ec44e40d794fa 0x20d461b87cb0f42)) (q (w 0x158444e40fb808e 0x22842728e4901f6 0x212c44588a1096a 0x35c282850f10fe) (w 0x11f4323807c81f7 0x194c063412588fe 0x19ca063c0d701f6 0x31e06b80c70d3e))))) (q (q (q (q (w 0x2c042cd80970575 0x1f2c3e1878f0e5a 0x210c18282d5186e 0x12d42d689fd0d3e) (w 0x216c43186531142 0x1394063880110c2 0x21fc282823901ae 0x2a402388350a1e)) (q (w 0x20d204bc2530092 0x33445080470e2a 0x5cc07c81be8153 0x17bc36b877b02e2) (w 0x245c39387290be2 0x15a40a386a70016 0x212442187ff0932 0x20d418982390152))) (q (q (w 0x12bc7088617008e 0x2e244a5825300fa 0x33402388350626 0x21e2054c8a30a66) (w 0x2a612980a90a66 0x252c25780471ca5 0x94c1898b89024a 0x20d40ba85051146)) (q (w 0x19646c28c65008e 0x3a6442540c78d66 0x5d428288a30e6e 0x11c41a828b103e) (w 0x3f2c78c40d7913a 0x201c10a889906ae 0x20d444e82d50616 0x35c3d3884b008e)))) (q (q (q (w 0x35e0ba85051146 0x360c0ec856f0909 0x1fb45c583b900aa 0x201c138827d103e) (w 0x197c02380d71096 0x176172805d02ea 0x17436480c7103d 0x174019817480bb)) (q (w 0x207c04b80a88067 0x207a02ec0330516 0x196434e80330152 0xcc72740a980ba) (w 0x22847df8047106a 0x228c00a8033171a 0x2a44518047164e 0x33402e86590d3a))) (q (q (w 0x12bc382807680bb 0x20d45f18ba50e76 0x1de07f827d008e 0x1a74441897f103d) (w 0x126403b88a30416 0x20243f7885f04fa 0x2e3402e884d111a 0x540198047106a)) (q (w 0xbc43780cd1142 0x196202ec0cd1142 0x1741c640778d2a 0xcc44540a98516) (w 0x35e1c78532818f 0x3e601986531d65 0xcc0668a1b00b9 0x36ec538805c81f7))))))) (q (q (q (q (q (q (w 0x5ae31388a0824b 0x3e147804171819a 0x14842588f4882e7 0x5c451441758a4a) (w 0x1b0432a417181a2 0x3be443541958066 0xbc0198047106a 0x345c38a41a39142)) (q (w 0x11c41a87f3069e 0x12d443c881f0066 0x2da0dfc8a1018e 0x14dc42880c709ca) (w 0x654287887f037e 0x3fa40b581711142 0xdf205bc99b125e 0x89442841c78aa2))) (q (q (w 0x15ec0b58171037e 0x143c43f84b5016e 0x21ba0dfc8a1018e 0xbc01981bf0ab2) (w 0x2dc2bd80151142 0x12d46e340b782e2 0x228c02380c710fe 0x20d474f87c2837f)) (q (w 0x168a0ecc81f008e 0x394c2578f9b008e 0x2dc45181bf03b2 0x5c402388a10066) (w 0x5ac0198eb1016f 0xb0205bc0b702f6 0x3340b98a2912fe 0x112401d416b816e)))) (q (q (q (w 0x369201dc9d710ba 0xec3cd8927086a 0x3340b98a29018e 0x5ac34a88a30ca6) (w 0x21ba0b5c537016e 0x12c43f441718756 0x1dec0ba817d01fe 0x212c45188df0fb6)) (q (w 0x280c7038695103e 0x4840198047106a 0x334514816b018e 0x2dc29b803d10fe) (w 0x1a243e8803a837f 0x1a5442588a30616 0x3340638047106a 0x31c33f81708077))) (q (q (w 0x1fa45b6885882e3 0x20d40ce87ec83b3 0x217401e887f008e 0xb3c42588f103b2) (w 0x2c0c1d0881f0606 0xec0b888a302f6 0x14dc01e887f037e 0x31c0198a290242)) (q (w 0xee0b580b7019a 0x217443f84b11441 0x200a0b8c03d10de 0x5ee42288591ffe) (w 0x5c20dfc4b119c5 0x237c3ed877b0a6e 0x1edc34a881f1146 0x5ac01d89b501a2))))) (q (q (q (q (w 0x2dc0638047106a 0xee05b80cd113a 0x18b2068c17b10e9 0x3442588b4102fa) (w 0x20d434087db0ef6 0x21fc0908033008e 0x14dc27240d1818e 0xee05b80cd0076)) (q (w 0x2ac43f8fe310dd 0x3ec360881f01ae 0xa8c01d89b51326 0x11c41a88a30066) (w 0x35e0238992816f 0x3ee15180331d65 0x5ae61f85491991 0x22740b581bf10dd))) (q (q (w 0x1f6c3bd80fb019a 0x329c43f80d715f2 0xec06380b71cd2 0x324205bc0471146) (w 0x1a544da40d781fa 0x5ee05b820d01f7 0x30c41268d830909 0xcc2ac804707ae)) (q (w 0x6fe02a82a30cb6 0x7661288e570d69 0x1a540df80150306 0x156432d80550cb2) (w 0x11c15180b702f6 0x1c7c0ec40b78066 0x5f444e41d9808e 0x1cf42eb417d8ef6)))) (q (q (q (w 0x196c2c581350417 0x76634e803b03b2 0x1260ec828b0091 0x76601d82a100b9) (w 0x1b040ec80f900b9 0x12601d80330092 0x1954150805d0b15 0x126024803b0cb2)) (q (w 0x14fc7df873d15c5 0x2dc01d80490ca6 0xd6c28e88068093 0x1a5445183d5137a) (w 0x21e401d803308ea 0x8e405b804912d2 0x7660238835103e 0x83e0238d811901))) (q (q (w 0x35bc28780a50329 0x12040ec820f0896 0xe14019853d1de2 0x3efa052c0490a7e) (w 0x1240cac9690076 0x2be4520834e83b3 0x21e4063887f0e66 0x228441a881f0472)) (q (w 0x11c1ea80331146 0x23dc38a87fe841f 0x11c57c42158472 0x1c9410a8f6e844b) (w 0x14f40d282250fae 0x228c1ea8b891296 0x29406681251142 0x20d40ec881f10f2)))))) (q (q (q (q (q (w 0x25a405b803b008e 0x5f43ed40498092 0x228c090804716be 0x1b740ba40a5818e) (w 0x1fa443a830b01fe 0x29409084b101d6 0xcc02388351146 0x296055887f018e)) (q (w 0x3ae2578aa31975 0x3d243e6877b1ea1 0x21143f4887510b2 0x1a54450802f1ca6) (w 0xcc05280eb1a82 0x12405580b7018e 0x3ae0ca80470076 0x1fa416a80ff1471))) (q (q (w 0x228465d802f108a 0x65409080eb019a 0x2ac05b80c70066 0x11c41a803b0092) (w 0x68c017871881d7 0x12443741759142 0x6563928f9e82fb 0x11c41a8463018d)) (q (w 0x3ac3f6817d103e 0x2dc02480ab10fe 0x228a0bec84b0076 0x20d440f869513fe) (w 0x14820d1c467008e 0x20d40ca8777076a 0x65606384b1008e 0x1fbc792836b1449)))) (q (q (q (w 0x6544268809114e 0x31c2588047106a 0x2ac0ba887f019a 0x3ac0ba81a3141e) (w 0x2ac43f817d016e 0x31c7f3803b0092 0x126024886f016e 0x33427282911445)) (q (w 0x1c5405e40b78cbe 0x228410784b5024a 0x1c9c4a588fd016e 0xec06388f70e46) (w 0x207c11c849f0092 0x2e1c43c8047106a 0x2de4b48807008e 0x308c51380f10a31))) (q (q (w 0x28642a5813d1226 0x11c4518b5f0fae 0x139424f803b0066 0x23c33440eb8092) (w 0x228472484b501c2 0x15742bf80eb0d2a 0x2dc4b4897f1336 0x23e02480c70066)) (q (w 0x179c48b8ce712d9 0x1cdc5c48f111296 0xa2c40f83d50472 0x228450d807b04de) (w 0x143c01e88a312d2 0x1240198047106a 0x2dc047887e816f 0x432047c03b1132))))) (q (q (q (q (w 0x2de047803b019a 0xec066890701d5 0x21fc05b8695011e 0x228c4de8049007a) (w 0xcc02380b70d2a 0x219205bc0cd0076 0x1dcc3ef8801095e 0x26f410f814700fa)) (q (w 0x390c48b80bd01a2 0x31c01988a307aa 0xec066890709ca 0x21e4024803d011e) (w 0x20d405b881f0472 0x67440640d1808e 0x20d440187df1002 0xf443f80cd008e))) (q (q (w 0x51c48040e18242 0x334272830501c2 0x38602388350472 0x213c3ff860f10a1) (w 0x226404b80e1108e 0x207c43c823901a2 0x33401e8907016e 0xec0638047106a)) (q (w 0x207a01ec08f0092 0xec0544097812e 0x241c0818097011e 0x11c0178049011e) (w 0x226401e88a10076 0xec44c40978076 0x51c55b87de8153 0x8e448b80bd0e6e)))) (q (q (q (w 0x25fc137881f07aa 0x228c36080a90cb2 0x11c41a84e5012e 0x12401d80c70066) (w 0xec02e803d1142 0x25e522803d811e 0x2282052c0f90149 0xa84052802f00ee)) (q (w 0xf404b803b011e 0x157418e407790de 0x194c32d88a10b62 0x21c43f80a500ee) (w 0xf4150809709ca 0x12401d80c7011e 0x540b582aa807b 0xce01e80330ab2))) (q (q (w 0x39240178b1910b1 0xf2017c4e51142 0x1dec0b8407781f6 0x1dc45186870fb6) (w 0x139402388351096 0xec055887f005e 0x227406380490066 0xbe01e8fe90aba)) (q (w 0x6fa019c17b0079 0xf40178033071e 0x2f1c433805c805f 0xec01e82a3005e) (w 0xaa2019cfc7005f 0xbc3308b330d56 0xbc4ba889c8077 0x51c13b8916807b))))))))) (q (q (q (q (q (q (q (q (w 0x25a401e88070bba 0x8e40178e130fda 0x11c41a881f0626 0x25d401d88991146) (w 0x3efc713403d805e 0x196c2ae8c23027a 0x11e0178969053a 0x2bcc5788e371d05)) (q (w 0xecc21985130912 0x444bd8b8506ca 0x11c4b4802f1c26 0xcc451803b007a) (w 0xce017885d12ea 0xee01787630419 0x12ac44e40338066 0x11e530802e807b))) (q (q (w 0xf2024c763005d 0xcc1df807d095e 0x1d42a180470076 0x21fc25a803c80bb) (w 0xefc445805d051a 0x11c62188a10066 0x150c03a88a30092 0x196c2c5802f0076)) (q (w 0xbc14e8033077e 0xa745318543008e 0x242c1b3403d805e 0x31045ac80150306) (w 0x25ec32d87ed00aa 0xa7401983bf007a 0xce017803b1886 0x5cc65b8435038d)))) (q (q (q (w 0xbc01d829d0cb6 0x1052017c0331132 0x9b2019c02f0d7a 0x17e201dc12b1bf6) (w 0x99c13681fb1fbe 0x3aac051802d0662 0x32e46c1403b8076 0x106c2208d1b1c1e)) (q (w 0x2f64156403d91a2 0xe2409381391f32 0xbc240824b049e 0x1f5c4b78e7a808f) (w 0x227a024c8a31d7e 0x24b4326405d805e 0x22842d987c912de 0x14141c4805d07fa))) (q (q (w 0x348c1378bd900d6 0x143c1ae81fb035a 0x1de539802b066a 0xb342a080c90009) (w 0x37dc0fd8161058a 0x29cc013807704da 0x228203bc3350a1e 0x214a03ec88b155e)) (q (w 0xbc6de882701ba 0x207c76d805c810f 0x25e200884a811f 0x35b201ec03d1991) (w 0x329461686930822 0x53c2fa85c90cee 0x1d72052c5bd0d2e 0x207a054ca730d1e))))) (q (q (q (q (w 0x256c45040ab938a 0x14f400482cc816f 0x240c016853f035e 0x2f656185170a2a) (w 0x1347558f991259 0x3b32063c53f0a7a 0xbc6688eb9155a 0x31c065847e819b)) (q (w 0x81c0b380cd009a 0x1a3c2cf853d0a7e 0x2abc419404d805a 0x13405540c799ce) (w 0x16ac06387c912de 0xbc44f850f10fe 0x9bc73d889e809b 0xcec5ec8d8704ce))) (q (q (w 0x31c3e4896f009a 0x25c2fa850f10fe 0x16fc56185ab0a0a 0x167c29e853f017a) (w 0xb431786310c52 0x145405288a1005e 0xf4c31e404d8a2e 0x12240458ce107a2)) (q (w 0x1a4c53981f70a2a 0x14f429f85f5009a 0x1934178408b9586 0x30343b6896f0dd6) (w 0x32ec766886b08ce 0x22c23f802f010e 0x21fc75580950196 0xd2c05285050a1e)))) (q (q (q (w 0x14fc05e8ac3012e 0x17d434983030a7a 0x1fd2045c04d1a82 0x224c45e883d1892) (w 0x24b47c740c7805e 0x3361a5847f095e 0x13bc76680b701b1 0x21c08c80c7019a)) (q (w 0x21fc0458f991e1e 0x14f428b85ab0a1e 0xd2c56180bd0a7e 0x350428280a5012e) (w 0x17d402686930606 0x14fc29e804b005e 0x7b402e404b9586 0x22e1408ba2809b))) (q (q (w 0x3182025c5370095 0x14f41fb840d0d1e 0x12c28783371d36 0x20d205bca730056) (w 0x3e9205ecda106be 0xbc41e880f1792 0xae440e40bd817a 0x12d44668e7b1066)) (q (w 0xd2c47480bd163e 0x14f473f40bd805e 0x32ec063c4af0a7e 0x33628280a50a1e) (w 0x3d8c3fb871d0fc5 0x380402e8da10f6a 0x14dc53980bd019a 0x17d428280a5012e)))))) (q (q (q (q (q (w 0x34605b850f10fe 0x20cc1408da10e39 0x3443f58893112a 0x21fc05e80cd1c02) (w 0x25c05285050a1e 0x17d405b8a730a6e 0x199c45e40bd805e 0x1bcc4b787cd1cf6)) (q (w 0x32ec13784a50eda 0xe409d81eb049a 0xfdc62e801f012a 0x16a4167853d07ca) (w 0x2dc05e81af058a 0x21fc539802b0a7e 0x29428285f50a1e 0x2de01785370096))) (q (q (w 0x199c1f28a150949 0x317416785a9012a 0x21fc53980a9035e 0x3b470540bd8a1e) (w 0x3bc475582670496 0x143c143853d17b2 0x364c75c40cd8a7e 0x1fb2068c02f1d9a)) (q (w 0x25bc66c808b1b26 0x21bc16a87c90476 0x20d444588991ca6 0x143c0668cbb1142) (w 0x39479140cd8696 0x25bc3f68cd90156 0x9d43e488831966 0x207c3e982d50e2a)))) (q (q (q (w 0x228441a888b1132 0x174066850f10fe 0x29404b8537016e 0x11a401640978a0a) (w 0x145c29f8515070a 0x2de2e98e7e8157 0x33644583b50a4d 0x14f477880ab016d)) (q (w 0x12c29f80a50a0a 0x2282055c0970bea 0x14142878cbb017a 0x12c04b8149014a) (w 0x2da025c0ab0bea 0x3f451c40979cfa 0xbc46240a585ba 0x2de017858c8157))) (q (q (w 0x22a205ec02f0b11 0xbc43b40d9805e 0x38601786c481bb 0x1afa075c02f1179) (w 0xbc35d40f9805e 0x3f601788b081f7 0x214a081c02f0d85 0xbc449410d805e)) (q (w 0x48601782ac8233 0x2bd2092c02f145d 0xbc7124127805e 0x53e0178daa8293) (w 0x22da0b0c02f1e41 0xbc7664167805e 0xde017803682d7 0x2bfa0b8c02f1e4d))))) (q (q (q (q (w 0xbc79c4173805e 0x5d675c8932805f 0x22e40758dcf1155 0x63c11a8a9281d7) (w 0x34da0bdc15b03f2 0x15f40bd417d8c12 0x232406e417b801e 0x60e496805c81bb)) (q (w 0x4620c7ce5901f9 0x1a6410241199d7a 0x6762758970832b 0x37a20d1c5831bb9) (w 0xa147b241a58532 0x6fe351891a835b 0x11da0c8c5750321 0xc9c4ee41c78512))) (q (q (w 0x7ae00f8aa483b3 0x250a0f6c58306ed 0xa0c1c841f99bc2 0x8362018746840b) (w 0x3f4a107c50f088d 0x3edc02e41dd83ba 0x87e24a8e18842b 0x3542112c29904ad)) (q (w 0x49c5444235896a 0x39e14c80e68477 0x2802126c12707f5 0xa7c0324253824e) (w 0x95e30b83de80cb 0x2d12138c41711e5 0x185c05542738972 0x9f61f9887e84ef)))) (q (q (q (w 0x21fa145c50d10fd 0x134443f428d87ea 0xa76269887e8523 0x21fa14fc4d510fd) (w 0x13f443f42a189f6 0xa9e280887e8547 0x21fa154c4dd10fd 0x28443f42ab89b2)) (q (w 0xab626f887e8143 0x21fa15cc4db10fd 0x39b443f42c189ae 0xb265d0887e8587) (w 0x2ba172c4ad10fd 0x127c1fb40af893e 0x1624f800485d7 0x13c2001c49f0005))) (q (q (w 0x127c28c42ef893e 0xc1624f84f485e3 0x352a0b6c5ad02d9 0x15dc073431d803e) (w 0x29626480a481cf 0x3802193c2870e7d 0x8c2100cd210402 0xbfc4b1423182b2)) (q (w 0x2a0c6bf80210ba2 0x395a19bc2870a6e 0xcc454183370b8e 0x34e40168fc50496) (w 0x9946cc80f10a72 0x35a19bc53b04d2 0x35e22485250966 0xf245e6800d013d))))))) (q (q (q (q (q (q (w 0x70c5fc84970796 0xe9c06b400d8892 0x112424b861f001a 0x1ecc0cc87b0801b) (w 0x35e2f48920813f 0x129a0ccc697130d 0x1dac320859d056e 0x1ec45041c38f1a)) (q (w 0x18c6ac8040856f 0x18e29d85390512 0x218a06dc69901b5 0xd3e2b6880d0ae2) (w 0xade0258199056d 0x222c44e84b10b2d 0x10121aac86f10ba 0x14fc28280e1050a))) (q (q (w 0xcec6ef8e491a82 0x19f41228eaa86b7 0xbac00e8411015e 0x9b40fd8cc30b52) (w 0x14fc29e8bd91f92 0x9c01589810c0e 0x13200ec33b1bbe 0x1b6c6b8867d095e)) (q (w 0x19443dd87bd0ef6 0x212c7b180ab0b56 0x2a3c09341fb80ba 0x5742a0838b03f6) (w 0x5761008011017a 0xfc0dc84070475 0x11f424084af150e 0x8dc71441fb824e)))) (q (q (q (w 0x332c2a0801f025a 0x94c06b81fb0712 0x1c1c3bd824d06aa 0x19443dc87bb11fa) (w 0x121c547812710ba 0x3d8c0ae826d00b6 0x2604349869b1096 0x4405e81e10156)) (q (w 0x31fc100833b1bbe 0x16ac1ad801d00ba 0x1b6c1848bf881af 0x25ac3dc87bd0f42) (w 0x1fb441a88070ca2 0x222c425805d0306 0x374c661826f113a 0x175410181ff0746))) (q (q (w 0x377c1ad8c7f01ae 0x16ac539833b0402 0x35e70482b70156 0x14e414582c30bd9) (w 0x2ba096c53b1bfe 0x1abc487415d81de 0x78e0f18e0083c3 0x7ee288828b0059)) (q (w 0x92c12782870f11 0xbb4661895d1fba 0x9c03981f8846f 0xb2c0fe80728477) (w 0x140018f9680e7 0x9361548020848b 0x36341b98ab315cd 0x94e18f82c51b52))))) (q (q (q (q (w 0x3aaa136cfdd00e5 0xab412642b78586 0x12845de8520849b 0x72c1108c6e8613) (w 0xe600280388397 0x80e11382030c75 0x886148829f0041 0xa462578c4b0539)) (q (w 0xb9214fcacf0f61 0x12d4080433b8142 0x26ba1aac7b1124e 0x1bd21adc445124a) (w 0x119c516848d0962 0xd7e4a087b086bb 0x2fbc3b885e30d01 0x14f416182ca86d7))) (q (q (w 0x14f429f82c286db 0xdf625c8c3886ef 0xe1e29f853d0b29 0x4a1c4cbf11cf9) (w 0x62e0c4818b0b06 0xcec21b842115a1 0x19f45d485c30142 0x190415a84a28143)) (q (w 0x11fc069867c856b 0x1502069c021150e 0x1a3c3468e411e6e 0x182c79b438d94e6) (w 0x6842a0438f94e6 0x29cc10e8f37071a 0x61c12441a18d1a 0x4e40bc83af15e2)))) (q (q (q (w 0x61e0ce81a1185a 0x5e473e8c2d15d9 0x1a6c0c380bd024a 0x141428a819d08ca) (w 0x34e2e780d2824b 0x30b409c8125049d 0x32069c19d01a6 0x1eec3bd87a10a12)) (q (w 0x2ac32887b90ea2 0x217444e8899024e 0x3628289811116 0x49619e88cd0219) (w 0xd120c3c2fd07fd 0x9a40c480f103ee 0x120c4c1531a1e 0x4e40a041a18476))) (q (q (w 0x92c12480570042 0x23c1378c2d0772 0xa043f6408f80ba 0x13ac66441f79096) (w 0x23e02e81f7011e 0x87633c89910205 0x622134cac71b29 0x2ae40234189826a)) (q (w 0xe1429d80d2808f 0x48457640d393ce 0x34e33c838501a6 0x5ca023c0471239) (w 0x2a1c68a814f009e 0xcf629f84750ce2 0xd1629e8ef1049d 0x23445e98c8714e5)))))) (q (q (q (q (q (w 0xe4629f8296871b 0x4ac346820714e5 0x34dc1c281d103ae 0x4ae0ce85150b9e) (w 0x1502103c2970041 0x2ee4508847b13e2 0x14547048465017a 0x2f61dc8fad0022)) (q (w 0xec1cac15d1d55 0x3bc47778bd90766 0x74539403b8a7a 0xe8638f8bea803b) (w 0x98a1d2c5370039 0xf54342426380aa 0xe9e3d889271146 0x7e21d5c1270c9a))) (q (q (w 0x30a40028027157e 0x323c23e4007800e 0x2dcc34040278cfa 0x228c41a8a4f1776) (w 0xf2609c81728787 0xf2412743cb975e 0x1ec44938da48793 0xf460b888a30ca2)) (q (w 0x212426789b71039 0x18343fc43d3912e 0xf4c39083d790ae 0x358c3d8818d124e) (w 0x13c55c81df0c9a 0x4c54384af0396 0x138c09383d113ca 0xeac013808f00ba)))) (q (q (q (w 0x23c02e802709c6 0x2a1c05883ca831b 0x4dc1e441cb89d6 0x72c1d541df849e) (w 0x138c02e808f031a 0x14163418d804e 0xe2c24481cf04be 0x2c40278e7d0492)) (q (w 0x72e5b084ed0556 0x19443d889271572 0x2a1c0c68fad16ae 0x23c01384e3024e) (w 0x1a1444b41cf80ba 0x97c34283d684bf 0xf5a12fc4f30606 0x97c5ab888b1da2))) (q (q (w 0x1ec449384af039e 0x6347d68b570ca2 0x138c093805d150e 0x7aa0c6c08f004e) (w 0x192a0d0cbaf0342 0x23441cf81a1074e 0x1541dc818716ae 0xaac02e808f031a)) (q (w 0x9c27584ed150e 0x222c432889c830f 0x1dec3f6884b10ba 0x23c09386510f76) (w 0x5c427184af00ba 0x61e013818713ce 0x13ac0c38ccb11a1 0x3e442904187804e))))) (q (q (q (q (w 0x249c3bd888b0d0a 0xf5432687b10f76 0x12bc02e808f067a 0x138c09384750206) (w 0x61a0c6c027030e 0x10dc13441a18e3e 0x3aac0ae81f90bf2 0x93c29e81cd17b2)) (q (w 0x13b415581a1031a 0x138c0818a870a7e 0x5760c38475004e 0x16400282eb04d1) (w 0x37040d581eb03f2 0x57434888d080b3 0x576013818709d6 0x9c0c6c1df150d))) (q (q (w 0x2a1c2e283a50342 0xe340ae8187004e 0x2a1c0c385c502ba 0x8746894027804e) (w 0x61e4c8867c82bb 0x61e0c381030cf1 0x69c54d81f90005 0x2ac0cf8f528343)) (q (w 0x138c45182fb07aa 0x66e0cd805d004e 0x66c7d680470091 0x138c1c282a10342) (w 0x674010805d011e 0x61a024c057004e 0x2d4a0c3c04900ae 0x228c55c80ab0c26)))) (q (q (q (w 0xb20cdc05d011e 0x160c0bc84551592 0x13c1a9814f1cfa 0x15c0ce80210162) (w 0x25bc10a404f93ca 0x228c55c8ebf0fae 0x1240c3819b009e 0x249c0e54049804e)) (q (w 0x61c55c8e7b0f62 0x67401080491f5a 0x23c02e802700ae 0x13e5b582e48093) (w 0xbc202bc04908fd 0x122475583b301de 0x93c0ef813717b2 0xaac54384810732))) (q (q (w 0x9c0248beb00ae 0x368a02bccc90093 0x3e6448e88a31b42 0x2a1c09b84810732) (w 0xee42208d1100ae 0x9c02e804900aa 0x142441788988093 0x15e425889d100e)) (q (w 0x19e433e812b01a5 0x2c602489e7004e 0x1eec3bd804d1095 0x12bc55c80ab0c96) (w 0x279c02e808f0162 0x173a026c04919b6 0x19f4241839d03be 0x1244f38027031a)))))))) (q (q (q (q (q (q (w 0x13ac05e404d809a 0x9c02680b1150e 0x1360248cdb13ce 0x98c33e831d0b9d) (w 0x11c2a040b180aa 0x2a1c09b84810732 0x13402a8d110162 0x11e013804913ce)) (q (w 0x1260238d9b1751 0x2a1c0ef871f008d 0xec013404d8092 0x13429f84ed0556) (w 0xe52026c049008e 0x120402c83991f32 0x13b42758103026e 0x12427182ab150e))) (q (q (w 0x15412783b908ea 0x1660268027008e 0x145453982eb190d 0x13ac33684810732) (w 0x1644c08049150e 0x11c23a804d00aa 0x5c41e14027804e 0x9c176805d011e)) (q (w 0xbfc17e8586808f 0x12435680468093 0x23c1d54047804e 0x11c01382ed00ba) (w 0x11e0138c2d033a 0x11c61684eb0721 0x10646134047804e 0x13ac17f869918fe)))) (q (q (q (w 0x1260238027185a 0x1b6c44583b506b1 0x49c0b886510f7a 0x6741678b871096) (w 0x30b4176805d011e 0x12402389e7004e 0x23c1d083c2808f 0x9c0b882ed00ba)) (q (w 0x9c616819d0d5a 0x1a146fc87f88093 0x1ef449386db06b2 0x2c9c451404d8f62) (w 0x49c32682cf009a 0xbb4047805d0092 0xe52024c84b004e 0x14fc29e8ef117b2))) (q (q (w 0x12202cc2ff05da 0x1260138c2d033a 0x2c60178d970155 0x164704800d1095) (w 0x1244c089e7033a 0x30b402e808f008e 0x30b42758cc9004e 0x13c241400d804e)) (q (w 0x120c5e982e4804f 0x126149817a808f 0xb9202cceff0c99 0xbc2047c27d06ee) (w 0x249c59e40bd8056 0x2fea069c64d0f62 0x1ebc40a412b860e 0x53e41b88390ffa))))) (q (q (q (q (w 0x30a20bdca9d0f61 0x21ba0c3cd271fba 0x380411b418d801a 0x217414f8ce48337) (w 0x228c44e800d10de 0x316a0cfc05d1136 0x12ec70a41cb964e 0x1fb470d881e839b)) (q (w 0x9fc1408275100e 0x77e29b8898839f 0x67e0cf889d0bba 0x6341b48a5b1265) (w 0x9d44f6419f833e 0x1740cf88a2843b 0x1c7cb8186833f 0x2a1414e8d6f0342))) (q (q (w 0x14a4291400785da 0xcc45fa41a19a26 0x15f409d424f8336 0x10741508ad70006) (w 0x76c11d802108b2 0x6841a182ed00e6 0x61c041891c83b7 0xd0c0ed8c6d0492)) (q (w 0x207a041c2ed0342 0x3442589b7049e 0xc0c0cd816083b7 0x1c5c08f4161801a) (w 0x1d340b3859b1e82 0xea450c878d0f42 0xe043eb87d50fb2 0x7940b08c5b0376)))) (q (q (q (w 0x76c08680fd01b2 0x2ac44e82af077e 0x340cf80830c26 0x20c2d581a08107) (w 0x7fc62f82cc8107 0x122459c8f0f17b2 0x14ec2838bf50a72 0x20c45140d9876e)) (q (w 0x3f60e5889a8107 0x207c13f8e1b100d 0x2aa086c9b70c96 0x1e943f6810d195e) (w 0x20d434387d712de 0x436425886f0bb2 0x47e1db8b3917e9 0x20c02e810d1145))) (q (q (w 0x2aa041c19f001a 0x3bfc325410d8a6e 0x59e29b808282c3 0x249c40f8f551131) (w 0x66a0cfc64b0f62 0x67c44c892b0606 0x434006889d02ce 0x1ec2086c8a30106)) (q (w 0x24ac0ef416795c2 0x434041889d164e 0x212c0e7884b1146 0x3744db408380ba) (w 0x20a06ec6131036 0x7a405a40838d5a 0x43613f88b2816b 0x57604182ed02b9)))))) (q (q (q (q (w 0x19da0cfc17b0c99 0x249c5b841a185da 0x14e47cb41bb8f62 0x846b7853b030e) (w 0xd0c176815d083e 0x20c08181a1001a 0x227407e88a282bb 0x32bc3f640fd82ba)) (q (w 0x1f5c4b789330f4a 0x396c006886f01fa 0x212c006808310de 0x5760dd88a281fb) (w 0xf4c0c3c0d11009 0x37406888028377 0x228c13f81bb145a 0x376055864b0c92))) (q (q (w 0x6ee422848d1091 0x2ac0ae864901ba 0x37607e8083001a 0x233c08681871039) (w 0x224444681191d4e 0x37402e40fd9092 0x436041888a81bb 0x191208cc5af103d)) (q (w 0xd740a5cc0d0296 0x35ac2578f4f1776 0x28b43d9876b194a 0x61e29b80dc82bb) (w 0xc0c186819b1039 0x249c34386831066 0x345b280fd0f62 0x3f604181871146)))) (q (q (w 0x249c3bd8b7b02b9 0x123451687b10f76 0x3f44378ca5095e 0x20c08188a3001a) (w 0x212c0c380ab01ba 0x172412640dd80ba 0x364c74a40fd97b6 0x28b43f68da10207)) (q (w 0x2c2440f415d8116 0xc0c09641879dae 0x249c5dd8685106a 0x4340c681870f62) (w 0x25b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2804229396314603143186),(1,734173611150237787),(2,878288799226093659),(3,5152358508624891591926401876844700),(4,873801142919995547),(6,16980287680),(12,224855228514332),(14,9408979018055740604599),(17,579425761673960989393551065144),(18,220457316237342),(19,8634067135522416001114),(23,16107503721),(24,11437260579666835709971),(25,42208100627670428237446784386340159637),(26,3568541200344887694725964917444956644356325397),(27,127007821332569),(28,5977456734395329323099),(29,71032251120659005571301467),(30,117110874644633),(32,127005942415513),(33,14353287334229587796014),(34,1039986911791292881122376384544),(35,8117526769114331381850),(36,72544072477968894795260057),(37,17114734827),(38,933483564675548184130062090296),(39,1053963272305459290),(41,574471885933533171827502031001),(43,111230030895670034185912428),(44,7084369449263758508088),(46,120),(48,110513871986841),(49,15503646873),(50,70125999527355296708370585),(51,8265100722256313917593),(54,106663500832919),(55,15101239453),(57,1053945679448416410),(59,1148556459149582519),(60,455617247277708161600534552596),(61,15704498285),(62,1711506411899158619),(63,905329640188616825),(64,15503450263),(65,139654957113536),(66,869295893823824020),(67,105565331324985),(68,5152326321275404726187439694741560),(69,1693419986854879257),(70,1715994615545528441),(71,1058466872469971034),(73,77078356133926475384127681),(75,117111411720354),(76,14094456518569368543294),(78,1270046982769172501),(79,933440039066194784690918350876),(80,76473229051237972301013082),(81,873801142920011931),(82,563003285641371677),(83,1139539912636768443),(84,1157565307738882235),(85,16108011625),(86,38387859366772102945759273),(87,837756402579759195),(88,1148549859865190505),(90,33551233620475823016599576),(91,128108541313192),(92,72846525257771540408631456),(94,1144037462399762523),(95,69521056876091378421137558),(96,36573843362473366077866013),(98,7859186774893921509512),(99,15772328029),(102,106393737132207086766850128),(103,8265010644216184234160),(104,67707668182698231744897113),(105,6862760819098988847160),(106,139103053480093),(107,17114259565),(108,76775312954711436370075817),(109,1148557008704381118),(110,139654957236416),(111,1085491219281748151),(112,1157563658807279808),(113,123156108107928),(114,1008923428009615513),(115,77380144848956313791070377),(116,13909417042062166655007),(117,9298240003512543969368),(124,1157564759124213952),(125,1157564759124345056),(126,140754468872282),(128,7748813913772566174357774911668248),(129,569520125001547321642658504809),(131,4888615369955333828465656279031960),(134,139654956843104),(137,9335110973667598205121),(139,8301904130714000228505),(140,13872771265088727982145),(141,4706088541220902511881684694409369),(142,4132561623149070229532),(143,1071983720008327337),(144,864792845495894168),(145,1035923583082487973),(146,105565331456057),(147,123158725328985),(148,8818602118711533289630),(149,96718234826097957422956591),(150,62645021659871878596989988232592310337),(152,77380661380308927698772137),(153,72845197051657589330616483),(159,210019606847543),(160,864783497633407033),(161,207266465144887),(162,8892393616748611903657),(164,76776124679023917602144443),(165,520008948342105497920728837664834607890453),(166,30830043577578349324943378),(167,579425458483194352749568204858),(174,7626755531098029626699417104588865),(176,7084369449263758639160),(177,15906545869),(178,1071985918763180202),(179,1697962625118683263),(180,14094456518576549871798),(181,123159530635353),(182,4686036011203685081191),(183,89464347849000257130405926),(184,16107765865),(185,7084369471806498865300),(186,13873032530499682762873),(187,106115422937245),(188,1044952225498603715),(189,13909989077839454404790),(190,1148549312122708151),(191,8560329698827103183043),(193,15033630809),(195,58035154528368710302474305),(196,628931575259332240217187049608),(197,72844569826326987182211224),(198,16980115540),(199,1053958874459881561),(200,1085494517682479240),(202,1148557009174143159),(203,126941897095534071480254528),(204,140204713058487),(206,139102516781257),(207,628946084140091075087441788984),(208,140754468831419),(209,8892235967670164725913),(210,918840438198337684),(212,71335294173751263377039523),(214,113262651170966),(216,4612231016111217008713),(217,71939794188730202393526444),(221,8265096213704118837312),(223,9408924968810616201385),(225,1032474637709154357225894404147),(227,1139522868193075353),(230,299608995816468067364255277081),(233,990909029500158114),(234,9408852893623184064665),(236,106115154436265),(238,15906308269),(239,1925222),(240,139104396083393),(241,1144019870952120473),(243,107213927809189),(245,102815948292244),(246,8892235973168259735705),(247,111225344855154133039587375),(248,25636626479),(249,131953275003048),(251,105563317805113),(252,1144017671995867295),(253,1425498),(254,103366643802266),(256,12282355865),(257,77380144848943669407244455),(258,84629271813875194875027476),(259,990909027553919132),(261,129206912090274),(262,4132435506966542458946),(263,1148521271623344281),(264,8523323608043005337753),(265,2804193363119000879125),(266,206723219898520),(267,1013420430030217337),(268,72846082535912671599206553),(269,8560140527299170836616),(270,11437526296992921608230),(271,37783396357874051482624025),(272,123709890592858),(273,1139537714083274921),(274,8892344070555104108713),(280,72846340961471986327167134),(281,873787398689079446),(282,4686035998008068808763),(283,9335007368884191158424),(289,1085491219550183577),(290,5829873774056508137563),(291,120960574791845),(297,77379886400860857977733303),(298,93696436785893249061896230),(299,7464506159603699943949495952048234),(300,8892267502764704694441),(301,1765621069173809217),(302,842274297670394025),(304,824250551969702036),(309,869299193969426585),(310,70729982713722604927254677),(312,5192893612434478673304842320461884),(313,3858478138927955857346986421497822238285725717),(315,15435964521),(318,129206375243866),(325,1695834),(326,129206509461594),(328,102768029733176194982649876),(330,140754603040955),(331,120960574922914),(335,207266465587307),(336,1843290),(337,15101190234),(339,15100797018),(340,139103053652058),(342,139103053258842),(346,12765561280204735209523),(347,7158178962800133701722),(348,121510330343514),(350,123709353566298),(351,1724947384008187995),(352,121510330736730),(353,873801142919979098),(356,873787398823305306),(367,2804193363119000879132),(370,120959836307546),(373,927853687049044059),(375,8265136757101452034139),(376,1144037464480137307),(377,1013427027100115097),(380,139103993340097),(386,9298167940975871361115),(388,29319845736440270149992480),(392,42540427911501838446173069813501624472),(394,1720444883556589615),(395,13909417057456738754619),(396,1720444883556556847),(397,1752110270291730497),(403,8670929081981044334754),(405,9445818439365111021737),(407,140754603065531),(411,72846303932872552156160166),(413,990902981246558298),(415,129203489153173),(416,1720480069539733611),(418,129206911991972),(423,1080973873006977129),(426,933445177628072409375164596248),(429,4464621033075992436809),(430,4464580493531379572756),(431,207270760669294),(432,1135035760232996921),(433,1711496509650378811),(435,959372836119806105),(436,109959283679317),(437,1765621069173891127),(438,8670816494189181943898),(439,4686017992406524878904),(443,129205166891098),(446,563009333156814898),(449,1693485409407508553),(450,120960574890146),(451,129206911991992),(452,7859186777094421291157),(455,140203236335785),(465,106115624263846),(470,1035929081647267993),(472,1058449279075770522),(476,117110606323865),(477,5192893617573557325527650999599297),(478,9372081028507380973679),(482,139103322210497),(486,9372081019710080008285),(487,8486367065098930667583),(489,5152311464787409479628646175801440),(490,1144019870952112191),(494,70126220865768382243831944),(496,1035897741404676184),(502,7822248241954135670935),(508,139104396075201),(512,17114734785),(516,871612549930657686858421125197),(521,127007888736440),(528,113262651236539),(531,8560248627435868070041),(532,100616656674964),(535,15502737432),(536,869297543963754644),(542,140196121911387),(543,72846303896839356083912867),(545,12987016787981905887311),(551,17114259609),(560,786522),(565,254446522970133052245708889862597052149428859447738388),(566,229254281846834),(567,309521583406349527972099579929),(603,58639949758828816805052564),(627,140754468823265),(633,104466155413652),(635,15772082327),(636,1747465382212231196),(645,9408924968810079256736),(662,68725718597717),(663,8892389113148447514785),(664,596758434229893701691321483425),(678,572025879401054268),(683,229253677768739),(687,139642339319867),(707,1013427027637010588),(711,111225344855152483705036847),(713,14295826585),(727,13872496532316513378359),(729,208922913775708),(733,14094177265709348806766),(748,139654084771951),(752,69519433296866425078251576),(761,33854018603831621241389086),(770,140203773485214),(776,1693479915003781208),(777,1080992568865448047),(778,5192893617573557325512256091717806),(785,112162736824474),(789,108208232855467524445503592),(793,106115422822563),(802,1765621069173604417),(811,1724947384008138837),(837,1720444883825188926),(854,16980517089),(859,1040442027056324760),(867,15906611389),(870,216059135492124),(871,218257487577106),(872,220457182003228),(874,131405465313438),(875,3481897),(876,9371765736944067092537),(877,3547457),(879,1058448729051619482),(880,213310356422684),(881,2878034374362090684444),(884,4612190481514137747484),(886,213860246470686),(887,139101912670395),(888,217708537167902),(899,3514649),(900,3219739),(903,1153060608935805085),(906,1711436584052072507),(910,37783396443447942565027896),(914,3449143),(917,869289847181066376),(918,3383611),(919,3416379),(920,4612231013362437890104),(922,38387859393793702656196664),(926,129206911778965),(928,12765637841950035558477),(935,596755109167304350809791520921),(939,10441334571815429300290),(946,3449173),(947,14130620340011451170884),(948,3383643),(949,3416411),(951,27985068082),(952,210015244181535),(957,3514721),(964,11476992165),(966,3416427),(968,96722921015237595484061756),(969,896321341556711574),(970,15238064573653617918079),(971,96718234826097957422948393),(972,4612231013362907709496),(974,792319408539014751439955533856),(975,37783396443447392473645085),(976,3481969),(977,13208440776058034642985),(978,1693419986049572889),(980,229254281994290),(982,127007888703656),(986,544988887400325145),(991,14295793821),(994,207266331328572),(995,9371954912317672464473),(1041,14094366420192233250919),(1066,9298113881829974696000),(1117,139101174423716),(1123,12617809977),(1126,864791195288543289),(1128,14295793817),(1129,123709353697433),(1130,4464621029225956573234),(1131,13289054361),(1134,215509513912350),(1135,1720444884026351671),(1136,106115624296602),(1137,139104127639708),(1138,2761035),(1139,3383607),(1141,4464575970687882510377),(1143,1697989016618508348),(1148,77379554359468630784417945),(1150,3481959),(1151,8892235973167320187033),(1154,5152311453301249089187822940962970),(1156,132507192058014),(1157,13691789501),(1159,140754468831425),(1160,140204713017537),(1166,15503794326),(1169,1711436584387829820),(1171,3383679),(1172,3137913),(1173,4686017992406457630776),(1174,123155503849561),(1176,3416405),(1177,1693485414709403736),(1179,210564597612600),(1180,14094393462681389940863),(1181,8892344070555909496992),(1182,37783396384898949728108568),(1183,36573400640615597048528916),(1186,106115624263830),(1187,140200686084250),(1189,3416445),(1190,3121529),(1191,4612231004565740683320),(1192,139104395894977),(1199,1148547110213738655),(1200,25301082174),(1201,127006210973865),(1202,9371810782839838269593),(1203,1144019871287656622),(1207,3449209),(1208,120960574922953),(1212,1153060609002537121),(1214,115465402853035462605004832),(1216,2089050),(1217,113262516822174),(1223,140200686051478),(1224,139104396091548),(1226,210015244574799),(1227,9408924951217490428057),(1228,9371765728147974070329),(1230,127006546518185),(1232,8892199942722308874400),(1233,106115422945444),(1236,9445818439364976648352),(1237,9445818439365110866080),(1238,210015244263479),(1244,1040437629345521833),(1247,572023680109576254),(1249,8892344074403931758745),(1251,139101174431892),(1252,9335011877982114857112),(1253,9445602263833278406807),(1258,132506655137993),(1261,113261980008599),(1264,70126220802705891154796680),(1265,9445602261634255159357),(1269,32342123319906909152313362),(1273,38386973855494325548884027),(1274,139102986403949),(1276,77380587588807590004719776),(1282,25637150847),(1283,210015244656747),(1297,13208364209916567019561),(1302,1693419987324903509),(1304,13208377722364784074822),(1310,4686036005156035502171),(1311,572025879535517756),(1318,36573843380489414056230980),(1321,209465086115896),(1326,572023680512360536),(1327,58337681405927365620785305),(1337,2089134),(1338,633898146676441619514552549552),(1339,123708011634841),(1341,9371999958215322099796),(1346,139103322218668),(1347,139103053717676),(1352,11585127268431583174682),(1356,72846562326919315621159088),(1357,846779545894019226),(1359,1058450378654703779),(1360,210015244607591),(1364,123156108116120),(1367,1711436585126076507),(1372,15503892629),(1374,12987232960764019671120),(1376,1058450378654703789),(1377,132507057873052),(1378,1058458075168858268),(1379,132507192090782),(1382,633893309792395881202069209262),(1386,4612231013361833705528),(1389,9445818464106941374640),(1403,210015244214327),(1405,1040448624864493737),(1410,1144019870682701883),(1413,89464975092337560468619289),(1414,67707225415796216883257401),(1416,819747501359702073),(1417,117110941876381),(1418,2292152470063406320357208804802588),(1426,210018935758907),(1427,105565599555647),(1428,32039412254177979615526942),(1437,38386272807148185243189276),(1447,104465954168985),(1448,106115624263833),(1449,572023680512360504),(1451,109962438058089),(1457,100066833408057),(1459,14093884491596361588791),(1460,1139540463198109889),(1466,131957099847791),(1468,1693419986855043128),(1469,115465402853035462873514063),(1472,127007083389081),(1473,76775607953990680858509482),(1474,113262651236535),(1475,105565600006207),(1477,117110270623897),(1479,83571004612693),(1480,4132561623149539852316),(1481,77380144848956864553558189),(1493,855785096552505507),(1494,117110941900953),(1495,112162736734356),(1497,123153691680859),(1498,9371900854832250650687),(1501,210015244263483),(1505,14295400541),(1506,15385147557460872699928),(1509,12544200351321898524740),(1515,50516667710399487297460786918454509576),(1516,106664910143639),(1517,140754468872412),(1519,1711436584387567645),(1520,1035929081647267990),(1523,123707877286046),(1529,15100919966),(1530,1843374),(1534,77380144655275690619691168),(1537,5192891128091365998975964708921504),(1542,1558296054712672282),(1544,8892344074404200194208),(1550,100065961246871),(1552,106115422781593),(1557,22972025817643301749407765),(1559,138554371817629),(1561,1148524020133912745),(1566,1720514711337615487),(1571,71939609532131683140452521),(1574,210015244214303),(1575,106115624296618),(1577,25300713522),(1578,1711436585461522509),(1579,124828527693225132561227858),(1581,1720444884228071486),(1587,12544348970109601751060),(1589,1711436583985127484),(1590,139100771614868),(1594,106115422937241),(1595,72846488539946320928448670),(1597,1720444883825385534),(1598,104465954168991),(1599,140204713017569),(1604,4612231011163079114812),(1605,139101174423700),(1610,4132561623149070090268),(1613,116556621914203),(1614,106115422855337),(1621,11437819065053359824918),(1623,15503794329),(1624,106389051204313617334280223),(1625,4612231011163078885432),(1628,13691756731),(1630,954870333856481429),(1633,139100973129898),(1635,9298023806544864845878),(1636,14765695129),(1637,13691846853),(1639,8892344063958369771673),(1643,113945944462624711372398674),(1646,11806407135271785529389),(1647,139104395952321),(1651,1711436585125814331),(1655,93696215424967663082061846),(1657,1711436583582310429),(1658,13909408017268712341533),(1660,4686036004055449870391),(1662,1711436585126076501),(1668,140204712886465),(1669,1148550411634352315),(1671,855785096552456355),(1673,139104060407995),(1674,1085496715363328169),(1679,8892375579808234807432),(1680,12282282137),(1683,954852741670437013),(1684,14020088499305101926459),(1685,14020354227076279738389),(1686,11437553315291949621286),(1687,140200686051494),(1688,1153060607593291963),(1692,15503384725),(1693,1080990367828877417),(1695,140754603040961),(1696,140754603040951),(1703,8376949636931952490051028109639710),(1709,1878051078097297463),(1714,1711436585126027349),(1719,130306960367764),(1721,123709890928812),(1735,76170481055981100928008345),(1736,117108794171545),(1737,8265046674112379166873),(1742,4021732516828828614684),(1743,15503950037),(1744,126455112474729),(1746,14094393464880413196415),(1752,1720444884227727407),(1756,9298167936026592124982),(1760,1139539911093215405),(1762,84119552073767),(1764,12765709898993914953754),(1770,1148544910922014895),(1771,123709353722004),(1773,1080961229026295973),(1778,127005875314838),(1779,12349243453),(1781,127006345191593),(1783,15503794359),(1784,869298094726373530),(1785,13909989077839454355638),(1789,113262516986039),(1790,900803496478711893),(1792,12752183449),(1793,1693437030896042069),(1795,15503646889),(1803,72846303896839356083912840),(1805,123707340431513),(1808,123159530414173),(1813,77379554359468630448930969),(1815,128658296529007),(1817,117110941909145),(1818,106115490046116),(1819,7859231815839406907541),(1823,72846562344933714600403120),(1827,13208688504274579947623),(1828,138554573144173),(1829,13872816334623797616744),(1833,1711473424000327772),(1837,123153423212629),(1839,1711499815500619836),(1840,8264898016285704233000),(1843,869295344672063636),(1847,8892344074403931758751),(1849,100616656683156),(1850,103365435662484),(1853,1693479915003781176),(1854,117111008805013),(1857,106663500767381),(1861,1711491017931202620),(1862,13909853954454651879549),(1866,126457259958377),(1870,1144028117624897718),(1871,227057674444855),(1873,100065759666233),(1874,14832402589),(1875,1693419987324641335),(1876,106115490046100),(1877,873787398487720084),(1878,116561655308377),(1884,1008922878186299481),(1885,309508586679025420711510655004),(1890,210019204644991),(1891,8892344063958369992840),(1892,207273647194239),(1893,207270425575551),(1895,210019607330943),(1897,1085480772847411358),(1898,210018935758913),(1899,210019607298175),(1900,8634112124237474758712),(1902,905332939461943454),(1903,11585393047884370771994),(1904,8892402623947866644649),(1905,105565331071033),(1907,633893008114343299756062015646),(1908,1693459025222377560),(1912,129206912041109),(1921,633893007081312119729128022171),(1922,4686017978659609444407),(1923,103366375317668),(1924,14094393462680987287679),(1925,12544781314024360525844),(1926,9298167936026860560442),(1934,140203236532417),(1937,123159530381401),(1942,7822239208911122407465),(1946,116561655562329),(1950,77380144655277889911382176),(1951,8892344059559786389657),(1953,8265096208206829166646),(1955,554661217752677401063823573080),(1957,8633923006041897058458),(1958,105564391546937),(1959,210015244263455),(1967,1067480119575584937),(1969,756688308402659385),(1978,7822320312739561152576),(1979,102816686645417),(1981,873802793664045225),(1982,873804443334140073),(1983,8892344059559786422441),(1984,8892344065607301841065),(1987,207266465587303),(1989,869295893689606280),(1995,106663500783765),(1996,106663500783767),(1997,14020534418896909189245),(1998,101167351930943),(2000,1711473424000327788),(2005,105565599539261),(2007,77378779596215884910428319),(2008,117111680147625),(2009,72846303896839356083912868),(2010,1693453525650972760),(2011,1693476617408675961),(2016,127005875314841),(2020,8486376073401455673506),(2021,139654083764327),(2028,130303403532450),(2030,116558635663509),(2038,1720444883556638767),(2039,77380144857966264442282185),(2046,103366375219353),(2049,8892344065607301841080),(2054,113262651170969),(2056,117111747322004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b404580630fd9 0x212c086818d030e 0x4b63ca87b08117 0x21bc09681191115) (w 0x66e0458ec8825b 0x4b40cd815d1115 0x22c041800d10de 0x52c239408b9096)) (q (w 0x12c424684670bd6 0x2eec445886f1136 0x1dac498800d1e9e 0x1ec449386810f66) (w 0x4b6425808b0106 0x1dac239809d1819 0x1ddc3ba87650297 0xd4432285210e12))) (q (q (w 0x1a147a78bbb0bd6 0x57625884670d02 0xdfc1f483c70419 0x1dec23884a10a3e) (w 0x1f543ed87650ed6 0x28b4233815d0fae 0x226c258848d16f2 0x20c006888b10de)) (q (w 0x4b404580dd0c2e 0x22e02e88a31096 0x4b642289ad1035 0x119c34284b10ecd) (w 0x119c498814a82bb 0x14841a8864c8297 0x1c240a587750f66 0x12c4342825b1e9e)))) (q (q (q (w 0x72e26084088337 0xb2c15682a91589 0x16f41bb82ed1a26 0x222c0b38118839f) (w 0x22c0e7800d10de 0x59e425808301ba 0x73e3d889271da9 0x6320b3c1671145)) (q (w 0x123440e41db9cb6 0xab419d41e59036 0x6ac0168021051a 0x1bbc16382cb0666) (w 0xaa404741e98dbe 0x2eea0f4c37703d2 0x19340ffc7b1124e 0x1fbc08189be841b))) (q (q (w 0x83413f82811012 0x7a40418537106e 0x434246808b02ce 0x7a40694103831a) (w 0x3bc17240d3891a 0x3a540d181b3158e 0x7c154827d137e 0xa0440387ed038e)) (q (w 0x7a42de80d304fe 0x123406e808b02ce 0x40c2a1818d021a 0x22c0b381e9164e) (w 0x34e02e884b1146 0x24da081c5af1115 0x20c0068ed71e46 0x92c09a833e82cf))))) (q (q (q (q (w 0x9bc0928087118e 0x49604582ed02ce 0x2e0c065816505dd 0x31b473a87890596) (w 0x9d449f87f9007e 0x20ac3e384670f6a 0x49442b887b112e 0x341768d13095e)) (q (w 0x37404585bd0106 0x49602e883501a6 0x6ec43789610205 0x228c771805903ca) (w 0x34092805d160a 0x2eec0cd40598106 0x17a092c4b11a9e 0x38043f4405f8e06))) (q (q (w 0x20c468984af0f6a 0x21b43428bbb0606 0x4320b2c7b1124e 0x3d3c0b28467024a) (w 0x3432687b1124e 0x16f42c886170106 0x16406980dd0116 0x1ac5c08be0824b)) (q (w 0x5ac75c80d10512 0x164041800d024a 0x17cc2158308824b 0x7c4340819b06a2) (w 0x12c42338f4f0d0a 0xdfc3ab809c82cb 0x12846068cb10a3e 0x1dec0e5847308e2)))) (q (q (q (w 0x1f543ed87650ed6 0x12c423381650fae 0xfbc472844c813b 0x1dac250837f084a) (w 0x5743ea8403078e 0xc2c5dd89f3137e 0x43423384b1013a 0x37430b800d10de)) (q (w 0x494069808b0b22 0x34473088028117 0x34092827f0116 0x2ca202cc0590106) (w 0x12840f8899506fe 0x353c3bd81cb08e2 0x3a4498876b124e 0x119c3d987b10f76))) (q (q (w 0x228c02c884a8107 0xc01c405980ba 0x35bc66182cb0672 0xbb433c8a8503a2) (w 0xe663f86991302 0x1e5c15d809b0299 0x1672045c2390256 0xc44f584a70566)) (q (w 0xb4433c84af0522 0x87404582cf05a6 0x155c23688e70db6 0x24c4397876b0f1a) (w 0x23543d987b10f7a 0x2e1c13a82390c9a 0x212c44e889b103e 0x16ac4c0818d08ce)))))) (q (q (q (q (q (w 0x1c3c01c883518fe 0xc602c86ad0d32 0x22e49980b10c91 0x26e0ca817d01b5) (w 0x8fc1f583c10001 0x28c400b80c10482 0x27c3b785990c36 0x23f404d80ab1132)) (q (w 0x1ecc3dc878d0f42 0x21bc44d84670116 0xc40ca85d5113a 0x343878039106a) (w 0x16ac35686991302 0x1a64273805918fe 0x32c4378401780b2 0x254606403183de))) (q (q (w 0xfc1768c6d00e6 0x12c413a8467127e 0x8e43b740399302 0x1ecc3b58039106a) (w 0x21bc40f811908ce 0x2604006884b1116 0x1ca01cc01700b2 0x6844c88ea50196)) (q (w 0x16ba039cbdb05da 0x207c233823918a6 0x20d4425888b10de 0xcd410782368137) (w 0x27602c800d05da 0x4367856b0061 0x70c11f83e707d6 0x1dbc25884430482)))) (q (q (q (w 0x24c43d0877b08e2 0x22c3d987b90f76 0x226c41a84b108ce 0x212c445889d10de) (w 0x2740cc898101ae 0x5c02c800d0072 0x1814054832e8003 0x16400082ed12be)) (q (w 0x1644c0800d0136 0x2c543c84031802e 0x2cc7fe8287019a 0x163c33788e30496) (w 0x35c00e80ab1132 0x32c401f8d410a6e 0x1e843bd86db08e6 0x1ee43dd87bd1262))) (q (q (w 0x119c04584b10f66 0x222c44e886f106a 0x12c018809d1096 0x260400680170002) (w 0x141402c400180b2 0x602e800103b6 0x307474181eb1e95 0x427183c4801b)) (q (w 0x7669c847e802f 0x682018c3c50001 0x417c86b1000e 0xbe4000400789d2) (w 0x1ac40038d308073 0x85c7da40078002 0x5a43eb896f1266 0x16600b8001000e))))) (q (q (q (q (w 0x227444d829f0c91 0x22c4ce802e8117 0x22741f080590002 0x20ea01cc0391146) (w 0x2b44064059829e 0x22e41288af114e 0x21bc24a8491085d 0x27e204dc039002e)) (q (w 0x1f8204ec29b0222 0x249c3f187f116ce 0x192c43787b1092a 0x2a140ee890e813f) (w 0x435882990062 0x274588809e8063 0x1ac400380590116 0x26c05580390002))) (q (q (w 0x417c8031002e 0xc60ec8bf4800f 0x43c69340598002 0xa144fc8b691fb2) (w 0x43588c8b1176 0x22e00b800700b2 0xdc65e8d271f91 0x13a40008c8b050a)) (q (w 0x1c00b80590116 0x300c13540178072 0xa3c2818b851c56 0x1ac402c80170222) (w 0x218a003c0070002 0x228a00bc8750922 0x281c12b4007800e 0x52411185ab0c26)))) (q (q (q (w 0x1e840008c9d150e 0x5a43d889270f72 0xe600387b1124e 0x227401c8ea30ca1) (w 0x15544e4403982e2 0x8a439581390326 0x4c14c8223150e 0xe600080390226)) (q (w 0xe4000819d1f61 0x28201cc0070306 0xdb202cc00105ce 0x840d582290352) (w 0xb9c15682a911c6 0x207a02cc0590002 0x3c22045c8351e0a 0x26e3d889270a6e))) (q (q (w 0xbdc4d1826d138d 0x3c2c111409d8002 0x26fc3eb80ab0eca 0x16423380010d0a) (w 0xfc7ee88e10606 0x5ac437809d138e 0x414c80070072 0x5ac04d8fb4813b)) (q (w 0x26e04e80070072 0xe40b58df31f69 0xe604d809d000e 0x10c204dc0a70001) (w 0x44708dc11fba 0x249c29f86850606 0x26c0b586490f62 0x26e01c802f000e))))))) (q (q (q (q (q (q (w 0x27644c85dd1c8d 0x226c0c1829f0ca1 0xe4588802f000e 0x52a04dc89d0136) (w 0x12c43b8836b0e12 0xc4c39a81de813f 0x1c40f8183106a 0x28604d80391622)) (q (w 0xc4c4758537114d 0x2094406883b0472 0x28604d80390142 0x26c05081830111) (w 0x1c01c802f1622 0x249c04f87b28073 0x281462740898f62 0x26e0008c210f12))) (q (q (w 0x3ae4499808910dd 0xe4000807f014e 0x16440f888b055e 0x24a44994059800e) (w 0x1fc053809b1d72 0xe4003800100b2 0xdc42578abc80b3 0x1a0c1048d130606)) (q (w 0x249c3bd861f0b56 0x1eec224835b0f42 0x24cc42e87b90f62 0xa6c5d68eb902e2) (w 0x1642ec888b00fe 0x41738039000e 0x125c4df4059913a 0x403f817110ba)))) (q (q (q (w 0xc4c003888b0072 0xe640f8059106a 0x5ac324835f1ef5 0x16609a873d0a7a) (w 0x44c0ce8e370e79 0xfb2044c0011916 0xa1404480bf0a7e 0x2e1410840898002)) (q (w 0x8040918d208137 0x322c29f833e813f 0x162050c0390002 0x14dc05588990bba) (w 0x414288bb1916 0x16600380a10072 0x28402c85370111 0x2ac52e40598072))) (q (q (w 0x1c0c185d912c6 0x16401c800105ee 0x9940fa8dda8113 0x249c62d8303019e) (w 0x201c14186510f62 0xbc0c187ed1136 0x22ec17b80070112 0x16401c8001050a)) (q (w 0xd6c15489f48113 0x71c0b8885d06ba 0x21bc645803f00c2 0x28600082f70772) (w 0x1ec44938f9d18b5 0x21bc050802f145a 0xee444585d91136 0xbdc14280590112))))) (q (q (q (q (w 0x227401c80070002 0xa6c7c540079146 0x145c1968ee68073 0x75c17b869b14e6) (w 0x1c4888d09150e 0x34fc04940598002 0x4003869b00b2 0x164282800680b3)) (q (w 0x228a02cc05d000f 0xca41bc40898116 0x1004000408b8212 0xbdc4bc89a88127) (w 0x28602c80010d5e 0x2d42053cd2d103d 0x235c035828f0f26 0xc42056c16b0153))) (q (q (w 0xbdc3578e331626 0x107c17740b18002 0x3f466f81e101aa 0xa1405880010d5e) (w 0x1ca02cc0590002 0x1ce00083f90d5e 0x2c60b5807f1d71 0x201c40f82790111)) (q (w 0x2c400380730142 0x1c049800100b2 0x60c782405980ba 0x1ce451881f106a) (w 0x1640008951000d 0x1084566400180ba 0x4356800680b3 0x15dc4f0400180ba)))) (q (q (q (w 0x44504007845e 0x24e5e287b28113 0x1922050cbc50541 0x14bc5fa40938126) (w 0xa82059c45f0a6a 0x2ff45fa40bf8972 0x5aa060c6b90222 0x2b6c53a40cd83da)) (q (w 0x15dc2fd86a3045e 0x3560838df081a7 0x2a6206bcfcb0d01 0x4448481911da6) (w 0x36e2ba89c31cde 0x242205dc0bb1b39 0x35ca036c91d00da 0x15d406d845f1726))) (q (q (w 0x272c48e40dd8d72 0x1b1c1168a991212 0x36e06d80dd1ae6 0x47a00ec01d1239) (w 0x117c0bf853b00da 0x14dc03d406d8aee 0x16cc69c8bc281bb 0x18e207ec537123a)) (q (w 0x106c22a8305185e 0x11fc240890905e2 0x14dc48e80811a72 0x8c40fd41078002) (w 0x15dc1db891d0102 0x16d425e87988103 0x36e2ba80da821b 0x44e22f83bb0165)))))) (q (q (q (q (q (w 0x44c2988faf158d 0x35cc27085c1045a 0xb743cf40b38166 0x1ec449380430dc2) (w 0x115c76940438c96 0x1ae456386350c6e 0x5440624113816e 0x7f40fd40c58236)) (q (w 0x23a08dc3770233 0x109c062411f8582 0x3c15288ff00a6 0x249c61e400f845e) (w 0x1f2029c8a30f62 0x4408407d8002 0x48e00085d0818b 0x1fda092c0010601))) (q (q (w 0x4070412b8002 0x526000882881c3 0x3ea07cc00101f1 0x461740fb8002) (w 0x5360008d8e8297 0x3c320a7c0011c91 0x46dc41518002 0x5960008cc682bb)) (q (w 0xf320b3c00110a9 0x41de417d8002 0x636000836082ff 0x1da019c0010065) (w 0x407540778002 0x6000830481d7 0xb12083c1070101 0xa8c0164191863e)))) (q (q (q (w 0x55e15381570327 0xae01585f70c29 0x65615c82c10041 0x3520cccb3b18f5) (w 0x5aa06ac31f18ea 0x198a0cdceb9195e 0x67627c86e1097a 0x6862b385651001)) (q (w 0x339c66e8c7b1721 0x68e4a589270db6 0x1a02021c7410085 0xccc63e41a98cae) (w 0x6ce25a886c8357 0xebc1d98b851ef9 0x64e15381928387 0x16dc30e81c10cc9))) (q (q (w 0x72e7c3864a838f 0x4361b7810d0dc5 0x2abc33184b910d9 0x75e1718ac083a3) (w 0x7ea0edc0e10529 0x278c65941dd83b2 0xf6405580fb030a 0x2aa4257825907b6)) (q (w 0x11f403882f10866 0x70c0ee839d0912 0x3941438fb11626 0x3aac064812480e3) (w 0x3bc41c38bd9064e 0x326143853d0a7e 0x32403d892d15a9 0x32ca092c2d501ca))))) (q (q (q (q (w 0x49441a41859766 0x212a038c0711096 0x4d439e412583ba 0x77c03d807c83bf) (w 0x6141678f070496 0x1ecc4a58287024a 0x4960388e950c96 0x20d467380c900f5)) (q (w 0x1ecc4a581250696 0x1c60388e950c96 0x14fc29e8e7d1ccd 0x210455088390193) (w 0x662092c82d106e 0xb6416b8995098e 0x2264451888b1136 0x32403d85b30cca))) (q (q (w 0x27c5c540c99296 0x4960648124813f 0x60c0c2c4b5032d 0x212a0ccc8a31116) (w 0x1ecc3d88927024a 0x112092c0711cf6 0x157c02640458dda 0x39ec04f883505aa)) (q (w 0x1c6044812500e2 0x332415c82c10349 0xb044b8412580aa 0x249c59288a283bf) (w 0x1ca0f0c64b0f62 0x15740558e95001e 0x1c441a884b03c2 0x12bc664804c801f)))) (q (q (q (w 0xd2c1ea864b0e3a 0x1fb2026c2d500e2 0x394445881f08de 0x3c41a804d1d2a) (w 0x78441a400f80e2 0x1c4044800f1b42 0x2272026c2a1001f 0xc5c5dd884b044a)) (q (w 0x192c45187b1124e 0x39cc0998e7c80e3 0x140c09c8179005a 0x2ac74a858708be) (w 0x141c14380710aba 0x3c41a804d00de 0x1ec44938ec500e3 0x1ba2039c8a30c96))) (q (q (w 0x1c5467384bf097a 0x34b42a285ba8267 0x1f243e18725124e 0x212c44c881f0266) (w 0x7c7d888a304ee 0x1cc74a85870372 0x3c41a804d00de 0x1b540c5404d80e2)) (q (w 0x91c08485031c7e 0x26ac22e84e102c6 0x90c14c8f810656 0x35cc1034071845e) (w 0x222039c139026a 0x2c42e404d809a 0x4f400f8bd70b0e 0xa141a583a32006)))))))) (q (q (q (q (q (q (q (w 0x140c5c2400b913a 0x1bb438d800b0267 0xc544ca88070fda 0x27c3dc86d700de) (w 0x1ec44938c4d062e 0x20d444c8da10c96 0x3b3c00782a1009a 0x368432587b1124e)) (q (w 0x192a005c8a3009a 0x2c0268da11d96 0x80c5fa400b9146 0xa141d1900302c6) (w 0x3e35c813301be 0x3aa2005c00b0111 0x1b342058479007e 0x32cc46e82cf05ae))) (q (q (w 0x12345ef8c4d132a 0x21bc71083150e62 0x252c49888991116 0x192c3d987b1124e) (w 0x136451800b106a 0x19344b7819903f5 0x2ac74a80cd00c2 0x2c1a581d9009a)) (q (w 0x344746864c809b 0x65a026c00b009a 0x222c4378e21091a 0x25bc005834b1146) (w 0x252c7cd804d1cf6 0x2c0268e7b0f66 0x2b1c31d404d8112 0x22c099c5ab00f6)))) (q (q (q (w 0x78606f86b9050a 0x1b8a0f4c0311b41 0xb6416b84710816 0x26542338c4d0972) (w 0x7b644c82a118d6 0x7b40f7cd650541 0xa1406087ed092a 0xc543d9894b1262)) (q (w 0x226432587b1124e 0x192c3d8892701ae 0x2264451883510de 0x306026800b03d2) (w 0x35e24a80bf129d 0x1ef467a84cb0345 0x192c38e87b30f62 0x35c3f641a39256))) (q (q (w 0xb540d18da11c36 0x212c41a8b2710de 0x2c06088991146 0x319a026c089009a) (w 0x1fb2060cc6b0426 0x192c24a8e9500fe 0x207c43781430c9a 0x13400588a3106a)) (q (w 0x50e0328cce81af 0x1fb20f6c1871095 0x7fc43787a50286 0x368474a81ed1116) (w 0x24ac0d1889d0aba 0x228c425883510de 0x22406b83d51132 0x2022005c04d0016))))) (q (q (q (q (w 0x1360d0885f0ae2 0x74206bc94d0429 0x142a0a1c7b31296 0x21ba0d0c2990222) (w 0x68e41a881f1ab6 0x20ca0f6c4010015 0x12d44a5884906c6 0x1ec32587990f66)) (q (w 0x7d6033886e83e3 0xb5456a848d0306 0x7fe41a888b1096 0x26040f88da11d2a) (w 0x3e82101c07b0016 0x1ecc4a5804b00f6 0x81e325800b03da 0x15746d081311d29))) (q (q (w 0x7b410186a1040e 0x1fa2098c00b0096 0x34a443641ed8126 0x4c40444203908a) (w 0x394c25c82028263 0x20d432587b31296 0x260403080e50156 0x21ba072c1310016)) (q (w 0x2c4c082038126 0x1d4103c5931d72 0x39609880e51a76 0x399a104cbb31ca5) (w 0x1fa106c05504c2 0x8344c7420f889e 0x83c103420d9a5e 0x39ec3d9894b0412)))) (q (q (q (w 0x1d400589811b42 0x24c43a40e581ca 0x3960728088840f 0x4ec1ce801b0001) (w 0xe1439e82990902 0x26041a2853f070e 0x12d449185b3059e 0x1ecc445894b1302)) (q (w 0x2c09880ab0c96 0xac41bf8dc8841f 0x102c3d4823f1856 0x7242338c67149a) (w 0x222c25a892310de 0x1dac498816b03a2 0x8464a588350156 0x26040d881311139))) (q (q (w 0x83c42e888b0016 0x2ac32587b30422 0x394098800b1302 0x2ac529820881cb) (w 0x394098800b1302 0x23bc32540e58112 0x2c28280e48263 0x39625785b28017)) (q (w 0x104a00bc017040d 0x35c07e41b1850a 0x2c6f780d780fe 0xfb414581ac8413) (w 0x14dc4ce807b03a2 0x252c142853b00c6 0x18c01b864d0f66 0x5447828f42841f)))))) (q (q (q (q (q (w 0x1ecc4a585b302fa 0x83c05885370c9a 0x2a0a8c2090016 0x7fc0b9417d9bde) (w 0x2ae465786b700f6 0x2c0be81510a6e 0x25bc0cd864c83ff 0x5440058f9b0f92)) (q (w 0x252c03e415183fe 0x50c32641ff8f66 0x83e20081508413 0xe3c108c1210f59) (w 0x5f40a8800b195e 0x1ec104420f841e 0x12c4c08caf006e 0x5460058151041e))) (q (q (w 0x36e06d8f5f0289 0x84016841d07b9 0x2a640a58227045a 0x5162ba890918ee) (w 0x54600589d502a1 0x56e0ad8287066d 0x21d2107cb810015 0x84e41a887b062e)) (q (w 0x83c03f421d8972 0x20cc18b8890841f 0x88e4b788a3030a 0x1e62112c5370015) (w 0x3ec40174229805e 0x1204257841b0f32 0x2c03d8ab908fe 0x16ca116c22502a2)))) (q (q (q (w 0x8de15082319c42 0x193411cc7b31296 0x8b410780370477 0x16ca11fc00b044a) (w 0x252c11f82130972 0x8b401b864d0f66 0x544005820f044a 0x29e0538834841f)) (q (w 0x84e1428dd514e5 0x822072c53701c9 0x260429b807b1e3a 0x16ca11fc07f006e) (w 0x8b411f42419936 0x83e005820f0426 0xdc69c8de715a9 0x12614380491bca))) (q (q (w 0x3e82109cc9b0f31 0x1c94655422d9296 0x36942a687d702ca 0x544005891d00b6) (w 0x1ec107817d07aa 0x7c202dc8a3044a 0x2c282838f005e 0x16c4c0820f02a2)) (q (w 0x3a7c40f405b844a 0x5964b7819882a3 0x11f20bec4b90365 0xce664847f0066) (w 0x1ec447380a71145 0x4f435c81270c9a 0x3d7c0038e1701ce 0x16c009800b0532))))) (q (q (q (q (w 0x1fc403c880a800f 0x1e43f640a790c2 0x4bc01f885d100e 0x1e61428e351d52) (w 0x192c09ec1510f61 0x1e61dc807882a3 0x86c56a8dd7024d 0x4c0038d1f059e)) (q (w 0x89403d805b0b26 0x8bc00585770532 0x12bc6cf800a800f 0x2d5c112807b0f32) (w 0x822003c05b000e 0xa8471041b39d72 0x16c11280070046 0x1c0118c9b0016))) (q (q (w 0x1e112805b0016 0x8e3cc84af1b3d 0x25e29d8539012d 0x6720f8c05b0016) (w 0x8b20cec31b05b6 0x2d4548420980f6 0xd5c1ac868b0d06 0xf5443488190e5a)) (q (w 0x3f0428d84910f86 0x3ae44378ce700ea 0x212c7d58f35031e 0x192c3268b57106a) (w 0x82439c87b30faa 0x16c005800703e2 0xa5a003c22500f6 0x5a471a8fb1026a)))) (q (q (q (w 0x1ec44938131059e 0x5c43cc84af0c96 0x1c112807b00b6 0x2d403c8150816b) (w 0x20d409882cf1146 0x894003805b02e2 0x5a41818dea80f3 0x26a05acb750d06)) (q (w 0x29a04dc2850546 0xfc09789450682 0xa14754824907da 0x22740b4853b0136) (w 0x4c4167800b016a 0x1ec449388a30462 0x5c432587b31296 0x1c112807900b6))) (q (q (w 0x1e643258079043a 0x1ec003805b02e2 0x192c3d98209044a 0x89402d800702e2) (w 0x201c10287ec800f 0x2e23f803f10ba 0x34a01fcbb30f31 0x14140d940799e3a)) (q (w 0x89403d805b03e2 0x36a003c0071302 0x335c041405b8d72 0x119c24684b10c9a) (w 0x32bc35b81728107 0x22204dcab900da 0x6245ec4007800e 0x37947e085390026))))))) (q (q (q (q (q (q (w 0xe741ec4013850e 0x70c0668fb108b6 0x2a409340a78b06 0x60c04f80ac8153) (w 0x28fa053c0a9014e 0x17542578389059e 0x5e431c847d0902 0x3ec422d839d02c6)) (q (w 0x9bc03f85831332 0x3a7417840ad845e 0x242c0008d911342 0x15446880850836) (w 0x2b409381251992 0x216058800704de 0x214588807f1619 0x962042c007014e))) (q (q (w 0x29e7d8845b073a 0xc0c29080f70171 0x1f343bd88a30d0a 0x16ac5618aaf05ea) (w 0x11542fb8638815b 0x2e64ed81ac816b 0x2d42d582bf0159 0xad41be8a7a815b)) (q (w 0x1da44518685147a 0x1ec2d987c3124e 0x29c0be888b015a 0x9bc2c181c303ba) (w 0x29e0ec80b9045e 0x3ec4664841b11a1 0x1d45e2886f015b 0x7740cc86490f66)))) (q (q (q (w 0x29c74a864912de 0x21441a834b000e 0x2d6145900c814f 0x2e1405c8bab07d9) (w 0x249c064828b035a 0x2d430887b30f62 0x21441a800704de 0x59432440b5814e)) (q (w 0x26fc43d40c99b42 0x27c7008bc50606 0x19243d980c900ea 0xd2c05380b51b42) (w 0x4f44cc40a7810a 0x20d400381251f6e 0x2bdc0ae40b5814e 0x3263d889270202))) (q (q (w 0x33641a834b1146 0x3a543248075016a 0x222c04280a700fe 0x34e13d881e816b) (w 0x2b44518bb5137d 0x1fc05a8e950126 0x2140038ea300ea 0xb0466540b5814e)) (q (w 0x33206dccc911a2 0x21432480db00ea 0x1c588807f009a 0x33644580b5014e) (w 0x40640282791039 0x1b6408083550199 0x1d403f804d0c92 0x21405380b51622))))) (q (q (q (q (w 0x201a026c34b000e 0x21ba042c7ed0506 0x29e3d9894b1aca 0x1ae404581d917e5) (w 0x134003826f045e 0x2d6150804c8117 0x242c22e874f1821 0x3cfc10c80f50692)) (q (w 0x24ec7d840cd8222 0x62c74e89830212 0x1ae4037807300e2 0x1fa2038c0cd045e) (w 0x6a207ac81b04f6 0x3b8428381330baa 0x42611786b908be 0x37f474a80d303d9))) (q (q (w 0x266403880f50212 0x9bc04580b5019a 0x3f22038c04d000e 0x2e145d59003072e) (w 0x44763850317ea 0x22e2838edd14ee 0x18d411385f70171 0x29c2d5818d03c2)) (q (w 0x22c05b8f350c22 0x37c0078a770542 0x13435c800704de 0x9c4608408b80e2) (w 0xde4167890b0606 0x1a45f9822706f6 0x1fc08880150122 0x1c40458b110db2)))) (q (q (q (w 0x13435c800704de 0x8040fd40158112 0x13600a800703ee 0x1fe43f182350fd5) (w 0x1c01e884b0502 0x7da026c04d002a 0x1c7a38e951b26 0x22400a804d01a2)) (q (w 0x1c0f18140809b 0x62a026c015009a 0x54c09a85870456 0x1a6469838500de) (w 0x540268e1b03ed 0x3d34003404d800e 0x1a026c015009a 0x160c03240719dc6))) (q (q (w 0x1340384065999e 0xc0c4df4015802a 0x26740318084809b 0x21b2038c007002a) (w 0x4a045cbc5030a 0x25940a0401382b6 0x54003826f0026 0x52c057401380e2)) (q (w 0x3e647cb8eab0516 0x14ec29c85370c72 0x15dc01485fd0866 0x1f0c3968ede8053) (w 0xb2452f81d1059e 0x3e5c755809501da 0x6dc62340718a72 0x3ecc125813906ca)))))) (q (q (q (q (q (w 0x29d429b81591f2e 0x1c4484802d0a72 0x374014800704de 0xa611780610aee) (w 0x222038c155087d 0x1c13780710052 0x24629c8f988053 0x1c13780710052)) (q (w 0x9bc06680ad1146 0xa600a8013000e 0x2560a4827b0255 0x29e2fe84510c71) (w 0x1c00980291d45 0x31413c81488053 0x9bc0208b10815f 0x4c0148015000e))) (q (q (w 0x4e00380131dc6 0x1a0c0bf822303b9 0xc0c32487b1124e 0x1c1378b4f0152) (w 0x18469d88a30696 0x26444c40158026 0x19243d889270053 0x217440f84970626)) (q (w 0x34ec45188351116 0x5600a801300c2 0x25bc0ee818501d5 0x1fb424d80ab0c92) (w 0xd2c451888b002a 0x1c00a8ea30026 0x3ec204cc99d002b 0x8c2054cab92022)))) (q (q (q (w 0x1ecc29b80b59296 0x2a40588fb50173 0x54003807f012a 0x2e40ba40958132) (w 0x4c04a8015015a 0x2640038ea30112 0x192204ac031002b 0xbcc75140998f8a)) (q (w 0x2a604a8015000e 0x1ec44938fcb11bd 0x217444c88a30706 0xda4054886e815b) (w 0x28443a40b980c2 0x19243d98075002a 0x18400981710172 0xc5c15040a18152))) (q (q (w 0x2e432488350142 0x4c0308171002a 0x25475180891146 0x106c0a64015800e) (w 0x1c1378cc911a2 0x25600a8007010a 0x1fc80683b311ad 0x2d3c18180288143)) (q (w 0x228c003826f0053 0x9bc02080a98026 0x1ec44938015000e 0x4c04a80a102ea) (w 0x2bc06481008173 0x28475c81750172 0x228c00a834b000e 0x1d404a8013106a))))) (q (q (q (q (w 0x2be00a8007010a 0x29dc10b80ad103d 0x254009883510de 0x1c1378041015e) (w 0x540038085002a 0x1067968802802b 0x2a204ac0150079 0x222c51687b1124e)) (q (w 0x254009886f0156 0x547718fc11c36 0x1c00a81f7000e 0x4e00380151e9a) (w 0x56009806b131d 0x1ae0098c3314e5 0x29cc0c0832d06e1 0x6941b3810b0072))) (q (q (w 0x3324468841b1216 0x154009800704de 0xe603580071d46 0x1ec04ac1430c91) (w 0x3ae474a80131302 0x12c03c81a10112 0x1e603080390026 0x26040ba81a30f65)) (q (w 0x1ac00985050026 0x3a8c03080790072 0x164a01cc00700d6 0xe4009820d00fe) (w 0x2d5c75c809280d7 0x1c00a807f0082 0x1d401c80131302 0x7545b1401580d6)))) (q (q (q (w 0xe40098007002a 0x1c01c80850112 0x3b8c2278012802b 0x2062009c007002a) (w 0x5aa01cc81b0706 0x4c0fb40418a0a 0x46a003c007002a 0x134451401385c2)) (q (w 0x1c75c837711c2 0x1ae05a87b2802b 0x251c19286a31e05 0x21ea03cc22f05c2) (w 0x8c400a80930116 0x2fca00ac94b0696 0x1ae479e83750646 0x25bc00a40858222))) (q (q (w 0x5675c86490f66 0x14e40488f97056d 0x1e400a8e9500e2 0x1d45d6829b0432) (w 0x22e00382e100c2 0x16cc4518c570f85 0x3a5404584670a6e 0x21bc03a80151c42)) (q (w 0x86403c8bad00c2 0x22400382e10536 0x2d5c04280148117 0x2eb417080750142) (w 0x1c04589970536 0x130c0cb40158112 0x3ae4451886f1116 0x18400a817512de))))))))) (q (q (q (q (q (q (q (q (w 0xa84003834b175a 0x3042db8d64810b 0x21741c989311296 0xabc4998a4d0f66) (w 0x12e42338171000e 0x1d4042801706d2 0x1c5d6886f0696 0x21600a806102e2)) (q (w 0x22e498894b0181 0x5c3d985b50b6e 0xabc75c8175012a 0x23e200bc171000e) (w 0x260419280170d4a 0xb841a58075010a 0x2eb44378061002a 0x64200bc089000e))) (q (q (w 0xb8418f837303e6 0x2ec29340618536 0x33f42248c8918aa 0xabc4458e21113a) (w 0x1dec437885d000e 0x5d43d987bb1296 0x3ec030807f0162 0xbc0038bad0696)) (q (w 0xda2030c015002e 0x1c00b811700fe 0x14dc3d18898810b 0x227440387b911fa) (w 0x1fc04289331146 0x18408b886f103e 0x1c5d68015002e 0x2dd40e382de8123)))) (q (q (q (w 0xabc26680911cbe 0x228c01787b90f42 0x1ecc4a5889d18aa 0xd2c43780851266) (w 0x45c03f8015175a 0x24600b800700c2 0x2442d985370139 0x252c47e88a3113a)) (q (w 0x21449987b30f72 0x540178bad10de 0x1c030811700fe 0x4141224061802e) (w 0x7cc128837100a2 0x251c1928c4f0f12 0x14614d82e11302 0x5c02880610111))) (q (q (w 0x3a2a00ac007002a 0x19243d9894b059e 0xddc02682c6802f 0x175451f404d800e) (w 0x16fc0478635095e 0xb3c65c845b000e 0x546c94051800e 0x1fe00a81f480c3)) (q (w 0x2160fe8967058d 0x146003837700a2 0x16cc3e4896f1dd1 0x3c8c028808f9c42) (w 0x160c00a806701f2 0xb0a028c8a300c2 0xb04241804f0736 0xee42148cb9023e))))) (q (q (q (q (w 0x5c026404f80aa 0x3ae429b8e95009b 0x1ae035864880cf 0x18c74a40919d72) (w 0x19e03380908127 0x1c02780931146 0x5401e404f80a2 0xddc00b80848123)) (q (w 0x14dc74a4017800e 0x16ca042ceb9002e 0x23a04ec64d129a 0x13c0488eb9010a) (w 0x13e150801500a2 0x188a028c8d300c9 0x884172819304fa 0x21668a806586ee))) (q (q (w 0x222a027c04f0111 0x1fc050c84b030e 0x18603088a3002a 0x24403fceb90405) (w 0x18402780750126 0x2a603a820280c3 0x222c43780830e61 0x5430b80911dc6)) (q (w 0x1864518061009e 0x234c756405180a2 0x33e2041c8d30152 0x124429b881900f6) (w 0x21bc77184b9127a 0x20c4258e950126 0x228c469801500ea 0x224027806100a2)))) (q (q (q (w 0x4dc16181ea809f 0xb041cc8021175e 0x15466484810572 0x2d3c1458dfa80a3) (w 0xf4a030c289000e 0x21bc00b807b0e62 0x20e4668da11e46 0x1ecc4a58e210cc5)) (q (w 0x20c06e819b0c9a 0x1c0288061119a 0xeb2028c015009e 0x4ea030c0630512) (w 0x2ebc00d80cb0762 0xe742d98cb90002 0x15423f88d1095e 0x1c73d87b31296))) (q (q (w 0x1846578015119a 0x249c050812c80c7 0x544668e7b0f62 0x1440308063195e) (w 0x36c028c8a3009e 0x228c5ab806680c3 0x186027805100c2 0x2ebc1cf801b03cd)) (q (w 0x11fc468841b0002 0x1440308055000e 0x2d5c030807f009e 0x6027807500a2) (w 0x6e1bb81fd0325 0x34845a781ab17cd 0x4028c0070512 0x9411e805e8003)))))) (q (q (q (q (q (w 0x2654186825519de 0x207c6e28f4f0632 0x239c42588071132 0x1d473d87b1124e) (w 0x228c6578015119a 0x582012c04f0002 0x45ab8015119a 0x224451804f004a)) (q (w 0xc3c02183ce8003 0x72423384b90ed6 0x1ecc4a58d6518d6 0x40c0f240258c96) (w 0x25bc437808f0376 0x10e03d81d10f92 0x11fc46684af0bc1 0x13e02a8015007a))) (q (q (w 0x1c03b89810086 0x4025807b002a 0x164c77181b280bf 0x1dc4c08015195e) (w 0x4025807b000e 0x4282808900be 0x17e64d85e08003 0x1ec44518927027d)) (q (w 0x53c40f8e7b052a 0xf404f804f119a 0x5400080e1000e 0x249c01488a2807b) (w 0x21bc24686490f62 0x2ac4c0888b007a 0xd423540298002 0x1d413a830d0d06)))) (q (q (q (w 0x207c1448028806b 0x1dec36d8b7b006a 0x1ef4498892711ce 0x3a43d987b10f76) (w 0x212c261848d0c92 0x2604451886f1116 0xf400080ab002a 0xd342db810c8053)) (q (w 0x32240748095061e 0x19244df80a5040e 0x21bc445884b091a 0x2ac00a80751146) (w 0x10a01ac17d0002 0xa401a829500ee 0x40708007007a 0x57c09d4029802a))) (q (q (w 0xba45c58d211f82 0xd600380290772 0x26fa01ecfc10051 0x2e04451834f1d72) (w 0x1c5a78303066a 0xa401e82890002 0x6540234035806a 0x39423f403d83d6)) (q (w 0x192c3d9894b00aa 0xd404888cd005e 0xd600a80010052 0xa4021c537029d) (w 0xd471040478002 0x44668228809f 0x32bc0ba4061802a 0x13c33187c912de))))) (q (q (q (q (w 0xd40148001008e 0xd600080428053 0xe642d4843705d5 0x13cc66580ed0252) (w 0x1e24030814f03d6 0xba46b78baf0772 0x12046eb84af09c2 0x15446982bd08fe)) (q (w 0xa40008015000e 0x11e15080288087 0x24e2027c0510051 0x212c75387b1124e) (w 0x13c40f80ab002a 0xa428288a30002 0x326a01ac0350053 0xe2023c0470086))) (q (q (w 0x25bc3248f7504ea 0x11c33187990f92 0x540008caf02e2 0xd4014804f0086) (w 0x56186892a8003 0x462000c0010111 0xa608f83771972 0xd61708299070d)) (q (w 0x3bc425b4039800e 0x13dc29e838704ce 0x228a021c2870a7e 0x10c325884b039e) (w 0x1ec01c800700f6 0x11e07189a08073 0x3454319873d0861 0x1a2027c07b000e)))) (q (q (q (w 0x13c0fb40519ae6 0xe644e80010072 0x76a027cc9d0861 0x13c02ac5050096) (w 0x1c29e853f1de2 0xe4025889c809f 0x72c451403980f6 0x1c021804f1d46)) (q (w 0xe444c807b0002 0xc7c01880ce8073 0x12bc14b403185c2 0x3ec40188ea30f32) (w 0x4003822f0c66 0x3fb475d40318072 0x228c42589951e9e 0x12f425f86651132))) (q (q (w 0x1ec43cc894b124e 0xa472580870f66 0xe400080070086 0x9740fd404f8062) (w 0x7dc5a94061850e 0x18e00088a31c5e 0x212a018c031009e 0x227444c88a3002a)) (q (w 0x10c40f8ea3006a 0x560188001000e 0x2264451816d1135 0xc400a8035913a) (w 0x15040778004802b 0x18cc5898947070e 0xc64c082e10532 0x21c7788bc30f31))))))) (q (q (q (q (q (q (w 0x1c00080430a7a 0x260421e8798809f 0x40038077010e 0x1c00a8031009e) (w 0x208c45140158072 0xc63d889271132 0x7ea01cc0011c96 0x3df46f8825d000a)) (q (w 0xb840d5831f02ee 0x4c00340058532 0x724205808a809f 0x19246448a4d0f66) (w 0x119c25c8007055e 0x40278b8f00cf 0x1a600a886f0696 0x1d619081af189d))) (q (q (w 0x13c25c8ea30f31 0x54437800100d2 0xaa002c007000a 0x8bc02c810f1586) (w 0x3dfc0da402b9352 0x64406a825d1a1e 0x16614c82e1063e 0x228c44d8e2f0b35)) (q (w 0x1994034c2df037a 0x1334265894b0f1a 0xabc32587990f66 0x3a8a03fc07b000e) (w 0x166003800100b2 0x94c1d1815701f5 0x402c8ea3063e 0x1403f829905c2)))) (q (q (q (w 0xd2c003801510de 0x1f244b78e0280b3 0x402c84b90cc6 0x1403d801510de) (w 0x12e40338662800b 0x16632487b31296 0x5ac00b86df03f5 0x540008377010a)) (q (w 0x5aa00bc007000a 0x9740d5800117e6 0x3252033c007050e 0x1fe02c8bcb19e6) (w 0x252c4378d2b18cd 0x19c32487b31262 0x20e00b8015050e 0x21bc042c001171d))) (q (q (w 0x198c0e4807f0117 0x252c43784b918d6 0x20c72587b31262 0x540008617002e) (w 0x1bb200bc591000a 0x3d3c370889d1b62 0x87c0e488a30816 0x16463586631796)) (q (w 0x108c03084b908ce 0xa1c0d5825d005a 0x544378495000e 0x249c4a589310fda) (w 0x7dc32587b30f62 0x1860028001002e 0x3fc44e86190a4d 0xc344458e210d06))))) (q (q (q (q (w 0x125445182a11096 0x207c00087ed10de 0x1fc296866280ff 0x249c4a5801510de) (w 0x1ecc3dd877b0f62 0x400b81f70c96 0x1a1200bc061000a 0x5c02c88a3004a)) (q (w 0x12543d8892700c2 0x1fb40fb886f0c96 0x5e00280150002 0x16cc43784b903f5) (w 0x97432487b31296 0x54003828700ce 0x1401c4025802e 0x162002c025002e))) (q (q (w 0x2604000850502d6 0x21ba00bc86f0696 0xdfc1394025802a 0x1b443ac870b0942) (w 0x319c331840b0032 0xb6c498894b0ed6 0x322452687b305ba 0x1c157864900b2)) (q (w 0x21400cc4670972 0x144c08591004a 0x1ecc4a58240804b 0x21c4c080410c9e) (w 0x4003802500ee 0x1600a8005002e 0xb840c887891c69 0x44c35c80b2802b)))) (q (q (q (w 0x17842d581990a0e 0x25bc1a58013018e 0x1c00a8b111cf6 0xbc200bc0050002) (w 0x2b1c05b86350866 0x240518ac30076 0x13dc29e8e7d1d56 0x3e400380290a7e)) (q (w 0x32cc16783868013 0x1400081210282 0x140048bb3004b 0x260038029002e) (w 0xe629f803b0415 0x1bc01c80c70049 0x5c00380290012 0x5e00c886e8013))) (q (q (w 0x4004816b0099 0x5a014c2a11146 0x164401480178116 0x126c23040098012) (w 0x229a014c0010fda 0x25f40228fed1b62 0x228c07f8f4f0f3a 0x212c00087ed1116)) (q (w 0x1b6c01482a10077 0x1ef44b789270ef6 0x50473d87b10f76 0x240028001009e) (w 0x201c7e58a228083 0x1ee447e881f1132 0x1c00a8b111cf6 0x11600480050002)))))) (q (q (q (q (q (w 0xe41748121070d 0x222c42e806f0b0e 0x1fb4003849b093a 0x14fc1c2404d8002) (w 0xe401284af0066 0x104026803b00de 0x1dec3d8892712de 0x39ec3de86db0f76)) (q (w 0x1400080450282 0x125400c40098012 0x1fb4020800910de 0x60a004c0010b22) (w 0x23f431540258002 0x54588864f0f72 0x1c00480050002 0x193a01cc0290067))) (q (q (w 0xa401c814100a6 0xa600480050002 0x940078b111db1 0x228c00480050002) (w 0x1a2012c00900c6 0x1e342d984bd097e 0x192404c87b31296 0x2403d8007055e)) (q (w 0x18c01280328073 0xce04580258012 0xce01980390051 0x940198f6300bd) (w 0x1ec00280010052 0x2600480350012 0x252c4c0850500f9 0x1dc5888e7b0f66)))) (q (q (q (w 0x1ec0028001000e 0x5ba012c0090096 0x201c44c881f028e 0x12fc25e82af05be) (w 0x1ee436b89810bc2 0x39ec3d9894b0cca 0x1c00480771622 0xa603d80050002)) (q (w 0x2a7c0eb813b0689 0x1a019c2e1064a 0xcc004403580aa 0x22019c005000e) (w 0x164400b8033006a 0xa200bc0091302 0x1e8402b80170696 0x1dc5888e7b0f72))) (q (q (w 0x1c012801700f6 0x1600480050002 0x2600080d7024d 0xb1a00bc5370009) (w 0x39c21086b9008e 0x3ec41178f5f014e 0x1c17080010aee 0x49c6f78008804b)) (q (w 0xb0c01e40098002 0xa655c853b0a72 0x25bc4a580fd0332 0x1c00486490f66) (w 0x26002834b0002 0x12bc07b87070015 0x192c3cc8f3d0f76 0x141c2818b11005a))))) (q (q (q (q (w 0x1c1708001001e 0x16c35c802500f6 0x2600b8009000a 0x1c43780190025) (w 0x40028009006e 0x14e4161400b8b22 0x132c16f81b91e96 0xa64437807100b2)) (q (w 0x1c170834b055e 0x1ecc4a585b30186 0xdc03d80990c92 0x1aa007c001000a) (w 0x2c0008005006e 0x2c2c42e40198012 0x7140a287ed100e 0x21bc26582df0382))) (q (q (w 0x1c1578019054e 0x30c3dc86d70696 0x19243d9894b0b66 0x1401b807b0132) (w 0x24005800f0022 0x164437400b8002 0xd2c00480370016 0x12004c0050002)) (q (w 0x1400380290102 0x1e64257801c8017 0x3e000815b010e 0x223c424819d112d) (w 0x249c2d98aaf097e 0x2643d987b11296 0x400781270c92 0x5c03d8009000a)))) (q (q (q (w 0x1b404b400b8016 0x9a005c0050016 0x14ec55c85390586 0x1e642578005000e) (w 0x24000800b0282 0x226a007c01700f6 0x212c16d86e10636 0x30c3d889271146)) (q (w 0x192c3d9894b0cca 0x5043cc800f097a 0x1ec00480010016 0x8e4324400b802e) (w 0x4002800b006e 0xc6c370400f802e 0x12e416d887b10e6 0x30c00784bd02ce))) (q (q (w 0x1ec44a589270b66 0xdc32480990f66 0x2400b807b0016 0x32004c0050002) (w 0x24740ef85391972 0x4014853b1bde 0x381c002400b800e 0x3e1708afa801b)) (q (w 0x34007817b1c95 0x240028001000e 0x5040114009802e 0x5c03d80050002) (w 0x2c44011400d8012 0x4003800d002a 0x2400b807b000a 0x3f743c482508013)))))))) (q (q (q (q (q (w 0x1c6f88191050a 0x5c11b400d8002 0xdc32487b31296 0x326c00080050012) (w 0x1ecc4a580170b66 0x400480370c92 0xa9c0a24009800a 0x3c588803e802b)) (q (w 0x1ec4c080011e3a 0x24002853700ee 0x21c0114019800e 0x1ec03b80010032) (w 0x2400380050a6e 0x3c7404382128033 0x5c03d8077012a 0x244c08019006e))) (q (q (w 0x2240008007000a 0xb8414c802a800b 0x6a004c6b900ea 0x73200bc06505d2) (w 0x39f200cc467092a 0x1574218801b82f2 0x32743198fb108b6 0x2ac6d080071d2a)) (q (w 0x6c240401d800a 0x8ca00dc39d08b6 0xb1c1cc834701e2 0x8406587bf03fa) (w 0x1c0e9801b1972 0x14fc00dc0050aba 0x2ac0038d150086 0x740028e951b42)))) (q (q (q (w 0x18d40b181228043 0xb407c84550876 0x6ac7bb805104ba 0x142ae8007050e) (w 0x9e00082148047 0xc15040298062 0x69c1748a9b03f2 0x7c5d78e7d000e)) (q (w 0x1bc0bc858700e6 0x1c011802908be 0x3a546d080ab0aba 0xe010801d000a) (w 0x9a00ec00103ed 0x1dc03d850503fe 0x1c00189810096 0x3eda001c0050156))) (q (q (w 0xd2c00980d502ca 0x3684055800905c2 0x40448007000a 0x7a408a89a08013) (w 0x40bb831f0356 0xa6400382e10156 0x16ca009c0051b42 0xc0008e21011a)) (q (w 0x140c210401f8112 0x4c00f86b90656 0x368400382e10156 0x1e2004c009000a) (w 0x2ac0038009037e 0x260028e951b42 0x9745638fef0059 0x157400382870356))))) (q (q (q (q (w 0x198c2d580a1000a 0x5ac32687b31296 0x2ac0008e2101f2 0xc4378da11d2a) (w 0x2400e80050112 0xc04540139146 0x4c2d9401f8112 0x1ecc4a580031c42)) (q (w 0x2400e80890c9a 0x6408e4013803e 0x2f145e58c6b1aca 0x1c2c880170972) (w 0x19343d9894b1262 0x5c03d81ee802f 0x19343d9894b0026 0x224001886f04ee))) (q (q (w 0x7c004801d000a 0x12c25c809c8027 0x7400f80131302 0x224001886f0012) (w 0x94001c0050156 0x4e29b80028013 0x41c35b822b0035 0x56c002855d0002)) (q (w 0x56c04d80030012 0x1fb2004c0090006 0x2404b40178002 0x9b412540098006) (w 0x1c17080011346 0x6e14c804f0033 0x4c04e80011d45 0x21bc4dc801b0972)))) (q (q (w 0xc0048037000e 0xa0411d401b8002 0xdc009884b002e 0x6c00080030012) (w 0x12e4140809c803f 0x4c425886f002e 0x2401b801b003e 0xe3c004c0030002)) (q (w 0x12d404e40178006 0x21c00b888b024e 0x342c282804b00ee 0x400380091302) (w 0x98006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1253497),(1,1884281),(2,991336),(3,1523833),(4,132502493569145),(5,1053969320692883546),(6,7822288785347307700345),(7,1040448624864485545),(9,1925241),(10,596757829619409930791941111898),(12,1053958873990758521),(14,12885893177),(23,16107503721),(27,127007821332569),(36,326709458002847760275808184320932503715896),(45,8892371098751280423105),(46,120),(61,15704498285),(68,124),(78,8633639242976119685176),(94,1144037462399762523),(95,123703447494741),(107,571996005854962411277636313209),(108,76775312954711436370075817),(160,864783497633407033),(184,16107765865),(207,628946084140091075087441788984),(216,1040448624864493751),(264,8523355134339774218392),(455,140203236335785),(859,1040442027056324760),(920,4612231013362437890104),(1154,5152311453301249089187822940962970),(1166,15503794326),(1416,819747501359702073),(1451,109962438058089),(1550,100065961246871),(1783,15503794359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x3e001800f000d 0xa005c00b0005 0x140b880179bde 0x36405e401b8012) (w 0x247460e80f3120a 0xc00080070d6e 0x5c4007800b0036 0x2e0098009000a)) (q (w 0x2c00982990031 0x74024819e801f 0x1ec0058037001e 0x1400081710026) (w 0xa005c0090006 0x140b8800b071e 0x6c406b40098012 0xc00382e100b6))) (q (q (w 0x240028b57005e 0x1400b8b568017 0xc00582110012 0x32005c0090002) (w 0x222a003c00705c2 0x1cc404e84b9002a 0xbc00880071622 0xdc009807b16ae)) (q (w 0x2c43780010006 0x222a002c009000a 0x504398809d017e 0x2c01b886f000a) (w 0xc000801300f6 0x2e80890012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h50 h58 h59 h61 h64 h89 h90 h105 h107 h108 h111 h114 h122 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4036,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1153 71),(R u6 Z1915 6),Z2840⟩,⟨⟨Z555,Z4134,Z555,Z555⟩,Z1394,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R Z760 u8 8),Z1531,(R u111 Z2412 111),Z3425⟩,⟨Z989,(R u1 Z1653 1),Z2691,Z3784⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4071,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1193,Z1952,(R Z2885 u64 64)⟩,⟨⟨Z616,(R (R Z4151 u50 50) u114 114),Z616,Z616⟩,(R u90 Z1416 90),(R (R Z2297 u47 47) u61 61),Z3298⟩,⟨(R u1 Z809 1),Z1562,(R (R Z2458 u47 47) u64 64),Z3572⟩,⟨Z1031,(R (R Z1743 u66 66) u114 114),Z2736,Z3829⟩⟩,⟨⟨⟨Z425,Z4089,Z425,Z425⟩,(R u57 Z1235 57),Z2017,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z651 6),Z4167,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1457,Z2340,Z3314⟩,⟨Z902,Z1582,(R (R u113 Z2537 113) u114 114),Z3619⟩,⟨(R u6 Z1071 6),Z1800,Z2783,Z3868⟩⟩,⟨⟨⟨Z501,Z4108,Z501,Z501⟩,Z1356,(R Z2059 u72 72),Z3178⟩,⟨(R u7 Z700 7),(R u90 Z1508 90),Z2366,Z3372⟩,⟨Z942,Z1615,Z2653,Z3707⟩,⟨Z1110,(R Z1850 u108 108),Z2813,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4042,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1163,(R u6 Z1923 6),Z2849⟩,⟨⟨Z564,Z4139,Z564,Z564⟩,(R u90 Z1404 90),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨Z775,Z1537,(R u111 Z2416 111),Z3443⟩,⟨Z998,(R u113 (R u65 Z1676 65) 113),(R Z2695 u114 114),Z3792⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4075,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1200,(R u7 Z1971 7),Z2896⟩,⟨⟨Z625,Z4155,Z625,Z625⟩,Z1420,(R u111 Z2304 111),Z3302⟩,⟨(R u65 Z830 65),Z1566,(R u111 Z2464 111),Z3578⟩,⟨Z1037,(R (R Z1768 u3 3) u43 43),(R Z2750 u125 125),Z3835⟩⟩,⟨⟨⟨Z451,Z4094,Z451,Z451⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2028,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨(R u70 Z667 70),(R Z1478 u125 125),Z2345,Z3318⟩,⟨Z911,Z1586,(R (R Z2615 u49 49) u59 59),Z3635⟩,⟨(R u6 Z1077 6),Z1820,Z2794,Z3876⟩⟩,⟨⟨⟨(R u107 Z507 107),Z4112,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2072 57),(R (R Z3182 u61 61) u64 64)⟩,⟨(R u111 (R u71 Z721 71) 111),(R u90 Z1512 90),Z2371,Z3378⟩,⟨(R Z950 u67 67),Z1623,Z2657,Z3733⟩,⟨(R u7 Z1120 7),Z1866,Z2818,Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4046,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1176,(R u70 Z1940 70),Z2856⟩,⟨⟨(R Z578 u108 108),Z4143,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1408,Z2237,(R u111 Z3257 111)⟩,⟨Z784,Z1544,(R u111 (R u107 Z2421 107) 111),Z3500⟩,⟨Z1002,Z1695,Z2700,Z3811⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4079,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1210 u72 72),(R u71 Z1991 71),Z2900⟩,⟨⟨(R Z631 u69 69),Z4159,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1434,Z2330,Z3306⟩,⟨(R (R (R Z870 u2 2) u26 26) u50 50),Z1571,Z2476,Z3602⟩,⟨Z1048,Z1775,Z2761,Z3858⟩⟩,⟨⟨⟨(R u90 Z459 90),Z4098,(R u90 Z459 90),(R u90 Z459 90)⟩,(R (R u90 Z1321 90) u122 122),Z2040,(R (R Z3078 u58 58) u64 64)⟩,⟨(R u70 Z674 70),Z1483,Z2357,Z3327⟩,⟨Z925,Z1593,(R u113 Z2623 113),Z3656⟩,⟨(R u70 Z1093 70),Z1832,(R Z2804 u114 114),Z3880⟩⟩,⟨⟨⟨(R u107 Z519 107),Z4117,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1380,(R Z2138 u58 58),Z3200⟩,⟨(R u71 Z729 71),Z1517,Z2377,Z3385⟩,⟨Z975,Z1634,Z2667,Z3756⟩,⟨(R u7 Z1130 7),Z1881,Z2824,Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4065,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1186 u8 8),(R u70 Z1947 70),Z2862⟩,⟨⟨Z596,(R (R Z4147 u50 50) u114 114),Z596,Z596⟩,(R u90 Z1412 90),Z2241,Z3293⟩,⟨(R Z790 u72 72),Z1552,(R u111 Z2432 111),Z3525⟩,⟨Z1013,Z1721,(R (R Z2721 u49 49) u61 61),Z3824⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4085,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1229 57),(R u111 (R u71 Z2002 71) 111),Z2908⟩,⟨⟨(R u6 Z641 6),Z4163,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u61 61),Z2335,Z3310⟩,⟨(R u90 Z882 90),Z1576,(R u121 (R u113 Z2528 113) 121),Z3615⟩,⟨Z1057,(R u107 Z1786 107),(R Z2776 u50 50),Z3862⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4102,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1346 u59 59),Z2048,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z682,Z1491,Z2361,Z3337⟩,⟨Z931,(R Z1610 u64 64),Z2639,Z3670⟩,⟨(R u70 Z1100 70),(R Z1846 u108 108),Z2808,Z3884⟩⟩,⟨⟨⟨Z551,Z4121,Z551,Z551⟩,Z1384,(R Z2143 u58 58),(R (R Z3207 u122 122) u125 125)⟩,⟨Z746,Z1522,Z2381,Z3413⟩,⟨Z980,Z1638,Z2681,Z3761⟩,⟨(R u71 Z1146 71),(R Z1901 u69 69),Z2836,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),(R u6 Z1918 6),Z2841⟩,⟨⟨Z556,Z4136,Z556,Z556⟩,Z1395,(R (R Z2168 u105 105) u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z761 u8 8),Z1534,(R u111 (R u107 Z2413 107) 111),Z3427⟩,⟨Z993,(R u1 Z1658 1),Z2692,Z3786⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4072,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1194,Z1958,Z2890⟩,⟨⟨Z618,(R (R Z4152 u50 50) u114 114),Z618,Z618⟩,(R u90 Z1417 90),(R (R Z2299 u47 47) u61 61),Z3299⟩,⟨(R u65 Z821 65),Z1563,(R (R Z2459 u47 47) u64 64),Z3574⟩,⟨Z1032,(R (R Z1744 u66 66) u114 114),(R u113 Z2738 113),Z3830⟩⟩,⟨⟨⟨Z434,Z4090,Z434,Z434⟩,(R u90 Z1306 90),Z2019,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨(R u6 Z653 6),Z1468,Z2341,Z3315⟩,⟨Z903,Z1583,Z2594,Z3620⟩,⟨(R u6 Z1073 6),Z1801,Z2787,Z3873⟩⟩,⟨⟨⟨Z503,Z4109,Z503,Z503⟩,Z1365,(R Z2060 u72 72),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z714 71),Z1509,Z2367,Z3373⟩,⟨(R Z945 u67 67),Z1616,Z2654,Z3708⟩,⟨(R u7 Z1113 7),(R Z1851 u108 108),Z2814,Z4018⟩⟩⟩,⟨⟨⟨⟨Z161,Z4043,Z161,Z161⟩,Z1167,(R u6 Z1924 6),Z2850⟩,⟨⟨(R Z575 u108 108),(R (R Z4140 u50 50) u114 114),(R Z575 u108 108),(R Z575 u108 108)⟩,(R u90 Z1405 90),Z2234,(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨Z777,Z1538,(R u111 Z2418 111),Z3446⟩,⟨Z999,(R u113 (R u65 Z1682 65) 113),(R Z2696 u114 114),Z3801⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4076,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1202,(R u7 Z1974 7),Z2897⟩,⟨⟨(R Z627 u69 69),Z4156,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R u111 Z2306 111),Z3303⟩,⟨(R u113 (R u65 Z834 65) 113),Z1567,(R u111 Z2469 111),Z3579⟩,⟨Z1039,(R (R Z1772 u3 3) u43 43),Z2753,Z3837⟩⟩,⟨⟨⟨(R u90 Z453 90),(R (R Z4095 u50 50) u114 114),(R u90 Z453 90),(R u90 Z453 90)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R Z2033 u8 8),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u70 Z668 70),(R (R Z1479 u89 89) u125 125),Z2346,Z3319⟩,⟨Z913,Z1587,(R (R Z2616 u49 49) u59 59),Z3641⟩,⟨(R u70 Z1086 70),Z1824,(R Z2800 u114 114),Z3877⟩⟩,⟨⟨⟨(R u107 Z510 107),Z4114,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1373 u123 123),(R u57 Z2074 57),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u71 Z723 71),(R u90 Z1513 90),Z2372,Z3380⟩,⟨Z951,Z1625,Z2664,Z3735⟩,⟨(R u7 Z1122 7),Z1869,Z2820,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4047,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1178,(R u70 Z1941 70),Z2857⟩,⟨⟨(R Z579 u108 108),Z4144,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1409,Z2238,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z786 u72 72),Z1547,(R u111 Z2422 111),Z3510⟩,⟨Z1003,Z1704,Z2703,Z3816⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4082,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1212 u72 72),(R u111 (R u71 Z1993 71) 111),Z2903⟩,⟨⟨Z633,Z4160,Z633,Z633⟩,Z1436,Z2331,Z3307⟩,⟨Z872,Z1572,Z2477,Z3610⟩,⟨(R Z1051 u69 69),(R u107 Z1777 107),Z2762,Z3859⟩⟩,⟨⟨⟨Z460,Z4099,Z460,Z460⟩,Z1322,Z2042,Z3096⟩,⟨(R u70 Z676 70),Z1484,Z2358,Z3331⟩,⟨Z926,Z1598,(R u113 Z2624 113),Z3661⟩,⟨(R u70 Z1095 70),Z1835,(R Z2805 u114 114),Z3881⟩⟩,⟨⟨⟨(R Z521 u67 67),Z4118,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1381,(R Z2140 u58 58),Z3204⟩,⟨(R u111 (R u71 Z730 71) 111),(R u90 Z1518 90),Z2378,Z3386⟩,⟨Z976,Z1635,Z2678,Z3758⟩,⟨(R u71 Z1139 71),Z1886,Z2829,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4066,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1187 u8 8),(R u70 Z1949 70),(R Z2880 u64 64)⟩,⟨⟨Z599,(R (R Z4148 u50 50) u114 114),Z599,Z599⟩,(R u90 Z1413 90),Z2242,Z3294⟩,⟨Z792,Z1553,Z2435,Z3545⟩,⟨Z1019,Z1724,(R (R Z2722 u49 49) u61 61),Z3826⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4086,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1231 57),(R u111 (R u71 Z2004 71) 111),Z2909⟩,⟨⟨(R u6 Z647 6),Z4164,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1451 u61 61),Z2336,Z3311⟩,⟨(R (R Z894 u66 66) u114 114),Z1578,(R u121 (R u113 Z2529 113) 121),Z3616⟩,⟨(R u6 Z1060 6),(R u107 Z1789 107),(R Z2778 u50 50),Z3863⟩⟩,⟨⟨⟨Z474,Z4105,Z474,Z474⟩,(R Z1347 u59 59),Z2049,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z686,Z1496,Z2362,Z3339⟩,⟨Z933,(R Z1612 u64 64),(R Z2645 u123 123),Z3689⟩,⟨(R u70 Z1102 70),(R Z1847 u108 108),Z2810,Z3885⟩⟩,⟨⟨⟨Z552,Z4122,Z552,Z552⟩,Z1385,Z2161,(R Z3208 u125 125)⟩,⟨Z749,Z1523,(R u111 (R u107 Z2409 107) 111),Z3415⟩,⟨Z981,Z1639,Z2682,Z3762⟩,⟨(R u71 Z1148 71),Z1905,Z2837,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1156 71),(R u6 Z1920 6),Z2846⟩,⟨⟨Z558,Z4137,Z558,Z558⟩,(R u90 Z1402 90),(R (R Z2169 u108 108) u122 122),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨Z771,Z1535,(R u111 (R u107 Z2414 107) 111),Z3434⟩,⟨Z996,(R u65 Z1670 65),Z2693,Z3787⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4073,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1196,(R u7 Z1962 7),Z2891⟩,⟨⟨Z619,Z4153,Z619,Z619⟩,Z1418,(R (R Z2300 u47 47) u61 61),Z3300⟩,⟨(R u65 Z824 65),Z1564,(R (R Z2460 u47 47) u64 64),Z3575⟩,⟨Z1034,Z1746,(R u113 Z2739 113),Z3831⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z4091,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u90 Z1307 90),Z2022,Z3052⟩,⟨(R u70 Z661 70),(R (R Z1476 u89 89) u125 125),Z2342,Z3316⟩,⟨Z905,Z1584,Z2601,Z3632⟩,⟨(R u6 Z1074 6),Z1804,Z2788,Z3874⟩⟩,⟨⟨⟨(R u107 Z504 107),Z4110,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1370 u89 89) u123 123),(R Z2061 u72 72),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z717 71),Z1510,Z2368,Z3375⟩,⟨(R Z947 u67 67),Z1617,Z2655,Z3710⟩,⟨(R u7 Z1116 7),Z1852,Z2815,Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4044,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1172,(R u70 Z1935 70),Z2853⟩,⟨⟨(R Z576 u108 108),Z4141,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1406,Z2235,(R u111 Z3245 111)⟩,⟨Z778,Z1541,(R u111 (R u107 Z2419 107) 111),Z3469⟩,⟨Z1000,(R u113 (R u65 Z1685 65) 113),(R Z2697 u114 114),Z3803⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4077,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1204,(R u7 Z1977 7),Z2898⟩,⟨⟨(R Z628 u69 69),Z4157,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1426,(R (R Z2327 u105 105) u125 125),Z3304⟩,⟨(R u113 (R u65 Z837 65) 113),Z1569,(R u111 Z2470 111),Z3589⟩,⟨Z1041,Z1773,Z2755,Z3840⟩⟩,⟨⟨⟨Z454,Z4096,Z454,Z454⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R Z2034 u8 8),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨(R u70 Z670 70),(R (R Z1480 u89 89) u125 125),Z2348,Z3320⟩,⟨(R Z921 u3 3),Z1588,(R (R Z2618 u49 49) u59 59),Z3644⟩,⟨(R u70 Z1089 70),Z1825,(R Z2801 u114 114),Z3878⟩⟩,⟨⟨⟨(R u107 Z513 107),Z4115,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2081 57),Z3198⟩,⟨(R u71 Z726 71),(R u90 Z1514 90),Z2374,Z3382⟩,⟨Z956,Z1626,Z2665,Z3737⟩,⟨(R u7 Z1124 7),(R Z1874 u5 5),Z2821,(R (R Z4025 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4063,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1181,(R u70 Z1944 70),Z2858⟩,⟨⟨Z580,Z4145,Z580,Z580⟩,Z1410,Z2239,Z3291⟩,⟨(R Z787 u72 72),Z1549,(R u111 (R u107 Z2425 107) 111),Z3512⟩,⟨Z1004,(R (R Z1716 u2 2) u50 50),Z2704,Z3817⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4083 u50 50) u114 114),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1213 u72 72),(R u71 Z1994 71),Z2906⟩,⟨⟨(R u6 Z635 6),Z4161,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1440,Z2332,Z3308⟩,⟨(R u90 Z873 90),Z1573,(R Z2487 u108 108),Z3613⟩,⟨(R Z1053 u69 69),Z1778,Z2767,Z3860⟩⟩,⟨⟨⟨(R u90 Z463 90),Z4100,(R u90 Z463 90),(R u90 Z463 90)⟩,(R Z1344 u59 59),Z2043,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z677 70),Z1485,Z2359,Z3333⟩,⟨Z928,Z1604,Z2630,Z3663⟩,⟨(R u70 Z1097 70),Z1837,Z2806,Z3882⟩⟩,⟨⟨⟨Z527,Z4119,Z527,Z527⟩,Z1382,(R Z2141 u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u111 (R u71 Z732 71) 111),(R u90 Z1519 90),Z2379,Z3388⟩,⟨Z977,Z1636,Z2679,Z3759⟩,⟨(R u71 Z1142 71),Z1892,Z2834,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4069,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1190,(R u70 Z1950 70),(R Z2881 u64 64)⟩,⟨⟨(R Z601 u5 5),(R (R Z4149 u50 50) u114 114),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u90 Z1414 90),Z2243,Z3295⟩,⟨(R u1 Z795 1),Z1555,Z2446,Z3546⟩,⟨Z1022,Z1730,(R (R Z2725 u49 49) u61 61),Z3827⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4087,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1232 57),Z2011,Z2910⟩,⟨⟨(R u6 Z648 6),Z4165,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1454 u61 61),Z2337,Z3312⟩,⟨Z898,Z1579,(R u121 (R u113 Z2531 113) 121),Z3617⟩,⟨(R u6 Z1065 6),(R Z1795 u67 67),Z2781,Z3864⟩⟩,⟨⟨⟨Z480,(R (R Z4106 u50 50) u114 114),Z480,Z480⟩,(R Z1348 u59 59),Z2051,(R (R Z3103 u108 108) u123 123)⟩,⟨(R u7 Z688 7),Z1497,Z2363,Z3341⟩,⟨Z935,(R Z1613 u64 64),Z2647,Z3690⟩,⟨(R u70 Z1103 70),Z1848,Z2811,Z3886⟩⟩,⟨⟨⟨Z553,Z4132,Z553,Z553⟩,Z1392,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨Z755,(R u90 Z1525 90),(R u111 Z2410 111),Z3417⟩,⟨Z982,Z1640,Z2683,Z3763⟩,⟨(R u71 Z1150 71),(R u6 Z1912 6),Z2838,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4041 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1158,(R u6 Z1921 6),Z2847⟩,⟨⟨Z561,Z4138,Z561,Z561⟩,(R u90 Z1403 90),(R u111 (R u107 Z2214 107) 111),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨Z772,Z1536,(R u111 (R u107 Z2415 107) 111),Z3437⟩,⟨Z997,(R u65 Z1673 65),(R Z2694 u114 114),Z3789⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4074,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1198,(R u7 Z1968 7),Z2893⟩,⟨⟨Z622,Z4154,Z622,Z622⟩,Z1419,(R Z2301 u61 61),Z3301⟩,⟨(R u113 (R u65 Z828 65) 113),Z1565,(R Z2461 u64 64),Z3577⟩,⟨Z1035,Z1752,(R u113 Z2745 113),Z3833⟩⟩,⟨⟨⟨(R u90 Z450 90),Z4093,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u90 Z1312 90),Z2025,Z3072⟩,⟨(R u70 Z664 70),(R (R Z1477 u89 89) u125 125),Z2343,Z3317⟩,⟨Z907,Z1585,Z2613,Z3633⟩,⟨(R u6 Z1076 6),Z1811,Z2793,Z3875⟩⟩,⟨⟨⟨Z506,Z4111,Z506,Z506⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2070 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z720 71),Z1511,Z2369,Z3376⟩,⟨(R Z948 u67 67),Z1620,Z2656,Z3713⟩,⟨(R u7 Z1118 7),Z1860,Z2817,Z4020⟩⟩⟩,⟨⟨⟨⟨Z187,Z4045,Z187,Z187⟩,Z1174,(R u70 Z1938 70),Z2854⟩,⟨⟨(R Z577 u108 108),Z4142,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1407,Z2236,(R u111 Z3247 111)⟩,⟨Z781,Z1543,(R u111 (R u107 Z2420 107) 111),Z3489⟩,⟨Z1001,Z1693,(R Z2699 u114 114),Z3806⟩⟩,⟨⟨⟨Z368,Z4078,Z368,Z368⟩,Z1207,(R u71 Z1988 71),Z2899⟩,⟨⟨(R Z630 u69 69),Z4158,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,Z2329,Z3305⟩,⟨Z845,Z1570,(R u111 Z2471 111),Z3591⟩,⟨Z1045,(R u107 Z1774 107),Z2757,Z3854⟩⟩,⟨⟨⟨(R u90 Z457 90),Z4097,(R u90 Z457 90),(R u90 Z457 90)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2038,(R (R Z3076 u58 58) u59 59)⟩,⟨(R u70 Z673 70),Z1481,Z2356,Z3321⟩,⟨(R Z924 u3 3),Z1590,(R (R Z2620 u49 49) u59 59),Z3654⟩,⟨(R u70 Z1091 70),Z1828,(R Z2802 u114 114),Z3879⟩⟩,⟨⟨⟨(R u107 Z516 107),(R (R Z4116 u50 50) u114 114),(R u107 Z516 107),(R u107 Z516 107)⟩,Z1375,Z2117,Z3199⟩,⟨(R u111 (R u71 Z727 71) 111),Z1516,Z2376,Z3384⟩,⟨Z973,Z1628,Z2666,Z3739⟩,⟨(R u7 Z1129 7),(R Z1875 u5 5),Z2823,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4064,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1184 u8 8),(R u70 Z1946 70),Z2859⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,Z1411,Z2240,Z3292⟩,⟨(R Z789 u72 72),Z1550,(R u111 (R u107 Z2427 107) 111),Z3519⟩,⟨Z1008,Z1720,Z2710,Z3823⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4084,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1215 u72 72),(R u111 (R u71 Z1999 71) 111),Z2907⟩,⟨⟨(R u6 Z638 6),Z4162,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1445,Z2333,Z3309⟩,⟨(R u90 Z876 90),Z1575,(R u121 (R u113 Z2525 113) 121),Z3614⟩,⟨(R Z1055 u69 69),(R u107 Z1780 107),Z2768,Z3861⟩⟩,⟨⟨⟨(R u90 Z466 90),Z4101,(R u90 Z466 90),(R u90 Z466 90)⟩,(R Z1345 u59 59),Z2045,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z679 70),Z1490,Z2360,Z3335⟩,⟨Z929,(R Z1609 u64 64),(R u113 Z2632 113),Z3666⟩,⟨(R u70 Z1099 70),Z1841,Z2807,Z3883⟩⟩,⟨⟨⟨Z550,Z4120,Z550,Z550⟩,Z1383,(R Z2142 u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨Z739,(R u90 Z1520 90),Z2380,Z3412⟩,⟨Z978,Z1637,Z2680,Z3760⟩,⟨(R u71 Z1144 71),(R Z1900 u69 69),Z2835,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R (R Z4070 u50 50) u114 114),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1191,(R u70 Z1951 70),(R Z2884 u64 64)⟩,⟨⟨Z612,(R (R Z4150 u50 50) u114 114),Z612,Z612⟩,(R u90 Z1415 90),Z2276,Z3297⟩,⟨(R u1 Z804 1),Z1561,(R (R Z2456 u47 47) u64 64),Z3551⟩,⟨(R Z1025 u5 5),(R (R Z1742 u66 66) u114 114),(R u113 Z2733 113),Z3828⟩⟩,⟨⟨⟨Z421,Z4088,Z421,Z421⟩,(R u57 Z1234 57),Z2016,Z2911⟩,⟨⟨(R u6 Z650 6),Z4166,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1456,Z2339,Z3313⟩,⟨Z900,Z1581,(R u121 (R u113 Z2532 113) 121),Z3618⟩,⟨(R u6 Z1069 6),Z1799,Z2782,Z3866⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z4107,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1354,Z2054,Z3158⟩,⟨(R u7 Z694 7),(R Z1502 u26 26),Z2365,Z3353⟩,⟨Z939,Z1614,Z2652,Z3696⟩,⟨Z1105,(R Z1849 u108 108),Z2812,Z4015⟩⟩,⟨⟨⟨Z554,(R (R Z4133 u50 50) u114 114),Z554,Z554⟩,Z1393,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3211⟩,⟨Z758,(R u90 Z1526 90),(R u111 Z2411 111),Z3422⟩,⟨Z985,(R u1 Z1647 1),Z2690,Z3764⟩,⟨(R u71 Z1152 71),(R u6 Z1914 6),Z2839,Z4035⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
