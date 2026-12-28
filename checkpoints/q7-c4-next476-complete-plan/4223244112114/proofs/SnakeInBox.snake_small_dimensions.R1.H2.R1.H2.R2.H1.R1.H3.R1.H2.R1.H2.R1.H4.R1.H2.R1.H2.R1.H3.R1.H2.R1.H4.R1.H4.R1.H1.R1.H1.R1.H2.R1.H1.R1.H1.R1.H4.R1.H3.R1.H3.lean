import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2460678 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178785) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 128657491050586) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138605) (lf 14698586269)) (node (node (lf 1302663) (lf 1089553) (lf 1302663) (lf 1302663)) (lf 4094009381) (lf 106115691421857) (lf 136905372803273)) (node (node (lf 819738705199775878) (lf 16912539772) (lf 819738705199775878) (lf 819738705199775878)) (lf 3691405331) (lf 128107668906183) (lf 132507192090799)) (node (node (lf 2080595991) (lf 102266661453876) (lf 2080595991) (lf 2080595991)) (lf 106115288703145) (lf 16040845519) (lf 17249050813))) (node (node (node (lf 73733) (lf 3309867) (lf 73733) (lf 73733)) (node (lf 26940786647049) (lf 131957099724906) (lf 26940786647049) (lf 26940786647049)) (lf 35738356244511) (lf 8523620447)) (node (node (lf 1543675923) (lf 14228168788) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 9445602263833815416992) (lf 130307900137643)) (node (node (lf 101715094446217) (lf 13422960712) (lf 101715094446217) (lf 101715094446217)) (lf 103366442524820) (lf 12175256455500821782594) (lf 1974385)) (node (node (lf 14966841503) (lf 119858981978166) (lf 14966841503) (lf 14966841503)) (lf 33539064487963) (lf 1080978823360118928) (lf 1153061708313116862))) (node (node (node (lf 1630343) (lf 3227973) (lf 1630343) (lf 1630343)) (lf 128104984289445) (lf 106115691405495) (lf 139652943691934)) (node (node (lf 29139004497941) (lf 17046741118) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 5167947843) (lf 7584194637)) (node (node (lf 120407060603027) (lf 16912621692) (lf 120407060603027) (lf 120407060603027)) (lf 12819292311) (lf 5436448837) (lf 9445818464107210014896)) (node (node (lf 864779649611399312) (lf 136351925076026) (lf 864779649611399312) (lf 864779649611399312)) (lf 104466155389082) (lf 46734747664404) (lf 3227907))) (node (node (node (lf 1679505) (lf 3318163) (lf 1679505) (lf 1679505)) (lf 102815948431523) (lf 9371810785588751548590) (lf 7248560196)) (node (node (lf 7822230220957885309060) (lf 13422878792) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132503030849709) (lf 4899528771) (lf 1135037413930401964)) (node (node (lf 270233571774644244) (lf 138548666662936) (lf 270233571774644244) (lf 270233571774644244)) (lf 66524816023605) (lf 6376005711) (lf 2039929)) (node (node (lf 2751766563) (lf 15436677192) (lf 2751766563) (lf 2751766563)) (lf 68723570810925) (lf 136903761928345) (lf 3211535)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 139652607492186) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472861) (lf 16980287645)) (node (node (lf 1695903) (lf 11274616837) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 106115691323553) (lf 1117024664621465800)) (node (node (lf 18143619768329) (lf 10201735192) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 128106595131529) (lf 140203907735759)) (node (node (lf 6375596055) (lf 119858847760436) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 53331750412361) (lf 69826438225983))) (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (node (lf 252224121671548936) (lf 136355548954736) (lf 252224121671548936) (lf 252224121671548936)) (lf 69823350956087) (lf 6376087631)) (node (node (lf 3422740499) (lf 1089632) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 5570601027) (lf 1071986469458493610)) (node (node (lf 7969822186296669536392) (lf 14630920282) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 129206375243971) (lf 508967238280806448)) (node (node (lf 53330676293663) (lf 131953610063926) (lf 53330676293663) (lf 53330676293663)) (lf 32439015923739) (lf 5704933443) (lf 141304358904001))) (node (node (node (lf 79791760533807327459983364) (lf 3211591) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123428) (lf 106115691372719) (lf 53332622835744)) (node (node (lf 83417800140907063963435012) (lf 10200743943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 5704851525) (lf 8389501005)) (node (node (lf 120409073901723) (lf 98966247473176) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558581) (lf 13758980293) (lf 9445818463007429755056)) (node (node (lf 3422855203) (lf 116561118134336) (lf 3422855203) (lf 3422855203)) (lf 35738222026781) (lf 14295802005) (lf 3326211))) (node (node (node (lf 1417373) (lf 3211631) (lf 1417373) (lf 1417373)) (lf 129205167055019) (lf 9371806279240076607646) (lf 16040927463)) (node (node (lf 30238650343447) (lf 14630838362) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766697) (lf 113812943986883) (lf 62129856929871)) (node (node (lf 1286299) (lf 102265856147496) (lf 1286299) (lf 1286299)) (lf 66524816023593) (lf 7449731147) (lf 16711884985)) (node (node (lf 3557105701) (lf 138551887888456) (lf 3557105701) (lf 3557105701)) (lf 95509714830349899919687708) (lf 136354006106264) (lf 3326223)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 16643981408) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401697964) (lf 138553096503452)) (node (node (lf 139273) (lf 12214255621) (lf 139273) (lf 139273)) (lf 12685025453) (lf 141300197728433) (lf 1925227)) (node (node (lf 252219172996694024) (lf 12080783412) (lf 252219172996694024) (lf 252219172996694024)) (lf 33538930286629) (lf 8560226109437932765320) (lf 131407411994799)) (node (node (lf 10805829783) (lf 131953475846196) (lf 10805829783) (lf 10805829783)) (lf 136902151184537) (lf 62128917192777) (lf 69826371108926))) (node (node (node (lf 1105927) (lf 3178813) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 139654620758136) (lf 101716168335525) (lf 101716168335525)) (lf 34638576148511) (lf 69825364451359)) (node (node (lf 10134659219) (lf 15704563818) (lf 10134659219) (lf 10134659219)) (lf 4058562945784431853606) (lf 6644392003) (lf 7584194667)) (node (node (lf 17044376608787) (lf 1884305) (lf 17044376608787) (lf 17044376608787)) (lf 252231819058266134) (lf 129207314768067) (lf 132507192074417)) (node (node (lf 87045020344130017658339344) (lf 105565599039546) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 270248416591036442) (lf 679955) (lf 141303956250817))) (node (node (node (lf 7379382255801213173892) (lf 3195211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034107016) (lf 105015911309487) (lf 811075)) (node (node (lf 99516339626131) (lf 12080021511) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446957) (lf 117111478853827) (lf 132507057873101)) (node (node (lf 981886983818403986) (lf 109961363914776) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558569) (lf 1712333) (lf 6577340466)) (node (node (lf 6644097059) (lf 128655746220096) (lf 6644097059) (lf 6644097059)) (lf 68723570860085) (lf 6375923735) (lf 3227913))) (node (node (node (lf 253969) (lf 3342703) (lf 253969) (lf 253969)) (lf 1053944579064422562) (lf 35738356162593) (lf 15503777959)) (node (node (lf 3691175955) (lf 1884295) (lf 3691175955) (lf 3691175955)) (lf 7084346957107568115856) (lf 1035941177349128326) (lf 69826438324303)) (node (node (lf 12684861589) (lf 11275075624) (lf 12684861589) (lf 12684861589)) (lf 106115288719541) (lf 14027448523) (lf 1153058409375531192)) (node (node (lf 99517145063587) (lf 15436775508) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187757) (lf 50033282596890) (lf 3277077)))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447494) (lf 16108011632) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9298023808193998979228) (lf 53332690034767)) (node (node (lf 1187977) (lf 12885426181) (lf 1187977) (lf 1187977)) (lf 15906349229) (lf 9445602264933595545776) (lf 495455339820105802)) (node (node (lf 119307817394327) (lf 12483436602) (lf 119307817394327) (lf 119307817394327)) (lf 270246767524986900) (lf 1663051) (lf 9372026984762366017710)) (node (node (lf 12819095707) (lf 102266795671606) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433495704) (lf 132505178595533) (lf 17249067199))) (node (node (node (lf 581639) (lf 3309887) (lf 581639) (lf 581639)) (lf 128104984289447) (lf 69823216672815) (lf 140202699612319)) (node (node (lf 1220629) (lf 16644087928) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 111063963566275) (lf 7315742765)) (node (node (lf 10404224882845128286226) (lf 16107315312) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819308727) (lf 1679437) (lf 141303419314385)) (node (node (lf 106113677910169) (lf 12483035194) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637226) (lf 46734814781461) (lf 3162371))) (node (node (node (lf 630829) (lf 3178833) (lf 630829) (lf 630829)) (lf 10994520702001000833058) (lf 140200551866527) (lf 7315677253)) (node (node (lf 117110136316053) (lf 12482723847) (lf 117110136316053) (lf 117110136316053)) (lf 91882494649641645491191824) (lf 954873085387358340) (lf 139104396091597)) (node (node (lf 4093878299) (lf 15436283928) (lf 4093878299) (lf 4093878299)) (lf 66524279136297) (lf 1941709) (lf 2089191)) (node (node (lf 11476983971) (lf 139650862661696) (lf 11476983971) (lf 11476983971)) (lf 35738221977629) (lf 6308806678) (lf 3260685))) (node (node (node (lf 9961593105864873607174) (lf 1105925) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234859) (lf 292768064666533920) (lf 132506789404841)) (node (node (lf 100615582834835) (lf 16107233392) (lf 100615582834835) (lf 100615582834835)) (lf 3557187619) (lf 43985364631620) (lf 13503584176538449985582)) (node (node (lf 2214846491) (lf 136350717116456) (lf 2214846491) (lf 2214846491)) (lf 106115288719529) (lf 14966972619) (lf 1024060)) (node (node (lf 810740302977712260) (lf 138552693194836) (lf 810740302977712260) (lf 810740302977712260)) (lf 103916399665309) (lf 14698504347) (lf 3162395))))) (node (node (node (node (node (lf 286739) (lf 3211553) (lf 286739) (lf 286739)) (node (lf 30239724199971) (lf 131956025983066) (lf 30239724199971) (lf 30239724199971)) (lf 106115557138589) (lf 16980336845)) (node (node (lf 1433735) (lf 1187973) (lf 1433735) (lf 1433735)) (lf 7315234853) (lf 141300197744829) (lf 136905372803241)) (node (node (lf 819742003734659206) (lf 17046683655) (lf 819742003734659206) (lf 819742003734659206)) (lf 3959840803) (lf 119311039013061) (lf 140203907735783)) (node (node (lf 4228112411) (lf 105565196386356) (lf 4228112411) (lf 4228112411)) (lf 106115288703129) (lf 8781650092566125297862) (lf 16980484285))) (node (node (node (lf 172037) (lf 3326251) (lf 172037) (lf 172037)) (node (lf 31338833158153) (lf 136355146301546) (lf 31338833158153) (lf 31338833158153)) (lf 69823350956091) (lf 6510338079)) (node (node (lf 1812111379) (lf 14630469637) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 1597507) (lf 131407411765419)) (node (node (lf 119309428007061) (lf 14227767313) (lf 119309428007061) (lf 119309428007061)) (lf 101167217803412) (lf 12175328513094859710530) (lf 62129856946257)) (node (node (lf 8191210140627843104918) (lf 12214599734) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576115755) (lf 1080978823225868432) (lf 141304359002361))) (node (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (lf 128105521160357) (lf 106115691405487) (lf 53332689952801)) (node (node (lf 46731190542357) (lf 1187847) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 5704818755) (lf 7584194605)) (node (node (lf 120409073885339) (lf 17046683665) (lf 120409073885339) (lf 120409073885339)) (lf 12282290327) (lf 7315529805) (lf 8892402629997261095088)) (node (node (lf 1335331) (lf 138550948364346) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 5704810516) (lf 3252619))) (node (node (node (lf 1286277) (lf 3244397) (lf 1286277) (lf 1286277)) (lf 129204227498147) (lf 9371810785588751548574) (lf 7248560164)) (node (node (lf 1237015) (lf 14227767303) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 5302198343) (lf 1135039063399170220)) (node (node (lf 10805813403) (lf 139648178307096) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 7449747535) (lf 17249018089)) (node (node (lf 3557072931) (lf 128656283091016) (lf 3557072931) (lf 3557072931)) (lf 68723570810909) (lf 136354006204616) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 1884256) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971885) (lf 138553096569036)) (node (node (lf 1695919) (lf 11275378728) (lf 1695919) (lf 1695919)) (lf 12684992683) (lf 141300197744817) (lf 1117024664621465768)) (node (node (lf 18143619751945) (lf 11274616849) (lf 18143619751945) (lf 18143619751945)) (lf 33538661834789) (lf 119311039013001) (lf 140203907735727)) (node (node (lf 6375858207) (lf 12080382004) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 62128917192783) (lf 8523726942))) (node (node (node (lf 1220741) (lf 3277107) (lf 1220741) (lf 1220741)) (node (lf 252227970163589128) (lf 138554572243056) (lf 252227970163589128) (lf 252227970163589128)) (lf 69823350956079) (lf 8523604059)) (node (node (lf 5570224147) (lf 1884165) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 6644342851) (lf 129758144315562)) (node (node (lf 7969822190145161576584) (lf 786449) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638307680279) (lf 129207314784459) (lf 62129789599792)) (node (node (lf 53328528777241) (lf 136351656640566) (lf 53328528777241) (lf 53328528777241)) (lf 2287666513556575436826) (lf 5704933395) (lf 141304224751857))) (node (node (node (lf 79791760605864921497911300) (lf 3227975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 106115691372703) (lf 53332622835744)) (node (node (lf 83418980732527781374738436) (lf 10201653272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416622121) (lf 5704884293) (lf 8389500973)) (node (node (lf 120409073868947) (lf 100065759117336) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813353) (lf 1679563) (lf 811091)) (node (node (lf 6644080675) (lf 119859653066816) (lf 6644080675) (lf 6644080675)) (lf 68723839311931) (lf 118761551593620) (lf 3350935))) (node (node (node (lf 1679517) (lf 3244399) (lf 1679517) (lf 1679517)) (lf 129205167022243) (lf 1581121) (lf 15638257863)) (node (node (lf 2080579607) (lf 786439) (lf 2080579607) (lf 2080579607)) (lf 132503030833321) (lf 127007083520195) (lf 62129856929839)) (node (node (lf 10805813397) (lf 105564391079976) (lf 10805813397) (lf 10805813397)) (lf 66524816023577) (lf 6375989319) (lf 141303956185273)) (node (node (lf 3557138469) (lf 139651399532616) (lf 3557138469) (lf 3557138469)) (lf 95509714830349899919622172) (lf 1794139) (lf 3178773)))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 16912449632) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808194401697948) (lf 138552693850268)) (node (node (lf 270353) (lf 12214902838) (lf 270353) (lf 270353)) (lf 15906250925) (lf 141300197728417) (lf 61030211084363)) (node (node (lf 252219172996677640) (lf 12214255633) (lf 252219172996677640) (lf 252219172996677640)) (lf 33538930286613) (lf 8560262138234951729288) (lf 140203773485263)) (node (node (lf 12819112095) (lf 136351522422836) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 101553310987325458780586000) (lf 69826371108926))) (node (node (node (lf 73735) (lf 3277117) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 139654889193596) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705591) (lf 8523604047)) (node (node (lf 10403094675) (lf 16107044869) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 13356277955) (lf 62129722712109)) (node (node (lf 50031738724379) (lf 15704342545) (lf 50031738724379) (lf 50031738724379)) (lf 279253966913847318) (lf 981897982156300482) (lf 141303419347177)) (node (node (lf 87046200935750735069642768) (lf 109963645616186) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 279255615845777434) (lf 6107586627) (lf 1157564759124410608))) (node (node (node (lf 7379454313395251101828) (lf 3244363) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1400875) (lf 105015911309471) (lf 811043)) (node (node (lf 117110136283283) (lf 12080701492) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446953) (lf 117111747289283) (lf 132507057873069)) (node (node (lf 1286173) (lf 116558433779736) (lf 1286173) (lf 1286173)) (lf 35737953558553) (lf 15906513101) (lf 2089209)) (node (node (lf 6644129827) (lf 131954281152576) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 6308905030) (lf 3178765))) (node (node (node (lf 385041) (lf 3252619) (lf 385041) (lf 385041)) (lf 1417261) (lf 35738222010401) (lf 1071984270166769830)) (node (node (lf 3691241495) (lf 15704342535) (lf 3691241495) (lf 3691241495)) (lf 8855234388183685070992) (lf 1646665) (lf 69826438324271)) (node (node (lf 1286293) (lf 15436415016) (lf 1286293) (lf 1286293)) (lf 101717107974313) (lf 14027448519) (lf 2072701)) (node (node (lf 99517413499043) (lf 128657088397396) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187741) (lf 423388398255423514) (lf 3326229)))) (node (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 16644882552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1564735) (lf 69825498701915)) (node (node (lf 1319057) (lf 12885991488) (lf 1319057) (lf 1319057)) (lf 8707709976289488486564) (lf 9445602264933595545760) (lf 495455339820105770)) (node (node (lf 101715094462601) (lf 12885426193) (lf 101715094462601) (lf 101715094462601)) (lf 252230719546621972) (lf 58829979623499) (lf 8855513644349823500462)) (node (node (lf 14966579355) (lf 105565330604086) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 132505178595529) (lf 17114718399))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (lf 101716168335497) (lf 69823216672799) (lf 139652943790286)) (node (node (lf 29138736029715) (lf 16912449541) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 1613893) (lf 68726792478797)) (node (node (lf 10404368998033204142098) (lf 16643981329) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416639143) (lf 5436448843) (lf 141303419314353)) (node (node (lf 106113677893785) (lf 15436562490) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637210) (lf 5704925252) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 3211601) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 10994736874783114616866) (lf 140200551833775) (lf 7315677221)) (node (node (lf 117110136348821) (lf 12483354682) (lf 117110136348821) (lf 117110136348821)) (lf 91882494649641645356941328) (lf 954875284410613892) (lf 139104396091565)) (node (node (lf 2214830101) (lf 128653061865496) (lf 2214830101) (lf 2214830101)) (lf 66524279136281) (lf 1695823) (lf 2089143)) (node (node (lf 93469629776035) (lf 116561655005256) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311925) (lf 136903762026697) (lf 3293453))) (node (node (node (lf 1302673) (lf 1089543) (lf 1302673) (lf 1302673)) (lf 3288703013) (lf 292768064398032928) (lf 136904835915977)) (node (node (lf 100615985504407) (lf 16643981319) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 43985364615176) (lf 132507192090855)) (node (node (lf 2214846487) (lf 138549740404776) (lf 2214846487) (lf 2214846487)) (lf 106115288719513) (lf 16040714443) (lf 8389492796)) (node (node (lf 810742502000967812) (lf 139652204838996) (lf 810742502000967812) (lf 810742502000967812)) (lf 139100906021045) (lf 122060489179290) (lf 3195163))))) (node (node (node (node (node (lf 548883) (lf 3244321) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 136354072559706) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 139101174472885) (lf 16980336797)) (node (node (lf 1695879) (lf 10200743941) (lf 1695879) (lf 1695879)) (lf 7315365933) (lf 106115691389105) (lf 132506789159081)) (node (node (lf 1253401) (lf 17046757502) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 128107132035269) (lf 132507192058063)) (node (node (lf 6375596059) (lf 109963242962996) (lf 6375596059) (lf 6375596059)) (lf 136902151184565) (lf 1712209) (lf 140754468831420))) (node (node (node (lf 303109) (lf 3178801) (lf 303109) (lf 303109)) (node (lf 2066251531580122365960) (lf 138554169589866) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738356211759) (lf 69825498701903)) (node (node (lf 3422724115) (lf 14630821978) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 4765294659) (lf 130857723322570)) (node (node (lf 6789122479188201341064) (lf 14228267092) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366241058964) (lf 113813212455107) (lf 62129789829200)) (node (node (lf 1318945) (lf 15436529718) (lf 1318945) (lf 1318945)) (lf 34638576115739) (lf 696403) (lf 141304359002353))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 40134926082057) (lf 40134926082057)) (lf 128105521160329) (lf 106115691405471) (lf 6510329936)) (node (node (lf 46732801155093) (lf 1105937) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 46734412161093) (lf 68727060930637)) (node (node (lf 102815008776339) (lf 17046839422) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552431766) (lf 7315497029) (lf 9445818464107209818288)) (node (node (lf 2617548835) (lf 139650460008506) (lf 2617548835) (lf 2617548835)) (lf 35738222026805) (lf 14564368581) (lf 3260675))) (node (node (node (lf 1417349) (lf 3342701) (lf 1417349) (lf 1417349)) (lf 129205167038635) (lf 9371810785588751483038) (lf 6577225764)) (node (node (lf 30238247673875) (lf 14228185172) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849705) (lf 5302181955) (lf 1957999)) (node (node (lf 10537361557) (lf 98967321215016) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 5302214727) (lf 17249018041)) (node (node (lf 29140078370853) (lf 131954818023496) (lf 29140078370853) (lf 29140078370853)) (lf 95507501207548606221221916) (lf 119311240331416) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 15704342624) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971869) (lf 119860996178076)) (node (node (lf 927837191354318982) (lf 12080021509) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218155) (lf 141300197744801) (lf 1117020816129196200)) (node (node (lf 252219172996694036) (lf 11275477032) (lf 252219172996694036) (lf 252219172996694036)) (lf 33538661834773) (lf 8560262142083443769540) (lf 140203773485287)) (node (node (lf 3468267126628559306774) (lf 15436513332) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115288604825) (lf 53331750395977) (lf 8523726910))) (node (node (node (lf 1351813) (lf 3211577) (lf 1351813) (lf 1351813)) (node (lf 252227970163572744) (lf 139654083887216) (lf 252227970163572744) (lf 252227970163572744)) (lf 69823350956063) (lf 6376087583)) (node (node (lf 3422773267) (lf 1884293) (lf 3422773267) (lf 3422773267)) (lf 7449468967) (lf 5033746499) (lf 130857655943338)) (node (node (lf 7969822190145161560200) (lf 1187936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253966913945638) (lf 129206509461699) (lf 62129655382064)) (node (node (lf 53330676293661) (lf 138550679928886) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205636650) (lf 745555) (lf 141304224751809))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 140200686117039) (lf 6510215200)) (node (node (lf 99516071190675) (lf 11274616839) (lf 99516071190675) (lf 99516071190675)) (lf 62125695688745) (lf 97926090784102505085681668) (lf 110016824881924623630434348)) (node (node (lf 837756402579759250) (lf 102264782405656) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813337) (lf 15906480331) (lf 811059)) (node (node (lf 2886000675) (lf 12885688384) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 6376022039) (lf 3178761))) (node (node (node (lf 1679533) (lf 3285391) (lf 1679533) (lf 1679533)) (lf 837765199746654370) (lf 35738356260913) (lf 128108608413863)) (node (node (lf 3691192343) (lf 1106016) (lf 3691192343) (lf 3691192343)) (lf 132504104607917) (lf 127007486189767) (lf 69826572574799)) (node (node (lf 12684894365) (lf 116559507521576) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 7449731143) (lf 141303956054201)) (node (node (lf 88253503491431971867082756) (lf 119860995244116) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95509714816837451367415836) (lf 51683154083914) (lf 3195157)))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 17046683744) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808194401632412) (lf 1826911)) (node (node (lf 401425) (lf 12482723845) (lf 401425) (lf 401425)) (lf 12684992677) (lf 141300197630113) (lf 59930565173323)) (node (node (lf 88520954929301) (lf 12215001142) (lf 88520954929301) (lf 88520954929301)) (lf 33538661720085) (lf 8560262142083443769480) (lf 140203773485231)) (node (node (lf 14966595743) (lf 138550545711156) (lf 14966595743) (lf 14966595743)) (lf 9150449853405433594024) (lf 101553901283135817486237712) (lf 17249067247))) (node (node (node (lf 188423) (lf 3309885) (lf 188423) (lf 188423)) (lf 128104447402149) (lf 69823216705583) (lf 8523603999)) (node (node (lf 10403111059) (lf 16107217008) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 13624713411) (lf 8389501035)) (node (node (lf 50031738740763) (lf 15704662122) (lf 50031738740763) (lf 50031738740763)) (lf 279253416822489110) (lf 1053955576194228418) (lf 132507057856689)) (node (node (lf 87046201075363972919820304) (lf 116560715481146) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105016045559963) (lf 6107586579) (lf 1157564759124410560))) (node (node (node (lf 368669) (lf 3293515) (lf 368669) (lf 368669)) (lf 58827831894059) (lf 140200551866551) (lf 7181459523)) (node (node (lf 99516339658901) (lf 12214255623) (lf 99516339658901) (lf 99516339658901)) (lf 91880723694654925561987088) (lf 117111747322053) (lf 139104127639757)) (node (node (lf 2214830107) (lf 119856968712216) (lf 2214830107) (lf 2214830107)) (lf 66524816023607) (lf 1679557) (lf 2040039)) (node (node (lf 11208532131) (lf 136352327729216) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 6308904982) (lf 3195149))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (lf 3288703019) (lf 35738221944865) (lf 136905372803303)) (node (node (lf 84022336846697872777953286) (lf 15704580202) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691421747) (lf 44535120453701) (lf 13503521126143666798638)) (node (node (lf 1548445) (lf 128654135607336) (lf 1548445) (lf 1548445)) (lf 101717107974297) (lf 14966989007) (lf 1024108)) (node (node (lf 99517413531813) (lf 131955623329876) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472891) (lf 14967070923) (lf 3162391)))) (node (node (node (node (lf 873787397950718084) (lf 3195179) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 16913318012) (lf 1384489) (lf 1384489)) (lf 35738356244535) (lf 53332690034719)) (node (node (lf 1450129) (lf 13422862408) (lf 1450129) (lf 1450129)) (lf 1433647) (lf 9445602264933595480224) (lf 495455339819909162)) (node (node (lf 101715631349909) (lf 12886089792) (lf 101715631349909) (lf 101715631349909)) (lf 270246767524872212) (lf 58829979639883) (lf 9372026984762097385646)) (node (node (lf 12819095703) (lf 109963377180726) (lf 12819095703) (lf 12819095703)) (lf 34638710399019) (lf 132505178579145) (lf 17114587327))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (lf 128105521160359) (lf 96111964126363120197550110) (lf 122610177917086)) (node (node (lf 46730922074131) (lf 16912523388) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 4899512387) (lf 68726792478765)) (node (node (lf 102815008792731) (lf 16644186232) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 5167996997) (lf 132506789224625)) (node (node (lf 725166411895472272) (lf 128655343566906) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844155546) (lf 5704925204) (lf 3195139))) (node (node (node (lf 1286289) (lf 3244369) (lf 1286289) (lf 1286289)) (lf 102816082665643) (lf 140200551833759) (lf 6644342821)) (node (node (lf 7822122132367603810436) (lf 12885426183) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318524526761) (lf 954875284611965060) (lf 1080994218401956012)) (node (node (lf 4093911069) (lf 131951596797976) (lf 4093911069) (lf 4093911069)) (lf 35737953542185) (lf 5436465227) (lf 1892535)) (node (node (lf 1351717) (lf 119860189937736) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 119311307448473) (lf 3326221))) (node (node (node (lf 1433745) (lf 1106053) (lf 1433745) (lf 1433745)) (lf 4094042157) (lf 292766964886405152) (lf 136904835915945)) (node (node (lf 100615985488019) (lf 16644104312) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 128106595147973) (lf 140203907735787)) (node (node (lf 4228128799) (lf 139649252048936) (lf 4228128799) (lf 4228128799)) (lf 136902151184567) (lf 14966972615) (lf 17249050861)) (node (node (lf 1368103) (lf 14630518874) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 14698586317) (lf 3244315))))) (node (node (node (node (node (lf 548899) (lf 3277089) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 138553095848026) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 139101174472877) (lf 16980287693)) (node (node (lf 1433759) (lf 10201636888) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 141300197744825) (lf 136904835670185)) (node (node (lf 18143619768341) (lf 10200743953) (lf 18143619768341) (lf 18143619768341)) (lf 92484965266054652776169490) (lf 128107668906181) (lf 132507192058031)) (node (node (lf 4228112407) (lf 116560312827956) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 53331750412365) (lf 2089087))) (node (node (node (lf 565253) (lf 3211569) (lf 565253) (lf 565253)) (node (lf 252227970163589156) (lf 139653681234026) (lf 252227970163589156) (lf 252227970163589156)) (lf 35738356211743) (lf 69825498701855)) (node (node (lf 1812127763) (lf 786437) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 5033730115) (lf 130857723322538)) (node (node (lf 7969714099905612644488) (lf 14630469649) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 129206509478091) (lf 62129789829168)) (node (node (lf 53328528793625) (lf 128655075131446) (lf 53328528793625) (lf 53328528793625)) (lf 34638576050203) (lf 6107603027) (lf 141304359002305))) (node (node (node (lf 79790579942186610048679940) (lf 3162439) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 6789194545579406164104) (lf 140200686117051) (lf 6510329888)) (node (node (lf 46732801187861) (lf 1187975) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 5167980613) (lf 68727060930605)) (node (node (lf 120407194820755) (lf 92369177608216) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 14027432139) (lf 9445818464106941382832)) (node (node (lf 2885984291) (lf 109964048269376) (lf 2885984291) (lf 2885984291)) (lf 35738222026797) (lf 14564368533) (lf 3293443))) (node (node (node (lf 1679493) (lf 3162479) (lf 1679493) (lf 1679493)) (lf 129204361715875) (lf 9371810785588483047582) (lf 7248314404)) (node (node (lf 1677910035) (lf 14630469639) (lf 1677910035) (lf 1677910035)) (lf 132504104607919) (lf 12027628456416746422278) (lf 69826572574827)) (node (node (lf 12684861595) (lf 100066832859176) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 6375989323) (lf 16712016057)) (node (node (lf 3020234789) (lf 136352864600136) (lf 3020234789) (lf 3020234789)) (lf 95509714830349899919687724) (lf 136354006204568) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 16107044960) (lf 100617059377319) (lf 100617059377319)) (lf 7084401006900703232156) (lf 138553096568988)) (node (node (lf 1187857) (lf 12080685108) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 106115557105825) (lf 1117024664621220008)) (node (node (lf 252215324504653832) (lf 12080021521) (lf 252215324504653832) (lf 252215324504653832)) (lf 29140480991253) (lf 7969930299079227113608) (lf 131407411994831)) (node (node (lf 10805829787) (lf 128654940913716) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 62128917192781) (lf 8523595838))) (node (node (node (lf 1613957) (lf 3309881) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 138555109113976) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148527) (lf 69825364451407)) (node (node (lf 3025491222364862709779) (lf 15704342533) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449600047) (lf 6644359235) (lf 1941613)) (node (node (lf 1269787) (lf 1884177) (lf 1269787) (lf 1269787)) (lf 279253966913945622) (lf 129207314800843) (lf 141303419363561)) (node (node (lf 53330676293657) (lf 139650191573046) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205636634) (lf 680003) (lf 141304224686273))) (node (node (node (lf 6198790635083801870468) (lf 3162443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123400) (lf 140200686117023) (lf 876643)) (node (node (lf 117108257235091) (lf 11275395112) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446959) (lf 112713432342723) (lf 139104396091627)) (node (node (lf 981871590655615122) (lf 105563317338136) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136309) (lf 14027432133) (lf 679987)) (node (node (lf 3422871587) (lf 15436611648) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 5570617367) (lf 3211529))) (node (node (node (lf 918828892453732484) (lf 3309935) (lf 918828892453732484) (lf 918828892453732484)) (lf 1053937981860438178) (lf 35738356260897) (lf 16040911015)) (node (node (lf 2080563219) (lf 1884167) (lf 2080563219) (lf 2080563219)) (lf 132504104607913) (lf 1035941177416278150) (lf 69826572574767)) (node (node (lf 1319069) (lf 119858042454056) (lf 1319069) (lf 1319069)) (lf 94298575369917379513745432) (lf 7449862223) (lf 136904835801273)) (node (node (lf 95119098552483) (lf 14227865684) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187765) (lf 51683154083866) (lf 3227925)))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 15705358442) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298010295745849426076) (lf 6510338139)) (node (node (lf 663569) (lf 12483338298) (lf 663569) (lf 663569)) (lf 15906218149) (lf 7121298999747529801888) (lf 61030076801099)) (node (node (lf 119307280507029) (lf 12482723857) (lf 119307280507029) (lf 119307280507029)) (lf 270246767524986916) (lf 8560262142083443753096) (lf 9372026984762366017742)) (node (node (lf 10671579287) (lf 139650057355316) (lf 10671579287) (lf 10671579287)) (lf 9150418326558640242840) (lf 114912858317001) (lf 17249067231))) (node (node (node (lf 319495) (lf 3277119) (lf 319495) (lf 319495)) (lf 97318121824393) (lf 69823216705567) (lf 140202699612367)) (node (node (lf 84672462880915) (lf 16643981317) (lf 84672462880915) (lf 84672462880915)) (lf 12819243183) (lf 13624729795) (lf 7315742797)) (node (node (lf 50031738707987) (lf 16107044881) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091735) (lf 1053962173398221003) (lf 141303419347153)) (node (node (lf 106113677910173) (lf 119859250413626) (lf 106113677910173) (lf 106113677910173)) (lf 105015911211163) (lf 1744981) (lf 1157564758855909568))) (node (node (node (lf 630813) (lf 3342667) (lf 630813) (lf 630813)) (lf 58827831861283) (lf 140200551866543) (lf 7181459491)) (node (node (lf 117108525703317) (lf 12214919222) (lf 117108525703317) (lf 117108525703317)) (lf 91882494582086001678942224) (lf 918844288368394372) (lf 139104127639725)) (node (node (lf 1946378261) (lf 10201333784) (lf 1946378261) (lf 1946378261)) (lf 31339772715033) (lf 15906480325) (lf 2039991)) (node (node (lf 11476967587) (lf 138551351017536) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 5503500310) (lf 3244301))) (node (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (lf 3020251173) (lf 292768064666533936) (lf 132506789404873)) (node (node (lf 87421443301523) (lf 16107044871) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 44535120437257) (lf 13503584177088541343790)) (node (node (lf 1302559) (lf 131952670539816) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 16040730831) (lf 8389492796)) (node (node (lf 774711505958748292) (lf 136353669906516) (lf 774711505958748292) (lf 774711505958748292)) (lf 103916399665325) (lf 14967070875) (lf 3277079)))) (node (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 17047535742) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244527) (lf 6510338127)) (node (node (lf 1712273) (lf 14227767301) (lf 1712273) (lf 1712273)) (lf 3288719403) (lf 9445602264933327044768) (lf 486447590205374506)) (node (node (lf 119307817394325) (lf 13422362641) (lf 119307817394325) (lf 119307817394325)) (lf 103366442524836) (lf 58829979607107) (lf 9372022478413690945710)) (node (node (lf 14966579351) (lf 116560447045686) (lf 14966579351) (lf 14966579351)) (lf 34638710399003) (lf 941365585509941392) (lf 140203773386943))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (lf 128104447402121) (lf 96114251522628260181950494) (lf 139652943790238)) (node (node (lf 46732801122323) (lf 17046683653) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 46734412128323) (lf 8389533805)) (node (node (lf 102814874558611) (lf 16912449553) (lf 102814874558611) (lf 102814874558611)) (lf 12819292327) (lf 7315497035) (lf 9445818464107210014928)) (node (node (lf 864779649745649808) (lf 131953878499386) (lf 864779649745649808) (lf 864779649745649808)) (lf 103366643761306) (lf 46734747664404) (lf 3219847))) (node (node (node (lf 1417361) (lf 3342673) (lf 1417361) (lf 1417361)) (lf 129204361732267) (lf 7084410014100092207262) (lf 7315431461)) (node (node (lf 7822230220957683957892) (lf 12886007872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751783085) (lf 1630279) (lf 9298240007368015970476)) (node (node (lf 4093878293) (lf 136349643374616) (lf 4093878293) (lf 4093878293)) (lf 35737953542169) (lf 5436465223) (lf 139654621610166)) (node (node (lf 29139809902627) (lf 13422559304) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311901) (lf 136903762026649) (lf 3162383))) (node (node (node (lf 1695889) (lf 1187845) (lf 1695889) (lf 1695889)) (lf 7315267629) (lf 106115691421873) (lf 128108608430249)) (node (node (lf 711652314142883974) (lf 16912449543) (lf 711652314142883974) (lf 711652314142883974)) (lf 3691405347) (lf 114912455614601) (lf 132507192090831)) (node (node (lf 6375612447) (lf 100067638165556) (lf 6375612447) (lf 6375612447)) (lf 101717107875993) (lf 16040714439) (lf 141304224653501)) (node (node (lf 30239321546787) (lf 15436824666) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 16980336853) (lf 3277083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28d61a783551305 0x28d44cd836112fd 0x28e61a3831f146f 0x266c51dc36912cd) (w 0x28fe1b0899a947b 0x4aa520c0d90b95 0x12d43524a4386fe 0x291e3f08078948b)) (q (w 0x21dc3f04a498f7e 0x292e00480790f7a 0x1dda526c4c913bd 0x10cc3c64a4f87b6) (w 0x294e1f783ba94a3 0x295636b86d500dd 0x16c3dc88750fa5 0x31c52cc00914af))) (q (q (w 0x297629886aa94b7 0x1f5252fc7b90011 0x298e02d8a618f7e 0x15340374a658fc2) (w 0x153635386ad0532 0x295a533c60300dd 0x1e1252bc00903d6 0x29344f74a698f2a)) (q (w 0x29ae076832e949b 0x16f2536c4c30cc1 0x3144c54a6f8172 0x12ec3324a7192ae) (w 0x29d612e83bc94e7 0x1ab253bc6b5149d 0x1ac434d4a798df6 0x9ac3564a7b8c9e)))) (q (q (q (w 0x213c43a883c94fb 0x2a0614f825894ff 0x1efc3de86510011 0x72e0e587e11507) (w 0x1ba542c5a70ea1 0x1b1c02d4a878802 0x13243324a898d8a 0x2a362aa806e9517)) (q (w 0x2a3e17a834b0635 0x2a4617b83d1062d 0x207e3ff886d103d 0x1e9c549c4050f09) (w 0x2a5e2d3889e952b 0x16fa54cc7030e8d 0x21cc4254a9b8b4e 0x2a7e3a58664953b))) (q (q (w 0x2a8601280230635 0x21cc40b4aa385ee 0x2a9e203806e954b 0x1e3a554c2ef0941) (w 0x111c5294aab8c36 0x2abe30a878e955b 0x2a6e01380231535 0x16fa558c3cb0ef1)) (q (w 0x9c0118ab38b4a 0x2ade1fd83ba956b 0x126a55cc2ef093d 0x1e2a55dc40506e2) (w 0x15b43c54abd8dda 0xfd41dd4abf8ba6 0x149629284b89583 0x1fea561c6210f1d))))) (q (q (q (q (w 0x4ec3f08ac590ee 0x15bc3c64ac780f2 0x6842334ac98f1e 0x1fe643a87f89597) (w 0x1e2a566c6db00dd 0x18943258acf8ac6 0x2b4e160808c95a3 0x2b3256acab5113d)) (q (w 0x1b643a44acd8db2 0x2b663ae88aa95af 0x2b6e2c886150c95 0xc6a56ec59109f5) (w 0x1afc3ba4adf85ea 0x16b430b85ee95c3 0x2b962c8864a95c7 0x1fa2573c41b1585))) (q (q (w 0x125a3f4c0790f96 0xc7a574c38105de 0xe045544aeb87de 0x2b3e2b08ace9553) (w 0x2bb6012802315bd 0x20da577c6bf0eed 0x1e421e87e510da 0x3b456c8890887b)) (q (w 0x2b66214878e906f 0x1d544554af18c42 0x10a43c64af3916e 0x2bde35a88ae95eb) (w 0x191a57cc4331585 0x19e43a14afb8c2e 0x2bfe372878a95fb 0x2bb2580c2c3049d)))) (q (q (q (w 0xbbc24c4aed869e 0x2c160b78acc9607 0xc82583c74b1515 0x18145334b09880a) (w 0x2c2e3c2840714cf 0x2c3658586db14cd 0x2a9a587c55509b5 0x18245664aa78812)) (q (w 0x181c5534b118f0a 0x1042589c7af1622 0x136a208c41300d2 0x213a209c4b50a92) (w 0x2184437484f90ea 0x2c5603c86f50fce 0xc6258bc4c90cc1 0xf6c3bc4b19818a))) (q (q (w 0x2c763a489389637 0x297a58fc6b50ee9 0x12ec2884a5f8f76 0x2c8e20d83b89643) (w 0x1f52592c2a904b1 0x3142de4a499492 0x16a594c5a5164f 0x2c843304b2b8fa6)) (q (w 0x1ac458b4b2189be 0x2743d28a98965b 0xf1418b4a99813e 0x2aca597c36105ee) (w 0x30418c4ab3818a 0x2cce2c887249663 0x11f259ac0ed0661 0x1a7a59bc28104f6)))))) (q (q (q (q (q (w 0x242538699164a 0x202c3dd87b91036 0x72417e830103da 0x2a643708742964b) (w 0x274030805f0e06 0x1dd44a04b39813e 0x1f2c42b4b3b8cbe 0x189430d88230a42)) (q (w 0xa9c12c84a70a7a 0x1e345288277038e 0x9de34d86990f16 0x1d1c3d78af11239) (w 0x27459d82770dca 0x251432f864f013e 0x175a13bc9351672 0x9dc49647cb81da))) (q (q (w 0x19e41258213122a 0x774498809d0132 0x208e3bb894084ef 0x244424b83c3080a) (w 0xd541a7841b123a 0x1d3c1988335068e 0x251219ac09d0136 0x2cf63108b3b8eb2)) (q (w 0xcd649683350baa 0xe1c57584771239 0x2464488828104f6 0xbf417a832b164a) (w 0x8740ee88c310fe 0x11b424b891c964b 0x1cb448883190786 0x24842f1859101b2)))) (q (q (q (w 0x944092867f0172 0x24b404e809b0132 0x299403c446d8836 0x24742148b3a94cb) (w 0x2c94196846d071a 0x242407187610c9e 0x77432f833501da 0x19fc06c85e288db)) (q (w 0xd3c12881251222 0x3b4484846d068e 0x26c04c833501c6 0x197c3b081dd013a) (w 0x188c213818c866b 0x1e40d680f10262 0x1ef43f1805b0012 0x1eec3df87c30fa6))) (q (q (w 0x8144098815102e 0x247413d82a50dd2 0x16441c6872d0e4a 0x24842f484c7097a) (w 0x71412582470cfe 0x264047833503fa 0x774461887f013a 0x197c3b08931043a)) (q (w 0x21dc3de4131925a 0xcd60048815031b 0x24e4098875d1229 0x4c6498893504ee) (w 0x19e433086b11271 0x1ac433042778c9e 0x25022f1c64f08db 0x1abc35a87490f5e))))) (q (q (q (q (w 0x193c330809f013a 0x1efe2f1893904ee 0x1d1c370877f0771 0xbf437289190e86) (w 0x119c214832d0f1a 0x18402f87bf123a 0x27c04e807d00f6 0x2ce44a28347122a)) (q (w 0x24d413b85e31272 0x834109826f04a2 0x4c413b824b03fa 0x27404c807d00be) (w 0x17e49881dd126a 0x2cd203ec4290659 0x2444484813185ea 0xd1c1c48393122a))) (q (q (w 0x92c12881fd0426 0x24c402f893d0cfa 0x17e0ee809d0132 0x245413bc0ed0221) (w 0x9da33ec34706ee 0x1d5c48a427786ae 0x6ac48482770dc3 0x1ee43dd87d300b6)) (q (w 0x21fc04785b10012 0x177c484892d1186 0x1ddc1e1831e84ef 0x19f40d7891c8eff) (w 0xbf43a8467d870a 0x1eee1fd89190f73 0x19f43bf831f1282 0x193c13b8757122a)))) (q (q (q (w 0x7840f381dd126a 0x131c32f81e91222 0x2424022892d097a 0x243426489250bbe) (w 0x30c52c427780be 0x230c43f808f017a 0x132c26185a50b7a 0x176c2f089251212)) (q (w 0x7840f382771242 0x1dda13bc05f121a 0x1dfe4a0867d8d6a 0x27435786b11639) (w 0x1db43b78661013e 0xc8a3b6c9350c9e 0x16942df876f8172 0x24942e383228f7f))) (q (q (w 0x77413b876d0f7e 0x17c48681e91222 0x11f4110811284ef 0x1982110c36d035e) (w 0x1db632786b70996 0xf0c20282211239 0x16ac52c42218ede 0x1eec48a47bf8b52)) (q (w 0x1eee0918375064a 0xc943dd83c31045 0x16f432f80b90646 0x16940ee85e70b76) (w 0x244413b864f124a 0x24d402f890d03d2 0x204e06c83228f87 0x242449681dd0441))))))) (q (q (q (q (q (q (w 0x7740f489111026 0x243449a83c30efe 0x1f0c13b893d00be 0x7a448881dd063e) (w 0x2512110c05f121a 0x16bc52f48138eb6 0x1f0e2e387c29047 0xc9258ec4c70cc1)) (q (w 0x7a448881dd0f86 0xc923e1c05f121a 0x87c23b4b2581b2 0x1d3c48c841d065a) (w 0xd1c0ee87bb07f6 0x24741ba89150786 0x2444327877f0706 0x204a3ddc3c303d2))) (q (q (w 0x24b2409c4790846 0xfec48c8813035e 0x11ac1cc867d1282 0x7a448883c3068e) (w 0x8843e187bb1212 0x24d402f890d04ee 0x2474202877e8443 0x24443e183c30442)) (q (w 0x24d402f890d03d2 0x8861b884a080bf 0x2b7213bc5910e59 0x18843c5477f8992) (w 0x198a3e1c6e70f77 0x16942de48138c9e 0x24d63d287849233 0x1e2a56ec4231555)))) (q (q (q (w 0x16943a84b358dce 0x192a59fc2fd1673 0x1d544984b41834e 0x193c35a86629687) (w 0x2d1e20d878e968b 0x16445a4c6170c89 0x2d362d285ba9697 0x16ea5a7c6e50e85)) (q (w 0xb4c3934b518992 0x2d5607685d496a7 0x1752596c64f1659 0x6bc3234b578b4a) (w 0x2d6e0f4831a96b3 0x1de25aec1e90639 0x2e448c4b5f8786 0x2d8e3c1849c96c3))) (q (q (w 0x2d965aa875b1229 0x174a5b3c2f50ea1 0xf141d74b6989be 0x2db63ac893096d7) (w 0x1ee03f807b0c82 0x191203fc1e9062d 0x31418d4b6f8b22 0x2dce35786a496e3)) (q (w 0x2743a3877d0e85 0x12ec2e54b75813e 0xe5406c839896ef 0x11be2378646872b) (w 0x2dda5bcc0d30649 0x4bc2f74b778172 0x2df617a831696f7 0x1de25bfc5c90a1d))))) (q (q (q (q (w 0x1abc3ba4b8187a2 0x1b9435787449707 0x2d7c24b4b858eea 0x2dfe5bf8126970f) (w 0x19925c4c5ad16a9 0x185c2ea4b8b83ba 0x10cc3c74b8d8b5a 0x2d8e5b18744971f)) (q (w 0x186c5c8c5ad0ba9 0x165459a85229727 0x17b42e9853b095a 0x21dc43a885110b2) (w 0x2b3c03c87e10fbe 0x23c3238645034e 0x1e2c15785ad1186 0x17a42798ac30c36))) (q (q (w 0x14ee49687611212 0x106c48e87af16c5 0x1e3c49c81af0dca 0x26c5b786470f16) (w 0x2d925b1c09f013a 0x24b45b2c5ad0c2e 0x14ee29d89451212 0x24f25cacb6f1271)) (q (w 0x199a29dc53b1686 0x1d1435786cf00be 0x1e2c2e984f50dca 0x17e04f809d0c8a) (w 0x1fdc48e8ad901e9 0x1f9402f886d0f5e 0x174c2b280a700f2 0x230c04785ed0bde)))) (q (q (q (w 0x2b0c0c3878b055e 0x2e4c5ca85ad0c2e 0x185c2ee8921020a 0x17c5b6894480bf) (w 0x24b430686110a76 0x17e494805d00c2 0x1d4227ac6570ea1 0x1e229dc3a50d2e)) (q (w 0x1ac440946578fc6 0x2476211878c8d2f 0x1e325b6c5a716a1 0x1843084b938dca) (w 0x1e2c4a2461180ba 0x24c45ba8a990dca 0x184449689290c2e 0x4e459781b09533))) (q (q (w 0x24443fd880703d2 0x1f9406c887710da 0x38c03c81270fc2 0x29c0c08155055e) (w 0x1e3c48485d50ad2 0x2d8c2f685ef0c8e 0x19dc48689210f16 0x16b430b8a990cf2)) (q (w 0x230c04d8099011e 0x1d644a2892900be 0x24f4308892d1262 0x12b427346119686) (w 0x21cc42585d30bda 0x1e3c0be80790fc6 0x1e2c37786ed0c8e 0x186c5b788c3011e)))))) (q (q (q (q (q (w 0x38c5bf47fb8b5a 0x24242e985d509be 0x185c5b78b651242 0x24e43fd89450b5a) (w 0x26c04c892d0c22 0x183402f8929013e 0x193202ec05d00c2 0xeea02fc591035e)) (q (w 0x106c3c64061816a 0x13e626484f88c23 0xe3424b47fb8b22 0x2a6637286a69273) (w 0x2d8e17a834f065d 0x2a3a5b2c15d0c8d 0xb4c3964a8f83d2 0x2dfe361866296eb))) (q (q (w 0x1fda5cac2f7062d 0x1e407a87e510da 0xf5c17c83168fef 0x32400481b103ca) (w 0x1fb43de880500b6 0x243443b88730faa 0x19fc1a388491096 0x56c288812509ce)) (q (w 0x38c050855f02f6 0x1754322864709be 0x264047887f0ba6 0x24c4461809f0136) (w 0x2cf405c8921020a 0x132c26484c30b7a 0x169449685bb0976 0x24c402e85ff124a)))) (q (q (q (w 0x143c33585168f7b 0x12ec26485e71242 0x27c04c85bb0f7a 0x24c42ff89250b4a) (w 0x219a02ecb4300ba 0x1bd43e9866b90ea 0x1b2456782af00b6 0x57414286bf0d6a)) (q (w 0x191432387bb1586 0x21fc31087790eea 0x24b402e8941011e 0x14d202ec9311676) (w 0x21d43ef408f896a 0x1ef63278a168a6b 0x201617b82f51331 0x26d44d98b6d136d))) (q (q (w 0x219e01f8ad29097 0xbf443fc41d0659 0x24862a9859e9187 0x24c64de83cb13a1) (w 0xc8c18f817101b9 0x2b4e2af85d29283 0x1ba59dc61f0c96 0x11da59ec6090c0e)) (q (w 0x28544dc82d30846 0x1e3a5a1c971141e 0x2e6621d8b978c6a 0x17625cdcb650ef1) (w 0x15b40d88b9d81da 0xabc21d807915a2 0x21d43ef878f0f16 0x1f6443688070fa6))))) (q (q (q (q (w 0x118c04384608fa7 0x1ac03486dc88c3 0x2e7e211899a88c7 0xeba5d0ca510f1a) (w 0x13325d1c2fd0866 0x2e9633186670ca2 0x1532423c875108d 0x2e9e1e083b902ce)) (q (w 0x1bc357859d0e85 0xfcc1f889f90eee 0x127c24b87af0786 0x14525d4c9251142) (w 0x44432580430b0a 0x176426f8ba9034a 0x16b44f64bab8c42 0x2ebe35f89f4975b))) (q (q (w 0x143a5d8c3c30eed 0x27c25d9c4bb0b0a 0x58c0de4bb58eba 0x7f41234bb7831e) (w 0x2eee05983ba9773 0x2ef61dd8bb7092d 0x1e2a5dfc26b0771 0x9941de4bc18c36)) (q (w 0x2f163dd89ee9787 0xeea5e3c67f13e1 0x12440308103032e 0x124c03081029793) (w 0x2f143728ba90322 0x1d644f84bcb93ea 0x2f3e14483b8979b 0x125c03081910205)))) (q (q (q (w 0x1c843d9406187ea 0x2f2c4728bb500c2 0x27ec4728bb5178e 0x2f245e689f10eaa) (w 0x442030cbb511ca 0x1344a980ed06b6 0x3b44a94bc98086 0x2eee5dd801c9797)) (q (w 0x27c25e8c1d90771 0x6943234bd38eaa 0x1ecc1fa849717ab 0x1ba5ebc9ef0e42) (w 0xa2413787430da2 0x6ec32583b90b0a 0x27d45d481a50926 0x754337821117ae))) (q (q (w 0x188433f8251049e 0x27bc5e689fb0ebe 0x2f4c49288a1009a 0x1afc5d84ba9976a) (w 0x1e9c4fa89f9177a 0x2f5e5d489250f52 0x1c845de83f50f65 0x1b945d54bbd924a)) (q (w 0x27d44f785e7178a 0x27ec3af867f177a 0x254c076835b17ae 0x267c5e989f71752) (w 0x13ac4f84ba9976a 0x2eec26785290972 0x1bc57581f104de 0x2284059816501be)))))))) (q (q (q (q (q (q (q (w 0xba417188e5124a 0x2ea424883b90776 0x2eee02681249757 0x19ca5dec1d703f5) (w 0x1b945ebc5d909be 0x19fc4f78bc50c42 0x7f45e689fb0ebe 0x2eec4a980ed0662)) (q (w 0xc844c382f5069e 0x2f4c4fb80611756 0x124424a8bb5133e 0x1e245eb40619752) (w 0x2f1c12844958dca 0x2ea61a7831703ba 0x2ee25d5c6b113e5 0x17843b84bb983ba))) (q (q (w 0xbd45d44bd78d0e 0x12641e183ef130e 0x27dc0268bb5133e 0x1e125d4c06117ae) (w 0x1afc4fc8bd987ea 0x1d2c5904bdb8d5e 0x1982590c5d50bb2 0x19c428884bb0396)) (q (w 0x20fc5d281dd049a 0x3c403c87e110ee 0x16142c78b2101e6 0x1c9c39686ed0dde) (w 0x27c43ac89fb0c42 0x27d45ed8bc713de 0x1345d482c905de 0x13cc491889f11c6)))) (q (q (q (w 0x72e0308bb5133e 0xbd418b8bb90661 0xfbc0d289871792 0x267c24c849f0786) (w 0x21dc41f4ba9976a 0x21cc40b8204907f 0xccc19787e305fe 0x1f8e31a878900f2)) (q (w 0x2c8426f82370ce5 0x1d7c37787e30bb2 0x2f342c2856313f6 0x238c393872d0dca) (w 0x2f6c164821d1246 0xd6c5d482ef13ea 0x254c0768bd313ee 0x1845da899f0396))) (q (q (w 0xf0c1dc4061978e 0x8de13483b88397 0x1f8e15182a10659 0x209a40bc8731081) (w 0x210616a805b14c2 0x210a530c67f0929 0x634004484390c2 0x298653089f0831b)) (q (w 0x43c08880c10369 0x21d440387cd0096 0x1e43f287df10da 0x1e2a060c6210c66) (w 0x10e421d80c114c2 0x7f4471889f1246 0x27ec076832f0662 0x11ac2798347179a))))) (q (q (q (q (w 0x2ed44cf82f5043a 0xe344a98381130e 0x154c3a3406180c2 0x1c344f840c18e82) (w 0x154e3a58660836b 0x18ac3efc5ad0ba5 0x16c43087da94c3 0x2c863108b6e8fb7)) (q (w 0x27ec4f7806113b6 0x2b844fc4ba9979a 0x2f1e1f187789773 0x2a225e4c43914c9) (w 0x189c3c74a499492 0xcb25edc43b1513 0x16a5eec2af055a 0x1dd45efc6c90d96))) (q (q (w 0x1e43f088770faa 0x248c44f88e315a2 0xbd41a78bdd17b6 0x6943264be1978e) (w 0x198c32786f497c7 0x16c430828110de 0x1e42c687770fce 0x694568864b17be)) (q (w 0x2f6c44f83ef15d2 0x2e6c23587d30f76 0x10e449188e30c42 0x1844ed89ef1586) (w 0x2ed44cf87af13f2 0x2ea44fa87a913f6 0x2f840d28b868fa7 0xbbc3dd87d3130e)))) (q (q (q (w 0x27e44f787a913f6 0x27dc5d489f50f5e 0x1f4e5da899f17a6 0x1f8443b87d517bd) (w 0x227c4718b8780f2 0xbd45ee8bc71246 0x18942b1864497bf 0x2e1a5efcbdb17be)) (q (w 0x1e343c584390c4a 0x248c44f88e317be 0x1dd45c3cbc717b6 0x1f4c1a38381130e) (w 0x1ebc4fd89f913de 0x267c5d489f50f52 0x2f344fd47d3976a 0x2f96146826e97bf))) (q (q (w 0x1bc5f3c5270d49 0x63c0b189f3011a 0x294c37286e70d5e 0xb8c174872b0e5a) (w 0xfbc24c849b0592 0x1f4c47289251142 0x2f8c24f4be997be 0x2f6c5e38a4897c7)) (q (w 0x152c533860c9493 0x27e41fa849b02de 0x1cb435786a51492 0x27cc5f182c905d2) (w 0x1b9437786ed0dce 0x227c47189251142 0x261c5ef87d31246 0x1844ed859117d2)))))) (q (q (q (q (q (w 0x29225f1cbb5133e 0x6944fc864b0c4a 0x1f8c24c849f07ea 0x2f8c392872b0592) (w 0x2fa44c382f5069e 0x248c44f88e30b22 0x1844ed8bdf0fa6 0x2ed44cf8bd313ee)) (q (w 0x14d629a807880c3 0x2f1c3c68ad11791 0x1ddc29c828317b6 0xbd41a78be1062e) (w 0x6944c389f900de 0xfbc1fa83f307e2 0xbbc24c849f0786 0x2494450806113ea))) (q (q (w 0x267c491889f11c6 0x27dc5ef87d3176a 0xee2030c9ef17a6 0x29543c24a4984ca) (w 0x1b44369806e9793 0x6945f089ee97c7 0x27dc5da899f093a 0x261c5ef87d317a6)) (q (w 0x27d417780610702 0x2e1c4f74bd39752 0x2f7c5e983c30eee 0x261c5da899f068e) (w 0x1e12030c0610702 0xfd424e8b05960a 0x2494450806113f2 0x2ea44fa82ef0fa6)))) (q (q (q (w 0xeea030cbdf178a 0x1aec02d419b8336 0x21dc3ea87750d7a 0x2f1c37880790fc2) (w 0x1f560b1849a8fa7 0x29aa3f0c04d0259 0x9943554b87869a 0x2f1629785829753)) (q (w 0x2f4e297870f0d49 0x1d225efc1fd0659 0x12825f0c7410aee 0x14bc3524be98376) (w 0x2fb6367878497d7 0x2fbe1fa8b050941 0x27ea5f8c52f0d55 0x27bc030844715ce))) (q (q (w 0x2fce57089f480c3 0x4aa5fac6e70f19 0x1ebc5f74bf7809a 0x184c036841897df) (w 0xd7c23c441982ea 0x7b43314bf9835e 0x104a5fdc74d05fe 0x15240474413805e)) (q (w 0x2ede04d8bb6811f 0x7da0fcc02d03f1 0xb40fd41f7805a 0x137601784dc83f7) (w 0x136a26bc02f09ad 0xfc10b44db805e 0x86e01f821a842f 0x3820dfc09b037d))))) (q (q (q (q (w 0xf408140e18056 0x85601f82148207 0x40210cc03f0431 0xf407f4101807a) (w 0x6f604d81bc81ff 0x142540c2751501 0x26c0e040518076 0x13e01d804e8383)) (q (w 0xbca178c09d05e1 0xac06f409d813a 0x37601580dc81bf 0x167a179c09f0b41) (w 0x27c2d1459f813e 0x14e01d80528b43 0x13ba26cc02f09b1 0x10427844ef8082))) (q (q (w 0x168e0178b0e89e3 0x2baa04fc09f1241 0x1eb45ec4921870a 0x2ef61448bbc961f) (w 0x12a064c0230191 0x25c2ca404b8042 0x11e01080468b2b 0x164a024c0210091)) (q (w 0x9c2664593812e 0x139e01c84e6899b 0x812103c037040d 0xd407a4205806e) (w 0x7b601281ec81eb 0x32a16ac09505a9 0x24c0d940cb8046 0x6c604981b08367)))) (q (q (q (w 0xb5a16dc09505b5 0x25416c42d7812a 0x2f5e1c98bd685b3 0x2c12586c7af1619) (w 0x193c542409b8136 0x1f063e08008950b 0x223e2c7c50011 0x1f2400447c78f8e)) (q (w 0x1f263ec805a8013 0x16a3ebc7d700b5 0x1f9403c405b8fba 0x1e63f380788fb3) (w 0x1fd2183c82b060d 0x21d440d47dd90ea 0x1f9e43b87ec8fcb 0x20723f6c8771019))) (q (q (w 0x21dc42847f590ee 0x1f4643987d0901b 0x203a3f7c8730fdd 0x21cc3e0480f90e6) (w 0x1f1643687c48f83 0x1f623e4c86d0f91 0x218440447d990da 0x206e43088549013)) (q (w 0x1e23e3c8610f8d 0x20ec3f9407990c2 0x2641d80088fe7 0x7202dc83b00b5) (w 0x21400e403d807a 0x207643c801c810b 0x72018c0310039 0xfc00e403b8076))))))) (q (q (q (q (q (q (w 0x106020801c807f 0x72040c0810039 0x231400e40838106 0x20ee463801c9057) (w 0x72428c8e90039 0x233c00e485591b6 0x21b6478801c90c3 0x72439c8cb0039)) (q (w 0x238400e487591a6 0x21e647a801c90ef 0x72462c9050039 0x23b400e48c791fa) (w 0x233e480801c9197 0x72469c8d70039 0x239400e48d791be 0x7647c801c91b7))) (q (q (w 0x232008c0110119 0x5404640138026 0x23643e808c802b 0x11a025c0330095) (w 0xcc02440478066 0x12e048804a8093 0x122023c091008d 0xa402840498122)) (q (w 0x13e014804e80a3 0x2ef2029c02900a5 0x7c40e487d805a 0xc643d8030903b) (w 0x20aa01dc0290075 0x220c41d482b9102 0x236441808c9077 0x2142441c4411581)))) (q (q (q (w 0x225c42a4851914a 0x2186445886090ab 0x21ca436c8ad10d9 0x223c43a4873910e) (w 0x21de44e887690eb 0x231243cc8b110f1 0x22e446348879182 0x231645488ca9163)) (q (w 0x234a45ec8bd119d 0x226c46b48c79126 0x233e45088da9197 0x2fea00ec8b50039) (w 0xa3435648d385ea 0x14c425c48d78d4a 0x10741a8847691b7 0xbdc1ae807e91bf))) (q (q (w 0xc8414a81f680ff 0x239606988e18646 0x17d430088d700dd 0x23b60f48a9091d3) (w 0x23922e7c5cf0661 0xa1c35348e5802e 0x1ec2fe88e891e3 0x255407689a080f7)) (q (w 0x23d6476897e91d3 0x3fa029c09900a5 0x1ccc3524099833e 0x20432040ff8e5e) (w 0x22431d48f9810a 0x21c320463b8c7e 0x23f62c0871d0c7f 0x240635f86b51441))))) (q (q (q (q (w 0x21e4482c64f0cc1 0x26c456c89989523 0x2c1635a86609583 0x24145134bbd8f7a) (w 0x26a459a89a697b3 0x1ad45134bfb971e 0x2e7a5eccbd917fb 0x266a5cfc78f171e)) (q (w 0x2b025ffc4230866 0x15f42784ac1973e 0x1ab446b826c8afb 0x1a922bcc08b0af2) (w 0x2f8c3534b9f97c6 0x2e3c5184c0184d6 0x6f2601c9ab1382 0x1141164c05832a))) (q (q (w 0x1ad44d34c0786da 0xd6c1ac89469813 0x259c1b6894a9817 0x100c1904c0b9816) (w 0x141c3a14c0d81b6 0x162c53245038a06 0x6ac0d38c0f8b1e 0x28a44af86470c8a)) (q (w 0x22dc50888fb1276 0x304e1358ba69823 0x107460ac3cb08ed 0x306612f86a8982f) (w 0x282260dc2fd0659 0x27f260eca150c2e 0x307660e86210c56 0x17ba03fc3c500fd)))) (q (q (q (w 0xbdc0f48317073e 0x26842d28365183f 0x1e3c4cf896712fe 0xd3c4b34c21971e) (w 0xd944bf4c2392ca 0x307a611cc2306b2 0x25ac4c189cb0b4a 0x307e3c784231392)) (q (w 0x30964b583651305 0x30941b4836112c9 0x175260fcc1f184b 0x309e32389fd0b4e) (w 0x38c6138b9113d9 0xb2411381fd068a 0xf0c24d8499034a 0x2e4617b81e9062e))) (q (q (w 0x41c52387e70191 0x17542b6815b0146 0x174c2de86470bde 0x234448789890b4e) (w 0x292a3f3c9871316 0x129c0508c278ca6 0x1d442b685bb0b7a 0x16b42e985ed0baa)) (q (w 0x25b448588cd12de 0x1f9c17b8aa31722 0x1e3c3c58437086a 0x10d43f34b91983e) (w 0x2f042f7878f026a 0x261c4c589890b4e 0x1574525413586ca 0x194432986450146)))))) (q (q (q (q (q (w 0x1d442de85ef0bda 0x1e3c21b84351853 0x16b446688891216 0x25b44b2896f05ee) (w 0x4d65c8813512e2 0x15741578ac5148d 0x28c5c8c1810272 0x1e3c322864702b6)) (q (w 0x16f42f785ed0baa 0x245c4db85a71782 0x4d44dc89b511b2 0x30ae1e18b94826b) (w 0x30b632381a50936 0x201c0d881550bdd 0x19143238acf0fb2 0x30b41b18c2f8b4e))) (q (q (w 0x7a43c78437086a 0x20040d84c2d80fe 0x1fc61689d49863 0x24ec50289c11326) (w 0x27dc508897911f6 0xf3452c4135826a 0x17bc32980a302ae 0x132c26185bd062e)) (q (w 0xd9417b85bb0ea2 0x28244cb81e90b5a 0x250c4be89c513f6 0x307451888bf1206) (w 0x255c61789549867 0x2d6a464c8c9120e 0x23264648907818a 0x15b405d8651184d)))) (q (q (q (w 0x16b42e9831b0ea2 0x238c4f6895303d2 0x23263c588c91246 0x23344b785ad1851) (w 0x23244b8896d1216 0x10d43f382f71546 0xdec3c7878b086e 0x30842358135068e)) (q (w 0x4d66198c1d183e 0x191406380bf1721 0x17bc2f685d50f1e 0x26dc2d38bc11232) (w 0x26d446c89171302 0x30cc60e81351372 0xdec5b8895e826b 0x23ec6018c2d068e))) (q (q (w 0x275417b81e91276 0x28144c989c100fe 0x4d44fb8a1112f2 0x27fa09acc1d1866) (w 0x1c3450647e78eb2 0x1d4432786171416 0x23263d087e70b4e 0x2e464f7861713d9)) (q (w 0x2622464c2f71191 0x30864c58c1f8c2e 0x185c4db48c99192 0x4d45c888c91372) (w 0xe404b8a589193 0x191406380bf079a 0x246418b86530ba6 0x16ec26584c30ea2))))) (q (q (q (q (w 0xbdc1b281e9156a 0x309c3ac8972984f 0x1d645054c298b4e 0x30a63f38c29185b) (w 0x30a4619c7591319 0x1d644dd4c29979a 0x232609a88c91852 0x2324614c7591435)) (q (w 0x132c2dd4135826a 0x30d652f8b2b1193 0x194c06380bf079a 0x1d4418d8b950ca2) (w 0x239c4518c3785ee 0x30e62d281e9124e 0xd2c61dc7571341 0x213261cc96f1872))) (q (q (w 0xe42b284e70012 0x132405f85d3187b 0x24642f686510ca6 0xbdc3a88a9b0b76) (w 0x1f244034c3f8b4e 0x282a621c1b11883 0x1d5c4d14c458eaa 0x312660e8c3e988f)) (q (w 0x30e2625c75512e5 0x10d43fb4c399892 0x131c29f86669893 0x174c2b28c3d0a46) (w 0x17b409b87c110a6 0x1944329864f0bde 0x16b4471889f0ea2 0x30e44b681e913da)))) (q (q (q (w 0x25fa61cc2f7183a 0x194c61e4c4d8eae 0x1d441818c3c989f 0x4dc2e98c51989e) (w 0x17bc2f684c90986 0x22344c485a70b76 0x30e660e8c39130e 0x5ec05381550271)) (q (w 0xbe43e087fc98a7 0x313c0c087510272 0x2fc62ac5d30baa 0x17b427984c3018e) (w 0x212c2dd89190bde 0x23644c089b70b4e 0x307461c89b5112a 0x265a09ac1350ea6))) (q (q (w 0x2822425cc3f0f1e 0x212e60e884b0f1e 0x3074425878f13f5 0x30743c789c49097) (w 0x12b42648c509873 0x16f42f685bb0142 0x212c61c4c3f9536 0x286c61389729097)) (q (w 0x30da613c7590b4a 0x25bc50281e906ca 0x30e645188e7124e 0x26242e98c3f0ba9) (w 0x2f342d28c2d184e 0x185c6164c278ea6 0x30fc2d28c38987f 0x309c5c887531842))))))))) (q (q (q (q (q (q (q (q (w 0x17bc62a85ec9843 0x16f406380bf184f 0x185c2dd84c90986 0x23644c089b70b4e) (w 0x30844dc89b5112a 0x4d609a841b1096 0x212e52a8aa70f09 0x1d4246cc6090c0e)) (q (w 0x23645068c218c9e 0x1fc17b8c39939a 0x22a449689711316 0x24c3254c3f9426) (w 0x245446c4c51812e 0xd8c5ca4c559126 0x269a1cfc39f0362 0x1d5c2198bff18aa))) (q (q (w 0x289c46c89d898ab 0x315462bc8c1128a 0x287262ac64f00fe 0x315662a8c598eaa) (w 0x17bc3238133073d 0x1e2c2b687d9100e 0x61c6288039086a 0x316e3f787d6873f)) (q (w 0xbdc2d68c550ea1 0x315e03f8c5698ab 0x16b43a8864f1586 0x2b0c5194c5d85ee) (w 0x312e6258c5518ba 0x2b0a62ac13714b1 0x23644c18c5d8846 0x2444447864f131e)))) (q (q (q (w 0x2b0c2198c4c98bf 0x1182625cc4b132e 0x312c61f4c4d8eae 0x2e3c61d4c3f8b5a) (w 0x32c3e287f09877 0x30fc61d8a089897 0x16b461c4c3b983a 0x24b44b889fd00fe)) (q (w 0x175261cc2f71152 0xe7e3c785d3073e 0x30fe03f81e90e96 0x22e449e88d91445) (w 0x7a403f839e98c3 0x236462e896a873f 0x30fc486888b12ea 0x315c4be4c3f8c9e))) (q (q (w 0x236403f89ca98af 0x22944b789291402 0x30743278c57187e 0x16b43a84c399872) (w 0x299262bc2f7187f 0x1ae41e78437086a 0x1e3c3c586f10d6e 0x23645008663062e)) (q (w 0x7a403f83651396 0x22944b78929140a 0x282445188e7124e 0x307417b8c3918ae) (w 0x17cc25687c0914b 0x61c21a83a50cae 0x174c2ea878f0ada 0x2f043a88303060a))))) (q (q (q (q (w 0x243c4c485ad18be 0x265c4c5888d11a2 0x298a452cc1d114a 0x24a63318a470d6e) (w 0x25ec51985ad073d 0x22945038a13132a 0xe6c09a8c1d1876 0xb4c13b41358c76)) (q (w 0x22965aa89a8873f 0x1dc261cc433065d 0xd7423b4c3b8722 0x5d43064c5785a6) (w 0x27cc59a89f498bf 0x3196169872a98c7 0x81a633c8471079 0x8ae116822b038a))) (q (q (w 0x31a61e681e5062d 0x1272635c2d308ed 0x16343224c6d834a 0x31c62c2864498df) (w 0x1d42639c1b10c99 0xc6a63ac6550b66 0x29925bbc66516ee 0x1e3a63bc92f11de)) (q (w 0x108c3c74c79886e 0x219263ec96b18f7 0x17ba432c6cd00b6 0x1f0263fcb770e96) (w 0x31d43a88c818b6a 0x321635782769907 0x321e2d485ab14bd 0x1992644c5a7164d)))) (q (q (q (w 0xc6c645c74b0b72 0x31a617b8c68991b 0x1b9c5284c8f86ca 0x31c05f8c349923) (w 0x323c18d86510ca6 0x23ac17b81e90ea2 0xd942d3892b114e 0x180c302884a986b)) (q (w 0x27d459a89f31097 0x249403f89c9161a 0x204c4f94c939142 0x325e3108c92992b) (w 0xb2c06587ef0cad 0x2fe423c80a302aa 0xb2e18c83af08ee 0x25b2563c2a9158d))) (q (q (w 0x27ea64bc5ff192e 0x325e64b8c998bfe 0x326e57c87571359 0x325e09a8c971466) (w 0x199a64ec1e91729 0xf141654c9f83d2 0x3252165c2f70846 0x1e1435786d703d2)) (q (w 0x299c16589c9080e 0x249464986270c4a 0xd9447189231142 0x1bcc4944c9392da) (w 0x163c39249298c9e 0x324c4fb4c958d82 0x2872649cc990bfe 0x2e3c4d68ca18eba)))))) (q (q (q (q (q (w 0x329602284fa9947 0xfa651c6211945 0x28ca653c0150022 0x4d464b8c931946) (w 0x325e06383189927 0x25d2654c2f7079e 0x6a423c4cab9096 0x32aa657c3c5195b)) (q (w 0x243458689770dce 0x1e2c63e8cab9116 0x32c613186a698fb 0x252a63ec62118f9) (w 0x224a1bec39106fa 0x32d65338cb38eae 0x32de4e886e713a5 0x207e09d881f04b5))) (q (q (w 0x1e1265cc7571581 0x13243334c2b9856 0x32f63aa89ce9977 0x22b265fc78f0846) (w 0x188465f4cc18eaa 0xdf45ea849a997f 0x2e3c3c185a5164e 0x1884615878f0836)) (q (w 0xdf663e81e9197e 0x269a615c7571335 0x193c6598a550eae 0x32ce35786050cc6) (w 0x32cc3c284071969 0x1b8463e834b03d2 0xd746158c7d0696 0xdf663e837d0696)))) (q (q (q (w 0xebc1d680bf158d 0x189c3128ca90632 0x108c1e2878d0f1e 0x17ac48588cd12d6) (w 0x2b3c322440785ee 0x30ae40085350dc3 0x2b1e1d78ac70759 0xf145ca81e9080d)) (q (w 0x16a425f85ba98fb 0x16ac05f85bc897f 0x30de6468c369967 0x226465ac2f703d2) (w 0x101c63e891b11ba 0x12fc65987c0880f 0x31f629a86571656 0x1e343138625086a))) (q (q (w 0x170a661cca90f16 0x331629a8b2b0996 0x170c64384cb1655 0xc545634cc78b7a) (w 0x32a417b8cb3198e 0x32ac6614ac783c6 0x222448581eb03c6 0x22244668c37119a)) (q (w 0x1d4261bc2f71216 0xab411344ab8956 0x2c1c2dd4cc3854a 0x193c5114b078992) (w 0x24404a822c998f 0xcc01b82289993 0xbdc5508cc9196a 0x12416c82249993))))) (q (q (q (q (w 0xecc2c6858f039a 0x2b140d8813b0c9a 0x1f3440088251656 0x330c63e8535148e) (w 0x1e343c786270c4a 0x2fc6348ca91542 0x163617b831b018a 0x30ac665c1b10c8d)) (q (w 0x30dc0f48cc89857 0x13242df4407880e 0x33263ae8a1a986f 0x28a452a86e71445) (w 0x22e43028b0d1616 0x2754310878b127a 0x101c1be836506ba 0x190c0b08c0e927b))) (q (q (w 0x16e418881eb074e 0x198c53d87250f16 0x25d432787510bc6 0x2c2c4bb86af14aa) (w 0xbdc3028cab161a 0x222c46688891216 0x2b0c21a8437121a 0x101c49e8979184a)) (q (w 0x3084513437d86fa 0x23043028b0b14aa 0x1d5c4d743a7928a 0x276420e89ae880f) (w 0xe9e2d283a69117 0xe9c486c07f13b1 0x2fe21d3c97d05ee 0xdf41d3493d878a)))) (q (q (q (w 0x1221becc93026a 0xb2411285bb098a 0x16943a8849903a2 0xdec20d82f70786) (w 0x1f3463e8433135a 0x30ac31285351656 0x163421a84371952 0x11ac47f810503d2)) (q (w 0x2e5445d893f18d2 0x7a4597422583d2 0x89611289d706f7 0x25ec1128c9b145d) (w 0x10dc62442258bd6 0x26b43ab8a2e874f 0x25ec112834b06ca 0x24fe0ec826c844b))) (q (q (w 0xd8c06282f70635 0x16ac0c6494583d2 0x108c49e4bf98b52 0x8944a289609893) (w 0x324c1be897b1466 0x1b9c5064225826a 0x204c506437d941e 0x7a4585884b0d5e)) (q (w 0x2732649c92d1152 0x284c4b88c9300fe 0x2d5a112c135044a 0x194c5414c938c42) (w 0x14844068a469507 0x1a6459a84c30ace 0x193c37385e30eda 0x212c3578991131e))))))) (q (q (q (q (q (q (w 0x23442f58b0b161a 0x2346488888f121e 0x12fe59584bf0319 0x16f2487c0c3017a) (w 0x14d4523890f17f2 0x108c4688982921f 0x2b0c4ca8437086a 0x1b9c4c848d19316)) (q (w 0x193c4c74b0b931e 0x32ae60786449937 0x265446885ff130d 0x4d609a8225132e) (w 0x89629a84bf148d 0x174a25fc6250dc1 0x18cc55f46e18ada 0x4d65c0813491a3))) (q (q (w 0x311a55fc3651939 0x5f43234c478696 0x16c405385d4999b 0xe401a85d8999f) (w 0x334e295859e99a3 0x33563ab87551349 0x8c0108837021d 0x298c25f8a4699af)) (q (w 0x2842d885d499b3 0x174c05580f499b7 0x316c06540f58bb2 0x3376576889098b7) (w 0x218266fc0131161 0x23b44be4ce18026 0x604053813a99c7 0x6060b7812c814f)))) (q (q (q (w 0x191c29a815b1861 0x31ca618cc51097e 0x14d466c88010a86 0x4c43a4ce5897e) (w 0x24464888011002a 0xf2c673c1af08f1 0x33ae2a3859e99d3 0xf4c676c6cb0eed)) (q (w 0xf4c2a18a6499df 0x1de43ba8645097e 0x33c63c78435086e 0x2e3c4bf875d1319) (w 0x33ce4cb898b0c42 0xbf461c4135826a 0x10dc21a8a469873 0x1ddc13c83ac99eb))) (q (q (w 0xd94654427987a6 0xd940f4858c99ef 0x25c049864c8b1b 0x23dc2c78a6299f3) (w 0x23740d887af1006 0x30ac323864511fe 0xd946478cf71546 0x1e3c2118435086e)) (q (w 0xec412986a691ff 0x54c1e7815514aa 0x30ae17b86470362 0x33ee62888ff1991) (w 0x1bb429a88011855 0x27243d789f518c6 0x2494450892311c6 0x108c3728cfb13f2))))) (q (q (q (q (w 0x1e3c3c58437086a 0x25ca492c1350c42 0x24964928c2b8eba 0x243c01a8033021d) (w 0x323c551831b03be 0x43e062836305ee 0x248c44f8c951655 0xbdc1e78b30921f)) (q (w 0x1e2429a890e9663 0x248c3128627086a 0x734114490f91c6 0xebc1d9831504b6) (w 0xbdc05d810b0276 0x1fd43268b5b06c6 0x1bbc5238c0f158a 0x2cc4487878d0dce))) (q (q (w 0xb2c4e487af13ea 0x248c47189f7191e 0xd8c4a289f9113e 0x189431385eb05ee) (w 0x151416a87288597 0x14d46078a63104a 0x189c21a878919ea 0x2b1c3c647298c4a)) (q (w 0x25ac3d789770e52 0xc6418d83c5079a 0xd9c06285c31952 0x2224466897912da) (w 0x1894165897b1216 0xb2e2f582f70c4e 0x43e67c84bf021d 0x1ebc63481051821)))) (q (q (q (w 0x10dc0878a2f13aa 0xd8c3c78423086a 0x27d45988caa821f 0x27dc4e48c8f0f5e) (w 0x27e444f892311c6 0x10dc1b1810f0e53 0x43e3c78423086a 0xc6432283cd181d)) (q (w 0x3143d789771952 0x25e44b6896b06ce 0x25ec4858889119a 0x10dc21a8423021e) (w 0x4d449282cb0f1e 0xdec2c642cb85ee 0x244c08788fe86f7 0x2e3c6018967133e))) (q (q (w 0x4d41cd82cb0c42 0xb2e5418750821f 0x16360d88c0f0c95 0x6c45018c0f0c99) (w 0x1f644e588070f5e 0x33dc1bd84350846 0x27b45028945191e 0x239c493896f140e)) (q (w 0x186c31386251146 0x23fe62888fe86f7 0x281447d893b185d 0x108c21a843711fe) (w 0xf3c18c48ff8f1e 0xbdc2c6890f9862 0x1bb43ec88070846 0x1e3c21a84370f16)))))) (q (q (q (q (q (w 0x238c491889f0b1b 0xd943d789f5191e 0x23fc4fc89f71392 0x1ca2471c78f0846) (w 0x10dc4718363128a 0xd8e3c78423086a 0x25b42d38b27185d 0xd8c48588cd12de)) (q (w 0x1e3c21b84350846 0x43e09a810f06f6 0x77c15481850449 0x1e3456483ad075e) (w 0xbdc21183c5165e 0x77e6598c8f19ee 0x175c2dd84c509cd 0x298c0038a9d0b4a))) (q (q (w 0x33d41d382250cae 0x18cc21a8433086e 0xaa649588a711d6 0xecc2d281d30ea1) (w 0x8945238ac50276 0x1e3456486ef0c6a 0x27343d78a0f0552 0x33dc6478cb303be)) (q (w 0x24ac45388eb05ee 0x74e2f5897113de 0x4d40e98c3513f9 0xbdc48389ef12e2) (w 0x74e4b8836513de 0x268c0efc75d1415 0x28440e982a9971e 0x26a2087c10f1426)))) (q (q (q (w 0x23720e9c99b0f5e 0x243a1b1c8f70f5e 0x108c21a843705ee 0x24a437a437b8f1e) (w 0xe9e03c886f03d2 0x2b442ec810716b5 0x1e2c17b83a70ada 0x2a8c6478435086e)) (q (w 0x1e3c62883651662 0x10dc65543a786c6 0x1a92394cc51086a 0x31442c648cd8a32) (w 0xd946688aa3191e 0xdc0f482288b1b 0x323c3c787290066 0xe9c1b28b311546))) (q (q (w 0x3d2019c78f0846 0x2b440d888010fba 0x332a07ac78b0ada 0x314407a87d9100e) (w 0x10d421b8b8f06f6 0x1e3c211836306ca 0x6c43ec880681eb 0x188401980f486c7)) (q (w 0x4d4019858d026a 0x30ac4b340338c42 0x328c3108b8f0066 0x3d609985ee8067) (w 0x18840198cc91805 0x17fc50940338736 0x43c01982a9183a 0x6c42c78c408067))))) (q (q (q (q (w 0x43e323864502f6 0x2462154c58f0c89 0x2e04019437b818e 0xe9e14586a68067) (w 0x163625984fd09ad 0xbca394c75d139d 0xf1462b47dd8ae6 0x238e3be86a4900f)) (q (w 0x1e3c56084230e51 0x139a47fc6210736 0x1eb447f490b895e 0x243e2d285d291ff) (w 0x23fc651491389be 0x26a247fc033026a 0x2bba491cb8f0eae 0x248e3d8892307a2))) (q (q (w 0x23fa492c097181d 0x188401981351246 0x248e2d785d291ff 0x23fe01988ff197d) (w 0x27341e2835d1685 0x25c41cd87ad0f56 0x25c462388ec86bb 0x4d4019835d1426)) (q (w 0x31fc504403391fe 0x8b21aec1e90bfe 0x69c0858925059a 0x7a418d86470c8a) (w 0x22fc50a82f71662 0xd945168c8f1206 0x42e019897d1462 0x4dc32886531895)))) (q (q (q (w 0x27ac2ee835d16ee 0xf3c2ff8a0916de 0x258c0f48c9d0636 0x22fc50a82f70216) (w 0x28b451985b71206 0xcc518897d06ca 0x42c2ff8c1c8217 0x191a085c0331466)) (q (w 0x138449142cd835a 0x27641e28c9c86bb 0x28cc09a810b0f5e 0xcc4be8a3106ca) (w 0xf3e32a87c08217 0x1c92270c5a70b75 0x27ea32ac58f0a8a 0x28c41b2810b196a))) (q (q (w 0x25f44a18903117e 0x1eb4486410b8066 0x4d4519810b12fa 0xf4455f410b8066) (w 0x338c1a58406826b 0x25f408581351462 0x152426b410b8066 0x42c6794407896a)) (q (w 0x1b1e36387768217 0x31bc59543d387a6 0xf543bc48ff9736 0x1b163628774921b) (w 0xf4c493c90d1656 0x2516377878c9277 0x16ea563c75d1359 0x1b0464f44c5898a)))))))) (q (q (q (q (q (q (q (w 0xa8416c4b438996 0x175a114c22d0452 0x28625bbc039006a 0x2512607c9a90eba) (w 0x2543954435886a 0x1ac43924c11812e 0x30c642c8592985f 0x1a5a61acb35142d)) (q (w 0xb2c5234c4183d2 0x311e2d2896c8597 0x32a62bc2cf08ed 0x1d12631c1370266) (w 0x169c2f74c6985da 0x323e2d68c2098ff 0x247a64ec62f0f15 0x24604b809109f6))) (q (q (w 0x247e00980150079 0xc62543cc0d150d 0xcc2651c0bb05f6 0x291a655c32f0556) (w 0x2baa65ac56b0316 0x298c65a4cbf8706 0xbe43a84cb58072 0xf846764cc98ca6)) (q (w 0x295e0f18a569997 0x24b400980111189 0x334629e84cc925b 0x198c671c74d062d) (w 0xefc15e8be499db 0xa2c1e04cf38776 0x5a41df4cf78776 0x33f63aa8a1e99f7)))) (q (q (q (w 0x2a3267fc4b309e1 0x2a363c2840b081a 0x3406205840d00dd 0x204a681c0d90641) (w 0xf743bd4d0583d6 0x18845604d078d96 0x342e2d28b549a13 0x343626584c314b1)) (q (w 0x1f7428b4d0f818e 0x1b3c35247dd8a26 0x4a40c881be9a23 0x18ac56c4d13825a) (w 0x237e16988de9a2b 0x297a68bc74b0b7d 0x7b268cc6510ca6 0x942405cc871016))) (q (q (w 0x7a43314d1b85de 0xa40168d1a9a3b 0x347e0f488129a37 0x348618d865f0b85) (w 0x348e3a886590b75 0x1d44692c65d0b7d 0x34a669187749a4f 0x1a9a695cc830a41)) (q (w 0x2f743c64d2d84d2 0x298c5238d2f8872 0x7ac1eb83169a63 0x83c22483449a67) (w 0x34de2c8864c9a6b 0xb1a69cc3d10eed 0x2af269dc21105c6 0x2f743934abd8c66))))) (q (q (q (q (w 0x18943c54d3d859e 0x24626a0c6ed1a7f 0x56c48c4d4382be 0x2d326a2cd4308f2) (w 0x169c2de4d478a82 0x352e1b38b189a93 0x32ba544c4371511 0xfbc1dc4caf8842)) (q (w 0x353e2d688509a9b 0x21b26a8c3f50771 0x3c006800b0eb2 0x1f2441983e49aa7) (w 0x355617e833087cb 0x33326abc0f30ba9 0x129c2904ccd8c46 0x356e36487749ab3))) (q (q (w 0x357621982fd14d5 0x22a26afc75510d9 0x354c460889715f2 0x65c08148979126) (w 0x38c197841b0776 0x224c1a782f50016 0x2c0a6b0c89707ea 0x110c10d4b038f5e)) (q (w 0x346c58182470cf2 0xa4006802d05de 0x160a68dc89707ea 0x19b444e85a115b6) (w 0x86c297867f0e1e 0x53c15d826f011a 0xcb420d83bb0772 0xb4123825103fa)))) (q (q (q (w 0x194031802900ce 0x22a444b83f51126 0x340058d1b003a 0x13b42884067801e) (w 0x1cb42c2859110ee 0x86c38786a50d5e 0x3c006800b0472 0xbe164802f0052)) (q (w 0x1c3c44e8c850d49 0xbc126886d0cfe 0x9bc046814f0a5e 0x122417183bb0772) (w 0x6940dc80670592 0xa40168d61024a 0xbd403280630056 0x225c1fa8893069e))) (q (q (w 0xe3468d801d1152 0xa6007800d0016 0xfac017c7c91065 0x1f8c5ee82b080c7) (w 0x14d40e281c70872 0x220443d801f190e 0x44c2c8804a80cb 0x6ac1f540678c9a)) (q (w 0x1943e6883100ce 0x2c9c5ed8281097e 0xbd40628b190636 0x17fc6a74067869e) (w 0x236007800d0016 0x17bc20d812f0775 0x122630d878f0473 0x233c04685ff10a2)))))) (q (q (q (q (q (w 0xe6c23588a900ce 0x3400788bd07ea 0x106c63640678016 0x22a430d878f0c8e) (w 0x3400585ff10a2 0x13dc2ca408d801e 0x15c0ae864d0226 0x194418885907d6)) (q (w 0xc6c5ed84bf0502 0x22a458c85bd0b86 0xbbc04688a1018a 0x21cc03388b50f5e) (w 0x2c45e83f50052 0x2304235800f001a 0xbd444b839b1aa6 0xa610e8893069e))) (q (q (w 0x34c2032cae10039 0x2f6c25f83e10d92 0x7c3bc8775178e 0xd3c17a888110f6) (w 0x354c46088931152 0x7f424a40298052 0x3a419740678662 0xf84363408d8876)) (q (w 0x39405d80ae892b 0x1d44664865114be 0x39617a887b003e 0x33922d0cc8b1a45) (w 0x168406580a11956 0xc6c235887b1152 0x1dd436487d70fde 0xbd418b83e31102)))) (q (q (q (w 0x16861a78ccb003e 0x1682336c0a30271 0x6243c745a183d2 0xb620c4c43b065e) (w 0x12a42668c070fc6 0x1d2c68e86650d7e 0x31405d813901ca 0x1fe440b81890b42)) (q (w 0x298c59587d7104e 0xc6c18b83e31ab6 0x11ac440801f1996 0x7a41a782f50736) (w 0x16863d7878481cb 0x20d43ed86c1116a 0x7c357828507d6 0x3c45e846b1102))) (q (q (w 0x1b1e0af800b001a 0x186c3c585690be5 0x17fc454853510a2 0x2fc05088cf1956) (w 0x194c3288a5f0146 0x6243638d1d0e96 0x21ec00f831b062e 0x7a41a782f51102)) (q (w 0x2c006800f117a 0x12406284cc803f 0x31ca2f9c83d0f9a 0x22a42f98c0709ee) (w 0x347464f86510312 0x16413e8285045a 0xc6c18b815f07d6 0x7a41a782f508d6))))) (q (q (q (q (w 0xfd400f88311002 0x3400580e5117a 0x14d200fc39b001e 0x7c43040e58de2) (w 0x3c006800b0052 0x225c4498d531182 0x363738a7a8017 0x2c44783ef0649)) (q (w 0x2e44b802b005a 0x22e2007c0c5151d 0x1dc2005c00b1982 0x342a00fc7b10d02) (w 0x185c5aa40298c42 0x10a4535402b8b5a 0x6460c88102805b 0x174a2f9caa50409))) (q (q (w 0x325a363c63309c6 0x3cc197483d87b2 0x21ee17a8349084e 0x220613484570781) (w 0x1a9a447c2c508cd 0x9a41e048978576 0x11f469b82d6913b 0x11da16bc05507b2)) (q (w 0xf5c18b88a184f6 0x139419a8204916b 0x1396100832c866b 0x2c44d8af11125) (w 0x2e4548d531182 0xc92449c4c30b75 0x345c58b489b87f6 0x15842ca48a98992)))) (q (q (q (w 0x16ac3a848b98c9a 0x3c419748c18602 0xa861508476951f 0x73e0e781c5062d) (w 0x1e3a150c2ab0541 0x1a920bfc17d02fe 0x16942eb4adb8b02 0x14bc37f86a49633)) (q (w 0x31ce2bf87a098db 0x1e3a456c75d1159 0x10b45324c858c56 0x33061678924992f) (w 0x1752672c1af0219 0x16142884d1b8c56 0x34de30b8cda9a63 0x353e25e86510cc9))) (q (q (w 0x1eca68dc5ad1a35 0x354e24d84970e76 0x85e10b82c3112d 0x174a44bc3df0ef1) (w 0x2cd26b0c5ad0c2e 0x22b40054d638c56 0x1c463888d2c8017 0x432456c6830ee1)) (q (w 0xde41a2410d81da 0x78c17c831a9acb 0x79c0f08a589acf 0x175c2b585d494b3) (w 0x35a637d86728ad7 0x295e26584c314ad 0x1e426b5c6210c89 0x8126b6c635085a))))))) (q (q (q (q (q (q (w 0x2c8c3c641cd839a 0x2f96005808317ca 0x10346b7c1730641 0x7dc0b983249ae3) (w 0x35d657383449ae7 0xc84192838903ed 0x21da6bcc1731aef 0x90c2dd85110992)) (q (w 0xc8419285a703ee 0x233c26d82f310a2 0x2143048a6702e6 0x1b5c36780410076) (w 0x20ec52a840d0daa 0x14ec3c546d58016 0x215463f85ed0f1e 0x214467985a70c36))) (q (q (w 0x18140b488cf118a 0x1e0c36a88790c12 0xe8c42b8d2a8a77 0x62c42a87e90cae) (w 0x15040e382a7094e 0x2cd43c68be5159e 0x2a443318a7b0d32 0x7432786e70e4a)) (q (w 0x20ac40e853b159a 0x21e4357883b0062 0xe8e00587830daa 0x148454083051905) (w 0x195c42b8821031a 0xa9c3f48079148e 0x1c9c0e38541094e 0x198c330869914f6)))) (q (q (q (w 0x1e340c58725159e 0x20ac40e864f166a 0x21e437386af0062 0xd3c5be453b803a) (w 0x2c6b78acc9503 0x20ec3d784050f0a 0x320e30d8b8e97cb 0x6f2695c169029d)) (q (w 0x35cc5664d7b82de 0x20ec3d784050f0a 0x2f960058be50702 0x1e126b9c16b0939) (w 0x1ebc5f28d7d8db6 0x18ac3c54be5880a 0x2c04081bc9aff 0x126424e838302de))) (q (q (w 0x158432b4d81880a 0x41c3e086470c9a 0x31d410081ff01d2 0x2f417e8c1b065e) (w 0x169c22385bd10aa 0x2314467888710f2 0x1e1459e83a30daa 0xdc44308873118e)) (q (w 0x12841a383810706 0x1a4302885102de 0x20ec018882b103a 0x2c6c0841b080a) (w 0x1f0437486569b07 0x80407480ab0e4e 0x306c197821f03c2 0x1d4433186610952))))) (q (q (q (q (w 0x111c42a82fd0c9e 0x1e1435783a3110e 0xdc44308873118e 0x20741a383810706) (w 0x2f9400e80311056 0x2f2443c8d810836 0x2c202883b1b06 0x87e14b831e81d3)) (q (w 0x1e141d1c5590dba 0x20ec6c18bc917ca 0x3a6005840501d2 0x1b5414985590db9) (w 0x3a45f284050f0a 0x2adc5c7885481d3 0x17fc428814f0c36 0x2c040817301ba))) (q (q (w 0x214614483248dbb 0x5a40a783b914ce 0x2adc040883b0dba 0x231c57c88550016) (w 0x10141c18371090e 0x3a446287a7110e 0x53c1448a668dbb 0x2b9c0058ab70772)) (q (w 0x2c040883b02e6 0x14ee36a853a9077 0x1014575883b0641 0x3a43d38887118a) (w 0x2f9429d46d58dba 0x14ee07487a7110e 0x20ee20286dd063d 0x29426c0c28904d9)))) (q (q (q (w 0x360e44386a70dca 0x36046c18c9110f1 0x1b5442a853b1076 0x2f9400e8083118e) (w 0x2c07487a7110e 0x221c46286dd1aea 0xfc01e80e90f4e 0xdac67340e98016)) (q (w 0x1b562ee81268a77 0x153236ec00b14a9 0x2c037454d8016 0x20ee0058a6680df) (w 0x2a9a52ac00b1619 0x2c5894a678016 0x2b360058acc954f 0x2502586c00b1621))) (q (q (w 0x2c5f149418016 0x2c4e0058ba69623 0x2fba59ec00b1679 0x2c04d4ba78016) (w 0x10600580408137 0x21201fc00b007d 0x2c01e40858016 0x2060058080807b)) (q (w 0x2e7a03dc00b00f5 0x2c47c4b9f8016 0x20e005808291f3 0x30025f1c00b1825) (w 0x2c6534be58016 0x212e005884a97df 0x2f2246cc00b11b1 0x2c48f4bc98016)))))) (q (q (q (w 0x30060058d00923f 0x2a32543c00b150d 0x1294491400b8016 0x2a361688a649247) (w 0x2562609c50709b1 0x35aa653c32f01da 0x444394d018b1e 0x21ce4848013002a)) (q (w 0x1f0232dc65b19c5 0x199a484c8c105fe 0x1d226bac027004a 0x231a6c1c7af05de) (w 0x24540098011002a 0x16240ae8a64922b 0x162663786450c8e 0x4e258ec6c91639))) (q (w 0xc0c3a84d858ffe 0x16ce2d98c809b0f 0x32062ac817500dd 0xf040ba828b00dd) (w 0xd898776 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,9445872506200609169552),(6,69826572541994),(7,382836208453361689),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,1080970574069645424),(15,9187564034978299257016),(20,572010484694704153),(21,53332421304345),(22,4685765759488022167577),(23,11695578040494670872580),(24,106663500726279),(25,9371756729744878952501),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,92369178460297),(40,109961364504713),(41,13423149193),(45,15089778950057228369924),(46,145),(47,508960089106292761),(48,954869236425367636),(49,2515206977083842388215272709423108),(50,1080970574069645437),(51,4706090994732827617749172052443158),(55,112161730035856),(60,14942214005766452543494),(61,1071985918897512661),(62,4685765759488022167590),(63,35738087759913),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,4685725226541284319257),(71,128656686538949),(72,13422329873),(76,122605748281490),(77,1153060609002537121),(78,1080961229026328744),(79,130306155331784),(83,1270064574820999191),(96,9445818464106941358256),(100,10182836931263069331474),(101,10182981046451145187346),(110,954848893111279762),(111,954862087519248530),(112,954862087519273109),(114,963155738054457713162245505030),(116,9334926305739763105938),(122,423388398255300637),(127,1157557611157856458),(128,100065759912082),(129,100066162565266),(133,139650057699387),(134,252231817850200084),(135,18777313066945562739002315829355347972),(152,252231819259592729),(154,563016477834649641),(191,8523096095),(192,7969822188495894118536),(196,571987942693027871),(198,14499438098204019703812),(200,100066363891858),(205,1004407183126257823),(216,10625612834976808796184),(217,10625756950164884652056),(218,1148549312391315540),(222,88521290514584),(223,105563922088092),(224,105563922071704),(229,104466155388989),(230,1324083582100373543),(231,270246767524896803),(233,9482765964655509110838),(239,1499232),(246,10773132750418941878306),(251,94569275629730),(252,98967322140834),(253,98967590576290),(258,1324083581899038754),(259,1324087980348203042),(266,819750800968704162),(267,8707921675158453280930),(268,1035927981531660455),(269,1035927981531652258),(271,1067456478129332397),(272,77378373745326066475860128),(274,115708965659177771275718529090860410257412),(276,752701396169895883961522225160),(277,88858114020232271055101960),(283,1058450378654703791),(284,6936817996528263774271),(315,508966138030923824),(316,562984042241605677),(336,292766964886396967),(340,62128917299277),(357,1663350721258835474842090330963972),(358,53332622712861),(362,11215908654132681343016),(363,50512631414317250228884101360561422365),(364,11216124835161333678124),(365,11216124835161333661736),(376,864788446912544936),(377,131955422773452),(387,120894722026998438381764626),(410,1602486160078183328244079173615620),(430,6308831299),(433,1582186419313723367543556622385158),(445,5704687645),(446,1080992561953103968),(458,74961259993875254596665493),(463,4169450602749328105513),(465,8855504637147750006965),(467,1071986469458387117),(487,119989835645858775448993796),(489,68727060521005),(498,1541621604640814286542195166150660),(515,13624737989),(520,1135012671898730676),(521,14228742341),(524,1135023667216359604),(538,69826572148783),(542,1582186424452580546205703156662278),(560,1144019871287689398),(561,131957302050973),(566,62129588420676),(567,436900845264035901),(580,6936818014670608359506),(586,68727060471853),(597,45084607799346),(607,8523620431),(610,46734747738185),(614,11953868503918762827842),(619,112163609419970),(620,116561655931074),(621,116561924366530),(622,116561924391109),(624,6107603012),(626,2287648496959042740265),(627,1468216364308684866),(631,126457663258823),(632,126457663250626),(634,58829375422499),(636,46734613487686),(641,72846562344929316084162736),(658,932357836096700611),(666,14351918195407746891782),(669,4464548950739855573017),(678,8781708628913437245584),(681,7248437316),(693,5503574038),(700,8781708647607618191522),(702,126458804101314),(708,16118796176152531767691784536337727492),(710,128106796474565),(713,12396644407632502292552),(714,12396716465226540220488),(719,114912791199944),(720,1139543212715155644),(721,14228693186),(729,14647124667723489001476),(743,3062479302599345848358),(753,7584178244),(761,1787954343518199842),(776,12818833518),(797,17047478490),(799,139652943691951),(810,508967237542584389),(811,14610172612439680614406),(813,490946789235949621),(821,3187055),(822,10404224882845128286229),(830,8389484604),(843,7584178212),(866,8389533773),(867,69824491937865),(874,64382716206256697879199880),(878,1139541013624488080),(880,61029204246607),(904,1062978720179380399),(916,12886401088),(950,7181344845),(951,101167217803285),(959,508960089911664648),(988,53881573171255),(989,8523726945),(990,15705358435),(991,1724210337328127398455371941068804),(992,14647012050793696116740),(993,69826572542049),(994,14794586003383372529668),(995,14942159955973048942596),(996,14794631044877875544068),(997,45084674809881),(1000,3252489),(1001,21104030009141025383742096736209911812),(1002,77378373754336014710841499),(1003,14610163604140780027908),(1004,14794640053176776130566),(1005,14942204997467551956996),(1006,72544109439017634902868104),(1007,6308978758),(1008,65289410679062857581273236),(1009,252231819058356271),(1010,3186987),(1011,17114546266),(1012,15089787958356128956422),(1014,3219749),(1015,3252501),(1017,3350805),(1018,3219755),(1019,1582161660512826952449269436645382),(1020,3186971),(1021,508960089911664710),(1026,102266795630643),(1027,4169256928722958065705),(1028,3318049),(1029,1724210330074572507794143667339268),(1030,3219787),(1031,3252517),(1033,7248633892),(1035,3252549),(1037,3318091),(1038,106663500726277),(1039,17614096474918247351157474233877225490),(1041,14351940706808008589316),(1045,106663500726289),(1051,1677910021),(1053,139102919164048),(1054,3136239257296285614109),(1055,3219781),(1056,1541621601013594069809542570573828),(1057,3318085),(1059,3187015),(1061,9445872505652329848976),(1063,3187019),(1064,846776247359201428),(1066,873800593164091450),(1072,873790697559441448),(1074,2515296122368746694291070814126084),(1075,927846537807249552),(1078,126456857641106),(1081,927837191354384408),(1082,873797294629208116),(1083,900826588974825544),(1084,1053948976305422442),(1085,35737819324447),(1086,12080996517),(1087,2398342472750273544230),(1088,1148547110146531482),(1089,1139516821147672730),(1091,1144020968852832382),(1093,9371810780636921716795),(1095,9372022455321329320094),(1097,5704925251),(1099,8389140509),(1101,1139513522209980564),(1102,1058450378587496602),(1104,2398355985748245979173),(1106,8855256872091726266393),(1108,59379332751380),(1110,9445854494552153850025),(1112,1116999371088609400),(1114,2398355983549021437997),(1116,101553901355202757373001760),(1118,1135013769598091388),(1120,53881774465043),(1121,292766415130648614),(1122,106663500726368),(1123,873798394140835894),(1124,5704925261),(1125,873803891698974784),(1126,130857723322443),(1127,954869784503271508),(1128,8523497551),(1129,88255569576313871021703172),(1131,130857655943341),(1132,9445872505651927195792),(1133,1058466322244468931),(1135,4169256927623446454313),(1136,828761848514101396),(1137,1157564208428966090),(1138,959367887847751827),(1140,981884784526180375),(1142,562982392772861993),(1144,1071986469458288813),(1146,55012766183314555660582953),(1148,1144036913919049874),(1150,1144046262788341983),(1151,960679252996409779283183140868),(1152,131957099831405),(1154,7248633924),(1155,3136198723250170437657),(1156,982954013011416257030707527684),(1157,1468227909583437895),(1158,8389091357),(1159,6308929606),(1160,927840490963058740),(1161,13355434069),(1162,927841590474686518),(1164,696340),(1166,69826370871355),(1167,7600842271575050961040),(1168,1121502422638174372),(1169,6308798531),(1170,2292152470062705267505270049783812),(1171,117270416697576653773209604),(1172,172881887604689214683500412041150859362308),(1174,927848187544453216),(1176,8633941019887496151101),(1178,1148557009375559868),(1180,58337681405927365620793497),(1181,14315236413278399889412),(1182,3578961118364252413977),(1183,837765199746654375),(1184,7822248249101095469202),(1186,69826572173359),(1306,864790092622274615),(1307,864791196093849657),(1308,7084396501100978446393),(1309,6715371514092491055158),(1310,7084369471803746623542),(1311,7084369445960928378933),(1312,972894630655205529),(1313,65288746528717261354745992),(1314,1071986469458452675),(1315,14462598659850004201478),(1316,1058450378654703789),(1317,1582191371073917402547305542893572),(1318,116561655103557),(1319,68726725025845),(1320,69826370822199),(1321,869299194237984922),(1322,1139543211574304912),(1323,1724175668055445663579429754945540),(1324,1541626550355567458638367574507524),(1325,115708633757849303062952939926953771712516),(1326,1062978719374139562),(1327,14351864145614343290884),(1328,8523571270),(1329,14499483139698522718212),(1330,1582216129875072045039775274549252),(1331,1139522868864327824),(1332,1148557009241342140),(1333,279253966913945625),(1334,59380205264963),(1335,9999917138),(1336,810731502253547541),(1337,13221249060),(1338,7010609527555657932954),(1339,68726657916981),(1340,1085496718316355754),(1341,62129789820970),(1342,1071985917487964323),(1343,2711877),(1344,544968543952085028),(1345,1769969080590188548),(1346,58829979689010),(1347,64382827035359721331007632),(1348,69825498406943),(1349,53881774612516),(1350,153820591362847165308878712191096675418116),(1351,279253966913945619),(1352,8633950013894020661316),(1353,1153060608667033781),(1354,1148557009039663285),(1355,116554340130821),(1356,129758144053359),(1357,6107602949),(1358,3252551),(1359,5570592804),(1360,30789882757125),(1361,32439351549957),(1362,3252519),(1363,1139543211171651728),(1364,77380144655277889508679840),(1365,69825498669118),(1366,1148524020402397338),(1367,14966317118),(1368,8389140539),(1369,46733808017433),(1370,696325),(1371,1139515171880214682),(1372,77380144655278989221634208),(1373,77380587377136758183862432),(1374,8523751503),(1375,544968544220520489),(1376,864793395251372126),(1377,8523620414),(1378,3219739),(1379,138553968263222),(1380,8523472958),(1381,9371950397727291392174),(1382,1139543212781961360),(1383,8523489359),(1384,69825498570784),(1385,51682550095951),(1386,1736709),(1387,77380587593332631719747760),(1388,69825297129527),(1389,1062978719642673354),(1390,572010485097439291),(1391,252231819259576340),(1392,1024113),(1393,6510305306),(1394,508960090515644448),(1395,12818833505),(1396,72844901930781155104465056),(1397,869297544769216676),(1398,66524144902149),(1399,8389533756),(1400,69825498456119),(1401,983045),(1402,69826370871351),(1403,128651249950725),(1404,69825498406967),(1405,6510305312),(1406,72846562344937013135147177),(1407,16040058974),(1408,72241877839983394625495176),(1409,76473450290568017609162921),(1410,68726658187332),(1411,5704851492),(1412,1139516820946329748),(1413,8855491096657959706676),(1414,9445872508950462038160),(1415,1139547610761666747),(1416,1085497818096042128),(1417,8781708629464334024848),(1418,277332120402480537225142599686),(1419,59380205264969),(1420,5704826902),(1421,8389140533),(1422,68726054035529),(1423,1024107),(1424,69826572460105),(1425,103366643761215),(1426,959370086870974617),(1427,46734747541529),(1428,5704687641),(1429,14315015698961427202052),(1430,62129588314185),(1431,544971292999589924),(1432,265743167897444377),(1433,508967238280945737),(1434,69826572542046),(1435,292764765124861984),(1436,6577365042),(1437,53331817521184),(1438,139102516510864),(1439,53881774497847),(1440,436900846270406681),(1441,508953492304863273),(1442,8389484580),(1443,12818833502),(1444,6510305360),(1445,62128917274697),(1446,696388),(1447,8892393620597372223599),(1448,5704925257),(1449,508967238280683561),(1450,51682549882905),(1451,6308929558),(1452,53332622712857),(1453,252230719546662932),(1454,270246767524913172),(1455,1548413),(1456,1220693),(1457,544969643463712790),(1458,53332622680093),(1459,53881573138485),(1460,13355434066),(1461,2398355985198288879642),(1462,6107603017),(1463,62128917299273),(1464,3136198723250170396697),(1465,130857655943277),(1466,508966136890007593),(1467,671751),(1468,959370086870974611),(1469,85218460131410),(1470,270246767659229220),(1471,62128984006692),(1472,8389091381),(1473,1941629),(1474,9445818447610508189807),(1475,279253417023914009),(1476,51683153862681),(1477,11073765444),(1478,6510305302),(1479,69825297080375),(1480,119860995285076),(1481,16040058942),(1482,270248416993779748),(1483,8523333663),(1484,8523276319),(1485,68725987065885),(1486,51681744576537),(1487,8892402629445491589264),(1488,864791192536989755),(1489,571990141984759834),(1490,97926976263849039387459588),(1491,76473450290566368073220240),(1492,1062978718233223341),(1493,1053958868621434964),(1494,119860995194963),(1495,1080980467190964308),(1496,12684599404),(1497,7969898772228406386757),(1498,14228578388),(1499,10805797016),(1500,138552693104724),(1501,60755311598650549368701076),(1502,1053968765031374916),(1503,1058450378654703779),(1504,69826371133531),(1505,8670825501939333439642),(1506,71939757236704607144108230),(1507,8389042205),(1508,9445872505650249171088),(1509,954846689523851287),(1510,17114497108),(1511,855787295844180133),(1512,855787295844130979),(1513,1062978720179642575),(1514,10805321822),(1515,1153058407294771353),(1516,1144042956669296708),(1517,69825498374175),(1518,499930348655099951),(1519,752135226389880882),(1520,9445818463007429746864),(1521,8781708629464333967504),(1522,72846562340409221231902864),(1523,1071986469458534605),(1524,77378373745326615895974041),(1525,1071986469458632911),(1526,1153060609002922172),(1527,7600842276523591581840),(1528,1062978719374237866),(1529,131955623436372),(1530,69826572542014),(1531,65289410679062857581273238),(1532,14499523693536048365572),(1533,8855491097757471195195),(1534,1144042956669296749),(1535,864791192536604731),(1536,1139522868595826832),(1537,9372062984418836283486),(1538,122606352302232),(1539,4464440855001540362265),(1540,1053942376752324662),(1541,819747501359702073),(1542,959372835851509917),(1543,16107044918),(1544,7584202769),(1545,1049458024417632450),(1546,4611978786491987329072),(1547,4611978784842518552624),(1548,8781713157803979694253),(1549,279255616248537126),(1550,17047437407),(1551,981883681323606068),(1552,7181320242),(1553,819754099503210553),(1554,864790095776915513),(1555,127961291594060786494793287383021927841796),(1556,17114792056),(1557,12282298408),(1558,2089056),(1559,62129789821008),(1560,14315105791298295660616),(1561,17114234932),(1562,1053968765165641822),(1563,46734747705364),(1564,571989592027619350),(1565,9445854489604351598745),(1566,22670015768712770910044164),(1567,6577414194),(1568,62129588052009),(1569,1541621599501957116888347532460036),(1570,2039904),(1571,116559507513384),(1572,4685909879624168808473),(1573,1703885825068828578298268649308164),(1574,1144051207436230842),(1575,29923681371371338769514500),(1576,6510329873),(1577,1270046982970499095),(1578,123875410563966681466545386598760192196612),(1579,4169256928723025199151),(1580,16913473660),(1581,1703910586891928834940339568640004),(1582,69825498456123),(1583,119860996178109),(1584,77380587624847382743548010),(1585,83419239239165634297397269),(1586,508967236401635369),(1587,2679109),(1588,77380144857966262831554733),(1589,4169256928723025199145),(1590,1085497268340744399),(1591,53332622811209),(1592,14026547294),(1593,9445881505703953752254),(1594,58829979541554),(1595,569475994928869700700484108292),(1596,69825297080351),(1597,69825297129531),(1598,115708965801159593283899495581450191814660),(1599,51683154108442),(1600,130304812875920),(1601,572010485097390135),(1602,8523571262),(1603,14351949740946371952644),(1604,50033483751449),(1605,46734814511125),(1606,3136320322089578283044),(1607,7181393970),(1608,572019282264154167),(1609,69825498619926),(1610,62129789739085),(1611,172876403910419723494068121908872589918212),(1612,1144053408270893140),(1613,128654940856372),(1614,69826371084367),(1615,59378191736873),(1616,16912932988),(1617,270246767524782099),(1618,360328106927792153),(1619,8486186855138373066802),(1620,382838407678042141),(1621,252231819058339862),(1622,3578961118364319547423),(1623,3578961116714783645727),(1624,1071986469458256035),(1625,5704687635),(1626,1927017100693637863179502787624964),(1627,8855491103255029473344),(1628,1121501872814809182),(1629,59379332751396),(1630,16711680064),(1631,869297544567750809),(1632,18777313034759424133576833969275584516),(1633,499930348118155300),(1634,14124629597067598885097520321049706500),(1635,136355146301539),(1636,5503361059),(1637,8389042221),(1638,6510075935),(1639,6308454419),(1640,11953868503369007013954),(1641,8670956117874674589896),(1642,2039862),(1643,3758301189),(1644,21103462014997883936131031854999453700),(1645,6308405267),(1646,100063678734341),(1647,614080526323379183558149144696),(1648,510089935508051612032952303656),(1649,445889352217042980),(1650,3578961115063435575316),(1651,3578961118364319547417),(1652,37782510824075525962006553),(1653,114912791191752),(1654,486421748863377444),(1655,8389091373),(1656,2576175533993502868178412828147716),(1657,8744810636617775857818),(1658,118479416146543790858043398),(1659,104466155413658),(1660,794641),(1661,103366643761309),(1662,17047691390),(1663,126457663250629),(1664,69826572460109),(1665,959370087072440473),(1666,59380808982573),(1667,8389140525),(1668,864793395251372129),(1669,51682751209497),(1670,1724175665335251888982071854546948),(1671,14124447072712326717601454937149063172),(1672,1139543212849717450),(1673,65289078637662383513960584),(1674,69825095802935),(1675,54431530385428),(1676,1751954682080706564),(1677,8523571222),(1678,59380205002793),(1679,59380808982569),(1680,4021773044826891501588),(1681,59929088639026),(1682,445903097857089556),(1683,382851051658977300),(1684,68725181661234),(1685,119857371898002),(1686,1071986469458370735),(1687,571987942693027887),(1688,8560194582591139020881),(1689,292764765661839405),(1690,7121271975400382472342),(1691,53332421025811),(1692,68726724976693),(1693,71939609532131683140452521),(1694,34156139193597961244655663),(1695,69826371133519),(1696,69826572460111),(1697,5704753181),(1698,382841706615603229),(1699,5704917069),(1700,6107602964),(1701,4464494904794943995929),(1702,869299194237984938),(1703,4899495972),(1704,1139516821349032106),(1705,5152356036069321987485702773211296),(1706,265743168031735830),(1707,51682549882911),(1708,12175256455500821782597),(1709,1024077),(1710,571989592027619353),(1711,136902218104978),(1712,6510305350),(1713,69826572542043),(1714,7121298996997744017558),(1715,30789882634260),(1716,8892389116999288537254),(1717,8523620432),(1718,69826370871327),(1719,103366442524829),(1720,139100570427549),(1721,77378373754336014173970581),(1722,884741),(1723,9187325324954648723604),(1724,9187325324954648723613),(1725,10805821592),(1726,1153060609002537133),(1727,8523726939),(1728,837765199679496354),(1729,76473450484245892672528553),(1730,14757656484240582467602),(1731,53881573171235),(1732,918838790138839184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460678,get4 s2460678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139a6c5c2a31289 0x18843c585d30ada 0x363e3f488709b1b 0xfe61fb83f900dd) (w 0x9ac3554d91863e 0x136400c80dc9b27 0x1d3c2e744d982e6 0x365635886988b9f)) (q (w 0x1d026cbc3fb0771 0xdc41904d9985de 0x13c425b86a49b37 0x145467f8516896f) (w 0x19943a6831a99ff 0x367e3ae81029b3b 0x4b409580b10205 0xc1e3e283069b43))) (q (q (w 0x368e21c86ef0f21 0x165210acbd10429 0x1a4c3c54bd190b6 0x1fbc0644da58bda) (w 0x36a60a583be9b4f 0x1c926d5c27f08ed 0x1dda2b0c5610ade 0x15bc3704dad8796)) (q (w 0x1bbc21c878c8adf 0x36be2d28b508dc3 0x17b43ba851916e5 0x2a361678a8c96e7) (w 0x17526d8c3550665 0x36d63c78db3830e 0x7ea6dbc61b15b1 0x36e6128824f03aa)))) (q (q (q (w 0x2caa6ddc6e716a5 0x77418f4dbd8d86 0x193c33e86630786 0x7745834dbf8d6a) (w 0x370e216878e9b83 0x150c3264dc58c4e 0x154e2a985ba9b8f 0x2d525c3c2f5170d)) (q (w 0xe0c6814dc98c42 0x373657384969b97 0x198a37ccd8f0df1 0xcc26c7c653038a) (w 0x179c2874dcf85ea 0x177406c87e09ba3 0x9ac3534dd3870e 0x170c05c83269bab))) (q (q (w 0xbc1f64dd783ba 0xfb60eb81f6805f 0xc8a61dc7b11875 0x376e06c8dd9870e) (w 0x3776062834d0631 0x2df26efc61b0c89 0x10cc60d4b7d8692 0x27e46498a329bc3)) (q (w 0x2fbe0098bee9bc7 0x1a9a433c05d10cd 0x544654de58e1a 0x379e02e80130022) (w 0x4c008801510d9 0x15cc28b4de980ba 0x75c6c04deb8a26 0x24fe15d893e9b03))))) (q (q (q (q (w 0x33426f6c75319f9 0xde469a4cd1894e 0x15e62c085789a6b 0x30f2258c4b1189d) (w 0x193c6ca4c3d895a 0x31de4558c76989f 0xca1b1c09306c5 0x9452b40338f0e)) (q (w 0x29660128a5894af 0x42a6cac7870215 0x1d344844def843a 0x43e628810e9213) (w 0x183a613c5ad184d 0x1c62305c60b00d6 0x3412307c7170116 0x1a445de47178d72))) (q (q (w 0xb61a9802c8e33 0x3422019c3090065 0x8746ca4d0588d6 0x36561848dee9a13) (w 0xb0c5f7c05d17dd 0x37c6026824e9bdf 0x136a6f9c04d04a1 0x37d628985150a9e)) (q (w 0x4445e4df789e2 0x37e602e8013002a 0xd7e062835f19c9 0x17ec0b485550c25) (w 0x151c1794ce58826 0x15443094dfb8ae2 0x16a40f18a5a9bfb 0x174008891e94b7)))) (q (q (q (w 0xd4c20e8ce8923f 0x37fe05a814c99d3 0x184a700c6bf137d 0x5a40a64e0380d2) (w 0x67422f4e058bf6 0x23d647a89669c0f 0x25fa704c1e912d1 0x2c12705c98105fa)) (q (w 0x15a458a4b058c9e 0x1e3c3c585ed055e 0x383e106824c9c1b 0x33aa708c28705e1) (w 0xe4c3f04e138ae2 0x113c22689108727 0x385e129829a9c2b 0x17c42f681850cd9))) (q (q (w 0x2840e88a5e830b 0x2424196832f0ea2 0x19b602685e683a3 0x14d440788d31a79) (w 0x11da469cb2b0fae 0xbf4610490985a2 0x386e1ad897e9c33 0xefa6f8c6851be1)) (q (w 0x106c5574e1d8286 0x37fe0cb8dfe955f 0x9ba70fc0e31925 0x22b2710c01b0a5a) (w 0x2632456c38f0f62 0x1eb44254e238eaa 0x30045e44e2580ba 0x389e02e86030c0a)))))) (q (q (q (q (q (w 0x1a92714c2bd04d9 0x5442a4e2b8f36 0x38b602e80130022 0x1aac35282bf04d9) (w 0x38c603681fa9c5f 0x38ce00c801709b6 0x66a71ac1e90cc9 0x5a46ff419b8342)) (q (w 0x17400a8ce09c6f 0x20ee02e883a99c3 0x38e602e86dd0d4d 0x38ee06a83830641) (w 0x38f614c8297064d 0x38fe14a81750829 0x1746818323150e 0xfe602e83f8950f))) (q (q (w 0x3906516842913a5 0x1b7e02e8b3d0dbd 0x337e02e801519bd 0x1e14721c2970649) (w 0x7ea722c05d1802 0x3645434e47852a 0x17f40374a8786ea 0x1aa2724c05d0c02)) (q (w 0x32145194e4b8d9e 0x13b43394e4d940e 0x394633b87051c9f 0xefc1dc81991a55) (w 0x394e14283e49a57 0x153236ec05d0db9 0x174037454d80ba 0x14602e805080df)))) (q (q (q (w 0x2952027c05d009d 0x1745334a5580ba 0x2a9e02e8aa694cf 0x2c32566c05d1599) (w 0x1745884b0d80ba 0x2c4e02e8b129623 0x2e9a59ec05d1679 0x17400a4ba780ba)) (q (w 0x4602e8010802b 0x2e7a009c05d0025 0x1745f14b9f80ba 0x2f9602e8be497c7) (w 0x2362425c05d1095 0x1745e448d980ba 0x300602e8c009793 0x3642005c05d0015))) (q (q (w 0x1746c44d9180ba 0x17602e8c809b13 0x320637f87010021 0x6641fe82610771) (w 0x228272ac14f00de 0xa146d548a18502 0x1e345648b149b57 0xc7c1ca8324962b)) (q (w 0x395e1fe8b3c872b 0x39661ff83fd00dd 0x396e1f983f100dd 0x39761df8199029d) (w 0x4a72fc4230759 0x14d4493426784ce 0x1e3c5648631124f 0x249a730c43507a6))))) (q (q (q (q (w 0x3272493c43707a6 0x39844938e638dda 0x1b646004927886a 0x39863d688d88db3) (w 0x1e14732c6071801 0x1b6658686d91ccf 0x39a61b5835b1335 0x39a44a783551295)) (q (w 0x39ae1fe8a489cd3 0x39b6201840100dd 0x1cee39d87330535 0x18843bc846f1585) (w 0xc8406a8acc88df 0x39c606a83209cdf 0x392737c7831cdd 0x5bc03740e58de6))) (q (q (w 0xe3c24c849b05d2 0x1bc0b483ba9ce7 0xee273ac5590526 0x5bc0378e77851a) (w 0x15643d68e75093a 0x39e60fb83269ceb 0x7da73dc28f0139 0x25064a080dd00d2)) (q (w 0x10273ec17301b9 0x14c47174e7f8022 0x1c0c3d487a09d03 0x203e40787d69d07) (w 0x221a742c0bd14b1 0x1d12743c011002a 0x11041dd4e89856e 0x3a360d2864a9d17)))) (q (q (q (w 0x91a747c3db08f1 0x1fe409c4e9185c6 0x3a563d286d89d27 0x315274bc4130a21) (w 0x7d41934c558266 0x383e0f88e0e9d33 0x3a6e0378e6d1ce1 0x133c28885470971)) (q (w 0x35f62058d7c9d3b 0x32cc2e18a5b0b75 0x19e41274a5b9516 0x4c7434e9f85de) (w 0x10bc2188a469d0f 0x65c05a8102885f 0x2c441fc8e1c816b 0x2e7a0cbc6a70da2))) (q (q (w 0x1a92218c06f0a56 0xa145324e1d8ab2 0xd3c19088749d43 0x2b9c6c44ea3868e) (w 0x14cc462806b0286 0x1e3435786e50d4a 0x106c00880150eea 0xefc137806b1b12)) (q (w 0x2316034817502d2 0x3a962998b831c55 0x1425287cb0191 0x1f5c59587ef03a2) (w 0x1dd458d83dd0a8a 0x24640e8c5a50ef2 0x3a9430088cf169a 0x231474384471bce))))))) (q (q (q (q (q (q (w 0x36241df841b04de 0x1ac018882b103a 0x3a8c0b4806902a6 0x4448a817302ea) (w 0x1d646f447cb802a 0x23163e584690fdf 0x2c6c42a84411195 0xce419089111702)) (q (w 0x5cc0088015118a 0x1fbc74348c582ea 0x21cc53584331d4b 0x232c43a83210706) (w 0x215417e8ab11702 0x5448a87cb1d46 0x1f2e0b981750022 0xd14465837110e9))) (q (q (w 0x247c4628ab11702 0x1f2c008801517de 0x1f2c6c488548f97 0x540088169118a) (w 0xffc03747cb80d6 0x26442f1898e918b 0x28ac2f18a249d47 0x3aa6620896c9d4f)) (q (w 0x27d2755c5e31419 0x1992756c9f30bc6 0x1e3c5164eaf8c9e 0xc941c380dc9d63) (w 0x1ef43324eb3863e 0x1a5c5124eb583ba 0x3ae661a8bd89d6f 0x28844bb8d1f1321)))) (q (q (q (w 0x3af63108a109d77 0x28b450786211d61 0x3afe5a689fa9d63 0x11b6515846d1449) (w 0x282c760c7c3142d 0x28b43108a0e9d87 0x3b1e3108a0a9d8b 0x18845094ec9943e)) (q (w 0x30d450f4ecb9466 0x286261acec91432 0x1d7a75cca1d1d72 0x1d7a19fc1db067e) (w 0x38d44be4ec98882 0x2f645194e35932e 0x3b3e763878e9d9b 0x3b464e88b1b131d))) (q (q (w 0x3b32769ca1d0e32 0x1ad468e4ed59d9e 0x121c24287449daf 0x2abe5578ecc890b) (w 0x1c644c781e912e9 0x3b3276cc7bd0cca 0x1c645194edb8f1e 0x16944da4edd944e)) (q (w 0x3b861b8831e9dbf 0x16944fa4ee39cda 0x263449e89589dcb 0x3b9e50589bb139e) (w 0x3ba675389010cc1 0x532775c10b1385 0x7cc0374eed82ca 0x26ea771cee301b6))))) (q (q (q (q (w 0x3b5c4de4eef8216 0x3bc601989c312d2 0x3bce16282bd0d4d 0x28b277aceaf144d) (w 0x1e3c77bca270bc6 0x28943588a2a9df3 0x185476d4efb9202 0x115c22c80129dfb)) (q (w 0x3c063c78a329dff 0x3c0e20d84bb1db5 0x3c16282854f09b9 0x3bb2783c07f12f5) (w 0x106c77c4eed8166 0x3c263d787449df3 0x2382785c10b1369 0x178c4df4f0d86e2))) (q (q (w 0x3c460858f0f937a 0x28fa789c4bb1df9 0xd244ea4a3f946a 0x2a4251fca3f1356) (w 0x72548c8790d6a 0x193c71a4f158022 0x153c2cf4e35944e 0xe1c1904f178a0a)) (q (w 0x3a9c4808d389e33 0x347a78dcea31e1e 0x25a44c08d1f8d6a 0x3c7608589bd1386) (w 0x265a78fc08b0c81 0x3c42790c9af069e 0x38244c04f1186e2 0x115430a8f029c13)))) (q (q (q (w 0x1d8c6348eb89e47 0x15d4269806f0eaa 0x12ec32088f90b02 0x22c22f44d38c2a) (w 0x2a8e55188949e4b 0x3c9e09383370259 0x25325b5c2f716d5 0x2212794cedf16aa)) (q (w 0x39b4192488599ae 0x2c2e58589969e57 0x27045188d0912f1 0x3cb67368b789a13) (w 0xc92797c2c50d49 0x19a438e4f3187f2 0x5a40cc814c9e67 0x3cd43ce85fa9e6b))) (q (q (w 0x1ef43304f378032 0x17ea79dcefb1e73 0x3cfe00c8f3d9e6a 0x1dd27a0c4130b46) (w 0x3bf47a04f439df6 0x104c20d84bb1e6e 0x68478f4f378b46 0x3be41768f089e3f)) (q (w 0x3c7c00a84650b02 0x1e740d086151076 0x6479a8f370bf6 0x12ec2098f050b46) (w 0x3bec3bb846c9df3 0x3c6c0fa829b0786 0x1d4c3a287bd0d16 0xaf415b87990eb2)))))) (q (q (q (q (q (w 0x39242ff84bb058a 0x17ea236cef90a0a 0x3c6e0448199011e 0x3c6c04780111e79) (w 0x275c29d89609e3f 0x28ba79ac7791426 0x3cd479bca230e32 0x3d163ad845e9e6b)) (q (w 0x3d1e3d4870918d1 0x3ba47a4c7590f79 0x11b478f8f451e8e 0x155425d84d70a0a) (w 0x3be478d8e490bfe 0x6425a8f3c88db 0x44548446d88da 0x2a466fc80150026))) (q (q (w 0x11a2236c79d08d9 0x1d7476a479d8116 0x2e2c39d4f1f8836 0x3ba463484831e8b) (w 0x3aae3108eaa9e8f 0x1ef433b8eb10f1e 0x3b3478f84611e8e 0x135c15e82c50836)) (q (w 0x11b472485ff0976 0x3be40458f170aaa 0x3c7e3d88c689d63 0x22c0478f3f1d61) (w 0xbac1928f1c9d63 0x2e4c3a2828f0522 0x101c79f84d69e8f 0x1ed47a34f3f8aaa)))) (q (q (q (w 0x366a7a5cecd0836 0x11a26cdc5551cda 0x3c746cd8f4d9e36 0x39242e486851e96) (w 0x11b425d85ff1d62 0x366e77c8f3f0a0a 0xc827a5cf1b08c9 0x3d2c7368f4d1e22)) (q (w 0x3b54787867f0216 0x106c25d8f3f1b36 0x3be423685ff0b92 0x270a6cdceb10aaa) (w 0x2ef608589bd177a 0xe14758ce6d0641 0x1a1c33d8bbd189a 0x155425d8d9b1e7e))) (q (q (w 0x11b477c85ff0b92 0x366e1628e88989b 0x3a9a744c4650f6a 0x3c0a76acefb0eea) (w 0x18542368ef90bfe 0x3bcc234446d989a 0x38b45588de6989b 0x116e22e845b1bf2)) (q (w 0x66422ec0b70101 0x3bcc22f8e071df3 0x1ea4634445b88b6 0x2f14658845b1e07) (w 0x136c2e485ff1c92 0x15542c686fd148a 0x116e2368f3f0a0a 0x17e422f8e0708b9))))) (q (q (q (q (w 0x11766588e2b1de6 0xf461e883cb1305 0x1d6c724879b08b9 0x37e4008806488bb) (w 0x3c465e28cb11c0f 0x3c4438980131c0d 0x116c22e844f089a 0x172428285550b1a)) (q (w 0x3d042688e490bfe 0x3be222dc46d1e7e 0xc84085445d833a 0x31a42428e2d0906) (w 0x32c422e8e890892 0x18845ac4483978a 0x26c44a689c5090b 0xcfc0f9810b1372))) (q (q (w 0x64c22e8f2704c6 0x3c34085433f9d12 0xcfc2258e2d0026 0x1d7c24187010dfe) (w 0x17fc34086770d0a 0x3bcc788433f9c92 0x98c5f880128907 0x19603288bc97e3)) (q (w 0x2edc250828b0d55 0xba41bc8dff0252 0x2f4c297868b0bf6 0x11945f880650022) (w 0x120e3d98483058a 0x21c22e8f331961 0x1d5c241445d8112 0x1174626448388ba)))) (q (q (q (w 0x116c19f84831c92 0x17242ff8e4909a2 0x14242828f410c02 0x15542c68f3f0a0e) (w 0x15e400a433f88da 0x1ea22dc5a30036 0x91c777445d8f3e 0xa1c19b833d1e5a)) (q (w 0x160435480b71b02 0x11a423288f917a6 0x135c284845d0c82 0x2fc42e485f70aaa) (w 0x3cbc0d0845b1c92 0xcde236833f0bea 0x291422dc5810029 0x6842fa8f2f066e))) (q (q (w 0xc8a19bc46d067e 0x3b7c2dd433f86ea 0x253222ec10b136a 0xdcc191446581da) (w 0x120e044879c88db 0x15e60b981750649 0xc9418f837501b9 0x1e7e2d289f88f3b)) (q (w 0x27125e9cb2712c5 0x14c479e4c4d8216 0x14ec4394e078032 0x304e2e28c128a77) (w 0x17d435285810e39 0x3a261db85fa8b03 0x1a9c355852f0e39 0x1a9a77ccef304ca)))))))) (q (q (q (q (q (q (q (w 0x3b64786c2650dfa 0x3c4633b8685143a 0x14ea797c7590d15 0x37e445883db024e) (w 0x379c496891f1222 0x2fc435387130022 0x3cbc33f8f3b04ca 0x111c22b841b1e22)) (q (w 0x14bc6f4453b88b2 0x3b6413286fd0d52 0x22c633b8685143a 0x2f1631b87131789) (w 0x1b5229dcf310a75 0xc841df8399016a 0x22c634288b117e3 0xa2414a81f517e1))) (q (q (w 0xd340d78e8e97e3 0x24b44888df9122a 0x4b45e288731bce 0x3cbc33f82431e76) (w 0xa5414488b117e2 0x135c28485050a76 0x155420d84bb0b1a 0x39242ff85c91826)) (q (w 0x11640df845508ae 0x168c19b84470c02 0xefc0a5886c88ab 0xfe4798828903e6) (w 0x1214439453b9c92 0x14bc6f38e87125a 0x3c9c76982650d56 0x14ec3af8453037e)))) (q (q (q (w 0xcdc25d87b51b36 0x17fc2e486011826 0x142422a85a31c92 0x155426b86770a0a) (w 0x155426b86771d92 0x366a242c455066e 0x1a9a29dc08b1e2e 0x1a2c76a82650cd2)) (q (w 0x39242ff84850976 0x3c6a242c3370b46 0x1a1426b48738342 0x392477c8f3a9163) (w 0x12ec26b867f0bfe 0x155424288b1066e 0x160a22ac5a308aa 0x116400a86370e12))) (q (q (w 0x1bfc00a448588ae 0x6845578ef3148a 0x12cc78284850976 0x2abe19b8455096a) (w 0x1cc45f8c5830029 0x1cee39d829b1b36 0xa6a557caaf19c9 0x304e15e82b71d6a)) (q (w 0x374190878f1c69 0xd042c1812b0c2a 0x106c3c2872f0672 0x6422981bf002a) (w 0xff42428c1308ce 0x12d425d887314aa 0x141c78284550966 0x137434286770a12))))) (q (q (q (q (w 0xcdc41d86050aaa 0x2abc41d8ba9155e 0xd0622a84b5066e 0xed4557cb8b0535) (w 0x2e2e2fd87bd076e 0x5439e85750eb2 0x119a242c457090a 0x256a2bac7b50a76)) (q (w 0x3abc4ba89e3194a 0xa6c0ee81f91b96 0x17ec2c183b70b0a 0xbb400a87051e26) (w 0x1d742ba844307e2 0x121400d841b0cf2 0x12cc72484d110e6 0x12ec19b8455096a))) (q (q (w 0x2e2a609c3410bfe 0x21cc24285751e46 0xcdc25a84b30bfe 0x304c34682eb0976) (w 0xd04724845509a2 0x21cc2428c131d92 0x12cc25a83370976 0x2ea422a83411c92)) (q (w 0x12d419b83411c92 0x18dc00a434188aa 0x2d34756448588ae 0xd045c5c4bb0aeb) (w 0x17ec0d0845a9827 0x1aac7798a45076e 0x17fc76a445b896a 0x116c25d83411826)))) (q (q (q (w 0x1cea1a0c33708aa 0xedc1da829b0e7a 0x1a0426b43b58bf6 0x17fc33d8f3a876f) (w 0xedc25d84db09ae 0x37a222ac5550682 0x3be422b8459178a 0x135c72485050cf6)) (q (w 0xedc19b858d09b6 0x115622a85550682 0x1bc0a18efd0bf5 0x1e1239dc41b1076) (w 0x3cec39ec3fd0ec6 0x1a0433d87530e76 0xd042aa84bb09ba 0xcdc22a845b096a))) (q (q (w 0x14ee3b1853a8e77 0x6c00c84d30769 0x14ec23385ff0c02 0x21cc25a84b30ea6) (w 0xd0422a875708b6 0xed639d8e49066e 0xed40fc83850641 0x1d4c29d846707e2)) (q (w 0x116c439801b0d06 0x1cec3ab8e490b92 0xed619b834108aa 0xed477d87551e71) (w 0xd0425d873b0bfe 0xcde19b845508b6 0xd0650c86e7142d 0xed63bc8b1f1261)))))) (q (q (q (q (q (w 0x1d1222ac1e91d5d 0x155426b445b8f2e 0x134e1da8a1c8967 0x2edc24e453b8eb2) (w 0x53239dce6d1b96 0x1b541cb47978022 0x1cec3cb818f093e 0x18042e485fb016a)) (q (w 0x1c2c3848731011e 0x142467287a109aa 0x2a42047c7a90d0a 0x1d1239dc6370c72) (w 0x23c39d870b05ce 0xcdc25d853b0f52 0x23e25985050eb6 0x23c29dc5ff0b45))) (q (q (w 0x21ce0f48994811f 0x24c64de842313a1 0x2a464e1842313ad 0x17247248f47076a) (w 0x23c3da84bb1d9a 0x304e2598ce50a0a 0x38d64d38c091209 0x2992747cb051379)) (q (w 0x2b241ea8bdd006a 0x294461c818904f2 0x3a3c17e84331746 0x1d4213cc8851c6a) (w 0xbf45c78c390b9a 0x26ec50e8e351747 0x24413c4ead9816 0x2c1451142799816)))) (q (q (q (w 0x302c535427984f2 0x26b44b082fd0866 0x9e475ac9c3145e 0x172419042799d9a) (w 0x135478e8e6d06e2 0x3ab2764c4b319ca 0x4a2756ca1b0f7a 0x4b609688e50322)) (q (w 0x3b3478e8ead0706 0x12ec6728ec90b92 0x1a1425985090a0e 0x23c60984b30cee) (w 0x38d42198e8e8323 0x270c21989ac8a13 0x3a3e76d85091827 0x1c6450b4ead9d9a))) (q (q (w 0x14243c74ec9943a 0x28fc4bf4509943a 0x1c6450e4a35946a 0x1e3c77cc9311da7) (w 0x14262848ecc9dfb 0x3c46756875d0d19 0x12ec78886791d91 0xdc478e4f118c2a)) (q (w 0x3c6e25d8ecc9e27 0x3b6c4c683711df1 0x7542e483229db7 0x239447c8099068a) (w 0x3bc476d40999e3a 0x2a1c78e48e58f7a 0x135478d88e50132 0x142430a84bb0b46))))) (q (q (q (q (w 0x12ec78886770d0a 0x64430a808f066e 0x266219899e811f 0x2b0a047c53b011d) (w 0x382a0c8ca0d1262 0x10744d64509900a 0x25ac4768982900b 0x26ec47a832f083a)) (q (w 0x2afa472c5091846 0x38b466f891107a2 0x2752476c01119c2 0x3b9c4e089ab083a) (w 0x2dc07180f711ca 0xa2c19288ed0102 0x1a9c2fc825f0512 0x22c42e487a101fe))) (q (q (w 0x1bf42d18e491962 0x14145e283370eb2 0x23c2aa858d09ae 0x168c3ad8a1d00f6) (w 0x3c0c04787590dfa 0x168c72484d70a0a 0x239604786fd0aaa 0x1a92476c0171c5d)) (q (w 0x23d6203868d0df6 0x276447cc7bb1399 0x382e4788744950f 0x22f44658ab110a9) (w 0x320437f80131db7 0x32063da8e0b0e02 0x1aaa705c7b51c15 0x67c05b4ee784c6)))) (q (q (q (w 0x3b9c04081470bf6 0xc8c19d8218833f 0xe6219dc1f303b6 0x2dc47080fd01ee) (w 0x1a8c777833b0102 0x21c705819f0bf2 0x22c428286771902 0x168c2e48e4909ae)) (q (w 0x3f6472808f0aaa 0x3caa0cfc2670d4d 0x39242e486a70512 0x35ea133c5550b46) (w 0x1cbc24e84990706 0xbb4047833704ce 0x155473685a31c92 0x3cb414486a684cf))) (q (q (w 0xcee7778cb10102 0x1cbc24c83710ebd 0x3bbc73682670676 0x135c45882ed0cee) (w 0x3f42aa85a31c92 0x23e047833711ca 0x3f64d884291331 0x99e207828b1c71)) (q (w 0x3cbc047c53b011d 0x18543ae8eac8677 0x3a3c7558ec491cb 0xcec3458ecd0eba) (w 0x3cea19dc08f0976 0x32062aa84d70cfe 0xc7a705c3410f15 0x320419d4eab83ea))))))) (q (q (q (q (q (q (w 0x199a19dc08f0976 0x3bac0858e091c02 0x1a9c14588509903 0x1d643458c810cd2) (w 0x1a2c2d185c91c92 0x214619d808f0976 0x2862640c67f0965 0x97c3534ef18d7e)) (q (w 0x2e044c84ef98e2a 0x2874781cae1137e 0x258420e8ce69e23 0x270c4eb8a13135a) (w 0xf0c1a383870ef2 0x7d419283231e56 0x3c6e043871c99cf 0x1b54094838d037d))) (q (q (w 0x270c5d08a329e47 0x7d42368ce69e4f 0x17247248f1119cf 0x32043448ce509aa) (w 0x3922788c08f10a2 0x3062673c5c919ce 0x3c0c6fc4c198e2a 0x339c72485f51832)) (q (w 0x2f142d184d50c72 0x1a2478884fd0a0a 0x23c19d88511902 0x26ec5c789a489fb) (w 0x2f165c789be8a0b 0x13f447e8beb0c81 0xcec4288c811e22 0x21c2c04ce7811e)))) (q (q (q (w 0x320478884fd19ce 0x23e19d808f10a2 0xcee1a783671295 0x1aaa27ec75d118d) (w 0xc8a15fc6a5057e 0x178c4d448518702 0x2fec7874c81934e 0xe644704ce79dee)) (q (w 0x3c3e20e89c89e07 0x2662788c0b10079 0x342c4b14f299e52 0x23a796c9fb135e) (w 0xbf44d5408f8a76 0x3c3e787899e9e5f 0x2eda407c80f03d9 0x3cce24c849d071a))) (q (q (w 0x9b279ccc511255 0x50603481410106 0x1f520b8c1711ae5 0x2a84446416782ce) (w 0x2a8637e87a08fab 0x96a6b9cef900dd 0x96e1d883af054e 0x9fe395827f0e49)) (q (w 0x25621d8cb5512b5 0x2e3c4d44f3d96aa 0x3d061b9831e9e7f 0x3d1e4cb836113b1) (w 0x108c7a5c6211371 0x2b6e2978ada9e9b 0x359601e803f1ac9 0x26e216fc2df0535))))) (q (q (q (q (w 0x3d3e543891d0f76 0x27ea7a8cb35137d 0x3af45184f538b4a 0x26ec21189ce9d7b) (w 0x222e44589c49eab 0x3d5e4de8033131d 0xce4df80331321 0x26f27acc0b90649)) (q (w 0xc7a5fdcbfb1ea2 0x3d543c74f518702 0x3d765a689f29eb7 0x26c27afcb4d13e1) (w 0x1de41e889811636 0x3d8e5a689c89ec3 0x28cc4eb8c5d1425 0x33342c44c5d9386))) (q (q (w 0xc7c1c580dc9ecb 0x10744d24f67864a 0x1fc4c64f69939e 0x23a03fc973139e) (w 0x1d9c1914f6b8ea6 0x3db414a83209edb 0x172472487678ece 0x3dac777808f0b46)) (q (w 0x3dae259808f0d0e 0x18fa7b7cec71581 0x31044c0463f8116 0x42c7ab803312d2) (w 0x23c3aa8f6a8067 0x1a9415f871c811f 0x3dae37e84309eaf 0x3d727b8c0b90b7d)))) (q (q (q (w 0xc7a774cee90c9e 0x2742091c3250246 0xfbc6e54f5d8d6a 0xfe45e78f309ee7) (w 0x15542e48e49179f 0x3dd604783370b46 0x26927bbc26b0781 0x26a27bcc9cf0852)) (q (w 0xf3c32b4e419c82 0x21ce439897a879f 0x21e211ac235058d 0x115643a886108aa) (w 0x2a02430cc4112cd 0x263c4ba89a703d2 0x1ad44394f7b9446 0x23d27beceaf120a))) (q (q (w 0x27427bfc6770cf2 0x28727c0c9a70852 0x1ad450b4ed99db2 0x278c7b28a0c9f07) (w 0xabc365802511e6 0x1e2c33086650e32 0x269a048c7bd0122 0xee27b2c9d115b2)) (q (w 0xacc1dc4f8584ba 0x3e260f186649f0f 0x25aa7bdcf7d1ef5 0x28f651e835506b2) (w 0x8d612e82350535 0x1c664ca8719131d 0x23fa764c4bb1d91 0x275247fc6f50cd6)))))) (q (q (q (q (q (w 0xb7a7c5c9ab0852 0x2cd472042df84ba 0x116a7c6c78f1eca 0x7a44b6445b85c2) (w 0xde47564f8f930e 0x3ab634682ef092e 0x19e47668f131d1d 0x3b72747cd531d5a)) (q (w 0x239430a84bb1dfa 0x297c1828b3891cb 0x239625d88e49d5b 0x64277ec6b51379) (w 0x2892582cc5d160a 0x3b4c7b24c5d8c9e 0x1d5425d8eb89da7 0x241464f89749d73))) (q (q (w 0x3c4c482898e9e27 0x17dc6c4808e9e27 0x28ca7c8c555066e 0x3e567b08f938f16) (w 0x27147cbcab113b1 0x3e4c2368ac11f33 0x3fc47a849d1f2a 0x29143728615066e)) (q (w 0x99426885c9032a 0x392414482870516 0x5431c85ff14ba 0x3e442fa82bf15b6) (w 0x23d43348f5691eb 0x2b6c00a8639148a 0x23d67c885f5057e 0x3afa7c9c0ff0f09)))) (q (q (q (w 0x23d430a84bb0f16 0xafc37280150c72 0x3e442fa8a4515b6 0x2874048877891eb) (w 0xcdc6c440919d9a 0x30127cac5f70aaa 0x3c747368e8f1b96 0x12ec76488e50cf2)) (q (w 0x116a472c4d10c2a 0x18dc39d8f170e16 0x155419b84bb11ca 0x3e547c88e490c02) (w 0x17fc76a88f50bfe 0x3d7a22dc8f50976 0x116c25d84dd0cee 0xff453a473b8aaa))) (q (q (w 0x1cec47a8b8a91cb 0x3d3c626445b88b6 0x26e455889cc8e77 0x3db439d48f59426) (w 0xa243208195093a 0x1b9439882650516 0x291452e8adb01fe 0x1a0c1db85f5066e)) (q (w 0x1a0426e8e490b92 0x2ef20cac45b0aaa 0x12ec0ca8d890ece 0x1a0c33a85f7066e) (w 0x13742ff8e490b92 0x1d4c22d85550d02 0x994047419588b6 0x19062fa8a450d52))))) (q (q (q (q (w 0x287439dcb1f142d 0x65447e86410ecf 0x1dac24b46419c92 0x1d54320476b893a) (w 0x160475c464188b6 0x18fc32084dd0cf6 0x65422d86150aaa 0xce0198c4c8c83)) (q (w 0xce01987630015 0x1a1c33d858119ee 0x20ec2ff863f09ba 0x17dc2aa83370c82) (w 0x116c3a9819508b6 0xef672d83bc832b 0xa6a22dc68109b9 0x33da2c0c2ed1cb6))) (q (q (w 0x3924355863f8bf2 0x2efc0fc85808c83 0x115233dce5b04ca 0xeec1dc814b04c2) (w 0x3dd44588e5b0cf6 0x155419b84bb011e 0xa2c799467b9c92 0x23f61768a5d01fe)) (q (w 0x283431080911585 0x3b3450e87750d6a 0x13442fd868d11fa 0xcdc25d867b096a) (w 0x2462ff8e49032a 0x190672482650c81 0x23c7ba88b11db2 0x17fc2aa83370976)))) (q (q (q (w 0x3d847a78a328cf7 0x1de41e589c491fb 0x11b47938f4f150e 0x2ea4372828911fa) (w 0x23f625a8a4514ba 0x77458d8f311319 0x1dd435a866513a2 0x23f43de8a1d076a)) (q (w 0x24433d84d10d1a 0x39242e485550976 0x9745f840918bfe 0xee439c872f0cf7) (w 0x23f61758e5b1e66 0x23c320c6411e75 0x12ec048868909a2 0x3622048c5ff066e))) (q (q (w 0x29d67248ba90bf2 0x9841dc83c31ef5 0x52c2fc8ba910da 0x23c7ba88b11b12) (w 0x15542ff8e490976 0x22c604883370eb6 0x1c243d087390b05 0x373c076895a950f)) (q (w 0x28d450e8e350cfa 0x8fc79b87190252 0xf0c1fb81fd047a 0x1c2c12e8235058e) (w 0x2ea40a488fd002a 0x2d42ff85c90976 0xbac2e2875b0bf6 0x2a1c72484d10d1a))))))))) (q (q (q (q (q (q (q (q (w 0x15542c688b1096a 0x2d619b81950122 0x287211ec6fd1489 0x1ea424e83c30ef2) (w 0x2aba11fc68d05d6 0xbac25d823f0822 0x270a11fc7bd0d1a 0x3cd41da89d7100a)) (q (w 0x21446ec83250786 0x8f4138823f03ea 0x2d40a68087031e 0x12d426885fb0d1a) (w 0x1d6c45880190036 0x18040ca83370976 0x2442ff8e490b92 0x23c53a8f3a8123))) (q (q (w 0x12ec048868909a2 0x2462ff8555066e 0x1dac1928f611dd5 0xa2c1448015031e) (w 0xafc5d486ff0e62 0x172419b8a4514ba 0x1a0c1db85ff1c92 0x101c0ca85fb0aaa)) (q (w 0x2eda05ac0910d02 0x396c24e84990722 0x283211fc7b105da 0x28747698621163e) (w 0x8fe3ab823f1dba 0x3c7c76e87571edd 0x2240438f170e3e 0x17ec05a823f029a)))) (q (q (q (w 0x392430083370976 0x6434084070bfe 0x2440ca8555076e 0xcdc25d8640816b) (w 0x3cea11fc0b50bfe 0x17ec0a680891eae 0x8fc0478019096a 0x2d42ff86010976)) (q (w 0x2460488753032a 0x264a05acbff1115 0x339211fc9d507b6 0xede04882c7832a) (w 0x1046397867b0771 0x1ef45a68f8f0cc9 0xcdc20887848c83 0x20ec1fe8f050b1a))) (q (q (w 0x6541db85fb0292 0x244209855509b6 0x5416e82348823 0x1044345860f0b06) (w 0xcdc1fe8ba90292 0x17ec41d8f050b1a 0x155426d8195076e 0x3d1211ac0910826)) (q (w 0x9c422e800b1802 0x136c00d84bb0f7a 0x3e4a138c4dd0d0a 0x20ec1388a5d0516) (w 0x181411a814d010e 0x6541db85fb0032 0x244209855509b6 0x9c47ab857484e3))))) (q (q (q (q (w 0x12ec11a814d0112 0xedc2fd86050032 0x104c2aa84db032a 0x2c32042358122) (w 0x12ec11e87a50d0a 0x29a2005c4dd09b6 0x15d45228a5d0516 0x20ec25d82350016)) (q (w 0x2442aa84db076e 0xedc39e883a8017 0x3d5c01942358016 0x6411a814d0112) (w 0x116c20985fb0c0a 0x155426e84db0d0e 0xedc00581950122 0x2892005c00b0ea6))) (q (q (w 0x2832019cf7d1da2 0x12740d2864d1efa 0x1c142c185850e72 0x396c17682df002a) (w 0x12cc00d81f90066 0x12ec7bf86770cf2 0xcdc72485c9179e 0x52400585550b1a)) (q (w 0xce16381950bf6 0x12ec0198ba91da9 0x392431f82c71c92 0x15d2019c337058e) (w 0x12ec26e80918cee 0x9e46ad8eb483f3 0x49c7368d5306e2 0x19e40298f1d160a)))) (q (q (q (w 0x17242688ecd1daa 0x4bc25d81f90b8a 0x37fc00c814d031e 0x155425a85fb02d2) (w 0x7e63348a44824f 0xcdc019808f024e 0x242019c00b032a 0x12ec20984dd1752)) (q (w 0x17fc41d800b0aaa 0x7e42ba40918066 0x19dc048808f0976 0xcc2ff855509ba) (w 0x5242fd40338016 0x1d64019408f802a 0x2e00587550016 0x31da019c38511c1))) (q (q (w 0x31a4037409191a2 0xefc15e826e824f 0x15e43ce41958776 0x8d60368e0283f3) (w 0x34b211bcef3046d 0x4466f423d8e02 0x9e61c18e9a84e3 0x39240ba854b0c25)) (q (w 0x52c67b83bb0bf6 0x115c22c8de8858f 0xb7e7c58a3085bb 0x1e3219bc3f11ced) (w 0x3de43c743b78682 0x116e35083be8823 0x266222ece5b1d15 0x2522259c96906b2)))))) (q (q (q (q (q (w 0x2a6225ac36506da 0x13761d6878d04a6 0x15d64c3834f133d 0x16364c2834f1339) (w 0xf22e2c1690bf5 0x1774520460f81f2 0x26fc52889a88c7f 0xda41b589468c83)) (q (w 0x263453b89ce8cd3 0xee233dca1d142e 0x3b5c4c647198882 0x287450b87bd12e6) (w 0x1cc6763878a8e5f 0x24a239cc6271415 0x24bc3c487391a8a 0x1ce637888ab11de))) (q (q (w 0x24a406383d90639 0x1bc439c878f085a 0x22ac477892f0e62 0x25cc1b281e9139e) (w 0x17fc4f88a55131a 0x25cc4c68d1d0d72 0xc7650b872f0f7a 0x7e2397c5671ab1)) (q (w 0x52c41d85ff0512 0x3d541fd8d97156e 0x7e652a841b1ef2 0x3b1c58f8a1d0f1e) (w 0x1b24330431d863a 0x350c3bc47398996 0xc7618e8a168e7b 0xfb23b5c897192d)))) (q (q (q (w 0x32b452348058512 0x192a428ca63005e 0x217c523859502fe 0x1ba458c05b14c6) (w 0xaac11348fd84ca 0xa8e661878d0546 0x23f2155ca55139d 0x24a61dd83b90286)) (q (w 0x2c44093494787f2 0x290642c8594824f 0x23164948e6b1189 0x3382522c10b1371) (w 0xabc4584a758022 0x1e3c25f86c90d96 0x282c5cd87750f16 0x23bc49784f30e42))) (q (q (w 0x26ea458ca1d1156 0x106c0fc810b118a 0x3b1c45886030f1e 0x24a20fcc31d0d1a) (w 0x25423d431d8836 0x193449548b18126 0x72a04bc0970126 0x72e724877904ca)) (q (w 0x8b2495ce5b1251 0x106c0e54a778092 0x1b4c72441cb8f1e 0x2a662ca8644950f) (w 0x217c52385951681 0x286a557c05b14c6 0x10ac3b541f983f2 0x396c18e878e8ed7))))) (q (q (q (q (w 0x9940fa829a863b 0x10c256dc3f705d6 0x8f40474b0580d6 0x26325a0c53118da) (w 0x322c0ee8315064a 0x16ec2e183c30172 0x27c450e84c90ef2 0xc560fc868513c2)) (q (w 0x16046d481ef10d9 0x2c6c3bc89cf0786 0x2b6c50e898d00da 0x7e418a8e4904ca) (w 0x364a18ac6151682 0x2e0c50e45818a56 0x379a18ac3151683 0xfc55882470702))) (q (q (w 0x215404080850076 0x2ef655889ce9717 0x14c446b4bf19376 0x30167aa878c97ff) (w 0x7be0f782630535 0x2d7c0f780831715 0x3ccc5f84b8b83ea 0x14c470380ff0bf6)) (q (w 0x2de41758b5f1716 0x263207fc1f516be 0x3fc5c5c9bb1702 0x185418a823503f2) (w 0x1c040cf40ff9d96 0x15e40f88eb2833f 0x7e41e1886d03e2 0x6c7404c978ef2)))) (q (q (q (w 0x15e41218320995b 0x14ac037824382e6 0x325c3bc83c311da 0x7e418a80ff195a) (w 0x31b40cf801291db 0xc544768b8a833f 0x3fe07f8e49143a 0x3fa18ac7751439)) (q (w 0x7d475940ff9682 0x2e2e1fb8eaa91db 0x3fe50e80ff0e75 0x1efa56dc6d315b5) (w 0x1efe2e185bb018e 0x251a52dc4c914b5 0x1e3c372841b160a 0x3fc0fc8adb0f16))) (q (q (w 0x282c2c48778992f 0x1e2c3c782af086e 0x22ac4f089bb19de 0x7e4342892f11de) (w 0x10de50e8c9701fe 0x131658e874b0989 0x1bd42b6856309f1 0xabc2628b2b0cd6)) (q (w 0x332c5e3878b0f1e 0x27844f88a1d131a 0x1c8421b892f1156 0x1a4407f81f90d0a) (w 0x7e434289e0886f 0x10dc07f81ca898b 0x31bc66c41cb943a 0x282c544890d19de))))))) (q (q (q (q (q (q (w 0x23bc4558a1d1376 0x1e2c3c782af1e72 0x3fe0e584c501fe 0x1b2c33182810eed) (w 0x3fe07f87668397 0x10de4dc82f71315 0x13161e2836108ed 0xaaa27cc1af0191)) (q (w 0x2c12155c9bb18f6 0x1b9420d88c51cd6 0x3fc155878b0f1e 0x1f44d242ab9d8e) (w 0x71452a89cf068e 0x1d3c600832708da 0x7744c6880b0172 0x2a2c52d85c30b76))) (q (q (w 0x285c4f8876d0992 0x24bc47788ab13c2 0x20ec2ff8273043a 0x3fc15587bd0c06) (w 0x91a03ec1f90d0a 0x37207fc38103ea 0x32343a841f9802e 0x202e00a892c8557)) (q (w 0x1532462c5a5133d 0xaf41dd492d8516 0x2c16159874494b7 0x287a210c421148d) (w 0x1b442c0407d80fa 0x2c762d28d288b03 0xc82646cb81132d 0x287264bc16b02da)))) (q (q (q (w 0x1f4661ca1915c2 0x338613581da99bf 0x3a42696c87d048d 0x2b8450c42098412) (w 0x364e755806e9aa7 0x39226d4c30f0cc9 0x106c6cb4dd991ae 0x380e7618a189bff)) (q (w 0x337c03e87b71c4e 0x1014755883a9c6b 0x38d403e868b0702 0xbdc72f4e3599be) (w 0x38e44dd8253078a 0x397e37289cf131a 0x337c3db86051791 0x397c6024e7780fa))) (q (q (w 0x273c1b0898c980b 0x39dc1fe8c049cbf 0x38d466f883b0c0a 0x26c457a8998980b) (w 0x1d3c2de4af59742 0x1f46028e029743 0x191c0ad810e980b 0x9cc3108c931232)) (q (w 0x22ac2ff883b13e2 0x282c50c846b020a 0x301603e8cdf180a 0x76615d81d90435) (w 0xaee3018e590f09 0x380e4c083671299 0x37ec17985770d49 0x12c0d581128aef))))) (q (q (q (q (w 0x321c26587cf1656 0x2c9c6b385c317f2 0x27c41398a0b018a 0x23bc49785ff1076) (w 0x26344ac83671156 0x1a24279868b043a 0x301471a8cdf00fa 0x44e30286dc80fb)) (q (w 0x20f203ec07d1435 0x1b043df4c058e9e 0x337e05f8a568f7f 0xc9203ec07d143d) (w 0x8d47b54e3596c2 0x1a9c1f683249cef 0x1bf473b817302ea 0x3a06342807d046a))) (q (q (w 0x1a3473b81750485 0x233a121c07d1d02 0x116477f80150022 0x3a063d28e269cef) (w 0x27c2121c07d0486 0x3a3e05b80e316ae 0x3a4622786390f41 0x90a75acdad139d)) (q (w 0x90e03e8e811682 0x251a5a0c0d51e31 0x5ac1904eb9888e 0xe52761c3811552) (w 0xe9c3ad86a70512 0xe9e03e82430dfa 0x245471682fd194d 0x8841a3841b089a)))) (q (q (q (w 0x6f42cd84a1093a 0x39b475c82ed18d2 0x1a41d387a91d22 0x1a342fe863f1c92) (w 0x2c121807d0dfa 0x14c40698eda874f 0x7d465886a5064a 0x2b6c37e8e81125a)) (q (w 0x1b47b5463f80de 0x18fe03e863f18d3 0x6f2740c0691c91 0x1004554832701b2) (w 0x3dac1c08e8103ea 0x3a0431f87a91d22 0x1f412186fd074e 0x21b20dec243150e))) (q (q (w 0x3c3403e42438022 0x38e41458934874f 0x8d431fc0690dfa 0x152c494486d80fa) (w 0x1bf463686a505ba 0x20ec0de807d0832 0x3d8450e42dd90da 0x20ec0de82dd1d03)) (q (w 0xfcc49442dd90da 0xe9c3528f6b0a56 0xfce03e86fd088e 0x20c30a81711d1d) (w 0x9b40a087a105ce 0x3a440cf86a71c52 0x1ea47b58cad0dfa 0xb741f98a55046a)))))) (q (q (q (q (q (w 0x2c6c465414180fa 0x5c600888bd10ea 0x334a16ec63f1075 0x1bf43d08e2b18da) (w 0x21b60358c688c7f 0x18fe31f86370b3d 0xe9e0a083a71c91 0x21d600880151db5)) (q (w 0x5040de85ff1d01 0x381c12143a7874e 0x1ec74887a1089a 0x1804093863f0b36) (w 0x21b437e8e91033e 0xe9c0a0807d0f52 0x26c203dc3a707e6 0x1dda093c981149e))) (q (q (w 0x6f450e812707a2 0x49e03d86cf0d5e 0x50622b8be30105 0x116a0cfca8700f5) (w 0x5c2121c5fb0832 0xeec53e8457090a 0x18e431b84190bea 0x1b3c0de819f0486)) (q (w 0x49c58881430dfa 0x1f2a093c07d00f6 0x14bc6fc81718026 0x37e20cfc1690bf6) (w 0x90e7168e151a72 0x3a443d0844d033d 0x12742268242833f 0x127a121c16f02ea)))) (q (q (q (w 0x18dc12143a7871a 0x1f474886af033e 0x67c223892a833f 0x1b3c58886d1024e) (w 0x6f403d87330e6a 0x26b203dc07d0dfa 0x1e9426941278eb6 0x3ad20cfc07b00fa)) (q (w 0x1ec4dd8a170d6a 0x2ce44f841bd943a 0x35f43ad85090487 0x17fc03d87bd1076) (w 0x67e03e819f037a 0x19ea0decb1f1439 0x1e940de43d180f6 0xfce03d8a1700fa))) (q (q (w 0x20ec36d83fd1269 0x1f40cf83d10833 0x1ee03d8a16833f 0x6f41e8cd7d1075) (w 0x67e03d83f3033e 0x295450e8b1f00f5 0x2c44636407b833e 0x1ee03d8a1a833f)) (q (w 0x37620dec6cf05b9 0x17140cf42dd8a5e 0x58c3cb43f38a5e 0xb1c0404163831e) (w 0x11343d0418f88b2 0x1ec661445b8e16 0x134e75b8a2a890b 0x125a2e2c44f1bd1))))) (q (q (q (q (w 0x14ac70e463f85d2 0x3b943dc89a88cf7 0x1e5e1c08eb08e67 0x274a3e5c0f316c5) (w 0x1de470086bf0796 0x67409543cb8eea 0xa2c20a486d8326 0x14bc46b44158a9a)) (q (w 0x29f63898bea9197 0x1c6e04480870e35 0x3aca543c1f51e81 0x7d477c88cb0022) (w 0x3341228dd096c7 0x236c0408325063e 0x2d8c04482f3096e 0x1e040fa800b1962))) (q (q (w 0x20ec30186050efa 0x385a005ce2700fa 0x13140ee83ad0592 0x263417b8b2f078a) (w 0x1d6c03e4245939e 0x13167b489ba896f 0x181436b892d0489 0x12dc4dd84c51076)) (q (w 0x1ec344800b090a 0x212a005c4850bfe 0x1f400582458f4e 0x2c9c4a5400b890a) (w 0x2a25bc99f12fe 0x207a496c07d0f2a 0x11dc23c829f02f2 0x272452b8f6282f3)))) (q (q (q (w 0x55c0bc88dd1236 0xc5c18c81c70146 0x13141d783ad131a 0x1d6c2848a351376) (w 0x17ac4968bc90786 0x18142ff807d0d22 0x5e6242883b04e6 0xbf41928a6f133d)) (q (w 0x1e54713429f8e9e 0x1f4005848502f2 0x1a2c242807d048a 0x224792400b80f6) (w 0x14243de824282f3 0x121403e85ff0eb6 0xa7c12144c58016 0x16f2121c7bd1376))) (q (q (w 0x90a14fc9b51dbe 0x7d47a085ff0016 0x1a2c242883b0816 0x2692005c4c500f6) (w 0x27c459c824385fa 0x269a242c9bb0f7a 0x274a262c9d106aa 0x6bc4ad47958d2e)) (q (w 0xd7c4a6481f941a 0x26e44da89811362 0x23760638cde86bf 0x17ea005c00b1435) (w 0xd2c4c9491b9c6e 0x1c6e38d8e90925b 0x141204cc0991369 0x2d8e7638a358eae)))))))) (q (q (q (q (q (q (q (w 0x2a2a5f5c1d5007d 0x4b2634c31f03ba 0x4b606c838b0bbe 0x2782636c6211971) (w 0x1fc4dd4cb99b5e 0x1d4c5b18a1e80ff 0x7743b7400b8016 0xa3c14883248edf)) (q (w 0x27ec26489ea96c7 0x337e0098f1499a7 0x37464fd8b2912c5 0x37664fd8daf13d5) (w 0x3c6a371c5590dc5 0xb0410d4e078112 0x27d426489e49c2b 0x1eac1e84e178cc2))) (q (q (w 0x36ee3588dba9c3b 0x38a64f98c931419 0x26942198ecf143d 0x2692715c9bb143e) (w 0x3d4c5a84e2d95f2 0xa5c3c24e3793d6 0x3a3e301883b1802 0x3a464b28b531305)) (q (w 0x27e2758c6b1131d 0xf0c05c89190ef2 0x58c1f68f67024a 0x1aac2fd891b002e) (w 0x152c0cf8e2f057e 0x179474d806b0da2 0x58e1c2823500a6 0x14421f6c4031add)))) (q (q (q (w 0x67c656859d09e2 0x13c1f68b110c26 0x1dc467281630bc2 0x3bbc0058235070a) (w 0x2604593894c82c7 0xe44785810b1dbe 0x17962a88748833f 0x128248dcb110c26)) (q (w 0x246c656c17502de 0x2c0b182ef071e 0x53400b803282c7 0xae438f80891dda) (w 0x15442fd873f0e92 0xfb430985590a96 0xce777800b02c6 0x184a0a6c5590bc9))) (q (q (w 0xcc177814d195a 0xe3c0cf40338016 0x26c2019c033070a 0x2ef450e416395e2) (w 0x34144cd419f9376 0x3e5c51945e595f2 0x58c4dc45e58bca 0x67a0b1c9c51332)) (q (w 0x1d5c2f240338066 0x179463689c48bcb 0xc822f2c0330f62 0x259a38fc74f14de) (w 0x23d248dc97d1872 0xce01987b10bca 0x1796059816501b9 0xce3a980331985))))) (q (q (q (q (w 0x107417e835314d5 0x287a5dec9a511eb 0x16142864c6d8ea6 0x31244a94cad89be) (w 0x27bc4e489fb130e 0xafc6c086aa9893 0x33960ee8326857f 0x208a1c9c5e10725)) (q (w 0x24f44a948238b62 0x24f64f789c9130e 0x27144a68dc91331 0x3742682c9b91dbe) (w 0xa44cb4d6f8f1a 0x35bc4c5894912fe 0x2b3417587410dca 0x295462486051076))) (q (q (w 0x2d470e87ab0216 0x1d4c52a800b1a0a 0x2f842cf4c498066 0x2f5c0854d6f8e92) (w 0x1e141488d6e9b93 0x180c302883b159a 0x372459c89b49d37 0x312474d87bd0a12)) (q (w 0x38743d587530016 0x942624c7570066 0x3742285c7710a16 0x387c4cb44dd89ba) (w 0x2dc49e84dd1316 0x144c11d81db0076 0x1d2452e850b0ed2 0x2d435585f90216)))) (q (q (q (w 0x181452a80e11a0a 0x2f8427882950786 0x38742848e9b0522 0x20ec1458a5d0a76) (w 0x3863d586cf0f0a 0x76c2fc80b70075 0x144c08d81210d56 0x2f5c2f082190ee2)) (q (w 0x1c0414a853b01c2 0xa445f084f10e82 0x20ec1458a5d1d36 0x1d5c36787ab0f0a) (w 0x1d4c019800b1892 0x3843a98c3481c3 0x46e79e89a481c3 0x3b944ae8ec51149))) (q (q (w 0x86626f8d3083b7 0x3b3a11dc7bd0ea1 0x38943ab89bb016a 0xcc0708c6d0ea6) (w 0x3860d486468067 0x25423e44dd8c46 0x190c39640938126 0x25613d8283166e)) (q (w 0x17213dc38d1be5 0x172426c405d8532 0x136629e8d588507 0x2c22285c08b1c41) (w 0xc2451f453b86e2 0x1cbe29e872e8c87 0x2d222dc7a908b5 0x156436f40b58736)))))) (q (q (q (q (q (w 0x3fe17480fe8dbf 0x2f3a0a0c7150281 0x18dc1f9476980da 0x1dc60368e4487e7) (w 0x36523c1c7831ce9 0x39540a848a58f0e 0x28fe6ba8ba4927b 0x3e3259bc5dd1e45)) (q (w 0x31442c44ba58f0e 0x2abe6288aae8b13 0x214216bc1ad05ad 0x314467848519162) (w 0x234e6ba88d2979f 0x38ea61ac5a70be1 0x1e0c5874c498806 0x24f600b893c8f07))) (q (q (w 0x1f4a59bc04d166d 0x31c2de47d38de6 0x2b5e2ce8ad699e3 0x2df418c81e31895) (w 0x4c43b43498692 0x7a43bc011002a 0x1d0200fc3910bc2 0x28b204fc747013e)) (q (w 0x1db429047478d7e 0x2b644d14521989e 0x28d450f4b7d939a 0xce01986150ea6) (w 0x28d60d781ad0191 0x191a1e8c7a507a1 0x306227cc2cd09f2 0x30662fa883b0efa)))) (q (q (q (w 0x94412682b50435 0xce0198a1a856b 0xc5a625c2f51671 0x1b945f14d0591ba) (w 0x34c63c7878b0836 0x39da666cccd1585 0x14c43564d5988ae 0x50638a82690282)) (q (w 0x379a047c531011d 0x63a6cac45708b2 0x3ddc0438639011e 0x52c440418f8292) (w 0x11640c741418282 0x22061678726831f 0x11c63c884710e55 0x188450f87570821))) (q (q (w 0x37263a98a0b143e 0x191a238c4710c95 0x79411641ab8356 0x7963e68b2b0092) (w 0x14426e8c92309cd 0x1d9418f4df38b3a 0x387e33d806e9c3b 0x65a710c1af12c5)) (q (w 0x267a71dc70104d2 0x39164f789c915e2 0xfe272ac91913e1 0x4c0a483bf0b02) (w 0x9ac71d81970dfe 0x16061a08790832f 0x283c5068dbb12e1 0x106c31085809c77))))) (q (q (q (q (w 0x39d618087c08b03 0x34a273bc6211c15 0x16944c689a505ea 0x3a6e4f88a1d0eae) (w 0x1e0a712cdc91c4a 0xcc7128a1f0b02 0x16065058dc90ec2 0x160418acefb0629)) (q (w 0x39522c0c7531c4a 0xcc1f783210172 0xe166e483850ec2 0x295474d45818b02) (w 0x33522c0cdc90b02 0xe142c04e2585ea 0x44e08982ba870b 0xaee4d386b11351))) (q (q (w 0x28322c0ceb11321 0x3a6e50789df165a 0x1454289854f05e5 0x3ade54589e89d6b) (w 0x263a75cc2e5049d 0x18145664ec98d6a 0x1cfc15c82f09da3 0x296c1df42b98e92)) (q (w 0x3b4e107824e94b7 0x24cc5324ed585ca 0x23a479c8af11e6 0x202047c0870112) (w 0x23c0a482c71eee 0x24ce17a8ddc811f 0x7ea6eec78d1bd9 0x1ad47c04ed7852e)))) (q (q (q (w 0x3b6e3ba8a329db3 0x285276ec5e50641 0x1b9c4f9437d86fa 0x27943e189e29dd7) (w 0x1b9c6274eed93be 0x2764635897c9ddf 0x98613083be98d7 0x3bce13286d30d4d)) (q (w 0x2d4e5168b5312f9 0xe12775ceeb13e9 0x2cb44f54eff8eaa 0x3c164fd8a2d144e) (w 0x26b2786c8c50ba5 0xbca78ac9d70852 0x250447042f38aa2 0x25645de89ba9283))) (q (q (w 0x4400a803a977b 0xb7638982dc9e2f 0x3cc41fb8289077d 0x288c35a8a2e87ef) (w 0x24e60dc89389e37 0xa6a78ecb6f13d1 0x8c617484970462 0xa6e4ca8d1d12f5)) (q (w 0xbac12882970e85 0x3c8e0d48a8c9e3f 0x17fc792c7590ecd 0x2d3e2c28b4e9e4f) (w 0x3cd617581f504a1 0x1d0a79bc75b1349 0x3cf63548f3b850e 0x23627a2c74f075d))))))) (q (q (q (q (q (q (w 0x17fc50e4f4f8f4e 0x3d5e3ac8d530eb2 0x3d7e37e8ef31c91 0x3be47934f619e4e) (w 0x21d43d4873e9df3 0x2c446588ef90b3e 0x1bf43008e490bfa 0x1d4c03d8f27037a)) (q (w 0xfcc7ab8f610eb2 0x1a9a1f9cf271eae 0x17f4588859f1e76 0xfcc04486011c92) (w 0x1bf43ac875300f6 0x9c21f9cf271eae 0x13ac25c4ef9831e 0x3d862a086449e77))) (q (q (w 0x13622b2c56509b1 0x30a253fccd114fe 0x69c4924c298ea6 0x6bc1a9810c834f) (w 0x11640a48cf6821b 0x3d8e22b8f8499ef 0x25225fbc38d17ed 0x264a19dc33b1c36)) (q (w 0x3812321c643146e 0x4c24a4c0890a5e 0x25844ca89ad06ce 0xb740c780108263) (w 0x381602e8e4285bb 0x3b525decbbd139d 0x1ea70dc37f009a 0x1341254e438cee)))) (q (q (q (w 0xec01e86d49dab 0x7cc0a581bf0732 0xfdc67b832103ea 0x1d4c1fc875b1e62) (w 0x47424c403b87e6 0x2c446b9411d893a 0x12761768740837f 0x3c9c2fe8601037d)) (q (w 0x3d7c7ab41bf9eae 0x166c2978f3c8dab 0x33dc658887499ef 0x1bf472486011622) (w 0x390c0df86d50bfe 0x3c9c3a983f31eae 0x1b543ac8e8090eb 0x144a36acf270bfe))) (q (q (w 0x3c5c02085c90b8e 0x17fc0c782dd0076 0x32c45ff81bf0bfa 0x39243008b1119ee) (w 0x3c9c37e87531c86 0xee36a83f31eae 0x10543538d8116f1 0x1b5401d88750102)) (q (w 0x32c45ff81bf0bfe 0x3c9c37e86011622 0x127201dce491eae 0x3924588803b0f52) (w 0xfcc3a98e430c02 0xee7ab8f270dfa 0x27ba0c7c91913dd 0x17dc47241bf9d36))))) (q (q (q (q (w 0x159448242dd9076 0x31044b843f38d3a 0xfca20aca0d1316 0x213c66282590dd2) (w 0x295c59580ef0fca 0x243c5ab88dd06f6 0x178c1cd85a516ee 0x1ac46ba876d0e2e)) (q (w 0x27c4077c69703c6 0xfce4c68a171e72 0x192a24ec29d1432 0x164427182771e46) (w 0x2c7c16e8a1c8acb 0x1d4216ec75908ae 0xb743ad89bb0486 0xec4f885a50f7a))) (q (q (w 0x90e3ac8a170eb2 0xb764f9867d13f1 0x8ea22bc03b1799 0x17de4c689bb05ee) (w 0x1b560bd810706c5 0x26fa3f2c03b13e1 0x5b420b47338e66 0x127c72d8e6d0532)) (q (w 0x1854487416d8932 0x73c19a8c7c882f 0xe41e288b5100e 0x263460c8e26839f) (w 0x306c07880f3039e 0x26941aa841d05fa 0xb345ab8ab5053a 0x3ce44dd8a0b0c2a)))) (q (q (q (w 0x185412181410066 0x273c20b8a190076 0x6f43ac84570eb6 0x5040cf43358486) (w 0xcd63ac83350486 0x1914323855f0da9 0x24644878b5716ee 0x287420bc5a51736)) (q (w 0x1854616846b053a 0x90c3ac8335048a 0xd43fb424388ae 0x18dc31c87ee866b) (w 0xb4c53b42438486 0x18de1e38a6285a7 0x2a0c531809516fd 0x11da04ac9bf1192))) (q (q (w 0x22c45468a63078e 0x3240e28b2e8c73 0x1fc402c85bd044a 0x9d41d541c58fb2) (w 0x2caa112c3c708ee 0x306c11288f5038a 0x1ffc09d809505fa 0x22c43ec8a470a6a)) (q (w 0xd5455a8b771a8a 0x25630f86230b4a 0x1e820e2cd450c71 0x20ea1d5c70b0f4a) (w 0x37ec74b46d59ec6 0x21d647187a0900f 0xeac15b8ed10e81 0xdec53243ab8f4a)))))) (q (q (q (q (w 0x2634311861f0e2e 0x127445aca171416 0xfec29c8a370126 0x1d6c36a83c31cb2) (w 0x11ac14e803b0bd6 0x16945bb8ab50282 0x285c3b688b48127 0x16945bb849d925e)) (q (w 0x1d6404948b5956a 0xfec36a409388ae 0x1d640498a1a91c7 0x8ec17e8f368127) (w 0x174a472c5a51376 0x32a45478095039e 0x263420e887f10f6 0x24bc50589bb134a))) (q (q (w 0x11ac51b85090b4a 0x291a482cab5039f 0x93a0e2cab5038a 0x25cc164804d070e) (w 0x15b4632872b13c2 0x174c0e2858b09c6 0x7f407980f1012a 0x23d443f832f12b2)) (q (w 0x23241aa841d05fa 0x2ddc49789bb134a 0x282c48280958b4a 0x24c00580330eb6) (w 0xa7401d875908ae 0x24e3ac8a190bd6 0x1ee385807b0755 0x285c4c6849d01dd)))) (q (q (q (w 0x16945bb8ab5125e 0xeae1fa86d4838b 0x238c1d581c513a5 0x115c14e85eb0282) (w 0x90c3ac807b0126 0x239412289ce853b 0xa74121807b0126 0x28ea03dc75908ae)) (q (w 0x188c6ab409386aa 0x1ec0a08f24853b 0xeae22d819e8283 0x12763ac807b1985) (w 0x127236ac2fd1a51 0x90c0a0807b0756 0x10744e6407b8eb2 0x14320a0c9b91346))) (q (q (w 0x104c6fd88070cda 0x1ee3a9807a8757 0x16fc0ee80b91135 0x254224ec4c91516) (w 0x1ba4617466d835e 0xe401a8b188e17 0x26f420e89a691c7 0x30bc6608726883b)) (w 0x15bc52348e58d62 0x35144728a630dd6 0x35d43b688b10b4a 0x239634b88a10d62))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,15089733908562725355524),(5,128108541468858),(6,69826572541994),(7,382836208453361689),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,1121528811856863385),(20,572010484694704153),(21,53332421304345),(22,571992890495352857),(23,2515206976177037316018260806860804),(24,106663500726279),(25,1035948325047058552),(29,17114554581),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(45,15089778950057228369924),(46,1941693),(47,508960089106292761),(48,954869236425367636),(49,2515206977083842388215272709423108),(50,1135039060513144978),(51,4706090994732827617749172052443158),(55,13691617436),(60,14942214005766452543494),(61,17114554543),(62,1144050660432199899),(63,1035933479895204008),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,4685725226541284319257),(71,76170997605355808047456415),(72,569490804491656017881661161500),(73,819747499278868537),(74,21925111759497259135351795047414294075903647948846),(75,17),(76,7822257256847622438975),(77,1153060609002537121),(78,1080961229026328744),(79,77380144857964063674138800),(83,1270064574820999191),(90,1144019870682701883),(96,9445818464106941358256),(100,10182836931263069331474),(101,10182981046451145187346),(110,954848893111279762),(111,954862087519248530),(112,53332622712863),(114,117572721930475793989894150),(116,9334926305739763105938),(119,3793090402673974933168150276325392),(122,423388398255300637),(126,7084387493899240202298),(127,7121258459103539544200),(128,100065759912082),(129,100066162565266),(133,139650057699387),(134,436884901674033172),(135,2292152473992378264038368631513092),(137,1153060608600137915),(141,1035927980054659154),(142,77378373754336014173937813),(145,977384485380456601),(147,140204644991030),(150,75263491403740715653734536),(152,76169042061295972416167974),(154,563016477834649641),(160,864793395251118143),(166,1153054011328929968),(177,1144019870952112186),(179,9445602264933326889115),(182,633901471185425953764293410992),(184,7600842271575453442169),(188,932350688801276086),(191,8523096095),(192,7969822188495894118536),(194,85232627959588627222331413),(196,571987942693027871),(198,14499438098204019703812),(199,14227865620),(200,1053947878404251754),(202,8633923006041897058458),(203,8892389109849510027427),(205,122608164495519),(207,138553901711546),(211,18777313034753681551416683047986184196),(213,53332622417945),(216,10625612834976808796184),(217,10625756950164884652056),(218,1148549312391315540),(222,1148557009375551707),(223,1080992567658086496),(224,105563922071704),(226,579425458520078803459082199086),(229,8389410861),(230,1324083582100373543),(231,2676402514509484786612819464537086013372481540),(232,1393912282378827039214188563909661201067458564),(233,9482765964655509110838),(236,126456052408487),(237,9372026969915468742768),(239,1499232),(242,528130862587728608763308392004059899494404),(246,10773132750418941878306),(247,71335294173751263377039523),(251,94569275629730),(252,954852741670437013),(253,98967590576290),(258,1324083581899038754),(259,1324087980348203042),(260,58337459986447837324140680),(266,57430913249739798144680103),(267,8707921675158453280930),(268,8560194581487600410695),(269,1035927981531652258),(271,1067456478129332397),(272,77378373745326066475860128),(274,19647332230746031769624602),(276,752701396169895883961522225160),(277,88858114020232271055101960),(280,4787126568747871563520468321624224),(282,16913170605),(283,1062978717293699247),(284,6936817996528263774271),(285,128658296160306),(286,1085497268340482223),(287,9150449850652828827709),(289,17114587355),(290,1148557008972767425),(301,737844302162181460226912567322),(304,846779545894019226),(307,626469599635503999223128817820),(312,1117005968963780728),(315,508966138030923824),(316,918840439003775129),(317,70125113998057619821199513),(319,62129789599789),(321,109964384469141),(333,9297969753449839820898),(334,53331817324575),(335,116560715268116),(336,292766964886396967),(337,571987942156083236),(340,62128917299277),(341,3615944675205281366052),(346,574473698252265855907775398024),(348,633898146602654634422681567400),(349,1080992565644075062),(351,1062978718233215141),(355,9298158932676165722259),(357,1663350721258835474842090330963972),(358,53332622712861),(361,653666495553708809799954890776),(362,11215908654132681343016),(363,6166092701943023709580578779365405),(364,11216124835161333678124),(365,11216124835161333661736),(366,1135035763185582140),(367,9372062987717371166783),(376,864788446912544936),(377,16107839694),(387,1338782651207984607975840436764676),(394,138554573144294),(398,71032472495104188203655262),(410,193134968324319696343904960528),(411,1067459227311104173),(413,819754098429468729),(415,824258248618221716),(416,1080992568865448047),(420,936721143684347846216939499218707801251561476),(430,6308831299),(431,64080152827068147665682454),(433,193137990638882247014594314246),(445,5704687645),(446,1144046262451822688),(450,136904634491092),(457,9187383865151929393300),(458,614082641869839596455638401188),(463,4169450602749328105513),(465,8855504637147750006965),(467,77378373754329416634466457),(469,614090803594969619036603203753),(472,8633760831919855648823),(474,128655746875517),(475,1080992568865447998),(478,7527140881267734954138),(485,131954281758845),(487,17780432595306561345418996226648489988),(488,1148557009375420597),(489,68727060521005),(498,1541621604640814286542195166150660),(502,106115221594269),(505,4746653363752530486699085672431662),(507,7527113854721228750996),(508,112162871140533),(515,13624737989),(520,1035933479626334302),(521,14228742341),(522,1053941280126410848),(523,4612122919273994125358),(524,1148557009375420603),(526,8633913996089433268287),(528,970568567251581109587266371590),(535,118477608298068373619736582),(536,8892402629446632571036),(538,69826572148783),(539,102266661765171),(542,1582186424452580546205703156662278),(554,70729318594896708802592836),(555,17114554452),(557,1148550411030372527),(558,918840439406518426),(560,1144019871287689398),(561,131957302050973),(562,837753097467387927),(566,824258248953856148),(567,69827377766465),(568,38387564232374426289176641),(577,1144028117624897718),(578,1053968770870493366),(580,6936818014670608359506),(586,68727060471853),(590,76471457988114277001216073),(597,45084607799346),(600,3652793136153727483908),(601,6863008542919232012345),(602,810731503931039785),(603,7822239241351279034422),(607,8523620431),(610,8633941017688204460089),(614,11953868503918762827842),(617,1135039063197188132),(619,112163609419970),(620,1486237360290619461),(621,116561924366530),(622,6510092319),(624,6107603012),(626,2287648496959042740265),(627,1468216364308684866),(631,126457663258823),(632,126457663250626),(634,58829375422499),(636,83419460645133815298301970),(638,1040438177423310902),(641,72846562344929316084162736),(642,1035930181091450974),(644,102266796671027),(645,932356736383549611),(656,817074582141520725567565578306),(658,932357836096700611),(666,14351918195407746891782),(669,1139516820879220884),(678,1071985916615409820),(681,7248453700),(688,62129655504975),(690,1260139121818286236496783963529731200352567300),(693,5503574038),(695,7449755727),(698,7822239241349198676025),(699,1080993668713291980),(700,12148048029),(702,126458804101314),(704,1080992565509857332),(708,1967626486346744600548313541951492),(710,7379517383580169338937),(713,12396644407632502292552),(714,12396716465226540220488),(719,114912791199944),(720,1139543212715155644),(721,14228693186),(729,14647124667723489001476),(738,9408875418768817774766),(743,373837805493084198),(753,7584178244),(754,116558635663509),(761,1787954343518199842),(763,1053968769125613650),(773,16913219796),(775,873798943896707223),(776,12818833518),(795,973043842867233055622014566404),(796,4382250252102630294481007007933782284495273988),(797,17047478490),(799,58337681405931763935813792),(800,8855274924975357558894),(801,1116998272919437369),(810,508967237542584389),(811,14610172612439680614406),(813,490946789235949621),(820,756688308402659385),(821,3187055),(822,7379382229958327279649),(829,130857656082637),(830,8389484604),(843,7584178212),(866,8389533773),(867,69824491937865),(874,562996688168902711),(876,1153060609002741941),(878,139104127639708),(879,1080994218402029740),(880,69826572116015),(881,138554573168812),(892,311994441502471184922318077958),(901,62129588273231),(904,1062978720179380399),(907,7181082669),(908,869298094726373546),(909,633902377990606257510164209823),(911,846777897162809395),(916,12886401088),(919,1486240109874995269),(920,15436079214),(921,8855392020768383434850),(924,68726054101069),(925,15705358461),(926,8389304349),(931,1144046255204180077),(947,16913350886),(948,855786745685713044),(949,21104029927427614058603411876039671812),(950,7181344845),(951,101167216762901),(952,1153060604975882388),(959,508960089911664648),(961,1139547607875961019),(970,1080969470866358308),(971,918840439003750548),(974,64080005239605309669081234),(975,138552693194835),(988,53881573171255),(989,8523726945),(990,15705358435),(991,18777556433579095109843629295259402244),(992,14647012050793696116740),(993,69826572542049),(994,14794586003383372529668),(995,14942159955973048942596),(996,14794631044877875544068),(997,544969643463712799),(1000,3252489),(1001,2576175538225222825155033135366148),(1002,98959805005829),(1003,14610163604140780027908),(1004,14794640053176776130566),(1005,14942204997467551956996),(1006,72544109439017634902868104),(1007,6308978758),(1008,65289410679062857581273236),(1009,252231819058356271),(1010,140203169374292),(1011,17114546266),(1012,15089787958356128956422),(1014,3219749),(1015,140201558392990),(1017,3350805),(1018,3219755),(1019,1582161660512826952449269436645382),(1020,3186971),(1021,508960089911664710),(1026,11476992165),(1027,72544109421002686637588616),(1028,3318049),(1029,113261375897696),(1030,3219787),(1031,1541591888941272553707278082113540),(1033,7248633892),(1035,3252549),(1037,3318091),(1038,106663500726277),(1039,1053925882802479137),(1041,1751945887061426180),(1045,106663500726289),(1051,1677910021),(1053,16980336812),(1054,3136239257296285614109),(1055,3219781),(1056,1541621601013594069809542570573828),(1057,3318085),(1059,3187015),(1061,1153060608600137921),(1063,3187019),(1064,92796677174373202453330539077414905488675096538169348),(1066,873800593164091450),(1072,6715371509697263091765),(1074,2515296122368746694291070814126084),(1075,113262516822174),(1078,7969853728537095381128),(1081,1135006073419169829),(1082,77078356124919825750900926),(1083,927851486079336520),(1084,1053948976305422442),(1085,35737819324447),(1086,12080996517),(1087,2398342472750273544230),(1088,508967238280683567),(1089,1139516821147672730),(1090,10201006085),(1091,1144020968852832382),(1093,9371810782839703584831),(1095,9372022455321329320094),(1097,5704925251),(1099,8389140509),(1101,1139513522209980564),(1102,1058450378587496602),(1104,292768064398008357),(1106,69822948220969),(1108,59379332751380),(1110,1121528812863496361),(1112,35738289111057),(1114,8634112153372787908654),(1116,101553901355202757373001760),(1118,1135013769598091388),(1120,53881774465043),(1121,292766415130648614),(1122,116560447037494),(1123,873798394140835894),(1124,5704925261),(1125,1071985918628978861),(1126,130857723322443),(1127,954869784503271508),(1128,8523497551),(1129,10323059660070949977251214507322989011102968446982),(1131,130857655943341),(1132,1153060608600088769),(1133,1058466322244468931),(1134,25692219556204164505796614),(1135,4169256927623446454313),(1136,828761848514101396),(1137,696327),(1138,2292177233700633194200220316188678),(1140,981884784526180375),(1142,64080005230593712703373458),(1144,1071986469458288813),(1145,579387977797812130688010534940),(1146,35738087776281),(1148,105561639993408),(1150,1058458075168858268),(1151,1393949039853733143900089053615494075552759812),(1152,131957099831405),(1155,3136198723250170437657),(1156,4169256928723025199149),(1157,1468227909583437895),(1158,8389091357),(1159,6308929606),(1160,927840490963058740),(1161,13355434069),(1162,927841590474686518),(1164,696340),(1165,76773504917008959620317206),(1166,69826370871355),(1167,113261375897751),(1168,1121502422638174372),(1169,6308798531),(1170,2292152470062705267505270049783812),(1171,314474553079723567647203311620),(1172,8670956115124821655739),(1173,8670956115125022998715),(1174,9150395774467387613225),(1176,8633941019887630368831),(1177,382838957366747161),(1178,1148557009375559868),(1180,58337681405927365620785305),(1181,14315236413278399889412),(1182,9335034398176925941915),(1183,102266125508775),(1184,64079857656638373778096274),(1186,69826572173359),(1187,8670956115124821647541),(1188,8670969634171181809810),(1306,83419460514522278003908626),(1307,864791196093849657),(1308,7084396501100978446393),(1310,864791195288543289),(1311,11953976594708134690852),(1312,14315177848892333588552),(1313,65288746528717261354745992),(1314,1144016572014461024),(1315,14462598659850004201478),(1316,1058450378654703789),(1317,1582191371073917402547305542893572),(1318,116561655103557),(1319,68726725025845),(1320,69826370822199),(1321,869299194237984922),(1322,139104395944129),(1323,210470662604424519479910858758),(1324,188186834760201105790816354310),(1325,103366643802266),(1326,1062978719374139562),(1327,14351864145614343290884),(1328,8523571270),(1329,14499483139698522718212),(1331,139101912703165),(1332,1148557009241342140),(1333,279253966913945625),(1334,59380205264963),(1335,9999917138),(1336,810731502253547541),(1337,13221249060),(1338,927837192025522216),(1340,1085496718316355754),(1341,62129789820970),(1342,1148547663123931343),(1343,3320792278522405650501),(1344,544968543952085028),(1345,1769969080590188548),(1346,58829979689010),(1347,846777347407716521),(1348,69825498406943),(1349,53881774612516),(1350,18776927656597554358921924727409786884),(1352,9298023806541174374463),(1353,1153060608667033781),(1354,1148557009039663285),(1355,116554340130821),(1356,101553901355202207751438408),(1357,6107602949),(1358,3252551),(1359,5570592804),(1360,9445881516151193452734),(1361,102258339913733),(1362,3252519),(1363,139104395894977),(1364,77380144655277889508679840),(1365,69825498669118),(1366,1148524020402397338),(1367,1248973776296091386660318682958286283830509572),(1368,8389140539),(1369,46733808017433),(1370,696325),(1371,1139515171880214682),(1372,77380144655278989221634208),(1373,77380587377136758183862432),(1374,8523751503),(1375,544968544220520489),(1376,864793395251372126),(1377,8523620414),(1378,3219739),(1379,138553968263222),(1380,8523472958),(1381,9371950397727291392174),(1382,139104396091548),(1383,8523489359),(1384,69825498570784),(1385,51682550095951),(1386,1736709),(1387,77380587593332631518388400),(1388,69825297129527),(1389,8892389092256921264297),(1390,572010485097439291),(1391,252231819259576340),(1392,1024113),(1393,6510305306),(1394,508960090515644448),(1395,12818833505),(1396,72844901930781155104465056),(1397,869297544769216676),(1398,66524144902149),(1399,8389533756),(1400,69825498456119),(1401,983045),(1402,864793395251372142),(1403,128651249950725),(1404,69825498406967),(1405,6510305312),(1406,72846562344937013135147177),(1407,16040058974),(1408,72241877839983394625495176),(1409,76473450290568017609162921),(1410,77380144857966262831407275),(1411,5704851492),(1412,1139516820946329748),(1413,9372026982009962094644),(1414,1153060609002741948),(1415,1139547610761666747),(1416,132507057873052),(1417,1071985916682657962),(1418,314470623812424791535372075014),(1419,59380205264969),(1420,5704826902),(1421,8389140533),(1422,8389304370),(1423,1024107),(1424,69826572460105),(1425,103366643761215),(1426,959370086870974617),(1427,46734747541529),(1428,5704687641),(1429,14315015698961427202052),(1430,62129588314185),(1431,544971292999589924),(1432,265743167897444377),(1433,508967238280945737),(1434,69826572542046),(1435,527423211493718783650184741012),(1436,6577365042),(1437,53331817521184),(1438,16980287660),(1439,53881774497847),(1440,846776247090651289),(1441,508953492304863273),(1442,8389484580),(1443,12818833502),(1444,6510305360),(1445,62128917274697),(1446,696388),(1447,8892393620595224207441),(1448,5704925257),(1449,76775644739358347192270913),(1450,51682549882905),(1451,6308929558),(1452,53332622712857),(1453,252230719546662932),(1454,270246767524913172),(1455,1548413),(1456,1220693),(1457,99517682000020),(1458,53332622680093),(1459,53881573138485),(1460,13355434066),(1461,292768064599400474),(1462,6107603017),(1463,62128917299273),(1464,3136198723250170396697),(1465,8781708593723964350546),(1466,508966136890007593),(1468,959370086870974611),(1469,85218460131410),(1470,864791192536875102),(1471,62128984006692),(1472,8389091381),(1473,1941629),(1474,9445818447610508189807),(1475,34088551882777),(1476,51683153862681),(1477,842274297536159913),(1478,6510305302),(1479,69825297080375),(1480,119860995285076),(1481,16040058942),(1482,270248416993779748),(1483,8523333663),(1484,8523276319),(1485,68725987065885),(1486,51681744576537),(1487,1085498367852232860),(1488,5704671252),(1489,572011032705695799),(1490,8855491103258720591966),(1491,9335137974922652352688),(1492,1062978718233223341),(1493,1053958868621434964),(1494,119860995194963),(1495,1080980467190964308),(1496,12684599404),(1497,7969898772228406386757),(1498,14228578388),(1499,10805797016),(1500,138552693104724),(1501,60755311598650549368701076),(1502,1035933479895220376),(1503,1058450378654703779),(1504,69826371133531),(1505,8670825501939333439642),(1506,8855274894737781014583),(1507,8389042205),(1508,1153060608599883932),(1509,954846689523851287),(1510,17114497108),(1511,314474552489441268088185077764),(1512,14462751801482010001480),(1513,9371630605862750011445),(1514,10805321822),(1515,1153058407294771353),(1516,1144042956669296708),(1517,69825498374175),(1518,499930348655099951),(1519,752135226389880882),(1520,9445818463007429746864),(1521,1071985916682657955),(1522,8892402629444485013660),(1523,1071986469458534605),(1524,77378373745326615895974041),(1525,106663836426386),(1526,1153060609002922172),(1527,113261375971486),(1528,126456723619965),(1529,131955623436372),(1530,69826572542014),(1531,65289410719595254227607702),(1532,14499523693536048365572),(1533,8855491099960185708638),(1534,1144042956669296749),(1535,1071985918628880557),(1536,139101912670389),(1537,9372062984418836283486),(1538,3136320327037581959197),(1539,4464440855001540362265),(1540,1053942376752324662),(1541,819747501359702073),(1542,959372835851509917),(1543,16107044918),(1544,7584202769),(1545,9297996782744386895935),(1546,4611978786491987329072),(1547,4611978784842518552624),(1549,279255616248537126),(1550,17047437407),(1551,981883681323606068),(1552,7181320242),(1553,819754099503210553),(1554,864790095776915513),(1555,15620274828030008881807731849947037700),(1556,2089080),(1557,12282298408),(1558,2089056),(1559,62129789821008),(1560,14315105791298295660616),(1561,17114234932),(1562,50033483923482),(1563,46734747705364),(1564,571989592027619350),(1565,9187564043775398912153),(1566,2767335909264548052996),(1567,6577414194),(1568,62129588052009),(1569,1541621599501957116888347532460036),(1570,2039904),(1571,116559507513384),(1572,106115020071065),(1573,53881774465077),(1574,1144016572014461054),(1575,62129789821002),(1576,6510329873),(1577,1270046982970499095),(1578,15121510078609214046209153087049875460),(1579,4169256928723025199151),(1580,16913473660),(1581,1703910586891928834940339568640004),(1582,138554169589859),(1583,119860996178109),(1584,77380587624847382743548010),(1585,83419239239165634297397269),(1587,2679109),(1588,6936804533558607257673),(1589,628931574594988206295167238200),(1590,16711991422),(1591,53332622811209),(1592,14026547294),(1593,9445881505703953752254),(1594,58829979541554),(1595,69516112662215539636289564),(1596,69825297080351),(1597,69825297129531),(1598,115708965801159593283899495581450191814660),(1599,51683154108442),(1600,1080992565643739190),(1601,572010485097390135),(1602,8523571262),(1603,14351949740946371952644),(1604,50033483751449),(1605,46734814511125),(1606,1144013269855346747),(1607,7181393970),(1608,572019282264154167),(1609,69825498619926),(1610,62129789739085),(1611,101167217778845),(1612,1144053408270893140),(1613,128654940856372),(1614,69826371084367),(1615,59378191736873),(1616,16912932988),(1617,270246767524782099),(1618,360328106927792153),(1619,8486186855138373066802),(1620,382838407678042141),(1621,252231819058339862),(1622,8560262138234816569415),(1623,3578961116714783645727),(1624,1071986469458256035),(1625,5704687635),(1626,1927017100693637863179502787624964),(1627,8855491103255029473344),(1628,15436677205),(1629,59379332751396),(1630,16711680064),(1631,869297544567750809),(1633,16913400038),(1634,14124629597067598885097520321049706500),(1635,136355146301539),(1636,5503361059),(1637,8389042221),(1638,8523620383),(1639,6308454419),(1640,1459212463790161989),(1641,1144030867007455301),(1642,2039862),(1643,3758301189),(1644,21103462014997883936131031854999453700),(1645,6308405267),(1646,100063678734341),(1647,8855365003568129228912),(1648,1058448727910678691),(1649,445889352217042980),(1650,846777897163325477),(1651,76775645036628912779280452),(1652,4612122903329330618393),(1653,114912791191752),(1654,486421748863377444),(1655,8389091373),(1656,46734747541533),(1657,8744810636617775857818),(1658,118479416146543790858043398),(1660,794641),(1661,103366643761309),(1662,17047691390),(1663,70126184012814281074090120),(1664,69826572460109),(1665,959370087072440473),(1666,1724175670171766936787414979575814),(1667,8389140525),(1668,9372062984418702459000),(1669,51682751209497),(1670,1724175665335251888982071854546948),(1671,14124447072712326717601454937149063172),(1672,1139543212849717450),(1673,65289078637662383513960584),(1674,69825095802935),(1675,54431530385428),(1676,1751954682080706564),(1677,8523571222),(1678,59380205002793),(1679,68726657818665),(1680,4021773044826891501588),(1681,59929088639026),(1682,445903097857089556),(1683,382851051658977300),(1684,68725181661234),(1685,981888085410529426),(1686,55617229322867031479206024),(1687,571987942693027887),(1688,1058448727709048926),(1689,292764765661839405),(1690,869295345141883030),(1691,53332421025811),(1692,68726724976693),(1693,71939609532131683140452521),(1694,34156139193597961244655663),(1695,69826371133519),(1696,69826572460111),(1697,5704753181),(1698,382841706615603229),(1699,5704917069),(1700,6107602964),(1701,4464494904794943995929),(1702,869299194237984938),(1703,4899495972),(1704,1139516821349032106),(1705,16108011645),(1706,265743168031735830),(1708,9408794353975390855252),(1709,1024077),(1710,571989592027619353),(1711,136902218104978),(1712,6510305350),(1713,69826572542043),(1714,58640023550306512717234322),(1715,30789882634260),(1716,8892389116999288537254),(1717,8523620432),(1718,69826370871327),(1719,77380144848956864285180080),(1720,139100570427549),(1722,884741),(1723,9187325324954648723604),(1724,9187325324954648723613),(1725,10805821592),(1726,1153060609002479789),(1727,8523726939),(1728,102266259726501),(1729,76473450484245892672528553),(1730,14757656484240582467602),(1731,53881573171235),(1732,112162938249370),(1733,69826572066863),(1734,12027849146543121170498),(1735,7248076835),(1736,918837140670292132),(1737,7527118359970660556956),(1738,9408767324681045237824),(1739,1139515171880214698),(1740,77380144857966264442167465),(1741,9445818463005819003055),(1742,306275564543836180),(1743,127004197445778),(1744,65288783480752204265234568),(1745,572019281391706159),(1746,4685963945911790559314),(1747,14646948997100780822546),(1748,441390150434840597),(1749,490928097672495149),(1750,68726725025851),(1751,696393),(1752,4464404833902042333206),(1753,51682549948447),(1754,69825297268767),(1755,572010485097439287),(1756,70124486750212318741995656),(1757,572019282264203305),(1758,117269973957713831009583108),(1759,101167217483883),(1760,11073658953),(1761,69825297129503),(1762,69825498456095),(1763,59929893904416),(1764,16711991488),(1765,959372836119945369),(1766,58337607600936671668854881),(1767,252231819259592726),(1768,12027700517309386383429),(1769,7859218298442515480729),(1770,1071986469458370723),(1771,6936804533557734703141),(1772,139652205445246),(1773,959366237774971033),(1774,16711008318),(1775,69825498669136),(1776,571989592027619366),(1777,9372081013107104423958),(1778,1148547663124029610),(1779,927847088032825408),(1780,126457663045790),(1781,8560262141533687939208),(1782,2039934),(1783,131405465313438),(1784,72845197051658138817970329),(1785,72846340844380046826700936),(1786,70125667485961969869537416),(1787,574473699432992604957456220296),(1788,1135020367473262716),(1789,16107839691),(1790,138552693891228),(1791,1139513522210029631),(1792,1080966173539803194),(1793,6862999526923884249145),(1794,130304276013204),(1795,1144046262788341919),(1796,837768498012176421),(1797,1080992568865448030),(1798,2576143350272564686569056923418630),(1799,70126220762172394527023240),(1800,864788446912536744),(1801,14027415752),(1802,1035932929870848162),(1803,8855392028460267176034),(1804,58829375496247),(1805,72846340826355751168843929),(1806,1157562006049824932),(1807,1071985918628692124),(1808,9371630605863555178529),(1809,16711581748),(1810,16710541363),(1811,1153060608600137909),(1812,1053958869560934422),(1813,139653413290166),(1814,1035927978376962107),(1815,8707921659766498492578),(1816,112712022794402),(1817,954871434978828435),(1818,103366241058901),(1819,1144030867007455317),(1820,1139541563380416668),(1821,8855491090060889817153),(1822,1067454278904684692),(1823,1135012671898730661),(1824,9372026958920352137279),(1826,954868686333665364),(1827,103915929772194),(1828,14698586284),(1829,9335137999664885350570),(1830,1144052858447953982),(1831,8781695141206782714022),(1832,1085494517682479270),(1833,2210970833029067331860461986643972),(1834,15436775444),(1835,139102516650171),(1836,139101912670395),(1837,112163139592379),(1838,65893504672012992762839186),(1839,1035933479492067385),(1840,1139547610694721729),(1841,69826572410959),(1842,139102516650165),(1843,1153060608667197621),(1844,864791194214801465),(1845,1139539911093215405),(1846,112163139592373),(1847,9335137999111706812569),(1848,846777897163399321),(1849,77380439852725414145786025),(1850,119988322814695694584037380),(1851,1080992568865448033),(1852,56826302738952798155849876),(1853,1080961229026295973),(1854,116558434312338),(1855,7600954881358488158366),(1857,9408924972110560370878),(1858,14124589081765086717061592231679492102),(1859,1144027566728003710),(1860,8191340768108928786603),(1861,869298094726373530),(1862,88517196365904),(1863,1153060607526084773),(1864,58035080926035603012550708),(1865,14351828114618972332050),(1866,1148557009375371445),(1868,6936804533563641110676),(1870,8560212598639050645640),(1871,72846303896839356083912840),(1872,18112313658703887385969942125837598724),(1873,1080992565509521460),(1874,113261375897726),(1875,1135039063197188164),(1876,7822176154119836434485),(1877,846777897163530409),(1878,963146972382850174830203944964),(1879,7181205540),(1880,1053941276435390516),(1881,64080005230591513344573586),(1882,72544109439018734414512264),(1883,9298059801251386400804),(1884,72846340749790159054356616),(1885,8855491096660711178348),(1886,139654620708959),(1887,139652204838980),(1888,1053968765165641825),(1889,77380144655277889508679837),(1890,139654083772511),(1891,15436079199),(1892,1053941277240696884),(1893,139654889177183),(1894,1144052859521712196),(1895,15436079166),(1897,70124486763723117825433736),(1898,70125113921492577663877273),(1899,130304208838818),(1900,70729244816905070747426879),(1901,139654889193580),(1902,7822266265150013268120),(1903,116560715472954),(1904,869298094457921700),(1905,64382827035356422594650261),(1906,131955623329875),(1907,1062978718233108643),(1908,1135039063197909060),(1909,8855491114250145751124),(1910,1080992566852182088),(1911,69826572542026),(1912,131956831395949),(1913,1085498367852109997),(1914,1144042956668829732),(1915,1144046262451945540),(1916,5172638445673047561988331200168056),(1917,138554573144173),(1918,1053944575775580218),(1919,16711901396),(1920,1144052852139475006),(1921,614076294640320205283031974036),(1922,9372026982012110307454),(1923,9297915686061095739445),(1924,76473450493255290950525104),(1925,9371900854832117121108),(1926,954863182869479478),(1927,7822284278442500808763),(1928,106663500767381),(1929,1053941280126369860),(1930,9298023804342151118911),(1932,846776247090618516),(1933,1135043461243666541),(1934,9298059801252393132126),(1935,596759038582046463027678879880),(1936,9371765743541136859193),(1940,7822257256849300242490),(1941,918840439003709588),(1942,9371900852631214473310),(1943,1116992771199557683),(1944,918837140468826260),(1945,77378373754336014174068891),(1946,72846340749793457857699976),(1948,770065),(1949,1040442578087477443),(1951,8855256880339271532603),(1952,846777347407683748),(1953,138554573144189),(1954,373832857959227418),(1955,9371810779537410564153),(1956,17114677347),(1957,102263104987194),(1958,837739356055150655),(1959,1148557008972718273),(1960,869298094323605668),(1961,139652204838995),(1962,1035933479894769727),(1964,103366241058837),(1965,1035933479894769758),(1966,1053947874310463552),(1968,53332622811205),(1969,1148521271623278765),(1970,8633941017688607113310),(1971,75263454537274165730443410),(1972,1035933479625809979),(1976,81919321194564),(1977,959372836052836505),(1980,1035933479626334271),(1985,128658296512621),(1987,855787295844212911),(1988,53880633597987),(1991,954862088324022309),(1996,1144019870951653501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14d452f80f10ad5 0x11643018d888ad7 0x2142482cde90292 0x228403a862301de) (w 0xe6c34b876d11ca 0x712077c8b11a8a 0x22d41f941c5855e 0x7143588727059e)) (q (w 0x1ec482855b01de 0x17ac5058ad50ee6 0x273c01d8a3711c6 0x3be01d875913e2) (w 0x1c9c3928d471519 0x226a0e2cc11156a 0xfce34b81dd14de 0x1d6401d89f10b4a))) (q (q (w 0x1acc39340ef81de 0x3bc24246b385a2 0x1d6450b87590076 0x3bc20c8a1881df) (w 0xf442fb44198eb2 0x10643f285a51432 0x1d6450d80ef0eb2 0xf46144826e81df)) (q (w 0x243c37586230cad 0x212442b84e70a42 0x130c0c680090f82 0x178c59683050606) (w 0x23bc49788ab0476 0x3ba20cca170b4a 0xcdc41d40ef8eb6 0x1e9c22383f50f0a)))) (q (q (q (w 0x282c20c89ba890b 0x37a42ad85eb13e2 0x1e9c390871b090a 0xec03d875901de) (w 0x14863de87328833 0x1d6c242841914aa 0x1d9c01d875901de 0x3c465540ef8eb2)) (q (w 0x1f5c59587c10ad6 0x12163278c4a8833 0x15ae4d4834f1321 0x9ec2fbc1d50435) (w 0xce3ac80328c47 0x44c41d87991cd5 0x37e2399c0ef0e37 0x1d9e37e801d15c2))) (q (q (w 0x37e40b8867b0c25 0x540098767011e 0x3bc047803b00f6 0x23e3998243058e) (w 0x29f402e867b1251 0x23e077808f0e26 0x20ac018881d03a1 0x16f40088013002a)) (q (w 0xd5420d8d450b4a 0x35642238d95169a 0x245422c8df90076 0x23c22c873300f6) (w 0x14bc74486ac82e3 0x90c047879b02e2 0x50c70f408f81de 0x1c4c29785fb046a))))) (q (q (q (q (w 0x23e3ad808e82e3 0x23c38d81711df1 0x3bc03d82430076 0x12dc7b4832e811f) (w 0x38c07b850906be 0x246405c80b7064a 0x360451c89f10b4a 0x51c30287811c72)) (q (w 0x4ec11241478102 0x3c43e284190ffe 0x2d3209dc2fd065e 0x232409d81718986) (w 0x3da41aa8d450b4a 0x24bc4e789bb134a 0x27c4471813b956a 0x37a40bb81470386))) (q (q (w 0x1d643d088750a62 0x23c01d807b0bd6 0x51e0778243048a 0x4ec7138203039d) (w 0x117c0bb85eb0f32 0x6f450c8ab500f6 0x106c1aa89bb1836 0x23c077824511c6)) (q (w 0x26940778245139e 0x51e0a384570eb2 0x73a0dac03b0369 0x4ea04aca19012a) (w 0xd5443f80950406 0x26ec17e85a5053a 0x26944e78ab51416 0x6d4471800b0bd6)))) (q (q (q (w 0x6f40a3870d011e 0x1d6c077824501de 0x21d43ad81788017 0x2c38982450a5e) (w 0x2e12180ef011e 0x330c04ac7a91541 0x90c077808f033e 0x67c2e287590016)) (q (w 0x2c047807b0eb2 0x252400b826c8017 0x1c4c29788cb0d5a 0x3bc03d82430016) (w 0x34142dd400b811e 0x23c005803280f7 0x2b844e1400b8076 0x2fcc4fc4033937e))) (q (q (w 0x23e2bc8f668077 0xeb2005c7530015 0x6e41d340ef84ae 0x158456987248277) (w 0x25ac1b6894e828f 0x44009887882f3 0x208412c419f802a 0x6f62a28b4c836b)) (q (w 0x1d020e7c01519bd 0x257a0e8c6d311e2 0x2fec513420386a6 0x8d621d87ca844b) (w 0xcba121ce191389 0xa72122c17d02f6 0x7f433942579ea6 0x36c14b806e858f)))))) (q (q (q (q (q (w 0x1e121a9c3211b22 0x28221afc4050f5a 0x12ec10c43a78b4e 0x8665a68d610c8a) (w 0xd9c17d80bb0635 0x117e2758e9c88af 0x12de07b81b91775 0x393a2e2c4bb1dd1)) (q (w 0x1afc3938e870dca 0x93c51682c905c6 0x19ee519867f1d3e 0x14442ee84bb1d7d) (w 0x3a1c2cb84ed0a2a 0x2c243cb867b0422 0xe3433f804d096e 0x1c365708a2c8cf7))) (q (q (w 0x221c2758e9d0f2d 0x13433f8e0f0cf6 0x123c127467b871a 0x13401e8beb1776) (w 0x38bc774471b871a 0x14441d584bb0aae 0x445eb8dd30b2e 0xbbc1718491091e)) (q (w 0x10041f78b09009a 0x1cce1c684b70642 0x18f42a6845b0629 0x86c005808b0586) (w 0xe4c09283430ebe 0x24fc2018b09009a 0xe34190840107de 0x13c400c8102862b)))) (q (q (q (w 0x22c16180c11d6a 0x145222dc3430436 0x8443388bef0b2e 0x466026811908b6) (w 0x32043c784330065 0x160c28886150976 0x153406083ab0b2e 0x19bc338867b17de)) (q (w 0x24fc3ac875d0422 0x2c245eb840107de 0x124c08c8403166e 0x7c411781b90642) (w 0x1341c687970646 0x38bc3a48ee88757 0x104e25d84130aae 0x15340608f4309a5))) (q (q (w 0x165c20985110afe 0x1e82209c93f17de 0xb0c3af800b0c7a 0xeac209808b041e) (w 0x124c5eb8119166e 0x2c2402681b90902 0x100c20083ef0f2e 0x8bc0f881dd0642)) (q (w 0x86a08cc38d0646 0xc8c0f88315010e 0x1341c681250686 0x14442ab8502862b) (w 0x2fbc24f85970f66 0x3a7438d84b708d2 0x1d64108866f0ce2 0x4943f08343062a))))) (q (q (q (q (w 0x13411781190726 0xc841f787971612 0x4661c6832303e2 0x19cc288870f0b89) (w 0xf218ac4ed0b2e 0xc5448f80f708be 0xc8c0f887971612 0x4946e982e305de)) (q (w 0x13408c824f091e 0xea18ac38d0642 0xf474e84df1632 0x31ca01dc0e301ee) (w 0x40c00c87330afa 0xc5401d891f0eb6 0xbbc23f84911ba6 0x2c243cb832303e2))) (q (q (w 0x93c247812505c6 0x1341c683210232 0xf42748e9c8687 0x247c1a1875f01f2) (w 0x374c09283150076 0xb8c248848f17ae 0x7c408c824f05de 0xc8458483230f2e)) (q (w 0x93201dc38d009a 0xf608181f10416 0x1ba07cc6970a41 0x153c08cce6d1d32) (w 0x1f8428a85130376 0x125a18ac38d009a 0x21c171824f10ce 0xcf410d43438116)))) (q (q (q (w 0xcf61a1824f092e 0x27c45058c93143d 0x2c221c9c5dd01c6 0x45c01d43ab871a) (w 0x284c5c68a068807 0xe4c00580e30ef2 0x2aa21c9c4050786 0x185c10c44138f52)) (q (w 0xe341c9832088b7 0x19fc2014117822e 0x165c2884117822e 0x93a201c4ed0727) (w 0x1ba22fc21105c6 0x153c23fce6d0c7e 0x13ac06a85150a26 0x6740dc80810fc2))) (q (q (w 0x134707811701ee 0x367a07bc67f071a 0x247c2768315019a 0x13433f845f01ee) (w 0xcf207bc117071a 0x133c736806f05d2 0xb8c76943159e22 0x144c274891f0206)) (q (w 0x45401e8f11062a 0xe3402680cd01aa 0xf601d80f7022e 0x7d4081c55100dd) (w 0x1340448cff056a 0x1f8406a80f701f6 0x45c1c6803d0372 0xc5400d8df6862b))))))) (q (q (q (q (q (q (w 0xf404481b91ba6 0xf607b8117009a 0xc560f884051d65 0xcf65078ae11425) (w 0x27b224fc01b0b45 0x154428744b7971a 0x67423f849f09a7 0x134e26784d2893f)) (q (w 0x67423f849f1e22 0x137c58c89f0893f 0x6e43f080d5093e 0x45c071838d009a) (w 0x2c03e449f81ee 0x140e60e8b5689e3 0x2ecc326452193e2 0xcf458c84df169a))) (q (q (w 0x2c2425bc33d096e 0x127c6d081a5022a 0x45c071838d009a 0xf434384f10d0a) (w 0x15543cb411581ee 0x45424fc0d90b96 0x45c24f4115822e 0x38c3ad8520822f)) (q (w 0x3dc01e868709e2 0x1f8201ec115022e 0xe3406a80f78376 0x45e2ac860c822b) (w 0x101426988ed00dd 0x36408a831501d2 0xe3401e8129019a 0x1eb43af449f809a)))) (q (q (q (w 0x13ac202811d0f4e 0x13a400a8d3505c6 0x45418a80e90372 0xe3409480cd01b2) (w 0x47601e8bf7009a 0x77407cc0f90449 0x110c60e82471792 0x4742268867091a)) (q (w 0x34d417184eb080a 0x2fdc0dc84e9002a 0x36408a831501d2 0x1341c68129019a) (w 0x7d415a411d807a 0x2c1c2883b00fa 0x37c41608b0280fb 0xb8c69a807d023a))) (q (q (w 0x127c27584e9002a 0x3a42028bf70372 0x33406c8115062a 0x1341c6803d0252) (w 0x7c4104801280fb 0x27b42e88d60823b 0x12dc19e86471232 0xfa112c6850413)) (q (w 0x9ec28a81d509d2 0x134177859b049e 0x2e41128209071a 0xe3409480cd01b2) (w 0xf45fb81a5009a 0xba413d449f80fa 0x165c03784b783ea 0x13433f84ed0a2a))))) (q (q (q (q (w 0x3a7403744d3822a 0x75401f81f509d2 0x33408a824f04f6 0x4a406c838509e2) (w 0x134c01e804d071a 0x165c2aa85168a43 0x13c429082e900de 0x36408a849f070a)) (q (w 0x1341c6803d0252 0x37f467f449f89a6 0x822269c38509e2 0xad40fa806f0b3a) (w 0x34d40d280b919fe 0x10427584d3002a 0x1f424f81b9023a 0x4a4066811501b2))) (q (q (w 0xf45fb804d071a 0x10427584d3044a 0x69406c80b9022a 0x6e424f811d00fa) (w 0xe3409480cd17ee 0x1ba08ec03d009a 0x144c75a854f1e6a 0x896112820999fe)) (q (w 0x19fc22f80151be9 0x1341c6812901b2 0x127c01e8bf70372 0x13c410442b5823a) (w 0x47415a8225070a 0x3640d2807d093e 0x4a408a8bf70172 0x1f601e838d009a)))) (q (q (q (w 0x37c428884cf007d 0xe3402682ef0b3a 0xe340268f3500de 0x134311824e807f) (w 0x112c49c4115871a 0x1f42ee8e54823b 0x3540dd8bba8413 0x86a112c03d071a)) (q (w 0xe4a08ec22f023a 0xad6267801509d2 0xe4e323861713fd 0xcf224fcafb140d) (w 0xec34284f10726 0x82405c8bbb034a 0x1f42f0803d071a 0x360c2a8860c8413))) (q (q (w 0x17743428a55159a 0xad21c9c22500fa 0x47c5f58343023a 0x824202807d019a) (w 0x7c41c6804d049e 0x89413d81f500de 0x476104838d1612 0xd0e3d3844f0935)) (q (w 0x1d7c269c44b0689 0xad4091822f0686 0x33408f831501d2 0xba4171806f0756) (w 0xf41c6804d023a 0x89403e85dd0bc2 0x5208ec209080a 0x90424b844b0a4a)))))) (q (q (q (q (q (w 0x2464030422f8f3a 0x90425087a708d2 0x125c05c8405071a 0x10141c681230482) (w 0x14a435242b5823e 0x111407c86dd09d3 0x1c740ee8241092e 0x13c41a18c1d0112)) (q (w 0xe3411782b5063e 0xc54074811f080a 0x38e407c422f819a 0x11341238c1d03ba) (w 0xb0416282bd0886 0x8bc1718d35092e 0x13c4202838d023e 0x385207cc38d1612))) (q (q (w 0x3fc18a847f1e82 0x1bc066811f03ea 0x141c28080f90232 0x8242028393023a) (w 0x178401e838d009a 0x3e6112807d0bba 0x3fe07c867f096d 0x3a427584cf0a21)) (q (w 0x383c2a883ab019a 0x3e41c6804d0cfe 0x46611280ff00de 0x19fc2ee88071e75) (w 0x1f603e804d01f2 0x19208ec7bb1d0d 0x13433f8e0f00fa 0x1f608c80f9071a)))) (q (q (q (w 0x19208fc4cf00c9 0x383c08f807d09d6 0x3e41c6804d0cfe 0x46411280ff00de) (w 0x194066803a80cb 0x1d0a01dc0f90cfe 0x167420187050aae 0xfc2758bea80cb)) (q (w 0x2fbc0dc8125019a 0xbbc74f827b00ca 0x383c07f806f0076 0x89407c867f08be) (w 0xee1c6804d007a 0x3a7c13d820d03f5 0x13401d82ef071a 0x1ebc2ee8612807b))) (q (q (w 0xa5411884a110da 0xf403482970512 0x8345f781b91c62 0xec1778e9f04f6) (w 0xf6026838d08be 0x37c71986710a21 0x177409281fb00d2 0x9ec5f7886d033a)) (q (w 0xec245848d049e 0xfe026838d08be 0x93c12682e903f5 0x27ec7a985be80cb) (w 0x12ec60e8ce680fb 0x201c28886ad0bf6 0x84c01e86710cde 0x9b40cc81a1089e))))) (q (q (q (q (w 0x117c0328bef088a 0x37e01d804d071a 0xba413d82950941 0x1945f781b901be) (w 0x1341c6845f0076 0x13ac73f403f807e 0xfa032c51510da 0xe3422f80650bba)) (q (w 0x14273403f809a 0x16945ab85d30fee 0x16fa032c7e9109a 0x17473340df8ede) (w 0x3fe3608dbc81f3 0x4664d98b6f137d 0x394a08fc61b16dd 0x1dd43bc853f02b2))) (q (q (w 0x7ee2d28bac8343 0x8264d084291395 0x2802109c4c913d1 0x28ca112ca070d6a) (w 0x30244d6422f97fa 0x222c05a80fc8463 0xee40cc888e81fb 0x2c0fd4241877e)) (q (w 0x16944f742479ea6 0x27bc52685ba84f7 0x28cc7658ad8856b 0x23840588940857b) (w 0x275c15e89ac8163 0x255c47a89b8857b 0x2742160c9cd1346 0x169c15a42c5903e)))) (q (q (q (w 0xb8e1e48636856b 0x268218ac2550759 0x188430b89af0016 0xe4e2b385228687) (w 0x140518c3518fe 0x11fe0528d288757 0x3241868d190ea1 0x2cac3e487f108fe)) (q (w 0x16ec142815f0a8a 0x11fe2d387790eea 0x27ea25bc3811715 0x133e05c80d90b7a) (w 0x942061c0c30b79 0x2e6c66c44f18bee 0x1b2c3ba450198de 0x20740188bdb0a02))) (q (q (w 0x4400980151056 0x1eec56182af0c42 0x19dc43b84fd0a03 0x2fbc3dd86e50ce6) (w 0x4400a80130082 0x140628088768a0f 0x2b840e785071bd1 0x14863ae8de88a0f)) (q (w 0xf0c292c7af17d9 0x7a42808a81117a 0x4c0088a750d1e 0x72280c761002a) (w 0x21dc280867916de 0x18840088013002a 0x1332280caf11bce 0x347433285af0d82)))))))) (q (q (q (q (q (q (q (w 0x336c54187510556 0x7a4523831b107e 0x19fc00e8a750dda 0x2f7428084f30cee) (w 0x20ac40e80310f16 0xbd40088013002a 0x19cc1a782350c42 0x1045f7875f0063)) (q (w 0x202c00880150026 0x140619487610f0e 0x153603482651c71 0x35a22a7c7551bd1) (w 0xd8c32345578cf2 0x2b9c6b2457d897e 0x3a1c00a80130022 0x37a22bfc80b0fde))) (q (q (w 0x440208bef0062 0x153c1388013002a 0x1b943f78e871016 0x19ca018c57f122a) (w 0x1b9c6f481cf0cf2 0x2fbc3728031033e 0x4c00a80110082 0x472018c7ef1d0e)) (q (w 0x2444018880b0fde 0x3a42838df88063 0x4400a80130062 0xc640587ef1d0e) (w 0x4456c8521118d 0x18846f380150026 0x148a018c80b0062 0x18ac2f685d3095a)))) (q (q (q (w 0xc4752411d8b5a 0x13f621484fc8063 0x37a427e8ac31015 0x13f60088013002a) (w 0x37a43ae85011229 0x13f46f380e91222 0x9c400880150026 0x233a138c6e50a9e)) (q (w 0x21dc22a84c9154e 0x67c37381cf0cee 0x2fbc372867304e2 0x3a46f480310082) (w 0x5400984fd1bce 0x16840e740418022 0x193c68e8c410d5e 0x5400980e91222))) (q (q (w 0xfd40188a750022 0x3a448888a510aa 0x5400984fd1bce 0x73e0188a750022) (w 0xc5c0af828500c5 0x20ec60e40638636 0x1e343c5841b1cd6 0x73c0cf80410f0e)) (q (w 0x10445288548083 0x13f46f380e91222 0x29d400a80130022 0x141c40540118062) (w 0x1dd2008c0111bf2 0xf843bb40138d76 0x4475240158d7a 0xc635889e28023))))) (q (q (q (q (w 0x365a020c7ad1979 0x2dbc4ce40e99cba 0x27ec5b08320833f 0x1e8c1c583fb1a06) (w 0x3a61fd80e8839f 0x53c52d84670775 0x14a457f86a484e3 0x9c4043826f0dba)) (q (w 0x1e8c3ab81cf183a 0x357c144806f0f5a 0x3bfc06a80e903ae 0xc84066831f1a06) (w 0x1e120e7c3fb0716 0x1bc0e7826f8ab2 0x35406680e90512 0x340c18f83211dfe))) (q (q (w 0x35da0e7c3fb0716 0x1bc047817303ae 0x1564695828d167a 0x35e2138c3fb0f0a) (w 0x2cc3b843e180d2 0xf845e4806f19e6 0xfec3c28559002e 0x13f62ff8efe88ab)) (q (w 0x35da138c45504e2 0x75c14483e101ba 0xa2470e408f811e 0x13f4695808f167a) (w 0x23e13881cf07f6 0x27c44d280291415 0x255206ec959143e 0x26821f0c029190a)))) (q (q (q (w 0x346a1f0c3e1190a 0xf844f6899f1796 0x11563ae899e87c3 0x269a280c75d1341) (w 0x141e4ad8a011712 0x280c4ae8b891351 0x1aa471d85070f86 0x514233808b0a66)) (q (w 0xa5c14483f70482 0x35dc1c4837700da 0x5c0698b790642 0x2d544d143778032) (w 0x1d5c0fd83e112ae 0x35da1bbcc1d06ee 0xfec55b80b30ed2 0x258a1c4c08f002e))) (q (q (w 0x106c1bb8a1516b2 0x73c1fd80410712 0x307404787ab0f5a 0x10613887a309fa) (w 0x654034806d0c19 0x22c233408f87f6 0x9c61c68ab8839f 0xdde1c184050935)) (q (w 0xe263c582af0f1d 0xd401b8dcf11a9 0xf8634a85ec806f 0x6345fc84a50b7d) (w 0x276400589ca8a0f 0xc5c0af8c5a8a43 0xe0f180031ace 0x2722a7cb8d1429)))))) (q (q (q (q (q (w 0x1c14008457f850e 0x13c412745838e0e 0x1a0c2ef875700a2 0x16766ed896289e3) (w 0x168635786cf1db5 0x168e4d78c171389 0x17164fd8cd309c1 0x1d0c2e8c5470d49)) (q (w 0x21f22f0c6fb0da2 0x13fc74f824b0702 0x155c2b9859f0d4e 0x1bec33c87430bc2) (w 0x24ac4e244ff85de 0x153c20d82fd1412 0xd6c07683330662 0x15c4675803d12c6))) (q (q (w 0x1d744d78a310d4a 0x1bec33c87430bc2 0x2e0c27f81fd05de 0x2d02198ca330f6a) (w 0x862199c06b1802 0x20ec4fd8a09183a 0x1a40268a15167a 0x20ec28189fa8433)) (q (w 0x8644b180ed167a 0x2712034c9af00d2 0x152c037854d11ea 0x2da210cc6cf0d4a) (w 0x282460e85110b5a 0x1bc21885490a8e 0x2f7a27fc6cf0d4a 0x271407e8ed505fa)))) (q (q (q (w 0x13fc175854d0512 0x1a410c8963009a 0x1b3c37d86a70cf2 0xcc43d789d906aa) (w 0x8663ae89af1462 0x1d0c175854b00dd 0x19e435282191c26 0x13fe19886cf0df6)) (q (w 0x18245048b6d13f5 0x1d0c17584ff1076 0x19e410c89eb1c26 0xcc436786fb0d4a) (w 0x384c034806e8433 0x1cfc3ae86a50a8e 0x19e410c874105d6 0x3545dd40698df6))) (q (q (w 0x6bc4cb8963070e 0x64c23b847b07b6 0xeea198c41b033a 0x4409e833102ea) (w 0x285435285711c26 0xd5417282c90e7e 0x26bc5188d9913b2 0x1bc0348a330eba)) (q (w 0x19e410c874105d6 0x168c4ec42e58df6 0xbac2e882e485d7 0xb241aa80691466) (w 0x366439f874113b2 0x26bc33c86fb1462 0x1a62d082190eba 0x20e04280830021))))) (q (q (q (q (w 0xe046068e6d1b25 0x8660768d1a810b 0x922040c0810105 0x280a041c67905de) (w 0x3862172ca010d2e 0x271451382eb8b5a 0x15640424331935e 0xa5c2ac806e89ff)) (q (w 0x140e584831f01a2 0xe0419084ff1cf9 0x10141c08503080a 0xe0420283a28a07) (w 0x1ebc7618acc8747 0xccc36e4547880a 0xcce28185470746 0xee21d1c4450021))) (q (q (w 0xa5c3714503888a 0x28b22a3c3331ea2 0xa5c0fb454f8c82 0x258c373895a8aaf) (w 0x13ac268850c8ae3 0x268c5c789b88a1b 0x168613583be8ae7 0x1ba2d1cb2913e1)) (q (w 0xcde1dd833702d2 0x282c4ff8aab143d 0xfd4739841b088e 0x1eb43aa8b0f0ab2) (w 0x28b22e8ceff0c16 0x17e50a89d900be 0x27fa2fbc4630f09 0x273c66a8a1f1b6e)))) (q (q (q (w 0x3bfc2e887550ea6 0xbcc67f45d1988a 0xee40cc846685e7 0x114444e4199877e) (w 0x1a9c2bd86aa8c17 0x6342608a628c47 0x73e04481ce8c6f 0x2d4c4be856316e9)) (q (w 0x1c0400845638e42 0xadc04e463d8dfe 0x39c2320c49b0942 0x344040438b8716) (w 0x19ee30d8b3481a3 0xc82347c00b0c19 0x1e1234ac0d506ea 0x19b44e346ad98be))) (q (q (w 0x60606a81808cdb 0x307c310800b132d 0x103620685f68d77 0x191208bc1170f09) (w 0x308a0d3c647034e 0x17419b45f79856 0x1ad44ba43378ab2 0x1e4318872e8d7b)) (q (w 0x159c12c88211036 0x2cc0b280e88dc7 0x2ce1fd889b077e 0x37b2383c5ff0709) (w 0x3f427e8c1d0f26 0x1d0437287570ea6 0x18ac4ff471b8f56 0x3964148871a8e3b))))))) (q (q (q (q (q (q (w 0x1e140ba806f14ce 0x174420742918f56 0x246215cc1750572 0x23bc4b9834b00f6) (w 0x26344f88cd5125e 0x103e3ab85090eaa 0x27ec796801f1c6d 0x2c3c177840e8e37)) (q (w 0x1eac0fd83c30572 0x180c60e87928573 0xd7c02080fd0dca 0xae46f687570ea6) (w 0x180c30385510e7e 0x1e14148806d029a 0x38944c642918f56 0xe2c06e42b98eaa))) (q (q (w 0xd7e2d1895881bb 0x256a1c5c3a713f5 0xe9e5938955150a 0xe9c4c78a851311) (w 0x271417b8996874f 0x198c1d38f8e881f 0x137c16343a78f7a 0x7ec15c87508b47)) (q (w 0x1d543ab80dd0f7a 0x20ec59e8acd00ba 0x1d4c14886cf0db6 0x2de05b808081bb) (w 0x1eac148ce571619 0x37433a87068573 0x19d4341807e8e0f 0x19d465c407f81ba)))) (q (q (q (w 0x27c4399c0dd0d02 0x1fa3b3c0dd0cea 0xe9a03fc7670572 0x1b3c39a8ba70722) (w 0x19d43418b0f0d5e 0x8ea15cc70701ba 0x18f478443a78d9e 0xe44092848f0372)) (q (w 0x246407180b9194e 0x1a0c0298675065e 0x149417a80dd0d02 0x4941a58972824b) (w 0x154438d89f10866 0x1eac4dd823b0d5a 0x1d4c03f82b9074e 0x1a0c33a870705ea))) (q (q (w 0x2644fd412581ba 0x1fc55381248133 0x4962d689a080ff 0x19d438385ad13fd) (w 0x169c4b642b981ba 0x2b0c4fe43a792de 0x1ab604d84a08d03 0x269403f871d18d9)) (q (w 0x1c1c06e8675131a 0x1b644f8407f8572 0x37433a87ab00fe 0x283a03fc7570e66) (w 0x4206eca0d0d62 0x27aa15cc7130e2a 0x276450a897d073e 0x12640c98d7a873f))))) (q (q (q (q (w 0xd0c4d146758942 0x260c21489968687 0x1c1e73b8a1e8db3 0x176c278808b013d) (w 0xe3c45687b105de 0x36468947138d06 0x11fe23f89188e2b 0x28ac49b88f71166)) (q (w 0x126a38dc9f51406 0x1dc37a471d888e 0x18245e4473380ea 0x30fa3b3ce570e6b) (w 0x36419f476f85ea 0x1e66029812c867f 0x26a23cdc00b1405 0x38f459e479d8eba))) (q (q (w 0x1e8e06c83831cce 0x39ea20bc389082d 0x211c27347ab856e 0x6c42af88010f63) (w 0x2d3432386451246 0x2f743c8455f921e 0x1e6c76247cb8872 0xa4c037479b8c2e)) (q (w 0x156424d849902de 0x156436f860c8fc3 0x5cc74782970dba 0x1e1236fc4050f0a) (w 0x303a3f0c3f50fc2 0xa2407447e585ea 0x5cc59e85ff01a6 0x3a45d089f481d3)))) (q (q (q (w 0x2e45d047ef8172 0x27d43f289911612 0x15146d286cc8fef 0x198c33288630c36) (w 0x128c3d387c1145a 0xa3c501801d0cea 0x372c0698ee304e6 0x1fdc3038b3d0bfe)) (q (w 0xc1418189a9141e 0x22cc3f789bf05fa 0x1dcc3a7874d11ee 0x101418f81dd1612) (w 0x234200ec7e51322 0x38c5fb46cd8b4a 0x12843d5849a8fcb 0x1b6636c897e8f57))) (q (q (w 0x284a3f7cf151465 0x2d5a3fbca070c2e 0x290a316c62d01e6 0x5c0a74807809a) (w 0x40600c8100802f 0x5420a7c019029d 0x52c04040198032 0x33606680808297)) (q (w 0x202067c0cf0101 0x4fc0404145828a 0x2060698080827f 0xc52069c6fb173d) (w 0x1f040c68657085e 0x1ba41e7415185fa 0xc5634e869f0dd6 0x198c33081e30c6d)))))) (q (q (q (q (q (w 0x206410243cf9506 0x1d2c3a782aa840b 0xbec05f831a8c6f 0x1ba6215878c8d3b) (w 0x10b45cb480b8dde 0xf5c0f58cec9037 0x1dc291481d8d86 0x17bc2f683ab0272)) (q (w 0x129c35a80778b4e 0x2cac42787f90bda 0x1dd42a28917050a 0x16f43bc815f0b76) (w 0x1dd21d5c8950b4e 0x79c65d47f99c02 0x18dc664481f8d86 0xeac4e1482b83c6))) (q (q (w 0x26642328d1a8757 0x3e607c8734908f 0x3fa2efc5df1875 0x159437781a90a6a) (w 0x2af448784710c96 0x26ea424c5910c42 0x32cc687484f8eaa 0x370a428c9190b76)) (q (w 0x384c3a146318c62 0x218e33c82ef10ab 0x170c27d80c5008d 0x321c3e68b2b0a86) (w 0x2c5c0f481eb03c6 0x219e264874b0cca 0x2cac07f81eb0ccd 0x19dc2cd873e90db)))) (q (q (q (w 0x3c6c3ab823090eb 0x25841b6835710ef 0x1ad44ad487992f6 0x30243ab8f1a90ff) (w 0x1af443f835706da 0xd4443b487990f2 0x1ad44e8887f86d2 0x21fc4eb48878d7a)) (q (w 0x4243fc88712f6 0x3c6a224c4490896 0x3284118835918b2 0xd9443b488792f6) (w 0x1ad44f1434b8696 0x222e35a89f290ef 0x221c35e834b1d91 0xe140fd8b508697))) (q (q (w 0x1d5c3cc888b0eaa 0x21e477d801f10ee 0x7e1a5888710fe 0x28321a5c6351b69) (w 0x3e0c44347998d6a 0x3c6c1ac82310eba 0x7e44386bd003e 0x23ca35ec6210f31)) (q (w 0x23fa43cc6b50d96 0x1c8435a86cb115e 0x12fc3c583891202 0x21fe35e87991e72) (w 0x1d0a443c2ef0e85 0x15442cf488b8b06 0x22760f88082911f 0x3a0a27ac2ff09e9))))) (q (q (q (q (w 0x1c4c77f48a5889e 0x191c0bf88789163 0x1e6430d8b9b0712 0x22d6245874282ff) (w 0xa8a45ec38910f1 0x21fc43b48c783d2 0x1d6411789010cee 0x2f6c45e48cf8ee6)) (q (w 0x1d6411748bd8d92 0x23860a48a5291ab 0xb9c12e81030e85 0x21fc11741038022) (w 0x221c10a425d8ee6 0x97443b8e510b36 0xee40a181030116 0x160c3ae83ef14a6))) (q (q (w 0x2c3578901119e 0x31443658cd88207 0x2e645cd8389006e 0x1e6436486bd15da) (w 0x1dcc118834f045e 0x1d7408180379d92 0x22d443a41038016 0x4412e88770b36)) (q (w 0x233c2c181030886 0x40e00586af1202 0x8bc3cc8af90461 0x40c10acefd0ee6) (w 0x377a081c75d0016 0x89417387430b0a 0x1dcc3ac822f0206 0x160c35788cf0f32)))) (q (q (q (w 0x156c0bf425d9202 0x1d64117825d0022 0x1b243b98103044a 0x2e6c25f88bc8207) (w 0x1d74118817f8c36 0x5241dd425d8ee6 0x238401b46bd888a 0x9741128215088a)) (q (w 0x40c3ae87730f0e 0x1cfc30a8c70806f 0xdc11787a9114a 0x233c48086af0ee6) (w 0x3b2201bc7990206 0x10e44708879178e 0x1e3477e86250836 0x5fc1128a510f16))) (q (q (w 0x8c40bb86c90ee6 0x8bc37281030eba 0x1dcc48080370e06 0x2bc411740378f32) (w 0x1dcc3ae82310eb2 0x21e2081c0371eba 0x3b6456486c91036 0x5de3ae80371eba)) (q (w 0x36c423d80ed0365 0x5dc03a82ad054a 0x8c476c878d06aa 0x298c40187730eba) (w 0xdc7ae810315ee 0x8c41aa8dab0d92 0x1d7476c8f5d0ee6 0x1cc43c4075806e))))))))) (q (q (q (q (q (q (q (q (w 0x1b24564807500e2 0x225c01b875d1db2 0x1dcc46a80371eba 0xdc3aa8f1a806f) (w 0x3a4a01bcf830ee6 0x5ec0548b2b0742 0x191c67c87510bde 0xa142d685d516ca)) (q (w 0x4a2038c6170ef2 0xdd46814073819e 0x33e1c3871480eb 0x1f4a081c7bb1345) (w 0x34512412997b6 0x1b643c6400d9456 0x1b6464241778f0e 0x191210ac99702ff))) (q (q (w 0x1482112c6190b0e 0x3272118c6170c42 0x976318853501ca 0x111620287ab063d) (w 0xf643318cb314ad 0x1ac432789431206 0x2d843b845218016 0x11ac3b0883b0f6e)) (q (w 0x265a2c3c00b0e42 0x148600585870a42 0x1a9a2c3c0d1016d 0xad44f747158df6) (w 0x17e02f89ea856b 0x268c50a837d14a1 0x1d541a08c6c8f33 0x17414986748f57)))) (q (q (q (w 0x37c3324803967a 0x3ac0738a4a81bf 0x114c228801081d7 0x15ec29944518772) (w 0x144a43ac6a70d56 0x32b4487451389be 0x21de5a684bb0c8a 0x25744e988f51351)) (q (w 0x21fe206811690f3 0x1c04353825f0861 0x21d600d88748863 0x28ca443cc8d1389) (w 0xb4c1f548a58ef2 0x1f6c3eb88350fa2 0x9f468c81e485a7 0x7a41b282d316fe))) (q (q (w 0x1f04253818485a7 0x20d63e487d70ffe 0x22d634f86eb04b1 0x20843e084a7189e) (w 0x22f632787db0fae 0xc5434d856900f1 0xf0421f82531072 0x106c167812f0306)) (q (w 0x6b423c847d02c2 0x58632786b10736 0x1bac3e381b50d3d 0x22f432a84c10a7a) (w 0xbec187830b02c2 0x193c358839b05ea 0x22d20b0c1e303d6 0xb5a0dac6550a7a))))) (q (q (q (q (w 0x6b4266847d059e 0x6d445e83d9107a 0x244108829108a 0x78c0f58d1d0f8e) (w 0x1d4425486b10cc6 0x261b085e30c9e 0x16d42d58c991411 0x22fc48187510012)) (q (w 0x26327839b1286 0x220dac5211931 0xd842f1866302c2 0x1ac44a188bf1206) (w 0xe1c63540098c9e 0x106c2f185e5036a 0x365c1df83470bfe 0x38141468d910166))) (q (q (w 0x1e142ac806f052e 0x244cb83fb081a 0x28c434889d9145a 0x16ea004ca150f6e) (w 0x1ec3a782f91a1a 0x24246864161903a 0x198c55b86530836 0x45c0ee86af02d2)) (q (w 0x265c1fd889b0f0a 0x250c45f890302c2 0x27ec2de80b90b76 0x3c6471041618716) (w 0x9f42ab841b08f6 0x265c017889b156e 0xe6c3b98943117e 0x20ac41a402f8786)))) (q (q (q (w 0x5a42d0802f103a 0x5841e18785022e 0x240c46485bd0172 0x28241cd8943117e) (w 0xe2c4fd8a150b76 0x45a017c1130ece 0xfec190896301aa 0x27641a38f4706d6)) (q (w 0x2f241fd899682c3 0x1d9c4fd8153018e 0x2d4c69e86f8836b 0xe1c30e8619135e) (w 0x17bc1fd832106ea 0x28c691899712c6 0xbc05280bf017a 0x28244ec89431206))) (q (q (w 0x16f40da80b902c2 0x27ec50a8a31145a 0x289c08987670716 0x154a004c7b70012) (w 0x20740f18a570f7e 0x28b44a188bf1206 0x27145188ca9165e 0x954158402f93b2)) (q (w 0xb3c150841f0dd6 0xc6405f802e817b 0xbe4e289d9078a 0x28b42ff8c1d16dd) (w 0x3d1c207802f13f6 0x285400489971462 0x12c42f6411393d6 0x358466d875102c3)))))) (q (q (q (q (q (w 0x282427988bf0b5a 0x28541e28319183a 0x1d7450f41b593b2 0x44c2ff81b484ab) (w 0x3d1c207802f13f6 0x244e28a31132e 0x2f42b18420805f 0xf0c1a3837318d6)) (q (w 0xc9419189af031a 0x308417e8303060a 0x22fc48180b90b72 0x198c0ee89d91286) (w 0x2f626186b10c9e 0x3082089c58b0e15 0x3bdc05e8ba1048e 0x389c2ff8a2713f6))) (q (q (w 0x244e287b7145a 0x194c6c340bd805e 0x358466d8160836b 0x282450a88bf183a) (w 0x169c2de84f30ea2 0x382150c0bd1412 0x185c27c40e18c3a 0x1d341828ead0fd6)) (q (w 0x130c2de81b50542 0x22fc48185a70b76 0xbc18489d9142a 0x244e280bd1412) (w 0x139c63384cc8013 0x3584150cf611246 0x13cc50a8113183a 0x3bdc5138a2d1412)))) (q (q (q (w 0x1edc00489fb01f2 0x1672004c0bd005e 0x1a5c1cf81dd00be 0xbc07c8a270d62) (w 0x17e0048a2d0f6e 0x3bdc2708e271411 0x2402f89fb19a6 0x28ca004c7b7005e)) (q (w 0x17e516802f95c2 0xf8c3bd40098012 0x25f47428962817b 0x2e419383810706) (w 0xac60ee89431206 0xb5e2c586190c89 0xc2e4d7835912f9 0x33f44be83651461))) (q (q (w 0xc8e3888010862b 0xbca1c5c14b077d 0x1a1c02681150116 0x17b4258890e85e7) (w 0x22fc481847e873f 0xf8e4fd8a331286 0x239a210c4a90955 0x19e46cc443f8016)) (q (w 0x11f6348803688f7 0x12a647d88b71495 0x1d4223ec47d1a71 0x3b943a844ab8ca2) (w 0x14bc11e80108983 0xf0c35e863d0d4a 0x8f63b9805f0ef2 0x8f435787731db5))))) (q (q (q (q (w 0x16a41588c8a847b 0x191a158c5bb0b86 0x91c0da44f99172 0xac432c84c31d5a) (w 0x1b2c1e183d51656 0x1dd43bc88870d92 0x22fc481894313f6 0xc92158c23d138a)) (q (w 0x2ffc7368d810102 0x42c35384311962 0x271467e80690df6 0x180472485fd143e) (w 0x2e0c11e870d0562 0xac66c582d4847b 0x2d32218c0370ee9 0x186c70545218976))) (q (q (w 0x158e2a586a48a7b 0x104a2b4c4051dc1 0x26e3d484050136 0x1e1209fc13f00dd) (w 0x37c2209c3f5066e 0x14922cec2ef071a 0xd0c78645a987ea 0x9441068e468b57)) (q (w 0x294408145b9849e 0x18663428d988207 0x299a32ac07f1435 0x1b3c343c6a50a96) (w 0x1b3c3d787850df6 0x11440cc46558caa 0x1ba043c0870112 0x9940a2813d0a52)))) (q (q (q (w 0x1aec4c5470b84d6 0x1b7453486a48ef7 0xee41dd813d0e16 0x1de44e1413d88b2) (w 0xe2419582ca8f7f 0x2d5c07886cd0f1e 0xbfc73a42cb812e 0xc4e1898778906b)) (q (w 0x2e34310843f1205 0x23ac01a80390bb2 0xe626a85ca806b 0x177406c8dcb1cda) (w 0x10145af897a887f 0xe9c2de48398076 0x7c3ba43a792da 0x1a5c4bb8a5512f6))) (q (q (w 0x155c1d38a5d12ea 0xe0c18f81dd100a 0x2e401d8839087e 0x20e41c18321019a) (w 0x222423f896e907b 0x221e04b803512da 0x65c62386d512d1 0x2b843ba8977006e)) (q (w 0x25b44b38105110e 0x65e41e843f0076 0x7cc41d803b074d 0x25ec584831f0172) (w 0xe0c41c883d032e 0x19020cbc03b087e 0x26b2149c4a10526 0x65c1ac840516be))))))) (q (q (q (q (q (q (w 0x190605c8b08874f 0x297441d81f30199 0x201434b89a70dba 0x2c2418f80d503ba) (w 0x23142de48398706 0xd644cf83210172 0x65c1c183a71b96 0x20e452a89a8832f)) (q (w 0x267a1d3c03b080a 0x2c246e580b91a92 0x10141c183a71342 0x26bc1a18416874f) (w 0x41423f89a10016 0xd44d1899f1122 0x26b42358dcb012e 0x26b43bc83c3074e))) (q (q (w 0x350c72943a7874e 0xecc0ac80a69073 0x2ad441c40a7875a 0xe413c43b3812e) (w 0x1efa01cc5dd01b2 0x106c24c83c307de 0x1ecc02f8b8f0f1e 0x215c08e47618ec2)) (q (w 0x1bb437387e91a02 0x15cc4df89b70876 0x2e3c3c7878b0712 0x157a08ec035012e) (w 0x271441cc0f5053a 0x47450a8a0913f6 0x27b208ec1fb183a 0x37fa41ec5bd0912)))) (q (q (q (w 0x2c24267878f100a 0x7ec3b0811d197e 0x30741c1810508d6 0x2742218f868ec3) (w 0xe408e876107de 0xec082846b09e6 0x20f419e4039874e 0xc9c05980b9099e)) (q (w 0x4743b08287051e 0xe0c082846b03f6 0xe42008dcb0802 0xe61d3803b09e6) (w 0x1de44528c131c99 0x4761e183ef080a 0xcf64db83ab1369 0xd41c48b9b0af9))) (q (q (w 0x27f4453847e8757 0xd41d5857d93de 0x55c1b14761812e 0x31fc4688d49093e) (w 0x1d8450389f91426 0x30743c783890876 0x26e224fc03503f6 0x106c3f0837717aa)) (q (w 0xdde1c18b8f0f1e 0x1d863d78c49022d 0x11ac24f87af06ed 0xf8a1bbcc1d020a) (w 0x4741bb8a090ec2 0xe9c0828039087e 0x47642d84f88073 0xa142a28a631886))))) (q (q (q (q (w 0x19f476d873d04ae 0x2d34390823d144e 0x22fc235805f1466 0x8f604b89fb142a) (w 0x8f41c184cf1611 0x8f608284f3048e 0x63c1bbc7c313e9 0x29541c186410b7a)) (q (w 0x63e1d38039047a 0x63c13d87c31dc9 0xe452a83a7047a 0xf8e31082ca831f) (w 0x38a450685a501e6 0x8f40c789f3115e 0x63e01a8039074e 0x9940f98a5d0715))) (q (q (w 0x2134273438b997e 0x18843f489230ba6 0x3b7c4dc88d10b76 0x29a24fc097006a) (w 0x1f6435387ff04a6 0x294461c8ac90dca 0x624697849f0866 0x10142f583830e3e)) (q (w 0x26d224fc097006a 0xe2c24f89ef15f2 0x63c425877d1076 0xe411e84f3080a) (w 0xeaa0c7c197074e 0x27bc4fc8b990c42 0x169455a83e28717 0x3a821f1c0350312)))) (q (q (q (w 0x356c3bc87750e7a 0xf8c50988a70d9a 0xd404b81891a5e 0x157a24fc71f07c7) (w 0x127c1c544cf82b6 0xbf44e1449f88d6 0xfbc1c5877907c6 0x63c235849f0786)) (q (w 0x65c1c18105047a 0x372a0c7c039074e 0xe40c78e490802 0x63e1f7871c8073) (w 0x281c4fc88391425 0x1de43fb823d83f6 0x34a44f7438b8f7e 0xf542ea8ad5021e))) (q (q (w 0xbf40fd823d07a6 0x2e42087c39b0716 0xbf408787f71a52 0x1b141d9410f83f6) (w 0x11ac5c887790eea 0x2c3fb800b0612 0xf56159857e8767 0x191c4f78c7f13f9)) (q (w 0xee41ea8497034a 0xfbc5568447025e 0x1c6c08783b3067a 0x39e2087c00b08d6) (w 0xbb40a78017019a 0x63c0b384990372 0xe0c1f78aad088e 0x15f20b3c7a90016)))))) (q (q (q (q (q (w 0x185419e823d0c8e 0xb9c00887090f42 0x126c24c81a50372 0x2c1c583c30f52) (w 0x25c01a846b020a 0x8061008972831f 0x32432385bd1721 0xd429a87eb06c6)) (q (w 0x57427c423d812e 0x14d442c823d00ae 0x282c14e80f10402 0x306c19781fd1ca2) (w 0x1c840fd84f305fa 0x80601a80970ab6 0x26dc4dc86170679 0x113422780110402))) (q (q (w 0x59c1c5818f0836 0xc2423584f3021e 0x2c01d8383020a 0x65c1d38039087e) (w 0x1e140dd8292821f 0x10143d38761022e 0xe4005843f021e 0x21fa01cc03b0706)) (q (w 0x43e00584050f4e 0x45a0c7cf2f1381 0x3ada0cbc3fb19f6 0x8065a289f918ba) (w 0x17b211ec035060d 0x176c27842938a32 0x22b41c782ef0e02 0xc7420842e78e26)))) (q (q (q (w 0x1d5c2fe8af9109e 0x18843aa838519aa 0x1d54505875319fa 0x1d4c3aa8a0b0e0e) (w 0x33f457c8cd4860f 0x4a44ba431d8ea6 0xdc3318d7503d2 0x24844c68097006a)) (q (w 0x1ddc1e183b9100a 0x33543c7878b0836 0x33f431087550f7a 0x1d5c20880370ea6) (w 0x1d4c67e86210eaa 0x2c0218ec31d109e 0xbbc2ef84f100a2 0x1a0c45688b1071e))) (q (q (w 0xe143ab831d0822 0x33f43108755060e 0x13f43aa8a1d0ea6 0x1d0a18ec7551416) (w 0x384c14387450ec6 0x392436988d70d4e 0xc741838755070a 0xe2e5c7884e867b)) (q (w 0xe3e3aa8e490709 0x1d4c67e8a51109d 0xe9e19e86e519aa 0xe9c0a486110781) (w 0x1b943a98cfd0d46 0xc1c18e833d0c7a 0x1d243b28248874f 0x236c04042498d06))))) (q (q (q (q (w 0x42c09683250506 0xa2c143824900a6 0x3b9c42782bf03b2 0x167c1d38ba90d56) (w 0x13bc1c7806d0da6 0xc1c18e833d0dfe 0x1d541c287530eae 0x4b627e8c5880a7)) (q (w 0x4b2118c2311399 0x1d546e4412d8862 0x1b944028b128493 0x14143dd841b1242) (w 0x18843ab87551d9e 0x282c096875319fa 0xe142fe80850eaa 0x106c5c343078eaa))) (q (q (w 0x2e3c4278e5b1252 0x392417482f312b2 0xb9c7118a0b0c42 0x33543a98cfd0eae) (w 0x14c2ed85fd025a 0x14e1838755070a 0x33f47248b931195 0x24a422180110836)) (q (w 0x42c4278e5b0d7a 0x17f4183875300a6 0x9240968755070a 0x1d4c5788cfc80a7) (w 0xd43e9412d99aa 0xd46134249812e 0xbce04b8b2a85cf 0x1f5a183c09714c5)))) (q (q (q (w 0x25c02d431d812e 0xcf604b87da80b7 0x1e21c2c0970f91 0x1f6203cc035012e) (w 0x1fa21c7c035012e 0x14d21d3c035012e 0x195a1d9c097006a 0x291a1e0c035012e)) (q (w 0x297a1f1c035012e 0xd43e04401806a 0x63601a818c887f 0x1f1a24fc0350f89) (w 0xd45e744f1806a 0x14d601a892489fb 0x33621b1c03506c5 0x33d22adc035012e))) (q (q (w 0x33122afc035012e 0x31f22bec097006a 0x2a0a2bfc035012e 0xd464345d5806a) (w 0x177e01a8bf88bb7 0x295a308c0971969 0x296232bc035012e 0x1622341c035012e)) (q (w 0xd42d94589806a 0xd404b8e0c8b67 0x25c01a88d28d47 0x1bfe04b8e528d7b) (w 0x1c0604b8035124d 0x39601a809701c9 0x3152383c0351a31 0x10ba389c035012e)))))))) (q (q (q (q (q (q (w 0x2c52217c097006a 0x1daa38dc097006a 0x2aba38ec035012e 0x25c1f24749806a) (w 0x25c01a88dc87cb 0x1d8e01a8eac8ec3 0x1d9601a80971519 0x21920f2c09703c9)) (q (w 0x25c420476b812e 0xd2601a83488f43 0xcd23dfc0351045 0x25c49d4335812e) (w 0x71601a81c48f83 0x159604b80350ac9 0x1ee04b803500f5 0x106231cc0350c71))) (q (q (w 0x203a20cc035012e 0x25c03147c5812e 0x68604b81a080c7 0x1f1e01a80971a19) (w 0x19601a809700c9 0x1be604b80350df1 0xa0d3c035034d 0x25c07f4003812e)) (q (w 0xb8e04b82e281ff 0x1b8a283c0350a0d 0x10f2371c035012e 0xf3a21ec035012e) (w 0x21221e7c097006a 0x5423e4c097006a 0x4a20a8c035012e 0x2142094c035012e)))) (q (q (q (w 0x9723e9c097006a 0x21b212ec035012e 0x25c07547d7812e 0x25c23f40eb806a) (w 0x25c433447f806a 0xd416947d9806a 0x25c62142d3812e 0x25e04b84a88fb7)) (q (w 0x20d2165c0350595 0x8644ac4035806a 0x1d544ff44a993fe 0x1d5425447e180a6) (w 0x1d4c0298cd519fa 0x1fa61d982f28953 0x6823fbc40105e5 0x6862f785ed171e))) (q (q (w 0x106c2198413109d 0x1eb466a875319fa 0x33541c58cfc901f 0xe2e3a98053183a) (w 0x5bc250839106bd 0x110c08b898d013a 0xfd402087830a9a 0x1eac730838b0ba2)) (q (w 0x14c3aa8ddd0dca 0x10640787ad00fe 0x104203fc49f0ffd 0x33f43ab87550082) (w 0x1063a98053183a 0xeaa04ec43f0781 0x33541afc5ad053a 0x1f842358053183a))))) (q (q (q (q (w 0x1d4c67e87551416 0x14c60e8cd516aa 0xe2e3f085ad0ea6 0x31621c8c26300dd) (w 0x33f21c5c0410716 0x1d4c60e8cd506be 0x4b44e584a9020a 0x2732096c0530716)) (q (w 0x33f466a812d15b2 0x1d4c0298c1d0716 0x284c57889d680a7 0x3354020838b00a6) (w 0x104a020c75319fa 0x26aa029c7a7088e 0x4b66118979125a 0x3af430b800b1409))) (q (q (w 0x63c3a8438b9422 0xdd406683208953 0x18a14ac29503e6 0xd3c4d345d18d6e) (w 0x3c023a9ca23131e 0x6a43b247558fde 0x1e143038a668eaf 0x25f456e89688f07)) (q (w 0x1eb61d98c308f57 0x19d23f0c80d07c5 0x3a62176cb3d05da 0x7c4236480f870e) (w 0x2cf43c0880e88db 0x2a741e0482381b2 0xd5e1ab8d5c906b 0xf8a04fc2b7013d)))) (q (q (q (w 0x2b8450342b78dda 0x13542cb85169073 0x934147824e8b2f 0x82c3078072851f) (w 0x1bc6f584d1051e 0x1ce026837f0b2e 0x145a105c0fb100d 0xa3c03784d50aa2)) (q (w 0xdfc0398011041e 0x166c28a4073809a 0x604067420f89da 0x3da067c04d070e) (w 0x178c50740f7871a 0xdfe1b28b5a8303 0x2cf42ff826310e9 0x24f413044d58c0e))) (q (q (w 0x181c59e85ff1cb2 0x13b63048acc84c3 0x2dba06bc0d701ed 0x287c50589e11d8e) (w 0x3de7a78aa71432 0x2c222cbc36712b1 0x39ac059848701d2 0x23642ff8b3d04ca)) (q (w 0x113e227813a8c1f 0x812403c6bf141d 0x31c3fb420589e2 0x1e6c507483b817e) (w 0x1fd63fa83e2907b 0x21062c9805b10bd 0x1752424c4cd0cc9 0xecc520484b8176)))))) (q (q (q (q (q (w 0x3941794851959e 0x219e5b689f890cb 0x21b6318838907c5 0xeea43ac4cb1699) (w 0x5ac0e04145828a 0x28c0ab813882d7 0x8f6389823c90ff 0x1702443c5230309)) (q (w 0x1fc22e0c0270046 0x22b606488a5893e 0x21b42f78ac50271 0x1d12458c62b11a2) (w 0xcba45ac6a71c22 0x10fc42948b78142 0x263c062895a9173 0x232e3d78a92917b))) (q (q (w 0x20a2467c38d17d1 0x6bc16a807980f2 0x191432682a50c3a 0x3254360858f0e5a) (w 0x308216ac059044a 0x30fc4ff48d385ea 0x286a46ac7bd0016 0x9411648d78082)) (q (w 0x91423c40218042 0x2a5c2d948db884e 0x5e6334817891bb 0x65c2bc83871009) (w 0xfec49a81171cde 0x75c04746698016 0x45c0cb857902d2 0x2b1443f408f87f6)))) (q (q (q (w 0x65e3a58b72822f 0x1de427e85430dfd 0x13f65cd86450eea 0x1c22a1c7591349) (w 0x14221f0c77507c2 0x308474a87a50522 0x17b428d83e091c3 0x26841a181251122)) (q (w 0x26b21f0c9a30016 0x2c09283e111c2 0x44c15085e2824b 0x358427989a70b6e) (w 0x4944d4800b1342 0x4961a189a3134e 0xa8617785e10109 0x10f21d5cccd0755))) (q (q (w 0x1d0a1f0cccd097e 0x15ec6f748e18df6 0x238e35586a71c0e 0x23964688d5b0fd1) (w 0xcbc473c18b16ad 0x15bc0a348eb81e6 0x197401a8750828f 0x1d744ff465d8986)) (q (w 0xf960af83e491db 0xcb66c782ff0659 0xf8a477c7591411 0x23b44d04427884e) (w 0x104502834f11e3 0xc46188877691eb 0x6e410548f78cc6 0x1ce2ee80d700e6))))) (q (q (q (q (w 0x23c2105c8f51311 0x177406748f186b6 0x255247ac03b019f 0x281447a88f191e2) (w 0x3c6247ac20b0082 0x23ee06c87770786 0x1bf43528e130e89 0x27f457c8a090f52)) (q (w 0xdc3578f73136e 0x2b8450182ef11f6 0xd541ad89cb12aa 0x281447a88ed1342) (w 0x322a47ac0410416 0x16ec2e180b919ca 0x277401d88f091f7 0x1de41e188fb0992))) (q (q (w 0x27b4502820b068e 0x23c64e5804111ea 0x16c264885f09f1 0xf0c1ef847311f6) (w 0x1afc3648779068e 0x228c4788d070eea 0x27f447a89ed0416 0x2a241c4855a88e7)) (q (w 0x282460e8b9b19de 0x26dc73685390eb6 0x27f44518f731b96 0x6d2478c9cb12aa) (w 0x2434179876303f6 0x1b2436588a3136e 0x23ec3ba86590986 0x23c44f6834716be)))) (q (q (q (w 0xdb41b483591342 0x11cc0208a0512de 0x307420b46598416 0x280c32c81671412) (w 0x268447889ed1072 0xda41ac89551396 0x27f4239896f06da 0x82c0208a050ee6)) (q (w 0x10d41d987c08417 0x1966364830688e7 0x1d8e17783810931 0xe8a3e0c7e71411) (w 0x17543a843a38886 0x4fa221c0f10b9a 0x1c2c00885270a16 0x1a9409fc26904ca))) (w 0x4d3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1703910590519628748094148406607876),(4,1144050660901650558),(5,2089179),(6,9298240005711567224874),(7,382836208453361689),(8,13825851550),(9,8389484621),(10,68726657818669),(11,981874339568910491),(12,981891933634003099),(14,9335133471322823065651),(15,1135035760232996921),(16,30789547139077),(20,572010484694704153),(21,53332421304345),(22,571992890495352857),(23,139654889193585),(24,1053952271551668296),(25,138554572750906),(26,1787965339641208836),(27,15704498285),(28,7416460412427028340857),(29,905329640121639065),(30,596757225156414555084433989785),(31,38552297629426327288967101697735540889),(32,249),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,140204712665275),(45,1842014031989407748),(46,1941693),(47,139654890127486),(48,954869236425367636),(49,20605244905499224986651398806052306948),(50,232758419937334666912759791640),(51,4706090994732827617749172052443158),(52,76775940216086230847529086),(55,13691617436),(56,37782953694571326295605252),(57,70125556755953532657803417),(58,959370087005331609),(59,449219581772658368276835742474102397698069),(60,167680758104094),(61,25692699203085725853958165),(62,1144030862040924180),(63,1274554980711415812),(64,959373385405841557),(65,72846303896839356083912868),(66,959378883769442473),(67,9371810783939551117471),(70,4685725226541284319257),(71,77380587561799738015047861),(72,569490804491656017881661161500),(73,819747499278868537),(74,9408924974309583626430),(75,614054530138126393590352691218),(76,9371900854832250650687),(77,9408979020801700700329),(78,23576488659887275137712132),(79,633898146676441609618545172655),(83,85232590976020240381853719),(88,64079857656638373778096279),(89,9335034388832285180068),(90,1144019870682701883),(91,873787398487720084),(94,68726724927517),(96,9445818464106941358256),(97,46734747344921),(100,10182836931263069331474),(101,10182981046451145187346),(102,873797844385079445),(103,7859218304490634813593),(104,873797844385112213),(105,1085496718316355740),(107,65289853477495015019356313),(110,131957099700320),(111,6789217024539443740740),(112,53332421386271),(114,1751970081485447198),(116,9335011870834148286613),(117,23576488659887274802208772),(119,3947882487940049682467),(122,423388398255300637),(123,9335110973667598205121),(124,1153060608600088757),(126,1144019870952112191),(127,1747458785141817348),(128,107214598766743),(129,100064081854523),(133,139650057699387),(134,436884901674033172),(135,77078356133926474578665653),(137,62129588412495),(138,4706088541220902511881684694409369),(139,1769946541407297557),(140,8855337977567150587962),(141,1035927980054659154),(142,14462751810277968773152),(143,572019281593327689),(145,977384485380456601),(146,9408893437016154751030),(147,140204644991030),(148,314474553006008669839741591556),(150,1116992775226982457),(152,76169042061295972416167974),(154,563016477834649641),(157,77378373754329416634458265),(158,9408979017502830321823),(159,8670884048183659610267),(160,864793395251118143),(162,7158192487895150117023),(163,62129655398479),(165,986394983572717723),(166,1153054011328929968),(167,981891931754954907),(168,17780006634998555880309420412098461700),(176,245140540892942994387398443012),(177,1144019870952112186),(179,77077913200373682459181209),(181,105563922038933),(182,633901471185425953764293410992),(184,696387),(187,7084369478401219477556),(188,864783497633407033),(191,76773873915007353813164084),(192,131948576768068),(194,85232627959588627222331413),(196,571987942693027871),(198,1769950939722170372),(199,1116994974384062515),(200,1053947878404251754),(202,8633923006041897058458),(203,8781708593724299919451),(204,76773873942032803559751850),(205,122608164495519),(207,7379517346744919375926),(208,2576175533086697926605583946252292),(211,279803768797816672516078510084),(213,53332622417945),(216,10625612834976808796184),(217,10625756950164884652056),(218,5503410211),(222,7315562573),(223,1080992567658086496),(224,105563922071704),(226,279807698323414913204411940892),(229,8389410861),(230,1324083582100373543),(231,1144028117692047542),(232,9445818464107142906029),(233,9482765964655509110838),(236,126456052408487),(237,9372026969915468742768),(239,1499232),(242,64469099436978589936927293945808093188),(246,10773132750418941878306),(247,71335294173751263377039523),(251,94569275629730),(252,954852741670437013),(253,14631469139),(256,9298212972024073904164),(257,9150269673678358126647),(258,19948973304261590514810884),(259,1324087980348203042),(260,8043645207329901330495),(261,119855156772921),(263,72846340961481884079562888),(265,1135017065582338117),(266,9371810780640545824820),(267,8707921675158453280930),(268,69825095720985),(269,1035927981531652258),(271,1067456478129332397),(272,77378373745326066475860128),(274,53332421501005),(276,752701396169895883961522225160),(277,88858114020232271055101960),(279,1144052859521712237),(280,12885680192),(282,572023676820955167),(283,1062978717293699247),(284,6936817996528263774271),(285,128658296160306),(286,123875410563954304484631433385218742042628),(287,9150449850652828827709),(288,76775607953990680858509482),(289,9371783728251557003319),(290,252231819058225183),(291,14228111443),(292,38388006958741289752051716),(298,17047150718),(299,9371900821841197326367),(301,737844302162181460226912567322),(302,14352138905328686735406),(304,1139527816263786652),(307,626469599635503999223128817820),(308,71939794188721955049586843),(311,140754468577468),(312,77380144655278988214927513),(315,508966138030923824),(316,918840439003775129),(317,14227865683),(319,62129789599789),(321,109964384469141),(327,8560118007651766681736),(328,1153060609002741947),(329,111606739198034),(330,7158160958848528326809),(333,9297969753449839820898),(334,53331817324575),(335,116560715268116),(336,596758131887785350791488250025),(337,571987942156083236),(340,62128917299277),(341,3615944675205281366052),(344,91883048272648485057429544),(346,116561655103579),(347,14462819373070820950046),(348,140203773485214),(349,1080992565644075062),(350,1144052856703598716),(351,1062978718233215141),(352,864793395251576928),(354,1053947876122378273),(355,1071984270166769703),(357,38386863143501385687089156),(358,53332622712861),(361,11327987038219267693487300229837608219092011073540),(362,4169401059855160377369),(363,62128917274703),(364,11216124835161333678124),(365,11216124835161333661736),(366,1135035763185582140),(367,9372062987717371166783),(369,14499483151245609754628),(370,1080992568059838500),(371,1906771829593506943580045391839236),(373,58829979476023),(374,633901773564495342407775617176),(376,864788446912544936),(377,1747438439814627332),(387,1769956437951479812),(389,9371765736944067092537),(392,563009330874851365),(393,68723302375445),(394,1144006672785023029),(398,1783467236833591300),(401,8707921675710759395486),(406,486422848375021603),(408,9371999934024053145691),(409,1139541010806120617),(410,23576045938027306682605586),(411,130305081458875),(413,819754098429468729),(414,1823999633479925764),(415,959367338091905177),(416,1080992568865448047),(417,12214591542),(420,114345842734905742946403747463221167144964),(421,8523497503),(425,71636714043979869497786549),(427,571989591960395801),(430,6308831299),(431,314474552489441285682787442712),(433,23576414872910430543773720),(443,8855391988327757127764),(445,5704687645),(446,1144046262451822688),(447,544964695325745172),(450,1805985234970443780),(452,8523595823),(453,16643981407),(455,220457316237342),(456,1058458074095050908),(457,12175328522440708546626),(458,614082641869839596455638401188),(463,245140540892956510683905802244),(465,113262651236539),(467,224855362748446),(469,4686035998008270127128),(472,8633760831919855648823),(473,213860246470686),(474,128655746875517),(475,1080992568865447998),(478,7527140881267734954138),(480,217708537167902),(485,131954281758845),(487,118780946512572209063673860),(488,1053937981793280162),(489,68727060521005),(490,131953275003048),(496,38386973729379790610677806),(497,215509513912350),(498,188186231035255650212670251012),(502,106115221594269),(505,76471457988122524814843986),(507,7527113854721228750996),(508,112162871140533),(512,1751936541212688388),(513,70126220865768382243831944),(515,13624737989),(518,9445872508402115453085),(519,1144016572014116915),(520,1035933479626334302),(521,1153060605781328059),(522,1053941280126410848),(523,4686035998008270299200),(524,111625245354805472466764560261599346262020),(526,8633913996089433268287),(528,4631060530),(531,14462598670297579577390),(535,1765453939111059511),(536,1917053),(538,69826572148783),(539,102266661765171),(542,23576414949485369715179550),(543,1787965338231652356),(545,14499568714140233162756),(546,633901773527511777319536885920),(548,113262651236535),(551,77380661164105355500970137),(552,927844889882189994),(554,127007820775478),(555,544964694386090003),(557,8560194548499634413653),(558,918840439406518426),(559,70126220802706440843501704),(560,1144019871287689398),(561,131957302050973),(562,837753097467387927),(566,824258248953847956),(567,69827377766465),(568,38387564232374426289176641),(569,38388006967732546490843140),(573,77380144857966264375058601),(574,68726657867829),(575,562999986904825860),(577,1144028117624897718),(578,58829576790069),(580,6936818014670608359506),(586,68727060471853),(590,76471457988114277001216073),(591,1805979736741134340),(596,9150422830154240507986),(597,5503475762),(600,3652793136153727483908),(601,6863008542919232012345),(602,810731503931039785),(603,869297544567824553),(607,8523620431),(608,1080980466318458930),(610,8633941017688204460089),(614,11953868503918762827842),(615,1967626489973927968820568655069205),(617,7121271975399778410646),(618,1139540463869141155),(619,112163609419970),(620,1486237360290619461),(621,116561924366530),(622,6510092319),(624,6107603012),(626,2287648496959042740265),(627,1468216364308684866),(628,1071986469458518211),(630,139104396091605),(631,126457663258823),(632,1823994135250616324),(634,58829375463459),(636,12396716474022498992160),(638,38388006895683748881661956),(639,1067470222628659369),(640,127008223477814),(641,869298094726267039),(642,1035930181091450974),(643,118780098043404113621958660),(644,102266796671027),(646,70126220906305177406480579),(649,8560262138234817019975),(656,1613909),(658,1139543212648046780),(666,279803768318201326599764410372),(669,1139516820879220884),(670,8855491124145750286427),(673,17114251318),(675,8855504614607761612969),(678,1139541563380555949),(679,9372026955621817253998),(681,7248453700),(683,130303403532450),(685,314466089233724533559844372484),(687,1765480878152605755),(688,62129655504975),(689,130857723322573),(690,18777536180887911267530679159309434884),(692,1139516820879220900),(693,8855256909476933795897),(695,7449755727),(696,9371999915327724838936),(697,837769594772652126),(698,7822239241349198676025),(699,1080993668713291980),(700,12148048029),(702,210473382429295761661194567684),(703,1724197950976484913884095781765124),(704,1080992565509857332),(705,132507192058014),(707,7158151941202839290006),(708,240188780071624096746620305412),(710,7379517383580169338937),(713,12396644407632502292552),(714,12396716465226540220488),(715,1035911485299564597),(718,8892235973167320187033),(719,114912791199944),(720,1058449279075770522),(721,1071984270165729319),(724,1139543212648046779),(725,116560446930998),(729,1787979085415464964),(732,574474000668197213549538648200),(736,5704925189),(738,1144030867007455323),(743,373837805493084198),(744,20605244982251507422344975849798008836),(746,216060678782980),(749,1751946989861617668),(751,1769961388371099652),(752,8892389116999288594608),(753,7584178244),(754,116558635663509),(761,1787954343518199842),(763,810740300024061992),(773,1058448729051619482),(775,9335110964320407085237),(776,235231579674516340720154148868),(780,77380144857966262361792681),(785,129758144356522),(790,50033483767839),(792,69825095802911),(795,382851601817575460),(796,534942657727371862119263550773166782775300),(797,17047478490),(798,132507192090782),(799,58337681405931763935813792),(800,1139516820946329621),(801,1116998272919437369),(810,1139543212648046712),(811,3136257270044453732370),(812,14499703851815465615364),(813,490946789235949621),(814,119989023912577582500192260),(820,633902378470253118726251913369),(821,3187055),(822,7379562404181669642273),(826,9445602263833815416984),(829,572019282264465499),(830,8389484604),(832,119855290990654),(833,2804202359321729925138),(835,9335124487766491537597),(839,140201961291932),(842,846777347407585433),(843,7584178212),(846,382836758209134611),(849,38387527320870230891839518),(854,77380587593311189900656816),(857,508967238213574701),(861,98962556837940),(862,153825576008423417467642046620294287966236),(866,8389533773),(867,69824491937865),(870,8523522127),(874,562996688168902711),(876,9371810780640545595444),(878,139104127639708),(879,77380587588807589803368597),(880,69826572116015),(881,2576101250941131395784070798860322),(884,69826370871343),(892,4649079464412796272670),(895,269893900516243570783747801092),(896,4686036006804161781764),(899,213861655527428),(902,139654083887229),(904,1062978720179380399),(905,225328059175747842285173432324),(906,1085497268340842666),(907,7181082669),(908,869298094726373546),(909,4685977456158769004574),(910,314474551788383931794813452292),(911,846777897162809395),(916,12886401088),(919,1486240109874995269),(920,15436079214),(921,1648379043718709279),(922,1153060608600088764),(924,68726054101069),(925,15705358461),(926,8389304349),(931,1144046255204180077),(932,152462619176768968098183432978306431131652),(937,9150639002940380889145),(938,9372081002115880681566),(939,2292152469157117802024758612819972),(944,382843905034723349),(945,77380144655278989490167977),(946,279798025736176287515788148740),(947,1153060608600088763),(948,855786745685713044),(949,307042983687591149205452980228),(950,7181344845),(951,53882177118261),(952,1153060604975882388),(957,12080373812),(959,508960089911664648),(961,1153060608667197633),(970,1080969470866358308),(971,918840439003750548),(972,9372026982010096189499),(973,131948912320607),(974,131956898398262),(975,138552693194835),(976,188186230592479744849797677060),(977,9445872493555957014681),(981,76773652490982442366672936),(982,29017208394613598349279262),(984,1751943140833026114),(988,53881573171255),(989,8523726945),(990,15705358435),(991,213860581916676),(992,14630764634),(993,69826572542049),(994,188182603630526434778720468996),(995,25692219515670119061798916),(996,2576145823432228054244424442675204),(997,4685896363877215911983),(1000,3252489),(1001,3136315816840079360004),(1002,98959805005829),(1003,117269973809090646937665540),(1004,3136320331435426938884),(1005,188186230407953749620159610884),(1006,72544109439017634902868104),(1007,6308978758),(1008,181974409265182),(1009,252231819058356271),(1010,65289410719595254227607575),(1011,17114546266),(1012,23576857594774246886965252),(1014,3219749),(1015,9372081002115880681535),(1017,3350805),(1018,164382223220766),(1019,22972025741072761161400324),(1020,131953878605882),(1021,508960089911664710),(1025,77380587575307786842996888),(1026,11476992165),(1027,131949784834144),(1028,3318049),(1029,69826572197935),(1030,3219787),(1031,6936791018366443921556),(1033,7248633892),(1035,3252549),(1037,8523358239),(1038,508942495779299373),(1039,508953492036362281),(1041,9482765981702570713241),(1045,46733002711075),(1050,179775386009630),(1051,1677910021),(1053,210472778704296257388619669508),(1054,16107044959),(1055,3219781),(1056,237708971168674597677161480196),(1057,3318085),(1059,6863008534123541913658),(1060,97926607328967565196673060),(1061,14499586727437553278980),(1063,16711630906),(1064,38387527208270343327563806),(1066,72846562344937562555613360),(1072,6715371509697263091765),(1073,596759038729724008855957414057),(1074,314470321617926425320769159172),(1075,1135023662652153929),(1078,14462819362624118571073),(1081,1135006073419169829),(1082,696397),(1083,8560262138228172898389),(1084,8855301946574799503419),(1085,35737819324447),(1086,12080996517),(1087,1270046982769172501),(1088,508967238280683567),(1089,1139516821147672730),(1090,10201006085),(1091,449219581772650937916258681642505426141205),(1093,72846488539946319787458718),(1095,14027440328),(1097,5704925251),(1099,8389140509),(1101,1139513522209980564),(1102,596756921522908011636685324451),(1104,292768064398008357),(1106,1247533382947192836),(1108,59379332751380),(1110,163423802475829897463320428548),(1112,314464276066441616590098366482),(1114,5192893617573557370556499038159016),(1115,2287648496959042527251),(1116,1490727762825199620),(1118,8633886957998994792469),(1120,53881774465043),(1121,292766415130648614),(1122,116560447037494),(1123,571987942558785577),(1124,5704925261),(1125,1139543212715155637),(1126,130857723322443),(1127,77378373745322217379700889),(1128,8523497551),(1129,58829375463477),(1130,140203437899826),(1131,1884280),(1132,1153060608600088769),(1133,2398346976349900914719),(1134,1788045606406217762),(1135,4169256927623446454313),(1136,72846488553457669969150128),(1137,76775645045663053290750119),(1138,314474551935822764848581935108),(1139,46733472292886),(1140,981884784526180375),(1141,382836758343467039),(1142,14631231578),(1143,127008223772762),(1145,579387977797812130688010534940),(1147,563009333626347573),(1148,105561639993408),(1150,1058458075168858268),(1155,3136198723250170437657),(1157,1468227909583437895),(1158,8389091357),(1159,6308929606),(1161,13355434069),(1164,696340),(1165,76773504917008959620317206),(1166,69826370871355),(1169,6308798531),(1176,8633941019887630368831),(1177,382838957366747161),(1178,1148557009375559868),(1180,58337681405927365620785305),(1183,102266125508775),(1186,69826572173359),(1187,8670956115124821647541),(1306,83419460514522278003908626),(1310,864791195288543289),(1311,11953976594708134690852),(1314,1144016572014461024),(1316,1058450378654703789),(1318,116561655103557),(1319,68726725025845),(1320,69826370822199),(1321,869299194237984922),(1325,103366643802266),(1328,8523571270),(1331,139101912703165),(1333,279253966913945625),(1334,59380205264963),(1336,810731502253547541),(1337,13221249060),(1340,1085496718316355754),(1341,62129789820970),(1343,3320792278522405650501),(1344,544968543952085028),(1347,846777347407716521),(1348,69825498406943),(1349,53881774612516),(1352,9298023806541174374463),(1354,1148557009039663285),(1356,101553901355202207751438408),(1357,6107602949),(1358,3252551),(1359,5570592804),(1361,102258339913733),(1362,3252519),(1363,139104395894977),(1364,77380144655277889508679840),(1365,69825498669118),(1366,1148524020402397338),(1368,8389140539),(1369,46733808017433),(1370,696325),(1371,1139515171880214682),(1373,77380587377136758183862432),(1374,8523751503),(1375,544968544220520489),(1376,864793395251372126),(1377,8523620414),(1378,3219739),(1379,138553968263222),(1380,8523472958),(1381,9371950397727291392174),(1382,139104396091548),(1383,8523489359),(1384,69825498570784),(1386,1736709),(1387,77380587593332631518388400),(1388,69825297129527),(1389,8892389092256921264297),(1390,572010485097439291),(1391,252231819259576340),(1392,1024113),(1393,6510305306),(1394,508960090515644448),(1395,12818833505),(1396,72844901930781155104465056),(1397,869297544769216676),(1399,8389533756),(1400,69825498456119),(1401,983045),(1402,864793395251372142),(1404,69825498406967),(1405,6510305312),(1406,72846562344937013135147177),(1409,76473450290568017609162921),(1410,77380144857966262831407275),(1411,5704851492),(1412,1139516820946329748),(1413,9372026982009962094644),(1416,132507057873052),(1419,59380205264969),(1420,5704826902),(1421,8389140533),(1422,8389304370),(1423,1024107),(1424,69826572460105),(1425,103366643761215),(1426,959370086870974617),(1427,46734747541529),(1431,544971292999589924),(1432,265743167897444377),(1433,508967238280945737),(1434,69826572542046),(1436,6577365042),(1437,53331817521184),(1438,16980287660),(1439,53881774497847),(1440,846776247090651289),(1441,508953492304863273),(1442,8389484580),(1443,12818833502),(1444,6510305360),(1445,62128917274697),(1446,696388),(1447,8892393620595224207441),(1448,5704925257),(1450,51682549882905),(1451,6308929558),(1452,53332622712857),(1454,270246767524913172),(1455,1548413),(1457,99517682000020),(1458,53332622680093),(1459,53881573138485),(1461,292768064599400474),(1462,6107603017),(1463,62128917299273),(1464,3136198723250170396697),(1466,508966136890007593),(1469,85218460131410),(1470,864791192536875102),(1471,62128984006692),(1472,8389091381),(1473,1941629),(1474,9445818447610508189807),(1476,51683153862681),(1478,6510305302),(1479,69825297080375),(1481,16040058942),(1482,270248416993779748),(1484,8523276319),(1485,68725987065885),(1486,51681744576537),(1487,1085498367852232860),(1488,5704671252),(1489,572011032705695799),(1490,8855491103258720591966),(1491,9335137974922652352688),(1492,1062978718233223341),(1493,1053958868621434964),(1495,1080980467190964308),(1496,12684599404),(1498,14228578388),(1499,10805797016),(1500,138552693104724),(1501,60755311598650549368701076),(1502,1035933479895220376),(1503,1058450378654703779),(1504,69826371133531),(1505,8670825501939333439642),(1506,8855274894737781014583),(1507,8389042205),(1508,1153060608599883932),(1510,17114497108),(1512,14462751801482010001480),(1513,9371630605862750011445),(1514,10805321822),(1516,1144042956669296708),(1517,69825498374175),(1518,499930348655099951),(1520,9445818463007429746864),(1521,1071985916682657955),(1522,8892402629444485013660),(1523,1071986469458534605),(1528,126456723619965),(1529,131955623436372),(1530,69826572542014),(1533,8855491099960185708638),(1536,139101912670389),(1537,9372062984418836283486),(1538,3136320327037581959197),(1539,4464440855001540362265),(1541,819747501359702073),(1542,959372835851509917),(1545,9297996782744386895935),(1546,4611978786491987329072),(1550,17047437407),(1552,7181320242),(1554,864790095776915513),(1556,2089080),(1558,2089056),(1559,62129789821008),(1561,17114234932),(1563,46734747705364),(1564,571989592027619350),(1566,2767335909264548052996),(1567,6577414194),(1568,62129588052009),(1572,106115020071065),(1573,53881774465077),(1574,1144016572014461054),(1577,1270046982970499095),(1579,4169256928723025199151),(1582,138554169589859),(1584,77380587624847382743548010),(1585,83419239239165634297397269),(1588,6936804533558607257673),(1591,53332622811209),(1594,58829979541554),(1595,69516112662215539636289564),(1596,69825297080351),(1597,69825297129531),(1599,51683154108442),(1601,572010485097390135),(1602,8523571262),(1604,50033483751449),(1607,7181393970),(1608,572019282264154167),(1609,69825498619926),(1610,62129789739085),(1611,101167217778845),(1613,128654940856372),(1615,59378191736873),(1617,270246767524782099),(1618,360328106927792153),(1620,382838407678042141),(1621,252231819058339862),(1623,3578961116714783645727),(1625,5704687635),(1627,8855491103255029473344),(1628,15436677205),(1631,869297544567750809),(1633,16913400038),(1635,136355146301539),(1636,5503361059),(1637,8389042221),(1638,8523620383),(1639,6308454419),(1640,1459212463790161989),(1641,1144030867007455301),(1643,3758301189),(1645,6308405267),(1646,100063678734341),(1648,1058448727910678691),(1649,445889352217042980),(1652,4612122903329330618393),(1654,486421748863377444),(1655,8389091373),(1656,46734747541533),(1657,8744810636617775857818),(1662,17047691390),(1665,959370087072440473),(1667,8389140525),(1668,9372062984418702459000),(1669,51682751209497),(1672,1139543212849717450),(1674,69825095802935),(1675,54431530385428),(1677,8523571222),(1678,59380205002793),(1679,68726657818665),(1680,4021773044826891501588),(1681,59929088639026),(1682,445903097857089556),(1683,382851051658977300),(1684,68725181661234),(1686,55617229322867031479206024),(1687,571987942693027887),(1688,1058448727709048926),(1689,292764765661839405),(1691,53332421025811),(1692,68726724976693),(1693,71939609532131683140452521),(1694,34156139193597961244655663),(1695,69826371133519),(1696,69826572460111),(1697,5704753181),(1698,382841706615603229),(1699,5704917069),(1700,6107602964),(1701,4464494904794943995929),(1702,869299194237984938),(1703,4899495972),(1704,1139516821349032106),(1705,16108011645),(1706,265743168031735830),(1709,1024077),(1710,571989592027619353),(1712,6510305350),(1713,69826572542043),(1715,30789882634260),(1717,8523620432),(1718,69826370871327),(1719,77380144848956864285180080),(1720,139100570427549),(1722,884741),(1726,1153060609002479789),(1727,8523726939),(1730,14757656484240582467602),(1733,69826572066863),(1734,12027849146543121170498),(1735,7248076835),(1736,918837140670292132),(1737,7527118359970660556956),(1739,1139515171880214698),(1741,9445818463005819003055),(1742,306275564543836180),(1744,65288783480752204265234568),(1745,572019281391706159),(1747,14646948997100780822546),(1748,441390150434840597),(1749,490928097672495149),(1750,68726725025851),(1751,696393),(1753,51682549948447),(1755,572010485097439287),(1756,70124486750212318741995656),(1757,572019282264203305),(1759,101167217483883),(1760,11073658953),(1762,69825498456095),(1763,59929893904416),(1765,959372836119945369),(1766,58337607600936671668854881),(1767,252231819259592726),(1768,12027700517309386383429),(1770,1071986469458370723),(1771,6936804533557734703141),(1772,139652205445246),(1776,571989592027619366),(1777,9372081013107104423958),(1778,1148547663124029610),(1785,72846340844380046826700936),(1786,70125667485961969869537416),(1789,16107839691),(1793,6862999526923884249145),(1794,130304276013204),(1796,837768498012176421),(1799,70126220762172394527023240),(1801,14027415752),(1802,1035932929870848162),(1803,8855392028460267176034),(1804,58829375496247),(1805,72846340826355751168843929),(1813,139653413290166),(1814,1035927978376962107),(1815,8707921659766498492578),(1818,103366241058901),(1820,1139541563380416668),(1823,1135012671898730661),(1824,9372026958920352137279),(1826,954868686333665364),(1827,103915929772194),(1829,9335137999664885350570),(1835,139102516650171),(1836,139101912670395),(1837,112163139592379),(1839,1035933479492067385),(1841,69826572410959),(1842,139102516650165),(1844,864791194214801465),(1845,1139539911093215405),(1846,112163139592373),(1851,1080992568865448033),(1852,56826302738952798155849876),(1861,869298094726373530),(1862,88517196365904),(1864,58035080926035603012550708),(1866,1148557009375371445),(1871,72846303896839356083912840),(1873,1080992565509521460),(1875,1135039063197188164),(1876,7822176154119836434485),(1877,846777897163530409),(1879,7181205540),(1880,1053941276435390516),(1882,72544109439018734414512264),(1884,72846340749790159054356616),(1885,8855491096660711178348),(1888,1053968765165641825),(1891,15436079199),(1893,139654889177183),(1894,1144052859521712196),(1895,15436079166),(1899,130304208838818),(1901,139654889193580),(1902,7822266265150013268120),(1904,869298094457921700),(1909,8855491114250145751124),(1910,1080992566852182088),(1911,69826572542026),(1912,131956831395949),(1913,1085498367852109997),(1914,1144042956668829732),(1915,1144046262451945540),(1917,138554573144173),(1921,614076294640320205283031974036),(1922,9372026982012110307454),(1923,9297915686061095739445),(1924,76473450493255290950525104),(1925,9371900854832117121108),(1927,7822284278442500808763),(1928,106663500767381),(1929,1053941280126369860),(1932,846776247090618516),(1933,1135043461243666541),(1934,9298059801252393132126),(1935,596759038582046463027678879880),(1936,9371765743541136859193),(1940,7822257256849300242490),(1941,918840439003709588),(1942,9371900852631214473310),(1944,918837140468826260),(1945,77378373754336014174068891),(1946,72846340749793457857699976),(1949,1040442578087477443),(1951,8855256880339271532603),(1954,373832857959227418),(1955,9371810779537410564153),(1956,17114677347),(1957,102263104987194),(1958,837739356055150655),(1959,1148557008972718273),(1962,1035933479894769727),(1964,103366241058837),(1965,1035933479894769758),(1968,53332622811205),(1969,1148521271623278765),(1970,8633941017688607113310),(1976,81919321194564),(1977,959372836052836505),(1980,1035933479626334271),(1988,53880633597987),(1991,954862088324022309),(1996,1144019870951653501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460678 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241a285c2f51a5d 0x11e2293cb270e9e 0x179444d41b38366 0x1c2e6d485be8b9b) (w 0x98241cc18711cd 0x38644db42618c12 0x101429248e79402 0x1ebc553808e91e3)) (q (w 0x10be0c6842e811f 0x28243a88e9503f5 0x23c4db8af905fa 0x23e327869113fa) (w 0x16bc2d8842f065d 0x26dc47381e105fa 0xd1c1c080b312de 0x1e8c401828d11d2))) (q (q (w 0x1e9c0878785167a 0x1f0c08981dd1412 0x26840478a0305ca 0x101434889fd1146) (w 0x106c0d28aba811f 0x282460e8ac30c8e 0x198c3d786af126a 0x23c2b481dd05ca)) (q (w 0x193c34889fd080a 0x23c2188a06811f 0x2840c6408f8d22 0x2dbc26786468143) (w 0x307448c8b9916aa 0x27b450489fd03f6 0x23c450187e71342 0x2ce235808f1402)))) (q (q (q (w 0x2cc3078af9136d 0x27f44d087e71412 0x23e476808f1402 0x228c5048c1d09f9) (w 0x281c184846b13fa 0x7da047c759011e 0xfbc19283210702 0x23e04789fe8167)) (q (w 0x43e4ff87591839 0xb2a053c1cd014d 0x2a9c0e6c9ed03f6 0x28245cc810f1146) (w 0x7320fdc9ff0eb2 0x1d645048b991146 0xc620e6c10f13fe 0x28fa172cb6502b6))) (q (q (w 0xb9429a80ff03d6 0x162c1f183b3107e 0x2dbc6b586470b1e 0xd3c17a87cb1732) (w 0x228c50181cd0b6e 0x43c3ac8a0913fa 0x26240208a0513fe 0x23b44d081fb011e)) (q (w 0x736124878a821f 0x2f1c45185350c89 0x23c4c4849513fa 0x43c5038a090712) (w 0x9265ed850083f7 0x27fc4fe8a0903f6 0x356c50341fb983a 0x142c4d042e5821e))))) (q (q (q (q (w 0x9ac1f1813f1d16 0xf0c35286a7060e 0x1de425f86af050a 0x28244518ccd0eea) (w 0x280c37d89fd178e 0x2e044db875903f6 0x26240878a070416 0x4fe17289ff011e)) (q (w 0x7ee31387330f15 0x9240e6862507c5 0x28040098015060e 0x262409f8bc71146) (w 0x43c50389ff011e 0x142c280401593fa 0x262410589ff002a 0x23bc0878a07011e))) (q (q (w 0xbec21f401593fe 0xc740f1843e811f 0xffc2a58b9e821f 0x1bf436789351cb2) (w 0xee41328b3c827f 0x9263d282908417 0x3c62148cf610999 0x11d411642e581b2)) (q (w 0xcbe58384f90092 0x34921ffc7c70b75 0x1a546c9442f8e96 0x82434044759802) (w 0x5600a87c111da 0x1dd2104c0a5116d 0xc1c5e844959b8e 0xc5c0af80fe899f)))) (q (q (q (w 0x14060f48d1d06fe 0x34ca29ac6eb1101 0x15ec228458f86c2 0x8dc35586a70332) (w 0x11463d5896a846f 0x15ee50f8f551555 0x31d40a882250e25 0x2dac5138caf026e)) (q (w 0x1a44ec89af078a 0x1d7407e8aab138a 0x78c0f484510af6 0x30fa0a8c02503d6) (w 0x1bdc34c445185fa 0xc7411286b70a36 0x1fda112c64f10d6 0x28c22bdc51f0a36))) (q (q (w 0x213c4e0468199fa 0x282c64989f08dd7 0x1cce5f3806e8def 0x27421a9c3f906a5) (w 0x16b42f647ab9882 0x152c35447c18a32 0x2f0c59e46a98ab2 0x19b23b3c7670f02)) (q (w 0x19b632286470b22 0x25aa3f3c02b129d 0xbd41a447ab8f56 0x9663fa82588693) (w 0x1eea0ebc1d707a1 0x7fc04e41298252 0x1d5e0d6875687a3 0x27923fac00b0029)))))) (q (q (q (q (q (w 0x2cc408740318062 0x43e67687171946 0x2b428f851b0479 0x8f61d38870815b) (w 0x263a134c2690d4d 0x1ef434d89751a3a 0x16b41c585ec8fef 0x213e020800b002a)) (q (w 0x2752254c0410951 0x10473489ab0406 0x194432984188407 0x21c63ac89ce90d7) (w 0x65c3bc83a10ea1 0x2c00a8a1d0bde 0x5430b87590dfa 0x2c00a85ad0016))) (q (q (w 0xe8636486fe832f 0x282c3ac81971375 0x59458841978eb2 0x2f8c55680b304d2) (w 0x59637e8ef3088e 0x1062440cb671315 0x332c32886c9053a 0x1d4466487751736)) (q (w 0x28744d2834f05ea 0x2c00a85ad19ba 0x2e6c1d087789147 0x228c4ca888d0eea) (w 0x111c0b280950c2a 0x65c1cd875b0eb2 0x300204ac871185a 0x1e9437e87850ac6)))) (q (q (q (w 0x5d413341658d9e 0x1a1c0b2813f0dfa 0x4fe37e86cf126a 0x25437e88cd109d) (w 0xa4c3524165827e 0x28bc5c1816482eb 0x256020813f012a 0x270a0b2c0cd1775)) (q (w 0x333c38341979e0e 0xf7c17980710bde 0x1dd43bc86cb0d92 0x22ac50e85ad0c2e) (w 0x333c2f742679416 0x99c00a42938b5a 0x1d6409f80950016 0x1c846e286a28017))) (q (q (w 0x169400586810d22 0x8fc5a38946812b 0xeca09fc04108d6 0x286a11fcdc50712) (w 0x4fc035852b01a6 0x1bac04a80150ef2 0x2c340838b1562 0x1045088a2f13ee)) (q (w 0x92c1c68050812b 0x99e020868c827f 0x1a221d0c0410d15 0x1043af45638082) (w 0x1a26020895e8d0f 0x27da345c0411325 0x1042f4468d8082 0x1bf602089e68bd3))))) (q (q (q (q (w 0x1ed23afc041145d 0x1043d947b58082 0x213e0208a288f67 0xe5a438c0411355) (w 0x10451143978082 0x179e02085e69147 0x27523dbc0410f6d 0x10450848b78082)) (q (w 0x239e0208978919b 0x31821ccc0410731 0x10468448e98082 0xe56020839491db) (w 0x3c6a16fc04105bd 0x10403448ef8082 0x23d60208cc680d3 0x25a47dc0411805))) (q (q (w 0x1040c740978082 0x260208008831f 0xe2a47fc0411e05 0x104096438b8082) (w 0x190e0208642825b 0x5423a9c0410ea5 0x1e5c0fb40418082 0x34603780d11e56)) (q (w 0x397a0a8c5fb0029 0x239a2fdc6430eba 0x3d1c34045f78bee 0x240679086808f2f) (w 0x1a32259c4b30dd5 0x163437e45758aea 0x131626288a28b1b 0x1a2481ce030dd5)))) (q (q (q (w 0x337457940698016 0x241e3428e1a920b 0x9ba3d1c7a70f45 0x19dc107426f880a) (w 0x35e2ee80d6841f 0xfda23ac37508e9 0x943e243f780da 0x1f1e01387c68f8b)) (q (w 0x3aa01ec67f0079 0x140c04340eb906e 0x140e011883a810f 0x87a098c1310ebd) (w 0xd8440e421f8532 0x200e3be88028533 0xfa150c6850541 0x35d41e7403f8cfe))) (q (q (w 0x139621c84e4879f 0xc62285c34f0a15 0x4001407b80f6 0xe01081e48003) (w 0x52010c74d10d5 0x14c400a41e58a56 0x14be29780148a57 0x52298c6030029)) (q (w 0x52400a45ff8bfe 0x50e0a180148293 0x522fcc5f90029 0x180400a46038c0a) (w 0x17f62fe80148c03 0x522fac5f50029 0x17ac31d40158296 0x14ce2f585328297))))))) (q (q (q (q (q (q (w 0x53a29bc5eb0a6d 0x17ac00b414f8bd6 0x662f58018802f 0x9ba2f5c5eb0c19) (w 0x1e9c3c1426f8f4e 0x9a66ea82688c0b 0x220bc621082d 0x1a44100400185f2)) (q (w 0xac615882da8403 0x239a010c74b0041 0x24e049887106a2 0x193216dccdb073d) (w 0xea42f843518eae 0xea63a7874d0d3e 0x9de2c8835104ed 0x139c06487f31099))) (q (q (w 0x116e026845a86a3 0x213a273c90f13f1 0x1c7a306c8a30d62 0x7e4236463b8f02) (w 0x20f45ac80dc88db 0x4cc7a2475792ba 0x2aac340413381ea 0x1d7416f4783919a)) (q (w 0xb7e61488d70f06 0x6a60d681a90fd1 0x21c23c1c75d11ad 0x2b0c466481d8eba) (w 0xb7e16f85fe906f 0x1a3455388ef0d1a 0x21c241dc60d11de 0x1ebc23d486b971e)))) (q (q (q (w 0x244643586809213 0x24563c2853114cd 0x1d7448849178f5e 0xe2c61488d71223) (w 0xb34432878a923f 0xe2c48b88b71036 0x1adc4668af30d5e 0x1a0430688ef0d72)) (q (w 0x1e4a306c8a31852 0x1a4c05181390306 0x1ffc2d385ed18fe 0x16f463f8157070a) (w 0x186c35c86b715e6 0x183446685a70d02 0x247c41d88a31852 0xc941b988048307))) (q (q (w 0x365c55b85e50642 0x1bc469f460d87f6 0xefc52d81d68d27 0x53c00b80cc83af) (w 0x1e4e298806e802f 0x13f2251c4a30801 0x234411f483b8c36 0x21962f281d6847f)) (q (w 0x962477c6030f25 0x94c6a64259854e 0xbbc09f8082922f 0xd361a68688827f) (w 0xb8614382e10331 0x65248fc1490775 0xeea0cac5e503f2 0xd942fb49218746))))) (q (q (q (q (w 0x15bc41a43658612 0x35fc1c4834b1b1a 0x35ac48048358b5a 0x16145a487f5124b) (w 0x2a746e885ba924f 0x24a648785a50782 0x269433f85210a21 0x15bc3778929053a)) (q (w 0x243c26f89270b4a 0x15d4590858d009a 0xa7619d812d0ad6 0x186470a81b90b05) (w 0x11ac0e98b030942 0x1a1412881d50e42 0x74e2ce804d05de 0x22c2cd888b0229))) (q (q (w 0x2662045c68505de 0x38544d683b91702 0x75478f859b007a 0x134177868504a2) (w 0xf20e9c1d30b3a 0xbbc16181150e0a 0x74a08ac59d0d0a 0x36e4723887d1dae)) (q (w 0xbbc12881d512fe 0xd1c342859d009a 0x4b4438833b022a 0x3dc45dd41d38c86) (w 0x324c28880e30976 0xd1c2ba88c5124e 0x268c480867f009a 0x150c438833b025a)))) (q (q (q (w 0x36840448eb483ab 0x1341a381d50bba 0xcec096867f03a6 0x17743f241d390e2) (w 0x74c26f85ab0bb2 0xcec09683430c86 0x268a0e9c9a510e2 0xd0c0e981a50c8e)) (q (w 0x7562ed85be83a7 0x38e2161caef1359 0x148639584a18dca 0x268c2c8872d0576) (w 0x10240e9858d04da 0x21c42b582c307ea 0x1d4a136c6430786 0x16342c886970a42))) (q (q (w 0x268c438856b03a6 0x83412681dd10fa 0x15ac161840904da 0x16e416482ef05d2) (w 0x4b4321834708be 0x396a126c3c310e2 0x19f44cc87530bc2 0x25fc3d789ad1702)) (q (w 0x9b632184910786 0x9b42b587810585 0x267a136c8710786 0x13ec53384c90c0e) (w 0x190c2b585910586 0x163443880430786 0x1e3448042bb83a6 0xbbc06086e50e06)))))) (q (q (q (q (q (w 0x26b2161c12d0c86 0x35bc53386af0eee 0xbbc1e181d30586 0x9c420d812d0c86) (w 0x190c4d1826d0576 0x934438833b025a 0x304566816c84db 0x268c15d858308f6)) (q (w 0x6ec2498481091e 0xd1c126826d0372 0x21c419d812d0c86 0xd0c5b740c1934a) (w 0x5b60e9858d1346 0x5b44d486791349 0x268a060c12d0182 0x190c09682ef1b9a))) (q (q (w 0x1e320e9c3470182 0x3c22126c9ad170a 0x12341268acd1726 0x6ec09682ef0836) (w 0x93632188710676 0x1abc31e8afd1349 0x2c0c4d687750862 0x6e43268585049a)) (q (w 0xbbc4d181d3034a 0xd1c0608643025a 0xeaa0d2c8710676 0x15442f541d38c36) (w 0x1fd45668aa71e12 0x93423e89ac849b 0x11344cc80110e12 0x1d4c4678499088e)))) (q (q (q (w 0x26bc00587a9089e 0x190c1a382ef034a 0x21c419d897f025a 0x1e415840c18182) (w 0x1e24395827f1b16 0x11ac5b786270c4a 0x5b42b540798b22 0x1a92060c8710182)) (q (w 0x1024467416d8a5e 0x93631a8472834b 0x2b0a136cb831329 0x262c2b5858d00f2) (w 0x3041a78c33132e 0x9c6321812d043a 0x180c4c6867f08b5 0x1b7406b85751316))) (q (q (w 0x4b4060834f0c86 0x1dec59a427184e2 0x3041a78c33132e 0x9c62b582710ea6) (w 0x9c413fcae11329 0x9c6060834f0ad6 0x1d4215dcb830ebd 0x186c65982c3873e)) (q (w 0x13cc17a8af30b4e 0x35c2ba8603119a 0x240415d868b0dba 0x190c09680c104e2) (w 0x16942ff868c8813 0x1d4c47a8b670cf6 0x30446682bb0812 0x2404138884f0d16))))) (q (q (q (q (w 0x1a2a204c2711852 0x30a2226c0c10ede 0x1dd43af444f84e2 0x2bcc05e82f288b7) (w 0x1abc2638ccb0766 0x1abc333875f0dfa 0x1b84188884f157a 0x213c357875f1732)) (q (w 0x213c2c888cc817b 0xc4613884090dfa 0xd8c466838b0c95 0x11ac47a86dd02a6) (w 0x7ac158447d820a 0xc4423e86630e5a 0x213c35783b3104a 0x3043458409017a))) (q (q (w 0x2404235812d043a 0x2e643218271089e 0x30442786e1157a 0x2f6138844f1202) (w 0x25e07980f1012d 0x30419d834d0d15 0x36e414b825081e7 0x692128c04d0d0a)) (q (w 0x6961778acd0f5e 0x3cc05e86430576 0x10ec2ad4271825a 0xa043e242b18872) (w 0xaee33086670ca6 0x3cc05e81a504d9 0x4b4060834f0c86 0x1de44ca40bd84e2)))) (q (q (q (w 0x1e2c5a78644834b 0x2454641898084db 0x30cc4cb87af174e 0x694138c2ef1316) (w 0xd3c05e8643068e 0xf8a0d2c12d0182 0x1e2a188c6cd1732 0x265c4c5877b053a)) (q (w 0x694060834f1866 0xa7659a8752834b 0x17fa08ac1150c31 0x1de44ca833b9782) (w 0xd3c61989971316 0xf21a6c1a50182 0x1dec5b74409841e 0x19fc2c6844f9316))) (q (q (w 0xd3c096856b131a 0x19e44c6447d8182 0x3041a7812d08fa 0x1bc2a4851688fb) (w 0x1a9c35282651bf6 0x260420486e51616 0x13406b85dd15f2 0x102661989971316)) (q (w 0x265433e86a50ea5 0x1024372890910c6 0x2f40d2834d08fa 0xd3c096864301e6) (w 0x113c2b544818182 0x190c204858d0902 0x3041a780bd01e6 0x11f41a681a5025a)))))))) (q (q (q (q (q (q (q (w 0x696060834f131a 0x3bcc1a6c1e500dd 0xd3c4c644098d4a 0xd1c138444f8182) (w 0x3041a78643017a 0x1541f44271825a 0x35041c7405587ce 0x15441986e117b6)) (q (w 0x2be44cb898b0ee6 0x11ac4c582710ad6 0xd3c61989970c86 0x265a02ac1a50182) (w 0x3041a78c3315f2 0x9c6060834f1316 0xf601e80890115 0xf42b5805504fd))) (q (q (w 0x4b42278643017a 0x156060834f01e6 0x5b2045c34d0d49 0x2d1c4cb416d8e1e) (w 0x3041a7877b1866 0x9fc746849684ff 0xd1c38287430b0a 0x262c0d283c3017a)) (q (w 0xbbc060834f0ef6 0x4b422786790c86 0x34ec43e808284ff 0x24e42c180110422) (w 0xd1c177827f0746 0xf0c09680f30c86 0x9c44c0844f034a 0x15aa041c0c1069e)))) (q (q (q (w 0x262c3bd808316de 0x3041a780550b1a 0x2f6c15b878a80ab 0x1bbc15b40838dc2) (w 0x4472d8144834b 0x14bc29581e50746 0x5163888dd50d4a 0x1d7c42786bf08b5)) (q (w 0x1bf213fc05504e3 0x190c302857516da 0x1fd402a827f017a 0xe8c2fc83bc84ff) (w 0x249215bc2651752 0x213c37e859104fe 0x3244375427f80aa 0x15413f88cc871f))) (q (q (w 0xef602a88d684ff 0x24041f3caf90dd5 0x67424d875907ea 0x24640dc80b91776) (w 0x19fc22f84030022 0x181c2aa8575077a 0x233402680c1068e 0x190c09680f304fe)) (q (w 0x244c28843bd80aa 0x3cc096804d0cfe 0x154466861b0aea 0x14c42a8855511ae) (w 0x240402a827f0c0e 0xef632183bd0f4e 0x2e320ecc1d91a59 0x6ec0b98bbb01c6))))) (q (q (q (q (w 0x24e20ddc8cd0bd6 0x5b42bb8011007e 0xfe026867f08be 0x7641f4c623056d) (w 0xa740f7803f11f6 0x15442783470716 0x3cc05e827f009a 0x1bc174878714ce)) (q (w 0x190c09683bd0c06 0x3cc13f83470376 0x190c1de8055025a 0xfe02a8c291202) (w 0x106c3758b7b0ecd 0x16b4642829d171e 0x17fc30d884f0182 0x233401f86051202))) (q (q (w 0xfe02a8643017a 0x6ee2d283130b79 0x9c20eccae1109d 0x233201fc055007e) (w 0x223c6cd41ef8f76 0x9c63d7848308d2 0x30fa13fc52b0d49 0x233214ec00b11ea)) (q (w 0x414235862b06be 0xbd401f829d1202 0x190c07980c10d16 0x195447a40f380aa) (w 0xfc079844d0ebe 0x1a92079c0550c86 0xac4561429d90c6 0x3046ad8b9b1996)))) (q (q (q (w 0x2334480868b15e6 0xfc32a875f0716 0x3cc3fa80550c86 0x2334579812885d3) (w 0x235c34589090ebe 0x4b432182e90ea6 0x240401f80bd0182 0xfe02a80f30fea)) (q (w 0x15401f86e503dd 0xfe07987f51202 0x50c13f8be50029 0xe8c48f801080ab) (w 0x2f61f7816d0e22 0x1aaa060c26914a5 0x134479d412983ca 0x7be1a5843c825b))) (q (q (w 0x9a63c786f1055e 0x2cd4174cc290d01 0x10146e54313909e 0x6060c08a0c86bf) (w 0x109a1dece570f09 0x5f44794403884a 0x1c8c561864902b6 0x1b04731878b0dde)) (q (w 0x5f6506861b1442 0x1924041815d060d 0x1b0418c878b0e46 0x269c30d827305ea) (w 0x22bc3ae85ff167a 0x17fc0be8a0d1442 0x5f65538a210d86 0x28340be83410675)))))) (q (q (q (q (q (w 0x62c6d9417d954e 0x8bc5278a328677 0x24c51e88b6845f 0x8c41aa83428127) (w 0x109607e878f0716 0x36459e840b101d 0x1e0c049c2030126 0x1bc0fa81788817)) (q (w 0x1d4190831f01b6 0x102c04983471802 0x27641b4897c8127 0x24e303809282f3) (w 0x258a1b4c63d1c95 0x30fa205c9571556 0x3a447f418f831e 0x1e0459e8adb072a))) (q (q (w 0x109e36784d501f2 0x2e92226cc851de9 0x21e44df444f8c56 0x24c46b189be88d3) (w 0x11f63158c8518f6 0x11f44e88d6313a5 0x31ec65b878a88fb 0x26e41be891c8903)) (q (w 0x113e22780088907 0x19c433788550971 0x2041ca86790496 0x2cf413082e101d2) (w 0xac4d742e189da 0x3214205848d942a 0x16b408d440b81fa 0x102a247ca0b0c2e)))) (q (q (q (w 0x17a402885cb05c2 0xb862ff848f089e 0x124619281f511fd 0xb842e484d70036) (w 0x124200dc607167a 0x3612170c32503e6 0x2b40aa8385036a 0xa4c2f685ef0a36)) (q (w 0x2e34162817b1842 0x282c30b86470b5a 0x221419483090eba 0x6c13985ff0126) (w 0x2b8c50a401b967a 0x1da4097841b190a 0x321419840ad87ee 0x36403a80ad01fa))) (q (q (w 0x6e59e85ff0036 0xefc6cb8459029d 0x158c10d824b050e 0x3a40408759072a) (w 0x2cf42ff82611ec6 0x19b2056ce950c12 0x2b423482c10c2e 0x1d6c74a80510bfe)) (q (w 0xb8459e40ad8036 0x6c3ad80ad02f7 0x198c0ee8b24815b 0x86e50680dd0c9e) (w 0x2782125c4df1ac1 0x86c3ac8a191696 0x6c74a80ad0bfe 0x18ac40d86a28037))))) (q (q (q (q (w 0x2b650a89cd0b5a 0x38e4296825f0021 0x68a10dc63d173e 0x109c08084610032) (w 0x3e43db821b0382 0x17fc0a58b3d0c12 0x13bc3e084b88033 0x2b430b80190eba)) (q (w 0xa0c39086910bfe 0x1354040821b0112 0x182407c87b70dae 0xc92044c01b167a) (w 0x172c2038ba9057e 0x22459e86d70bd2 0x14cc1b440898036 0xfdc04381cf029e))) (q (q (w 0x30fa043ce6b04ca 0xbf463780f50042 0x271430b85ad09ba 0x22fc4f589d9135e) (w 0x21c07e8c85142a 0x1edc04480d900ea 0x181c30485ff0126 0x2cf400d80f904e6)) (q (w 0x21e3a785f08037 0x22609e82b90a99 0x278450c8b4b1415 0x6c74a85ff0eb2) (w 0x4b42cd85368037 0xe5434286870a1a 0x6c13080e90102 0x17fc22785c70c0e)))) (q (q (q (w 0x8c2056c5ff0816 0x3a67ad8c851e9a 0x4063ee875d0741 0x16b4642862b0471) (w 0x258c30b8b58825b 0x4b409eca1513b2 0x144c530414b8bfe 0x4f40a580e90cee)) (q (w 0x171c543804f0202 0x17fc59e86070b92 0x26e2056c01b015a 0x9b42f78751074a) (w 0x32146bf87890b5a 0x64407486770c9e 0x4f43b887b7025a 0x6c0568e0516c6))) (q (q (w 0x3f2056cb3d0bfe 0x1134080c41b1b2e 0x7742ff85cb0976 0x17741728b25100a) (w 0x6c05680d900ea 0x436086895a815b 0xeec0a5c12f15c5 0x210c668869e8383)) (q (w 0x7b41df881104a6 0x106c22c832d029e 0xc2433186610382 0x1ac43ab414f8fea) (w 0x9840a780808383 0x2cf413980db0b6e 0x53c10e8394829f 0x7043318bbd03ba))))))) (q (q (q (q (q (q (w 0x1ef450587e7021a 0x13cc04981250eb2 0x2e474a87f50036 0x5ec056875b015a) (w 0x172a049c0ad0eb6 0x2c940ee8f4914e6 0x2b404980d90bba 0x6404040938036)) (q (w 0x24c07c877d09aa 0x1d640448bbc8033 0x660498b3d0032 0xb82044c02b1299) (w 0x344200ccb3d0032 0x35fc2f686e50a32 0x1edc09e85ad0c56 0x1d6c04980f90bfe))) (q (q (w 0x321450f40198032 0x17fc3be87b70e2a 0x201403a80f90202 0xb9404980d9064a) (w 0x52c05b40938032 0x1fd45058b8d01c6 0x7cc2e5875909a2 0x17741928093167a)) (q (w 0x399400d801901b2 0x138c31487de8033 0x8200dce6313d6 0x185c099875104ea) (w 0xbf446d83ad0b5a 0x22fc4d789c5142a 0x26e2049cc8508ee 0x2832056ca150846)))) (q (q (q (w 0x2de4dc89a31c32 0xbf407ccf490ea1 0x1fd430b8118821b 0x49612c8a7a8233) (w 0x26bc099c64f0edd 0x5da0a7c997144e 0x323c51341779616 0xa34591417b881e)) (q (w 0x17fc59e805d190a 0x1763db8009077a 0x70645b8c7b0dd5 0x1cd414584a11afd) (w 0x17fc59e860908fa 0x17600487b700ba 0x235c10dcad91039 0x8e645b86810716))) (q (q (w 0x15602a81490c79 0x17fc59e83fd0259 0x191c0aa857a84b3 0xbe417d8ae30bda) (w 0x193c30b85ad187e 0x265c45f8a27142a 0x9cc2ff801904b2 0x106c1054155967a)) (q (w 0x2cf41fe8c8504b3 0x1bec77942618bfe 0x2cf40aa8261143e 0x1d74560415580ba) (w 0x17fc074862b04eb 0x332407540e982aa 0x2b44e6428386ba 0xa1e3ae89ba815b))))) (q (q (q (q (w 0x28541e280411729 0x27643cb840f138a 0x5542ff80e9132e 0x17b2020c01900ba) (w 0x2a746c6805d895a 0x3a619d88d10782 0xabc3c485ad14c2 0x96612c878e82ab)) (q (w 0x35842d6805d1069 0xa2e3ac804080bb 0x1043fa86171416 0xa4e0d68afa851b) (w 0xa2c50c8b6f13c1 0x104124828d185a 0x1fd43ad80f28493 0x30cc17a854281e7))) (q (q (w 0x269407881608573 0x16b427982b90ea2 0x16b42e9875b0fea 0xa3461687f5171a) (w 0xa2c00c88ab0492 0x2d9c43841618082 0x3d41e283488493 0x27444d38b5501e2)) (q (w 0x194430b8b8d137a 0x16b43a880b71842 0x4e42f8428d9546 0xa4c43d84f30962) (w 0x1fd44cc81191ac2 0x332424f87ff0016 0x4663a88651120a 0xc6438982d518c5)))) (q (q (q (w 0x4641e28abf04b6 0x1c1c27887eb1042 0x241434887f50b6e 0x1d443288cc90b1e) (w 0x1fd42db828c8233 0x30cc0b085090bf6 0x46209cc0190082 0xf1418c87f51a6e)) (q (w 0x282c50c85ad1376 0x30cc3fa81390016 0x142414585fb0082 0xa2c4e781610032) (w 0x315a00cc0410eb6 0x6416f4041883e 0x23e17c808e8033 0x4660fc85e519e5))) (q (q (w 0x1b9c2b0818b0249 0x27ca092cb3517ea 0x385c09289e3162e 0x4e633181eb03c6) (w 0xc4545830f186d 0xc209cc1390ea2 0x4e2018c6631516 0x4e64fa8a210c9e)) (q (w 0x198c0f581e30249 0x5865d589870c9e 0x2f7411ec23d0de9 0x1b74045425b91d6) (w 0x8242ea8b168117 0x16946a28c3701fe 0x1d94396428b95aa 0x56c2de428d8b26)))))) (q (q (q (q (q (w 0x21d4171863908f2 0x210439542b98b4e 0xafe0e287650d86 0xecc3b280ff0e4d) (w 0xb162d282ca8583 0x2d5c61b81b50141 0x230a050c5a506ba 0xd1c45042d586aa)) (q (w 0xb86132823685bf 0x1e72171c1470f59 0x27d44c8864f1896 0x2fc1e742e59442) (w 0x206c0d28919018e 0x3bac58583318532 0x5860b089f28677 0x1a5c61081c90249))) (q (q (w 0xb3c6a382e28393 0x169439387251ada 0x13cc167c33b02c2 0x7ac09242e385ca) (w 0x1694610879505f2 0xb8c4e489d11306 0x20e46a242e385ca 0xbec04787c70782)) (q (w 0x78c29a8c210986 0x3bdc331814703d6 0x91c4cb87970c9e 0x276451389fb145a) (w 0x2072171c2e3117e 0x1a2c34685a516ce 0xb8e1cd82e311ea 0x287c50c82cf139d)))) (q (q (q (w 0xe6c27982e311ae 0xb8e4158124859f 0x3a4439387ab05a2 0x140c18d433b8dce) (w 0x2d0c261874d0ca6 0x3c4c14c8d1d03d2 0xcec4e8898f12ea 0x239a0b0cc2502c2)) (q (w 0x58445b88a31b76 0xb440f641619d76 0x11520f6c72d16ea 0x194c0f642d195b2) (w 0x132c6a386670cc2 0xecc42c80ff051a 0xa363ae803e83db 0x351407f833103d9))) (q (q (w 0x18cc37783b30f12 0x7120f6c1a50fda 0x26ba15fc2bf0d82 0x169c70c433186aa) (w 0x266c24289828677 0x27ca1a4c9c913a2 0x2cfc4e243698c9e 0xeb633c88b4874b)) (q (w 0x11dc4bf83c51331 0x206c11e82a51a5e 0x266a152c509007e 0x2b2415289c904b6) (w 0x96e284803f15ea 0x18c4152cd2f0e35 0xf162d38cf0877b 0x1f1a1e7c71705e5))))) (q (q (q (q (w 0xbec38b8665078a 0x169c3278c2105f2 0x1f1c38543fd83d2 0xddc4f7440785f6) (w 0xdde004801913e6 0xdec3fd86210ac9 0x6fc77681391192 0x2e6435e41398b4a)) (q (w 0xa643e18147134e 0xb3c17288c906f6 0xd2448285a50272 0x58410e8177007e) (w 0x1e2a09cc0090736 0x4e20b0cb0b0ef6 0x32dc47c41398eba 0x8fc17941778012))) (q (q (w 0x38d211fc6210d72 0x4e403782971cb2 0x4e61bb80190d5e 0x180c2988e590f0a) (w 0x156409c42978f6e 0xfec3c2413988c6 0x31c21688b0859f 0x32cc2de8c8502ee)) (q (w 0x1edc09c82cf02c2 0xa5c2d380090736 0xb8c506413986ee 0x15fc2ef8cf082c3) (w 0x37146a0882b07c6 0x262a14bc2991016 0x26fa172c98f0cf6 0x6443e1883d0902)))) (q (q (q (w 0x5de0bb80090906 0x5da0c8c4d91ddd 0x1acc0e441398272 0x2474506827b01ba) (w 0x4e450c83411d82 0x178a0bbc0190012 0x5dc4e741918322 0x1f0c45141398272)) (q (w 0x4e4466884f0012 0xb3415482f28273 0xc441d9828a82ef 0x229c13d834b03da) (w 0x10a437786ed13de 0x27344d18b7d06aa 0x1d7450780090032 0xafc0a987928393))) (q (q (w 0x229c6bf8daf0d9a 0x1e3420d8e6b085a 0x4e40e4878d015a 0x283c00c89ef139a) (w 0x39043c741538012 0x7b64858a6c8393 0x2441e875d0391 0x1c8c0d4864a8393)) (q (w 0x2bc422a41a98d82 0xa2e00c800902a6 0x180c2988c011791 0xafe14b86ba8553) (w 0x21b21a4c9051119 0x186c6a48c7f022e 0x45e1548dc515ba 0x243c3e481ed1b19))))))))) (q (q (q (q (q (q (q (q (w 0x5dc42680590b4a 0x1e3c21683b3074e 0xafc16686ef0dda 0x1b0c0d44377956a) (w 0x1bbc37682bf06ee 0x6a63768117156a 0x8c0128d9d1119 0x17ec0d44023804e)) (q (w 0x1edc00486ed022e 0x54c14581c90272 0x18942c58470804b 0xafe55a82be8353) (w 0xb34216842b0581 0x325455a82bf0f22 0x2f0415485fb0352 0x72409c87b70012))) (q (q (w 0x9601281530516 0x8c42d28b990595 0x2400c89c91132 0x1d74012899b004a) (w 0x45a0a9ca0b004b 0x640a989f1097e 0x9409c87b70012 0xa5c0128a18822f)) (q (w 0x282c45589f1131a 0x2401281170bf6 0x301467841178032 0x9408b89ce8273) (w 0x45e10d88b6804b 0xe2c012800911ae 0xb7c3314025804a 0x1db417986b90e3e)))) (q (q (q (w 0x2734453864f0ea2 0x18ea0a9c27b13de 0x54c3a88d45068e 0x9ec32789ef139a) (w 0x6ca0a9c3fb0032 0x24646a280c5061a 0x17ec4c58b390353 0x3943c4880102a6)) (q (w 0x6432789ef139a 0xdd431d41538c6a 0x106c21489a30c1a 0x27bc4e687510f1a) (w 0x23a0d9c01904f6 0x1e3421583c102e2 0x6cc4c58b390393 0x27bc4e688a702a6))) (q (q (w 0x18d431980190c9e 0x6ce6be88ee82a7 0x3943c488010351 0x262c59c81c90c6a) (w 0x940a981b30bf6 0x193c4f789cd114e 0x54e31a86330032 0xc141818171087d)) (q (w 0x644f788a71672 0x18cc37983c10c9e 0x2b44dc878d0c6a 0x198a0a9ca0d02a6) (w 0x54a0b8c6b91142 0x1db41e741538c42 0x54e31581528353 0x7260a9875d16f9))))) (q (q (q (q (w 0x86e0a9801905a1 0x2c5c0d788510c95 0x2324054823f066a 0x2314649823f8ea2) (w 0xe2456c8dc50de2 0xb3455a864f0f16 0x9439080191eca 0xa2e0f3866284f7)) (q (w 0x72410d875d04f5 0x2f6c16241c982a6 0x644e488990437 0x7240a9899b139a) (w 0x2144083864a8393 0xc0c05083350a0e 0x23241f1843d060a 0xd2c649890f0ea2))) (q (q (w 0x722083c3890b4a 0x169411f41c98eba 0x37141c482cd0dee 0xca43c586f11156) (w 0x192c0d78334847f 0x37143a888510152 0x282c11f8a1684f7 0x1c843de89f10822)) (q (w 0x54c0e48019004a 0x2a620a9c1c9139e 0x21fc63f41c996da 0x1fcc42f423f8b7a) (w 0x32628e85950192 0x3514327817107fd 0xafe1c3863a852f 0x137c6fa84a30f99)))) (q (q (q (w 0x4442eb80430096 0x258c2f381af01da 0x27ec45f821d057e 0x10e4f58247142a) (w 0x175c28388051eb1 0xa5c19584030202 0x12744f586770086 0xe944cb83fb0366)) (q (w 0x1d4427a8c4b0c3e 0x285445f8025048e 0x26bc46089d906aa 0x54c4fd8a270c9e) (w 0xa2a021c75d0032 0x287a025c64f0d72 0x3aba021c1530086 0xbec3e385bf061e))) (q (q (w 0xa5a080c5db0ea2 0x1d744d784f50656 0x1d4405489fb117e 0x289c1238b570c9e) (w 0x640a989d913f6 0x2a60a98a1f0086 0x137c342804d1be5 0x37c48784bb19a6)) (q (w 0x258c4d78475048e 0xd1c0bc836b06aa 0x644fd89d9004a 0x54c513864f0152) (w 0x20ac08040a98086 0x37e0d487170c9e 0xb3405485fb132e 0x289c4ec88bf0086)))))) (q (q (q (q (q (w 0x640a989fb142a 0x2a630b8a148087 0x2d642f680c90c89 0x1c8418480a9059a) (w 0x29450a89d90b4e 0x265c09c80de8193 0x1d442de80c90bf6 0x10c2d38b6d10ea)) (q (w 0x193c4ec88bf004a 0x640a989fb144e 0x1a02064c38b0087 0x235c0648043022e) (w 0x36dc4cf40438086 0x8fa064c9ef1392 0x44656281018b4e 0x334788816b0345))) (q (q (w 0x97c23083250022 0x22c20482630512 0x300430185f50bf2 0x344413f86a703ca) (w 0x10c36786fb02da 0x14c447e4117804a 0x1541fd83bf0c06 0x189c15241398d9e)) (q (w 0x26ec1aa82fd171e 0x224c01a4153934a 0x45c76340358e9e 0x9402181391582) (w 0x5ae30184088273 0x10c01286cf0df6 0x68c07e825a8347 0x9402186910e42)))) (q (q (q (w 0x5aa09cc0190272 0x3de4367878d0dca 0x5ae02180250272 0x3f44e781531415) (w 0x94390813902d6 0x313209cc0430d22 0x9403481170346 0xf2423c41178086)) (q (w 0x45c50f4153835a 0x180c03741178272 0x14c472c83bf04ca 0x31ea09cc6cf00aa) (w 0x4e43ae89bb1d8e 0x9540128043022e 0x45e08b8729022e 0x9402181390381))) (q (q (w 0x45c1c581170d02 0x45c054862b022f 0xfec09681168273 0x5a435485ea825b) (w 0x3c6440283bf0482 0x16f44b180b91136 0x27ec50a85a716b2 0xfec09c812d13b2)) (q (w 0x4b608b80430032 0x3f44e28aab1371 0xef2096c117025a 0x262c17a81398852) (w 0x1c8430d89cd1346 0x1a8a0b5c03f0d22 0x2df40d1c5a7199a 0x1c840b581a98192))))) (q (q (q (q (w 0x1c1c331416b8d22 0xf5c265876b05e6 0x2fc03d85bb0cae 0x169c6a482f5018e) (w 0x27644fd89af132e 0x1a44390816b117e 0xbf409c416b807e 0x6a430d89cd1346)) (q (w 0x268a09cc6910e42 0x27320d4c35515ba 0x4e609c81a91556 0x54c3e383c70125) (w 0x16ec0da84cb0412 0x26bc2d383550b7a 0x4e44ec89fb142a 0x1a02049c0b50736))) (q (q (w 0x24c45b88cd15ba 0x643b9816b025a 0x24e08b80250086 0x2ada05ac61b0d45) (w 0x2b7420d89b50296 0x8da096c9ef1556 0xc8444d8373100a 0x1b3c1fd85bd0172)) (q (w 0x169c04980250086 0x2b46424139822e 0x6408b812d0272 0x18c409685a7016a) (w 0x10c34887210032 0x68a056c117004a 0x27244e680b58c36 0x1a443908019015a)))) (q (q (q (w 0x2b608b80250086 0xfec19083750279 0x27ec6a480b90126 0x4b600c80ad022e) (w 0x157429180a31171 0x185c2f68c7f0c8a 0x130c09689c5036a 0x22fc02186911192)) (q (w 0x28542d385bb1a92 0x45c00c80ad13f6 0x4b656e86ea815b 0x1a4439086cd0479) (w 0x18c4315878b0712 0x2ed209cc9ef139a 0x4e43908691016a 0x24c08b80250086))) (q (q (w 0x1fc08040258032 0x169c2dd84c31992 0x1d8459780a90087 0x2fc4ec80e1117e) (w 0x265c2d385bb1a92 0x6401289fb142a 0x10a012c0ad022e 0x186c31880439966)) (q (w 0x2334579812d0736 0x22dc34686810d16 0x6408b80ad004a 0xebc09b8204804b) (w 0x10617e804111be 0x127c27c87f11469 0x16ec01a84c310ba 0x13d4460875110ea))))))) (q (q (q (q (q (q (w 0x193c6a48b510127 0x27d451089a90b4e 0x2a650789d31166 0x48c090824b0a1d) (w 0x154413b89db032a 0x15e4347806d0a72 0x1fd41fd889b063e 0x2eac4f7889f004a)) (q (w 0x2b625d80191392 0x77405684511369 0x193c34b85e30226 0x2a44f989ef133e) (w 0x6401287f50612 0x2b42d383f2815b 0x943fa83090152 0x3841e041178032))) (q (q (w 0x19744d881218a6a 0x45c05b89990226 0x169c34b86b10bc6 0xc2405480ad1536) (w 0x44e00c80250fea 0xe9c01a8d231a79 0x17c4291885710a6 0x226c26181d7025e)) (q (w 0xfec05c85bb05ae 0x13144de8d4901c2 0x44c4e88a0d134e 0x2b454d88750b4e) (w 0x943fa83090152 0x10fc09040358032 0x308417e83051336 0x16ec26182d70d62)))) (q (q (q (w 0x34f41f141138b4e 0x38417e82b91a46 0x27444d384c5083a 0x6d405b82d70226) (w 0x169c54d80350736 0x1fd418480a9015a 0x254a01ac019004a 0x1e943fa86690056)) (q (w 0x2a600c89ef004a 0x237434c82ad0449 0x16d40b8832d0af6 0x2b61aa864f0ea2) (w 0xc741e180ef0b65 0x2b435786b70f0a 0xbf40a9875102e2 0x2a44da8f0f05aa))) (q (q (w 0x27bc4e4899f06aa 0x1c843c38019113e 0x943fa864f0f4a 0x15e40b481d68153) (w 0x2b61fd82cf159a 0x26e44cc80930b79 0x169c5a8864f112a 0x21d41a181c88127)) (q (w 0xea428e82fd1346 0x130c181843f10ba 0x193c3a883050b76 0x2de3fa85a70b82) (w 0xffc0c681ad0239 0xc1435c84c31346 0x21d42dd85c105fa 0x24c3a880b7036a))))) (q (q (q (q (w 0x169c5a8864f0e42 0x26c2049c0250fea 0x169c049899b0f72 0x1fd432783090152) (w 0x169c0864093804a 0x24c4f989a7137a 0x1e9405687f50032 0x9201ac025006a)) (q (w 0xd601a80938eb6 0xc143ef84c91879 0x1d440da85bb0bda 0x2f3401240a98c9e) (w 0x1d6401240b78032 0x712089ca0b01df 0x34f414982d70df2 0x384331874d1432))) (q (q (w 0x35843d8817681c3 0x286416b86c30c2e 0x2a6c07085a716a2 0x26942d385bb0986) (w 0xc840ee834701de 0x44c2de80b91136 0x169c1fd86910f0e 0x9401a800b0fea)) (q (w 0x3bc4e740b7816e 0xf1c17940b7816e 0x82402087070792 0x132c261865305aa) (w 0xbf42dd85bd0ea2 0x268c4dc814106aa 0x1062d388a7141e 0x20f417e8cdb0585)))) (q (q (q (w 0xd42070c5a7137e 0x35845c6829301e2 0x2d4407082d70056 0x16ec26185bd1536) (w 0x1fd400580410b4e 0x336c45640e1804a 0x6d41a18b59059a 0x16f426180e11332)) (q (w 0x169c0208a9b0b76 0x106012800b0fea 0x22642d3823105b5 0x26c417e8d490ea2) (w 0x169c5a880411336 0xc243fa8019179a 0x24c05b8025006a 0x235a01ac0ef11ae))) (q (q (w 0x7c42e6404181de 0x267a05bc3fb0b42 0x37a070c9f311a6 0x22444d38343059a) (w 0x17ec17a899b1346 0x91c07087bd0ea2 0x1e1c01a8c3301de 0xc6a070c0250032)) (q (w 0x1944077c503085e 0x1d3443a858f1992 0x26a414c87d28227 0x3324089875105ea) (w 0x45e5ee86f88227 0x27c44e785a70225 0x30cc3fa83490eb2 0x64070800b0bf6)))))) (q (q (q (q (q (w 0x660498035004a 0x37a012c4070ea1 0x10201ac3c51536 0x91432340198032) (w 0x32cc03f40418c3a 0x103c61f407f8202 0x3860788d1a8127 0x294461c84430349)) (q (w 0x221a078c189171e 0x10c3fe88530c52 0xc6c34e83cd087e 0x194401081eb062e) (w 0x21d417a87511056 0x8f2010c62d078a 0x2d5c157856d030e 0x27d46bf8c85121e))) (q (q (w 0x110420940438c56 0x261c0308ea88227 0xa041f5411d93e6 0x1dcc05f869d0632) (w 0x90a090c01908d6 0x2fc38341238b4e 0x4b62648c370fae 0x17da097c3830889)) (q (w 0x4bc00c4137896a 0x6425b8b3c825f 0x4f63cc89b88273 0x4f40a0c61b0bfd) (w 0xc1a09cc13917f6 0x186c1f181ab18de 0x1c5c28585ff097e 0x25744f28a0f046a)))) (q (q (q (w 0xd244d48a211322 0xdf43c48b6e8297 0x3bb42ff8d7f190a 0x2cf209cc1390296) (w 0x6420283811d56 0x26a441e8bc48297 0x5ae5c7808882a7 0x26742d682831719)) (q (w 0x15cc0b5897f1296 0x321400d82af0f12 0x9840a985ff1afe 0x5ae2ea86608037) (w 0x6e09c814b0035 0x4e600c83f50415 0x35fc642815506f9 0x6c13085ff09e6))) (q (q (w 0x16b4255883482e3 0x35fc64287890ae6 0x5c400d84f30a12 0x1194033401b8296) (w 0x6c2ff4067971e 0xd0c57c8f4a8037 0x261209ecbfb027a 0x52e4c58991023e)) (q (w 0x25744ab811f12a1 0x2aaa0a5c14b1912 0x52c4f780610132 0x1bc13283e88297) (w 0x6430185310dba 0x267406288a882e3 0x26e20bbc97f1296 0x65650789a301e2))))) (q (q (q (q (w 0x3ca20bbc177133d 0x363c2f941a3971e 0x10d46f081890782 0x5dc0d18f4b0ac2) (w 0x3ca20bbc509007e 0x1c8c6b541a99e96 0x5dc0d48103032a 0x52c0b8850903b6)) (q (w 0x87400c803f0692 0x3854127414b8036 0x321405e41778ac6 0x106c24581770666) (w 0x2c242f286df14a6 0x6c0288aeb016e 0x2de00c814b0702 0x5de4da8b6d1365))) (q (q (w 0x2d42b98b8f033d 0xad4555861b0132 0x2dc348801b02ee 0x180c755808a82ef) (w 0x22e00c8381080a 0x67e0d481030dca 0x6c0a580b702ee 0x76c5908eec816f)) (q (w 0x2de00d80b7037e 0x101457588651611 0x349c5b8414b8032 0x262c53882f502ef) (w 0x6b601f89a312ae 0x4043c58ac50349 0x6b430d8ccd016a 0x1840b881af8b4e)))) (q (q (q (w 0x1a4400d80190736 0x27bc2d381ac837f 0x2acc4918d8c835b 0x267c4bf894b118a) (w 0xf0454e86210346 0x6a421a8a891a82 0x6fc284819503b6 0xfc1a480b709e6)) (q (w 0x1c5c0b041a38036 0x283c50680dd1316 0x6ac14081a682c3 0xbd43e58d4b16e2) (w 0x2cd44d3895b131e 0x15f20d3c349007e 0x6ac3c582810de2 0x3146a5808d16e2))) (q (q (w 0x26444ae82f50f96 0xfc0d389a91442 0x1c5c171408d8692 0x188404641a98d62) (w 0x641cd806102c2 0x4f40d1801b007e 0x32140b8408d8346 0x2c242f28a530836)) (q (w 0x2341c0801b0296 0x2643c7414b8032 0x179c33f887682c3 0x52c0b085730a0a) (w 0x29a05bc01b016e 0x378461c82fd0866 0x6c315819e814f 0x6e05b814b011a)))))))) (q (q (q (q (q (q (w 0x6e00d814b0279 0x23600c83f504b1 0x2de1d985d50a01 0x20c21d82f508ae) (w 0x261c4b689531f1e 0x22140d781ad133e 0x302c73183890f1e 0x39ac2f280b28297)) (q (w 0x27d20b0c01914a6 0x106c0b081af0296 0x1a441cd8d310f1e 0x25c20a5c01b011a) (w 0x27bc4ab898b001e 0x2dc041419f9346 0xbd422b81891a82 0x261c4b689531f1e))) (q (q (w 0x1f1a05bcda3110a 0x115c6ce874d16fe 0x7a40d5837f1ace 0x25fc4a58967018a) (w 0x2da0d1cc0b133e 0x22140cf81a30436 0x2de046801b1816 0x39ac1df84871db9)) (q (w 0x180c298806f04ca 0x68e00c83f50552 0x27d44c8800f12b9 0x68c05b89a912ee) (w 0x2de00d808d0296 0x52e05b862b0bfd 0x6c0a58621033d 0x18ac0d1419f816e)))) (q (q (q (w 0x2de05b814b033e 0x25d41bf884b0a01 0x20c17a83b30ae2 0xb947318bc1166a) (w 0x17fc21d84390c36 0x302c20a8ac30046 0x256a0a5c01b016e 0x3e0d48975001e)) (q (w 0x1a6c02581e10dc5 0x326c37086990cc6 0x16044c78ea312ca 0x4740d3800f1616) (w 0xe6c60580190296 0x3e00d80b7082a 0x52e4d3886112fd 0x3e00d80b7001e))) (q (q (w 0x3aec00e81e90ba1 0x22cc51089771322 0x11ac3b98397001e 0xe6c00d8c0b0032) (w 0x2ccc53f400f816e 0x178c3588d410c36 0x25d459a86e71dde 0x784092401d92e2)) (q (w 0x283406e88130096 0x69e0ff818c833f 0x16bc2d885cf0106 0x22bc4ad83b1173a) (w 0x67c0a08c0b166a 0x2dc1cd85b7003a 0x245c53d41418036 0x67e5fa86e70836))))) (q (q (q (q (w 0x256a0d6c5a70911 0x67c4f98a0d0052 0x3c05b80190282 0xa40cf89a68053) (w 0x3e00780b70032 0x173c2d785b107a1 0x2e745aa86f10053 0x2b0c21c879b0f16)) (q (w 0x25dc5078bdb1166 0x3c4d48a2112ba 0x3e00d8c0b016e 0x2de4ab8d5d1371) (w 0x173c2d785b1034d 0x25347a58b9d16aa 0x10cc1f1889512d2 0x2dc5618d4117b6))) (q (q (w 0x6c605800f0dc2 0x2f6c08880828037 0x3ac491816a816f 0x2e3407f81b501ce) (w 0x2ba088c1ab0b5a 0x4442ff40af81ce 0xecc4a588910686 0x3504544843507c6)) (q (w 0x6c4d1800f1332 0x363407f81ec81cf 0x243c46281ab0142 0x2a74073899f0686) (w 0x35041d983c107c6 0x268c4a584351512 0x3c00d88911332 0x30fa007c00f02a6)))) (q (q (q (w 0x229c00dc0e10baa 0x8d455e83e302e2 0x286370898b05ea 0x5c44ef8b6d00c1) (w 0x3c05080390c1e 0x186c12c40a18032 0x38600c83f50bfe 0x18205bc61b016d)) (q (w 0x6405080b701c2 0x2e32050c1710736 0x2aac1c4843d030e 0x2844d180e18c36) (w 0x641cd846b1cc6 0x13dc00140a182e2 0x164116872d193e 0x20c41f5827d01fe))) (q (q (w 0xdfc1d98a8102be 0x1dcc17a823503d2 0xe370801908d6 0x32fc4ef8dc113dd) (w 0x16600c80390c1e 0x2b3c39286c100c5 0xbd40f480030dda 0x229c4b880591316)) (q (w 0x6423587731346 0x23202cc39b020a 0xc4c3408d8c36 0x2dc04680e792da) (w 0x8c1cd81051cc6 0x39e01180e6811b 0x33c43a881210ba9 0x48617a882b0bbe)))))) (q (q (q (q (w 0x5b429882b700dd 0x4820a0c6dd0032 0xecc1f1898d1062 0x35043708bdb01ce) (w 0x17fc30181410046 0x1641cd8105011a 0xe8a046c00f0142 0x1b744028d4d0c46)) (q (w 0x39e00c8c49197e 0x11ac070ce6301c1 0x5044d241878032 0x39c04681870c06) (w 0x2841cd800f00b2 0x164073803e80b3 0x49202cc00f0142 0x1c5c53d8813038e))) (q (q (w 0x28341be80dd1316 0x2aac03c8154811b 0x1e6046821d1782 0x215c0908191131d) (w 0xecc1d383e31062 0x8c6a086e117b6 0x1e42ff80610143 0x39e1cd808d0032)) (q (w 0x39c4d381a912fd 0xfc03c85ff00c2 0x1e602c80190736 0xc4073c74b186d) (w 0x18405c869713c6 0x32fc7b98b0903ba 0x641c680790072 0x269a018c059001e)))) (q (q (q (w 0xb947318c410006 0x16dc00e85ff007e 0xe01f80230736 0xb9405b8035134d) (w 0x2840a5401d807e 0x1054001811d003a 0xe1cd8019007e 0x278c4f980e71515)) (q (w 0x2c240ee80b90d2e 0xe41c18cbf1ee6 0x41400c80310006 0x8f2001c059001e) (w 0x16b45cc88d10a16 0x1a444c889a91afe 0x2a2a00ec00302e2 0x77426480b91a2e))) (q (q (w 0x32fc4f289f51612 0x7401c83830c1e 0x76001800f0032 0x2884018c1330bfd) (w 0x264417a84c11322 0x74510864f1352 0x2a2c4fa40598006 0x32fc7b989e503ba)) (w 0x288432780590072 0x3c00c8003003a 0x7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,25390246369237135664635928),(1,76776124678996976747929721),(4,139654084427902),(5,17114734827),(6,9298240005711567224874),(7,76776124678994225955594361),(8,13825851550),(9,8389484621),(10,873801142919979098),(11,54709723211336026663592027),(12,2072768),(13,14499712849119854084100),(15,1135035760232996921),(16,262470794527212669582424055812),(17,12080054277),(18,29621818896375254859661340),(20,1683633137209716745729700465459204),(21,53332421304345),(22,571992890495352857),(23,139654889193585),(24,1139527810894192693),(25,138554572750906),(26,481935193612419125),(27,15704498285),(28,7416460412427028340857),(29,905329640121639065),(30,596758434082211647316687134873),(31,12215287865),(32,3579078208655760703519),(33,8855391988328092745819),(35,145138219417609),(36,145140366901257),(37,7181017129),(39,11275534473),(40,13423018121),(41,140204712665275),(42,8892393622245230207066),(45,1842014031989407748),(46,572010485298978888),(47,139654890127486),(48,954869236425367636),(49,20605244905499224986651398806052306948),(50,232758419937334666912759791640),(51,315820421733913741978485560905147733172274),(52,1085496718316085374),(55,13691617436),(56,37782953694571326295605252),(57,70125556755953532657803417),(58,959370087005331609),(59,449219581772658368276835742474102397698069),(61,3136315820689175519282),(62,1144030862040924180),(63,1906771833522515857327590612385796),(64,959373385405841557),(65,14462819373069881819191),(66,959378883769442473),(67,50032745537562),(68,6862873395895734845495),(69,9335124487213111648346),(70,628946084140037001654806773818),(71,1787965339506991108),(72,569490804491656017881661161500),(73,9371783757939646152795),(74,9298244509866654629953),(75,36270652577782188994740247),(76,9371900854832250650687),(77,9408979020801700700329),(78,23576488659887275137712132),(79,633898146676441609618545172655),(83,5963726660042463511556447032164392),(84,32342234072451488657399812),(86,9445872508951871316149),(87,3025491222365064036371),(88,64079857656638373778096279),(89,7121285485099551572116),(90,4685977456161118183509),(91,38387564173824331994316855),(94,71335294367415394142429274),(96,71939794188725254859743413),(97,46734747344921),(100,7822284278445386719316),(101,10182981046451145187346),(102,873797844385079445),(103,7859218304490634813593),(104,7527145386516227129506),(105,1085496718316355740),(107,7859218305039585222809),(110,131957099700320),(111,3947986068532053114884),(112,38387564173824330585030710),(114,1751970081485447198),(116,2576106208444497945314588715638830),(117,2877989338365145849879),(119,2008169023540219681743914255351842),(120,38387564002668302687420420),(121,17114234937),(122,423388398255300637),(123,9335110973667598205121),(124,140203436687410),(126,1144019870952112191),(127,1747458785141817348),(128,10404387045970643730462),(129,100064081854523),(131,172882053575694058199993077946618997030916),(133,139650057699387),(134,1148546553343336503),(135,17946748349110790474213232848765394948),(136,534988350649663306977635258882943409659908),(137,1153060605781303479),(138,633898146602515014587224760473),(139,311994441502471190421554216990),(140,586854308603983972906508157077),(141,1035927980054659154),(142,70729982736240604070420564),(143,572019281593327689),(144,7971769428807629135302400330342404),(145,76773652301836755575414839),(147,140204644991030),(148,1062978718434410586),(150,2292157423033116538353135162458116),(151,77380587588800991861145753),(152,9297978767248043507750),(154,563016477834649641),(155,810740302104961081),(156,1139539912636743867),(157,77378373754329416634458265),(158,9372026982010365329535),(159,596757225156387529087012618404),(160,9335110974215608827994),(161,102814874558554),(162,71939794188746145781997658),(163,62129655398479),(164,102815008776282),(166,1153054011328929968),(167,9371999931824895672411),(168,122059347935322),(169,1080966177365155952),(176,626468692092580052561506353304),(177,1144019870952112186),(178,4077244706686494667585091468992662),(179,77077913200373682459181209),(181,1769974031748055044),(182,1062978720179544154),(184,139103993028698),(186,8781713157796731248722),(187,25692699185069677875503124),(188,9371810772940340797497),(189,9371999934023918927963),(190,5132029050044679084935845979291701),(191,76773873915007353813164084),(192,131957099593796),(193,15704457325),(194,85232627959588627222331413),(196,571987942693027871),(198,1769950939722170372),(199,837769594302906459),(200,12175423107930568474702),(202,594267440622781464971472945156),(203,9297996775047603691573),(204,76773873942032803559751850),(205,122608164495519),(208,2576175533086697926605583946252292),(209,76473229015205876277117018),(210,1765480880501809182),(212,38387564218857027921182773),(214,6936818014670608359509),(216,10625612834976808796184),(217,1153060609002479706),(221,68725181456437),(222,7315562573),(228,831929559901816493047213047884),(229,8389410861),(230,38388006940719744416989188),(231,1144028117692047542),(232,9445818464107142906029),(233,4686035998008068800536),(234,14351949732700034859012),(236,16107151480),(239,1499232),(242,129206375243866),(247,314461555835769030235809824814),(251,94569275629730),(252,954852741670437013),(253,13503588680687833325599),(256,1135023667752558628),(257,105565331324985),(259,1324087980348203042),(263,8892371093803075444872),(265,1135017065582338117),(266,9371810780640545824820),(267,8707921675158453280930),(268,69825095720985),(269,4685909895568832258052),(271,130304477405357),(272,77378373745326066475860128),(276,752701396169895883961522225160),(277,88858114020232271055101960),(279,9372081025201866285109),(280,12885680192),(282,572023676820955167),(284,17047224440),(285,128658296160306),(286,4132570630348928827422),(288,76775607953990680858509482),(290,252231819058225183),(291,14228111443),(292,819721109456437301),(294,38388006967741893614985220),(296,596758735206785338210514182297),(298,17047150718),(299,9371900821841197326367),(302,14352138905328686735406),(307,128108541313192),(308,314470321618007511007064703030),(310,72846488539916077781229662),(311,1148557006959288501),(312,42208120912559235775790617668909187230),(314,1040437079522140254),(316,918840439003775129),(317,11601918221451966257343992629068103646131096240151),(319,1071986469458436186),(323,12483747898),(326,15503622201),(327,8560118007651766681736),(328,97926570480519812097810498),(329,53332421386269),(330,7158160958848528326809),(333,9297969753449839820898),(334,596759038729742038647629684905),(335,116560715268116),(336,596758131850810791253706711209),(337,571987942156083236),(338,314470623812424797034608214046),(340,1153060608599826522),(341,3615944675205281366052),(344,314466089233801100801763147780),(349,32643801340972504824741916),(350,1144052856703598716),(354,4685896379820134350852),(355,1071984270166769703),(359,1153060608666984629),(361,11327987038219267693487300229837608219092011073540),(363,62128917274703),(364,11216124835161333678124),(366,1135035763185582140),(368,76775497467183221668536493),(370,8633886944255569256500),(371,1906771829593506943580045391839236),(372,1032312),(373,58829979476023),(374,633901773564495342407775617176),(376,864788446912544936),(377,1747438439814627332),(387,1769956437951479812),(389,9371765736944067092537),(392,1765480878622302254),(393,131949449273438),(394,1144006672785023029),(398,1783467236833591300),(401,8707921675710759395486),(407,3746884550143772743988573093513599043294756888),(408,9371765713853986906169),(410,23576045938027306682605586),(411,130305081458875),(413,481935193612443703),(414,1823999633479925764),(415,959367338091905177),(416,1080992568865448047),(417,12214591542),(420,12215287813),(421,8523497503),(422,1058457524406288474),(425,8744716069821694279861),(427,571989591960395801),(430,6308831299),(431,1139527816666587289),(433,23576414872910430543773720),(434,92367097372725),(436,128657088340052),(445,5704687645),(446,1144046262451822688),(447,544964695325745172),(450,1805985234970443780),(452,8523595823),(453,983135),(455,6862760818550911098935),(456,1058458074095050908),(457,12175328522440708546626),(458,64382384290980105672786084),(460,864792845495894168),(463,245140540892956510683905802244),(464,131957033582760),(465,113262651236539),(469,4686035998008270127128),(470,42540184515162581979711451554041561262),(473,213860246470686),(474,128655746875517),(475,1080992568865447998),(480,217708537167902),(482,50033483751453),(485,131954281758845),(489,68727060521005),(490,131953275003048),(496,38386973729379790610677806),(497,215509513912350),(498,188186231035255650212670251012),(499,837739357733134391),(502,106115221594269),(507,842272647731691668),(508,112162871140533),(510,481935193612394537),(512,1751936541212688388),(515,242661940399106091659307532316),(516,72846562344939210748952666),(518,9445872508402115453085),(519,1144016572014116915),(523,572025878663045184),(524,111625245354805472466764560261599346262020),(528,4631060530),(530,9371810782839703593017),(535,54431530131476),(536,1917053),(538,69826572148783),(539,102266661765171),(543,1787965338231652356),(548,113262651236535),(555,544964694386090003),(557,16912416876),(558,918840439406518426),(559,70126220802706440843501704),(566,64079820763150776181948568),(567,69827377766465),(569,38388006967732546490843140),(570,9334971336238478729369),(573,77380144857966264375058601),(575,562999986904825860),(580,6936818014670608359506),(582,1144014369366695961),(583,126456052252763),(586,68725986926624),(596,837769594302906450),(601,837769597523804217),(607,8523620431),(614,11953868503918762827842),(615,277323052425806766473933455364),(617,7121271975399778410646),(621,116561924366530),(624,6107603012),(626,4685725226541284450345),(627,1135023662652178502),(628,1071986469458518211),(634,58829375463459),(638,38388006895683748881661956),(639,1067470222628659369),(644,102266796671027),(645,572023676820955183),(658,1139543212648046780),(659,382836758209175577),(661,129206240960602),(663,129206509461594),(664,16980222042),(669,1139516820879220884),(670,8855491124145750286427),(675,8855504614607761612969),(679,9372026955621817253998),(681,7248453700),(683,130303403532450),(685,314466089233724533559844372484),(687,1765480878152605755),(692,1139516820879220900),(699,1080993668713291980),(702,210473382429295761661194567684),(703,1724197950976484913884095781765124),(707,7158151941202839290006),(708,240188780071624096746620305412),(715,1035911485299564597),(719,114912791199944),(720,1058449279075770522),(721,1071984270165729319),(724,1139543212648046779),(729,1787979085415464964),(738,1144030867007455323),(743,373837805493084198),(744,20605244982251507422344975849798008836),(749,1751946989861617668),(751,1769961388371099652),(752,8892389116999288594608),(754,116558635663509),(755,14564360344),(757,116561924030555),(762,14966939738),(765,105565196853305),(766,14295867482),(767,16980287578),(768,14295474266),(769,16979828826),(773,1058448729051619482),(775,9335110964320407085237),(776,235231579674516340720154148868),(780,77380144857966262361792681),(790,50033483767839),(792,69825095802911),(795,382851601817575460),(798,132507192090782),(799,58337681405931763935813792),(800,1139516820946329621),(810,1139543212648046712),(812,14499703851815465615364),(813,490946789235949621),(821,3187055),(826,9445602263833815416984),(832,17046683768),(833,2804202359321729925138),(835,17047535798),(836,10201530392),(837,12080578612),(838,14228062292),(841,69826169806927),(842,846777347407585433),(843,7584178212),(846,382836758209134611),(849,38387527320870230891839518),(854,77380587593311189900656816),(866,8389533773),(867,69824491937865),(870,8523522127),(874,562996688168902711),(876,9371810780640545595444),(878,139104127639708),(880,69826572116015),(884,69826370871343),(885,12483231802),(894,13422755912),(895,269893900516243570783747801092),(896,4686036006804161781764),(899,213861655527428),(902,139654083887229),(904,1062978720179380399),(906,1085497268340842666),(907,7181082669),(908,869298094726373546),(910,314474551788383931794813452292),(919,1486240109874995269),(920,15436079214),(921,8781713157804315213980),(924,68726054101069),(925,15705358461),(926,8389304349),(931,1144046255204180077),(932,152462619176768968098183432978306431131652),(938,9372081002115880681566),(943,16912449656),(944,382843905034723349),(945,77380144655278989490167977),(949,307042983687591149205452980228),(950,7181344845),(959,508960089911664648),(961,1499256),(969,139099764916314),(973,131948912320607),(975,138552693194835),(976,188186230592479744849797677060),(977,9408979005408537911449),(985,141304291885296),(986,141304291885248),(989,8523726945),(990,15705358435),(991,213860581916676),(993,69826572542049),(995,3136257265096450080786),(1000,3252489),(1001,3136315816840079360004),(1002,98959805005829),(1004,3136320331435426938884),(1005,188186230407953749620159610884),(1006,72544109439017634902868104),(1008,181974409265182),(1009,252231819058356271),(1012,23576857594774246886965252),(1015,9372081002115880681535),(1018,2089050),(1019,70730646760470012400336938),(1020,131953878605882),(1025,9335119971519661801624),(1026,11476992165),(1027,131949784834144),(1028,3318049),(1029,69826572197935),(1030,3219787),(1035,3252549),(1038,15503130678),(1039,508953492036362281),(1041,9482765981702570713241),(1045,46733002711075),(1050,4685909895569235050562),(1051,8523808830),(1053,38388006895682099614220292),(1054,16107044959),(1055,3219781),(1059,6863008534123541913658),(1060,97926607328967565196673060),(1063,16107110512),(1075,1135023662652153929),(1077,819724959223627835),(1080,12214796342),(1081,1135006073419169829),(1082,696397),(1088,810701815439573047),(1089,1139516821147672730),(1090,10201006085),(1091,449219581772650937916258681642505426141205),(1099,8389140509),(1102,596756921522908011636685324451),(1105,15704457322),(1106,1247533382947192836),(1114,5192893617573557370556499038159016),(1115,12885884992),(1118,8633886957998994792469),(1123,571987942558785577),(1124,5704925261),(1125,1139543212715155637),(1126,983136),(1128,8523497551),(1130,140203437899826),(1131,1884280),(1132,1153060608600088769),(1136,72846488553457669969150128),(1137,76775645045663053290750119),(1138,314474551935822764848581935108),(1139,11275272232),(1140,9445872493555956514922),(1142,1144016572014461048),(1143,16979951706),(1144,1139543212648046773),(1146,15704457315),(1147,563009333626347573),(1149,1144016572148285534),(1151,58035154771588933066358932),(1153,837768496938434617),(1155,8892235967670164725913),(1157,1468227909583437895),(1158,8389091357),(1160,1144041306998947899),(1162,1153060608667033690),(1164,696340),(1165,76773504917008959620317206),(1168,927847638728401050),(1169,6308798531),(1177,382838957366747161),(1183,102266125508775),(1186,69826572173359),(1311,11953976594708134690852),(1314,1144016572014461024),(1316,1058450378654703789),(1318,116561655103557),(1320,69826370822199),(1321,869299194237984922),(1325,103366643802266),(1328,8523571270),(1331,139101912703165),(1333,279253966913945625),(1340,1085496718316355754),(1341,62129789820970),(1344,544968543952085028),(1347,846777347407716521),(1348,69825498406943),(1352,9298023806541174374463),(1354,1148557009039663285),(1357,6107602949),(1358,3252551),(1359,5570592804),(1361,102258339913733),(1362,3252519),(1363,139104395894977),(1364,77380144655277889508679840),(1365,69825498669118),(1366,1148524020402397338),(1370,696325),(1371,1139515171880214682),(1374,8523751503),(1376,864793395251372126),(1377,8523620414),(1378,3219739),(1379,138553968263222),(1380,8523472958),(1381,9371950397727291392174),(1382,139104396091548),(1384,69825498570784),(1386,1736709),(1387,77380587593332631518388400),(1388,69825297129527),(1389,8892389092256921264297),(1391,252231819259576340),(1392,1024113),(1393,6510305306),(1394,508960090515644448),(1395,12818833505),(1396,72844901930781155104465056),(1400,69825498456119),(1401,983045),(1404,69825498406967),(1405,6510305312),(1409,76473450290568017609162921),(1410,77380144857966262831407275),(1411,5704851492),(1412,1139516820946329748),(1413,9372026982009962094644),(1416,132507057873052),(1420,5704826902),(1421,8389140533),(1422,8389304370),(1423,1024107),(1424,69826572460105),(1426,959370086870974617),(1427,46734747541529),(1432,265743167897444377),(1434,69826572542046),(1436,6577365042),(1437,53331817521184),(1438,16980287660),(1440,846776247090651289),(1441,508953492304863273),(1442,8389484580),(1444,6510305360),(1446,696388),(1448,5704925257),(1450,51682549882905),(1454,270246767524913172),(1455,1548413),(1459,53881573138485),(1462,6107603017),(1463,62128917299273),(1464,3136198723250170396697),(1470,864791192536875102),(1471,62128984006692),(1472,8389091381),(1473,1941629),(1476,51683153862681),(1478,6510305302),(1479,69825297080375),(1482,270248416993779748),(1484,8523276319),(1485,68725987065885),(1486,51681744576537),(1487,1085498367852232860),(1488,5704671252),(1489,572011032705695799),(1491,9335137974922652352688),(1495,1080980467190964308),(1496,12684599404),(1499,10805797016),(1500,138552693104724),(1501,60755311598650549368701076),(1503,1058450378654703779),(1504,69826371133531),(1507,8389042205),(1513,9371630605862750011445),(1514,10805321822),(1516,1144042956669296708),(1517,69825498374175),(1520,9445818463007429746864),(1528,126456723619965),(1529,131955623436372),(1530,69826572542014),(1539,4464440855001540362265),(1541,819747501359702073),(1542,959372835851509917),(1545,9297996782744386895935),(1546,4611978786491987329072),(1552,7181320242),(1556,2089080),(1559,62129789821008),(1561,17114234932),(1568,62129588052009),(1572,106115020071065),(1574,1144016572014461054),(1577,1270046982970499095),(1582,138554169589859),(1588,6936804533558607257673),(1595,69516112662215539636289564),(1596,69825297080351),(1599,51683154108442),(1602,8523571262),(1604,50033483751449),(1607,7181393970),(1611,101167217778845),(1618,360328106927792153),(1620,382838407678042141),(1621,252231819058339862),(1625,5704687635),(1628,15436677205),(1631,869297544567750809),(1633,16913400038),(1636,5503361059),(1637,8389042221),(1638,8523620383),(1639,6308454419),(1641,1144030867007455301),(1643,3758301189),(1645,6308405267),(1648,1058448727910678691),(1649,445889352217042980),(1652,4612122903329330618393),(1655,8389091373),(1656,46734747541533),(1665,959370087072440473),(1667,8389140525),(1669,51682751209497),(1672,1139543212849717450),(1674,69825095802935),(1677,8523571222),(1678,59380205002793),(1679,68726657818665),(1680,4021773044826891501588),(1684,68725181661234),(1687,571987942693027887),(1692,68726724976693),(1696,69826572460111),(1697,5704753181),(1700,6107602964),(1701,4464494904794943995929),(1702,869299194237984938),(1703,4899495972),(1704,1139516821349032106),(1705,16108011645),(1706,265743168031735830),(1709,1024077),(1710,571989592027619353),(1712,6510305350),(1715,30789882634260),(1720,139100570427549),(1722,884741),(1727,8523726939),(1736,918837140670292132),(1742,306275564543836180),(1747,14646948997100780822546),(1749,490928097672495149),(1750,68726725025851),(1756,70124486750212318741995656),(1759,101167217483883),(1765,959372836119945369),(1767,252231819259592726),(1770,1071986469458370723),(1771,6936804533557734703141),(1772,139652205445246),(1777,9372081013107104423958),(1778,1148547663124029610),(1796,837768498012176421),(1799,70126220762172394527023240),(1801,14027415752),(1813,139653413290166),(1814,1035927978376962107),(1815,8707921659766498492578),(1823,1135012671898730661),(1826,954868686333665364),(1841,69826572410959),(1845,1139539911093215405),(1846,112163139592373),(1851,1080992568865448033),(1852,56826302738952798155849876),(1861,869298094726373530),(1871,72846303896839356083912840),(1875,1135039063197188164),(1877,846777897163530409),(1880,1053941276435390516),(1884,72846340749790159054356616),(1891,15436079199),(1893,139654889177183),(1894,1144052859521712196),(1895,15436079166),(1901,139654889193580),(1904,869298094457921700),(1909,8855491114250145751124),(1911,69826572542026),(1912,131956831395949),(1913,1085498367852109997),(1915,1144046262451945540),(1917,138554573144173),(1922,9372026982012110307454),(1925,9371900854832117121108),(1934,9298059801252393132126),(1941,918840439003709588),(1942,9371900852631214473310),(1944,918837140468826260),(1945,77378373754336014174068891),(1946,72846340749793457857699976),(1951,8855256880339271532603),(1957,102263104987194),(1959,1148557008972718273),(1977,959372836052836505),(1988,53880633597987),(1991,954862088324022309),(1996,1144019870951653501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2460678 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e30d801b0105 0x2a74485836315c9 0x29841e0875101ea 0x6c4cc8a890b5a) (w 0x8c284861b0712 0x4142ff803f1a82 0x3c0ca801908d6 0xfc01180030a12)) (q (w 0x2e3c05b80988037 0x26d200ec61b1556 0x2a9405389810242 0xf8c1e08831158a) (w 0x350437081890766 0x6c00e821d0046 0xfc2848023032a 0x4b416940598006))) (q (q (w 0x232467880798ea2 0x260454086370d3a 0x42c7048f0b12d2 0x1424011877300b2) (w 0x3c0828003007e 0x7ac5ca40598036 0x3504415857f079a 0x267c65484351512)) (q (w 0x6c02c899912fe 0xfc2848023032a 0x32a406f401b8006 0xbf4453819480b3) (w 0x2362050c9a31372 0x22a05bc0191046 0x27bc52886e516da 0x2841ac8971016e)))) (q (q (q (w 0xc4d189b913be 0x64007801b0072 0x2de1af80188117 0x39e4da877f1365) (w 0x1f3455280a7008e 0xf8c1d983c1158a 0x29e6a08bdb0dc2 0x2c1c5a881e10bbd)) (q (w 0x2be444a89b51366 0x2f6c37080a707c6 0xe46a08105003a 0x56c07f401d8032) (w 0xecc2a985c30c9a 0x10d454484c90b22 0x22444cc899f133a 0xc05b8d41003a))) (q (q (w 0x64007801b0072 0x2be4073401d8116 0x1b841d987cd008e 0x74082835917b6) (w 0x3c01c80b71a82 0x22c001801b0032 0x11c1118b06814f 0x16441d984fb0f9a)) (q (w 0x267421a8a890992 0x35040538999133e 0x414045801d016e 0x3c00d80390006) (w 0xc09e400f8032 0xc0a9400f801e 0x110409c4003801e 0xdf453d400f8032))))) (q (q (q (q (w 0x18fc59e401b941a 0x6422083f506f2 0x29ec0be8eb0803b 0x94c3ae83410fee) (w 0xc00c84411aa2 0x220c0078bb7003a 0x4da007c0030032 0x220c5db800f003a)) (q (w 0xa007c0030032 0x4444ac401d83be 0x350454483b30c36 0x333c0574047886a) (w 0x19840b5874b0176 0x22c21082908117 0x263417b8b3101fe 0x1cc441f80230f12))) (q (q (w 0x350454483b30abe 0x13cc1438959086a 0xc00c875d01ee 0x74561800f0b6e) (w 0x29e3ae80028117 0x29c057c5971319 0xe745fa408b8116 0x30bc2108541021e)) (q (w 0x6c21b83670302 0xdf406e89b91316 0x6e4538a0d12ae 0x22c00d80a71ced) (w 0x6b4030400f801e 0x6e00c83f502e2 0x31441585df02ed 0xa1c2af895905ee)))) (q (q (q (w 0x1d743c7898d13e2 0xf342be408b9a82 0xbdc65480c51a96 0x27c44c689590177) (w 0x22c31389bb086a 0x350400d875d1156 0x2bc001800f03be 0x2c9a00dc0030eba)) (q (w 0x149c4b8408b8c6e 0x4dc4ab898b13de 0x25340458980815f 0x22e09b8e091e16) (w 0x27c206ec1430f25 0x39ac3ae80dd035a 0x22c1fa84411106 0x6400d810b015e))) (q (q (w 0x16200dc00f0006 0x262c4f7808d06ce 0x1664538a0d12ae 0x27cc7758bc10321) (w 0x263c1728190811b 0x2ec06f895a815f 0x2034011808d1952 0x2a246a0843507c6)) (q (w 0x50c31f8792811b 0xfd42208883176e 0x2ba05dc01906f2 0x26ec2af808d101a) (w 0x14f405d83b71a82 0x6c00180590eba 0xd9c4ad408d801e 0x157c40680af0322)))))) (q (q (q (q (q (w 0x35041db808d1206 0xc3ae853d0176 0x166007801b00b2 0x22f44ba8ba106fd) (w 0x263a046c1370352 0x94c0468b0b14f6 0x22c220811d1aa2 0x6400d80590216)) (q (w 0x372007c00f0006 0x6422088831cd6 0x64235839b01c2 0x7400182870652) (w 0x20d400283348037 0x13cc2ff861b171a 0x10d4544875d01ee 0xca400c8d410036))) (q (q (w 0xc007801d020a 0x18845908064800b 0x10d45448d4113e2 0x6c3ae81050652) (w 0x3c001801d000a 0xd043dd801c800b 0x16001875d000a 0x64220860f02c1)) (q (w 0x15a40f8875d1376 0x11046a8400f8032 0x29c4dd401b8032 0x15a400788050036) (w 0x3e0018019000a 0x35041f1804711dd 0x77c45584351512 0x142028a870eba)))) (q (q (q (w 0x6e00780190006 0x155c05888e30689 0x180c0fc401d900a 0x106c02385ff003a) (w 0x2a246a08ecf07c6 0x1d7450588ab086a 0x15a429d800f0036 0xc00c800506e2)) (q (w 0x13a43728d7e801f 0x11d40f88531019a 0x1a5436e85690a76 0x6e00c84050006) (w 0x1b435585eb0a55 0x7640280cd03ee 0x7cc355854b04f1 0x1b7400d8805003a))) (q (q (w 0x14ec202869500ea 0x3c00180190ad2 0x1a5c50b400f800a 0x15a400781dd0eba) (w 0xe0018019000a 0xe00180a71431 0x258a002c6030281 0x17fc007c003091a)) (q (w 0x11e0628d208037 0x132c12382570831 0x10bc02386610986 0x3145b883cd1ace) (w 0x2cc400d89fb1266 0xfc45f8171138a 0x258c4cb89af05ea 0x3e0078003142a))))) (q (q (q (q (w 0x6e30b8b6f13d5 0x17740268bd50255 0x185c5c680e30036 0xe340018a15145a) (w 0x169c010401b8032 0xfc45f801b13f6 0x1a440018997135e 0x32c32888a48037)) (q (w 0x16b466d87511992 0x285445f85b70c2e 0x7a418b815f020a 0x6c4be837f007e) (w 0xc4cb89af05ea 0x21d434e82d28043 0x57c01089fb16da 0x42c0f4837f062e))) (q (q (w 0x22fc3b9801b12fa 0x265c4d782f5007e 0x6e0828003145a 0x232409640218bfe) (w 0x752023c7d90ea2 0x16656f8d670cbe 0x1f8c6dc82730f41 0x1c9a045c21d0592)) (q (w 0x32aa046c147022e 0x6e41d98bbb01c6 0x1640088b3b0172 0x1b0c07f816d0fb6) (w 0x117c045808d0d5e 0x95c4648a1f0cfe 0x11c4f5804d048e 0xe340b889c51952)))) (q (q (q (w 0x285445f801908d6 0x265c4d782f5007e 0x6c0828691145a 0xc007802113f6) (w 0x18dc06380788037 0xdfc5a183170d3a 0x6c4be810b03d2 0x3c082802113f6)) (q (w 0xbd401f88bf0ee6 0xc5168997135e 0x6e0188a26801f 0x6c4fd837b01bd) (w 0x26bc01f800f144e 0x9540018997117e 0xac4b1400f8006 0x3a010c9af0037))) (q (q (w 0x26bc50a801b016e 0x19046a4401b8006 0xe04001801b13f6 0x23ba018c00f0032) (w 0x641c084051d56 0x17fa018c00f0062 0xe4010401b8036 0x285400c8b6d13d6)) (q (w 0xc00d89fb001e 0x9140ad87da8043 0x154c2e1864d0d82 0x1465289c505fa) (w 0x27ac782881f0b22 0x22fc00c846b19a6 0x25f41ac8a2d142a 0x6c4fd89af0062))))))) (q (q (q (q (q (q (w 0x2dfa023c0210006 0x184454e81e71216 0x187c58c8cab0782 0x3b453588c90186) (w 0x91c12b82fd1a16 0x285445f8005138a 0xc44be8359145a 0x8400d89fb135e)) (q (w 0x11c01c896309e6 0x160018019001e 0x30c20c83010d05 0x27ec45f824704ae) (w 0x1db402584c303c2 0x145138ef70d2e 0x64023803912c6 0xd64516800f142a))) (q (q (w 0x27ec4d7803112fa 0xc50f80030036 0x1d64001c00304aa 0x14c28488d4800b) (w 0xc00c8f4f000a 0x1f6c1e689ba801f 0x3224678804115f6 0x27c443a807b134a)) (q (w 0x11ac12380530a12 0x6461987f50f0e 0xc50588ab007e 0xc3ad800f000a) (w 0x2a543d18802800b 0xe041f6400f8032 0x1ba00dc019000a 0x2a541c0801b043e)))) (q (q (q (w 0x64001800504de 0x1d6424787f48037 0x143d1800f06e2 0x2932007c0190006) (w 0x12ec3ee811b0c2e 0xe842f389f10b76 0x13c0b9853b0eb2 0x5bc0978787048e)) (q (w 0x9bc3fa800f0bd6 0x6c00c80030f4e 0x2cd44274003800a 0x1bec367847a801f) (w 0x23ba00dc0190f5e 0xf9a010c9150db6 0x1bf408f803182e2 0x1a0400188cd109e))) (q (q (w 0x11e00188710eb2 0xe2c02383131145 0xfd424440478006 0xc00c8b8f0dd6) (w 0x1a342d280310097 0x1a04438838b119a 0x17fa018c7590006 0x16634480ed1a36)) (q (w 0x15dc14786710a29 0x177406b86dd00de 0x1641c6804d0c0e 0x643ac86810062) (w 0x11c33f800310e2 0x23343e1884e8063 0xba400180311146 0x30a2018c75d0006))))) (q (q (q (q (w 0xc446b40478006 0x2a9c00c40318006 0x2c0a02cc031009b 0x641bc83f50882) (w 0x18647098d1080f3 0x6417787af0e8a 0x1ebc010408b8d9e 0x1ebc35640218032)) (q (w 0x534533408d8032 0x19e400c87af011a 0x23600c837905de 0x299c581841b1555) (w 0x2d444f0868515ae 0x842d68a0b13e2 0x641bc82ef0f5e 0x166018808d00b2))) (q (q (w 0x29e00c840518d1 0x2b5c08a8a670ce9 0x6417787af0d0a 0x2c60108030815f) (w 0x2e3c4dd80b502e1 0x1a443908a0b1d8e 0x6c00c8aa713e2 0xc400d89a50062)) (q (w 0x2bc138401b80b2 0x5bc5d38193159a 0x10141c08aa90ec6 0x2be00c82ef0f5e) (w 0x268c01887871102 0x2de506864f00b2 0x2ee4d38b8f1379 0x6c2d6862b1842)))) (q (q (q (w 0x16405780b10a12 0xc4202cc0310f0e 0xe2408083e1158a 0x30e3158c85199a) (w 0x2c42d6801b016d 0xe6c55380610186 0x6423580b100b2 0x4ec5e9401b8062)) (q (w 0x27ec4cb863d0896 0x2a9c478800b0116 0x16600c82ef0f5e 0x1e601880790125) (w 0x29c5f0868513d5 0x5bc4fd8449159a 0x1014110804d0ec6 0x16b402c87bd00f2))) (q (q (w 0x1d6c04680b10f5e 0xc400c82ef06f2 0x1a450f40598036 0x53c045c00b00f3) (w 0x164018801b0162 0x24e28480f8811b 0x16b400c808d00a6 0x6c02c80b10116)) (q (w 0x26c057401b8062 0xc402c801b0032 0xc600187828037 0x30c4da40598042) (w 0x6c00c846b0216 0x23600d8a450117 0x132405f839f0555 0x185c0f48b4d1232)))))) (q (q (q (q (q (w 0xc544fd897d081e 0x23445f8a15132e 0x16a4046c5ad0036 0xc4553800b00b2) (w 0x9a46bf409b8032 0x185c08589bd0b5a 0x29e00d801908d6 0x2be5068437191d)) (q (w 0x1d6c05780a702f5 0x44c02c809b0652 0x16600c80310f5e 0x10143d78dcb05d9) (w 0x15642f5409b8032 0x1ebc0d988cb1ae2 0x1641b8809b0032 0x272018c0190062))) (q (q (w 0x333427a80a30a3e 0x35241f08c7f0bda 0x1bc41c48aab0b4e 0x347202cc61b0f16) (w 0xda417a8f8f0ba2 0x1644c3896d133e 0x6c00c846b0ee6 0x27ca04dc03f0692)) (q (w 0x14390809b016a 0x18ac1cd807e8137 0x2c3168a15011a 0xaac506882b0ca2) (w 0x27bc0f483fd05ea 0x229c4b889a31316 0x14018803f0036 0xfd4292809a80ff)))) (q (q (q (w 0xc400c808b0736 0xb9a045c07f000a 0x13246a18cdb0736 0x1ec48c808d1246) (w 0x265c4fd82f5169a 0x185c04588bf135e 0x1fc2d68031007e 0x14c005809280f7)) (q (w 0xc400c85ad00f6 0x2a9c0028021000a 0x922002c019000a 0x84346868b0b4e) (w 0x1ee002803111ea 0x239c03fcc41109d 0x32cc3e3408b9146 0x6c03d808a811b))) (q (q (w 0x12a03dc0050d16 0x50446b404b8b4a 0xe2c476804b0c06 0x64340807b0caa) (w 0x233400d803110e2 0x1461480050d1a 0x14e02980188097 0x12c451804d00fd)) (q (w 0x14345801b11ce 0x2af404b8d1a809b 0x13945b386510ca6 0x195442785ff0b5a) (w 0x239c01f8019009a 0xc443882f50036 0x14340804b0d16 0x2a9c03f88e8809b))))) (q (q (q (q (w 0x1a2c025804d0f4e 0x6c00c800511ce 0x39442c81c8800b 0x2f044648ccd0de2) (w 0x269c4cf861b0b4e 0x1ebc056404b9346 0x26e2026c01911e2 0x1ee4f78a0d0676)) (q (w 0x2ec04c889500b1 0x1ec30d8aab171e 0x48c513404b8096 0x11ac02589af13f6) (w 0x13447880210e42 0x6401880050006 0x26641a180a88097 0x16644889a7133e))) (q (q (w 0x16403d810d0111 0x91c54a8acd1892 0x23c4026804b0f0e 0x1400180210032) (w 0x169c254404b8062 0x14010804d00b3 0x86025868d0062 0x121c2068119059d)) (q (w 0xc7c19285e5156e 0x101433181dd197e 0x84427838f0032 0xc443880050d02) (w 0x12c47a88a30306 0x1fd402980588043 0x1a3401888f50042 0x6b446640218096)))) (q (q (q (w 0x101461486810d1a 0x136002804b0032 0x32fc0f9801d1611 0x1df447786030706) (w 0x6402682a90346 0x23ec01080050036 0xe2c018804b1852 0x2a9c001401b8096)) (q (w 0x6a00ec01b0032 0x186c0078019154e 0x7445188cd0d02 0x645538046801f) (w 0x7400785fe803b 0xc4435400f8036 0xc340860f0dd6 0x7400c800f154e))) (q (q (w 0xc1c580050036 0xe00c801b154e 0x28cc4be8d1f144d 0x1844e440058006) (w 0xb7469c83db136a 0xdc1b48d1d12da 0x1dda007c00313f2 0x231c4b340198576)) (q (w 0xd2c472401b8a16 0x8658d89c8803b 0x92018c0031439 0x2f1c39c82f30bb6) (w 0x152012c82b1996 0x49a023c1431622 0x11fa025c75105ea 0x13347c4404d95aa)))))))) (q (q (q (q (q (q (q (w 0x16c17988450802 0x1562d785b100a7 0x101a02cc06106c9 0x20ac3a88ccb178e) (w 0xbbc1c6825080f7 0x30cc20b899680ff 0x11bc044c003132a 0x30cc4ca898b132e)) (q (w 0x1b34083408b8006 0x28cc7658a130f1e 0xbd43a7874d00f6 0x22c3908003156a) (w 0x25e0018ac68127 0x3ba049c46b0125 0x19204cc6511192 0x1b341a584af01d6))) (q (q (w 0xe2466487510436 0x3b2c3cf8de309ce 0x1960018a131466 0x24c3ea808b09e6) (w 0x29e37d81448137 0x2663a586530131 0x24c04d8ccb1672 0x1ea049c7590116)) (q (w 0x9203dc74d0e9e 0x1ec3ea80258132 0x26e01880999996 0x1c5c1e2808d0b75) (w 0xc2d38a251992 0x2363fa800b00f6 0x24e04580930135 0x378c1c486cd04f5)))) (q (q (q (w 0xc5098a331d96 0x1d343a782f51192 0x275c03284f30e42 0x24c04584f31176) (w 0x1ec01240658006 0x22c0328ccb156a 0x10c462e804a804b 0x943fa800b0b4e)) (q (w 0x81a012c0030116 0x14c003842105ea 0x89c22b87070cca 0xa8c11482d90092) (w 0x11ac030896d1f1e 0x1f441798b81136a 0xc1c413831d154a 0x2f1c6ad889f1996))) (q (q (w 0x8400189f9130e 0x1c84007800b13f6 0x944fc898709e6 0x2244c540258006) (w 0x940dd85fb08d6 0x9401f875d0062 0x1845c089b48097 0x12c4c389f906ca)) (q (w 0x9600180250bf6 0xf8c697875d12fd 0x12fc0af8307131a 0x1b243bc874f0b86) (w 0x13245a88ccd0d96 0x262c4cb89850eea 0xc6198995111a 0x22ec76582c48097))))) (q (q (q (q (w 0xc5098a3317b6 0xc3ae89ad00a7 0x94025809900cb 0x1ee012804b0136) (w 0x169c3ac808d0475 0x12c03d87f50016 0x1d7465c404b804a 0x960258025007e)) (q (w 0xa8c025c1fb0ab5 0x26d4030896d1f1e 0x356c18388691702 0x261c6658bc7113e) (w 0x27ec010800313f2 0x1c8400786910016 0x944c389f913de 0x1642fd400f8006))) (q (q (w 0x27e45c089b5001e 0x3e0018025130e 0xc17a8b1d0ebd 0xf2010c75d10e2) (w 0x342a012c75d00fe 0x84345403d8716 0x3e007868d11ae 0x864ca8ae11321)) (q (w 0xc202cc099012d 0xc5dc407b9aa6 0xc010407f93ea 0x8402980588043) (w 0x214c4434059801e 0x338c21f83cd0ffa 0x1f4c3b084c316fe 0x21d416b8cb30b76)))) (q (q (q (w 0x169c6a483c5006a 0x1fd402c40359056 0x28ac45d8021006a 0xd6001800f1426) (w 0x8401a834f012d 0x2640104035801e 0xa3401a800f00b3 0x27e40078bf2806b)) (q (w 0x287401ac003006a 0x105c02f40898006 0x22e00183611416 0x33244558ccb0fa5) (w 0x16404587f50b4e 0x3c01a80210112 0x762010c03513e2 0xc010875f001e))) (q (q (w 0x1b1c157823c801f 0x16b46428d7f0696 0x1bfc30d8b9a8043 0x1b243bc810b1316) (w 0x11ac4cb888d132a 0xc4ca87750006 0xd63ae899702fe 0x16621981890549)) (q (w 0x1bec0a289810a12 0x265435780370d6a 0x1dd4001899112fe 0x1d744cb8089932a) (w 0x1022045c003006a 0x34bc284808d8c02 0x1b24179866b0dea 0x3c35780370d6a)))))) (q (q (q (q (q (w 0x2b2444b87750dca 0x1b64049cd070f1a 0x264401a808b1306 0x25fc4cb888d132a) (w 0x265457080030eba 0x57437f40358006 0x186c3bc8b8f0c92 0x1b2447085851316)) (q (w 0x22344ca86af006e 0x19e43ae897f132e 0xc01a82ef08d6 0xc3ba8994806b) (w 0x26443ae8215006a 0x2260018088806b 0x25fc44680931329 0x1b6400189831322))) (q (q (w 0x1d744cb80350112 0xd6001899515c2 0x43298c071091 0xb641138207000e) (w 0x1a8a003c1e90546 0x186c35b8545153e 0x8d40858a1300c6 0x11ac43989ad05ea)) (q (w 0x1a8a044c0030046 0x7fc1f185b30c5e 0x7a40038227046a 0x205c40c83070d6a) (w 0xcf441482d9063a 0x22e3658bc70d92 0x8d41f184bf12e1 0x6c183808b12ce)))) (q (q (q (w 0x22436586c9178e 0x16dc235875d0046 0x97200dc035001e 0x1dac17980e50dd2) (w 0x22600186311176 0x129c215862f0139 0xbe404384790bde 0x2940ab815b0e9e)) (q (w 0x196c5ae83170cca 0x18c445d808907b2 0x28c21f40878006 0x19440c285f10ffa) (w 0x19946ce874b0ca6 0x15e02b85450a7e 0x36ac044c75d0fdd 0x15c043800313ae))) (q (q (w 0x21cc4eb81970736 0x6c01a88bb12f6 0x142c04540578006 0x20a440c896b000e) (w 0x2f1c18e8817067a 0x8c58d86cb0d92 0x3c2db801b00ae 0x8d43514007806a)) (q (w 0x284c30d875d135a 0xa6c3a5864f0006 0x1dd40018007006a 0x16cc0c24007800e) (w 0x114047800106fe 0xc7409a81e91a9e 0x332c5e383850ffe 0x1c1c03840019ab6))))) (q (q (q (q (w 0x40248457142a 0x7a42db846b0452 0x1f3c19e882905e6 0x332c45f8bc7060e) (w 0x1abc35285191ab6 0x347c5138a2d0df6 0x60018a3312fa 0x28cc0008b1b13b1)) (q (w 0x1c51987750006 0x60018035001e 0x35840748c8f0041 0x284c555861b0b5a) (w 0x26b401a850b05ea 0x3212003c0030eba 0x8f200dc0030112 0x35fc468834b0712))) (q (q (w 0x2c7c011c5ad0c56 0x126357826c808b 0x274a003c045000d 0x384c35240459636) (w 0x1c60018eda80af 0x28b4043c069006e 0xc00080071466 0x1d3c17a81ee8003)) (q (w 0x289435b86f100c6 0x22ec23586af028a 0x1e00186e51386 0x193c1a588d10479) (w 0x1e3c003829b0e96 0x21cc765878b0712 0xc0858001006a 0xcf4437804a800f)))) (q (q (q (w 0x2a8c5cd83890097 0x1bec0a289b91e96 0x1abc01b86b50d92 0xd400387751996) (w 0x12a003c10b0002 0x332c6ad8bc70546 0x25dc50781e91a3e 0xd40038a2b1166)) (q (w 0x29c01b40078006 0x168c5ce404b8d5e 0xc4d689610262 0x78c2d8809c80c7) (w 0x289433187510d26 0x22600188bb18ba 0x29c045c6011621 0x27a41ae80890127))) (q (q (w 0x1b940248063004a 0x270c5cc850b0f16 0x284c0078ecb171e 0x26b417a82ef0cf2) (w 0x28ac00180350eba 0x1260018001000e 0x1eec561802500cd 0x3d2c28489990b3e)) (q (w 0x17840b688e11372 0x19e435780370096 0x2e043ba875d05de 0x1d7415889a8804b) (w 0x2e6c6658d5b0f1e 0x9450788b3107a 0x1c00080350092 0x3b2c3ae8754800f))))))) (q (q (q (q (q (q (w 0xbc2012c003000e 0x1a9c0e887410566 0x384c58288b48093 0x1a9c35280490cee) (w 0x12635780370df6 0x11451540638eea 0x19e3da8048808b 0x232044cf4b04e9)) (q (w 0x224218808b0df6 0x15c39f40899702 0x3c044802480af 0x960038001006a) (w 0x112044c16d0645 0xc0038035004a 0x28fc0258066800f 0x2f1c6ad831d102e))) (q (q (w 0x25f462681e91996 0x401a800f0b6e 0x1c45f8a2d1466 0x28cc27980870006) (w 0x960018007145a 0xc5c1ed809313b1 0x356c6a7831d011e 0x28b44be800503d2)) (q (w 0xc5198ccb117e 0x7f40558dce800b 0x7740f1813f0802 0x276417a875105e6) (w 0x193c0098b45097a 0x289c5ec822f135e 0x1433c80690eba 0x2e046658bc7138a)))) (q (q (q (w 0x28b445f802513d6 0x3c00080071466 0x172000c003006a 0x3c7427980058c36) (w 0xc0008a130c36 0x1f82003c00115c2 0xa9c2b3872f0316 0x347778b3517ea)) (q (w 0xc3908a251d4e 0x304c19b8144801b 0x106c372875d0fde 0x284c7658ac30f16) (w 0x1c000800d0006 0x4017800115c2 0x242000c7590006 0x7ec2c440078696))) (q (q (w 0x21bc1c48055168a 0x78c18b874b067a 0x332c6ad82f30f7e 0xe24003874f1736) (w 0x3b1c5cd8d5b1996 0x542009c8ab1416 0x18540a840258a5e 0x26340098a1e805f)) (q (w 0x3c2db8721143a 0x466180030002 0x2c21840138006 0x28745708a19006b) (w 0x600180010026 0x4e2fe804708b9 0x270a022c6cb0cb1 0xc4bd40558006))))) (q (q (q (q (w 0x19e001861280bb 0x28ca043c00313d1 0xc509408d8006 0x2460018a2a811f) (w 0x2582049c00313f1 0xc4eb40978006 0x26e001875e8133 0x1ed204ec0031359)) (q (w 0xc3d940a38006 0x2a60018a24814f 0x2a42055c0031175 0xc60940ad8006) (w 0x2c60018ecc815f 0x3a9a05ac0031df5 0xc76540b78006 0xce0018032817f))) (q (q (w 0x1fba061c0030425 0xc15e40c58006 0x32e0018e3e818f 0x80200fc003003d) (w 0xc02f40cd8006 0x35e001886680bf 0x116a04ac0030129 0x16b40ba40038006)) (q (w 0x1abc0c1804b0df6 0x1bac04d87750136 0x41c588d71222 0xc1c041881c81bb) (w 0x332c5798d5b178e 0x1a04466809b109e 0x1a2c06e88d70716 0x384c1d640838002)))) (q (q (q (w 0x1bec38886a500ae 0x20c000823880af 0x2c0c180028107 0x26c0ec80010106) (w 0x1a4401140038002 0x3bcc39940838e42 0x18042fe806e81bb 0x26d420b805481bf)) (q (w 0x544297892081c3 0x73427e40e5808e 0x333425f8cd7047a 0x186c0e9878b0712) (w 0x3a61088eb881cf 0x1ca075c0c51909 0x8400940738d0a 0x1c845c089bb13c2))) (q (q (w 0x1ef447b40138d22 0x287c0188013006e 0x4c03989588027 0xd9c2fd803f001e) (w 0x235c4c6800306ca 0x3c0798002801f 0xeaa007c003051a 0x11ac50580310c42)) (q (w 0x1d6c007805f020a 0x3c01f8000801f 0x3c2cb8000801f 0x314c57d400f931a) (w 0x31e2009cae3171a 0x1b143f440738c6a 0x3ba079ce6301df 0x105c4cf40ef9a82)))))) (q (q (q (q (q (w 0x3c146800081eb 0x1de1c98076801f 0x3de4ae82191351 0x2922007c00f11ad) (w 0x1d7400740f987e2 0x2007c003007e 0x1d7446b800f0bf6 0xc24000c003007e)) (q (w 0x1de41f28d488007 0x21410b400f8006 0x70c07185fd068a 0x28643df85d91622) (w 0x106c07780070ada 0x2b0c1c482f318ee 0x3b1c3dd890d1ab6 0x33bc60688ab1416))) (q (q (w 0xdc46df8a1700e6 0x36fc01140078002 0x445583710e02 0x105c5054007800e) (w 0x26ec50f800713e2 0x2fc4018868708d6 0xc41d40078062 0x38e4d18891007f)) (q (w 0x1fd43ad82eb1349 0x1c0058a171376 0x3fe54d847e800f 0x27d2003c0071aa5) (w 0xc2080c8b308fe 0x41e3ae8007800e 0x1b9426f82c70b9d 0x26643c58b55173a)))) (q (q (q (w 0x42e4e2894d1e96 0x258c4ab8af91295 0x4241158966821b 0x2ec2ec82d90542) (w 0x2b442b68815104e 0xe243a483070de2 0x33bc0818d5b121a 0x13cc4d789a30686)) (q (w 0x42c086846b0e42 0x1d7401c88850cee 0xbca05dc001000e 0x175c3df874b0396) (w 0x246c6ad84df03fe 0x7f437d80690ce6 0x3574218890d1aaa 0x42c08680bb01da))) (q (q (w 0x19dc3ae8039110a 0x268a05dc001000e 0x40e6ae80f581ea 0x26bc4fd82470da9) (w 0x3d44d741038206 0x42c081810c81eb 0x11ac05d875d0072 0x2ee00080070cee)) (q (w 0x8c4024c0491b59 0x2762081c0071582 0x28c00381030092 0x3054118404982c6) (w 0x1d0403482c91582 0x1c1da86fb0092 0x1abc0b180fd0146 0x2ec08380498eea))))) (q (q (q (q (w 0x2ee01a80070cee 0x54a021c0431459 0x41c05d805f15c2 0x3f60fa80d08177) (w 0xfc4dc8701141d 0x1c04423410380be 0x1c3ac80ba8213 0x42e0118a2c8177)) (q (w 0xa7202cc2fd00b1 0x43600086fb09fe 0x3cac06d83910101 0x17f4353827f100a) (w 0x434045810f8002 0x1bec14e408b8df6 0x44e5a080008223 0x24fc53c852b01a1))) (q (q (w 0x44c0288e9f1c1e 0x39b40888b110da6 0xe0433c82ef0bc2 0x14600080bb000e) (w 0x267a03eccd300f9 0x1f414f80591232 0x201473683250172 0x1a94353875d03ca)) (q (w 0x1bec39087f50d22 0x2ec003808b00a2 0x122028cb830002 0x1c3fa875d0cf2) (w 0x28c031404980a2 0x12400387f500fb 0x17f4042404980a2 0x153a089c00100a3)))) (q (q (q (w 0x44c08786e515c2 0x1c3ae87f50092 0x3d457c80a0821f 0x1d74087805f0066) (w 0x1fd4024846b000e 0x43e02c89a88143 0x282078c2fd01e1 0x12602483cb1706)) (q (w 0x864ef80211429 0x191c17e80410fb5 0x27144d786cb1712 0x185c5cd8d5b117e) (w 0x2ec01080e70eea 0x1c8423580490d22 0x8608380070eb2 0x106516810f137d))) (q (q (w 0x2b5402187010b89 0x28635f8d748087 0x1ddc1e18dcb0211 0x1c3400080a10d7e) (w 0x12434881070082 0x10600387590042 0x12434880430ff1 0x1d6405d80410042)) (q (w 0x20c0244021800e 0xf2c010800b1f32 0x2010c4310042 0xf942e14041810a) (w 0x3cb2021c0030ef2 0x229a024c41b0f1e 0x20e02f810303a6 0x72042c0f71459))))))))) (q (q (q (q (q (q (q (w 0x18c4079401d8b4a 0x39e05f878e8177 0x2e8a079c0530139 0x1d7404e80590c9e) (w 0x1540038721011a 0x3c404e40598042 0x23402a80ab020e 0x1d6401080590122)) (q (w 0xd6c4ab4007800e 0xd644d140219346 0x33bc183405592e2 0x2a2448681b1092a) (w 0x2024455811301c2 0x4141b7882d105e 0x874194846b000e 0xbc27e40598006))) (q (q (w 0x11ac001806702d2 0x342070cad5005f 0x125c5438c9703f2 0x14ac29784490642) (w 0x3460008e6d01c2 0x1b440f2846d1c5d 0x10c4068806b00da 0x1c1a380590226)) (q (w 0x282c50f800105de 0x1abc094801e80b3 0xf0c73688050eee 0x40038075067e) (w 0xc7c14a827881a3 0x4736802f0a56 0x24fc07d84d2805f 0x7945cf81290c7a)))) (q (q (q (w 0xbc035806d0da2 0x22ac00383470862 0xbe505805901a2 0x1ae4ac836d12e5) (w 0x287c02c8007005e 0x282c01f8a1e805f 0xdb444440599156 0xba036c1d3007e)) (q (w 0xbe715846b00b2 0x27c202cc78f143d 0xbc01840e1809a 0x1d4065833e805f) (w 0xbc5f840cb8002 0x3de5af807481e3 0x3c404680ad01cd 0xdac4e7402f805e))) (q (q (w 0xcc44ec40ad92b2 0xdb404b40f1884a 0x1d7401740fb80ba 0xfe01f89ee8207) (w 0x83444e410788fe 0xd6c04b41098002 0x16643a1410f813a 0xd6404e41158e0a)) (q (w 0xa84218411780ba 0x161c00041198002 0x145439b87148237 0x136c39b8516823b) (w 0x2aa408e84eb0d4e 0x24fc008806f036e 0x3a7c0748f35041e 0xbbc33c85e11cda))))) (q (q (q (q (w 0x3f418f40e98002 0x178408480011cda 0xc7a07ec2ef0cf2 0x3f427586730466) (w 0x19e42f08e6d01d2 0x43a074c00105de 0x3f600381030862 0x179c07e86fb01d1)) (q (w 0xd1c01c810f0232 0x40178103000e 0x45d88dca81d3 0x23405780e681fb) (w 0x39e0868430815f 0x10c43ba86af0221 0xbc08180e9015e 0x22c00f80fc81d3))) (q (q (w 0x7e235800700da 0xc2c08b8af901e9 0x15400f806d80aa 0x45c01784b308d6) (w 0x1c60580390616 0x3c400080e90206 0xc200fc0070206 0x282c455862109fa)) (q (w 0xc00f805f08d6 0xd6c071402f8eba 0x93441e408b83a6 0x2b542198b8f1592) (w 0x2bc02f803301ea 0x20c08940e3803e 0x38c057801f020a 0x142074c46b005e)))) (q (q (q (w 0x38c07480210116 0x17c2358007015e 0x86000802f003e 0x1b3403984731431) (w 0x27c456a8a1f0062 0x132435f8018805f 0x660018a190d8a 0xbe00f802f1375)) (q (w 0x282c4dd80d11c59 0x11ac010808300be 0x3cfa028c105003e 0xf4c07740738f36) (w 0x2a2403980a1086a 0x1d742598055121a 0x84003805f00a2 0x1d740184051803e))) (q (q (w 0x1c028811700ab 0x1d7403540518042 0x8400380511816 0x27c420b803080a3) (w 0x1d7402fc05f1416 0x7c019802100da 0x7e003846b00a2 0x3c43ae802f0196)) (q (w 0x2b2010c007003e 0x7c01082030eba 0xc401a8007800e 0x1e003875900f6) (w 0x1cea00fc7590061 0xc40268e8b008e 0xfbc03081050eba 0x8600080071ee6)))))) (q (q (q (q (q (w 0x106c3c7861501c9 0xfbc0238a531bb2 0x3fc017c001000e 0xce00380610862) (w 0x2ab422387a91e65 0x13600082ef07de 0x84026803301e5 0x3dcc082803b00c2)) (q (w 0xc7a010c001000e 0x10c407c8bbf03ee 0xe0c1f780390882 0xce00080070042) (w 0x13623f810713f5 0xbc0268a9b113d 0x414019846b0862 0x1c01081671ee6))) (q (q (w 0x15401c40338002 0x3a2c04e404d8002 0x1c1f7804700a6 0x375c06640518002) (w 0xfbc06b80510152 0x40438093000e 0xcc049804d0186 0x3dcc1c1802102ce)) (q (w 0x10a010c001000e 0x1c1cd86c90992 0xce3bc8775050a 0x41f785470179) (w 0x278439e80188087 0x3dcc030821d0086 0x401d8021000e 0x2b8408040198862)))) (q (q (q (w 0x3dcc0828019009b 0x660008021000e 0x2dc27080430061 0xec00c80c30042) (w 0x40038f7300c2 0x12641ea87188033 0x41c183ef0882 0x10e57089e48077)) (q (w 0x2f2019c8ab0065 0x11ac00380331706 0x1fc021804d0002 0x29c01d80390862) (w 0x640038f73020a 0x22ca019c0010042 0x6e400b40398142 0xf54193849701aa))) (q (q (w 0x2ab42238d4d100a 0x41c183ef0fea 0x29c01d80f2802f 0x5c0198f730126) (w 0x400380210032 0x4430a8024802f 0xeec20d84530f1e 0x1cec008c007008e)) (q (w 0x2946d3401996be 0x34a448c88c9063a 0x91c038873d0d96 0xc08288ab0032) (w 0x33c3ae890713e2 0x391200cc001002e 0x860008017019e 0x5440ce852b02c9))))) (q (q (q (q (w 0xeec56584670326 0x641c38b5f14b6 0x40038047002e 0xfe436881288033) (w 0x64012c26b0b42 0x10c40008007008e 0x1a8408d84088033 0x17f41fc40338a56)) (q (w 0x10e00080750077 0x11c3058b5f0021 0x1362188011800e 0x6400380431bb2) (w 0x1c01d8d028087 0xca01dc001070e 0x1e340a8819d0dca 0xeec20d8acb08ce))) (q (q (w 0x11c5af83bf14b6 0x11c0124033800e 0x1c01980258002 0x2c2029c43100a3) (w 0xec0298cd300f2 0x6600b80190086 0x23c02a80c51585 0x6401dc08d002e)) (q (w 0x4143ae80e08033 0x400c8017019e 0x41407f80208087 0x22fc23f89fa8043) (w 0x41406780430042 0x860008019002e 0x384021c0f70001 0x340a029c1050eba)))) (q (q (q (w 0x1ae000838716be 0x3fc357805713e1 0x1c036c7750862 0x1ac00b80a3020a) (w 0x3aa010c0210032 0x64010808d00aa 0x541fb4019802e 0x13440378f3103e6)) (q (w 0x17742e586010bfa 0x273200ac00101b2 0x14439d4021882e 0x64026806300e7) (w 0x18e00b804d8146 0x35fc3c4800516f9 0x5c02984f3190a 0x176c2dd400580c6))) (q (q (w 0x216c197865f03c2 0x225c02282f30f9e 0x27ec0388d070ef2 0x11650a8d5b117e) (w 0xa4c2f6855d099d 0x185c6838b490b5a 0x28546ad8045002a 0x22fc4be89d902f2)) (q (w 0x41400384f3000a 0x1600c80170e42 0x10c4037804707ed 0x36400086010bfa) (w 0x11200ac001000e 0x4144be89d902f2 0x1c8400a804d002e 0x27a00ac019002e))))))) (q (q (q (q (q (q (w 0xee40cc8241039e 0x1de41e18b25100a 0x5c02180a3000e 0x400c800504ce) (w 0x10c435780568033 0x28c00380190eea 0x540368005002e 0x41400380a3000a)) (q (w 0xd4002c03b002e 0x2002c005003e 0x7c400040158706 0xee1f780008033) (w 0x2021c3210001 0x294c0004045863e 0x14e06d8000809b 0x202bcae90001))) (q (q (w 0xfe400040639b22 0x1c600186fe80db 0x203ac3950001 0x2b6c00040799ee6) (w 0x20e1a9800080f7 0x2043c4ff0001 0x3b8400040818102 0x27e73c80008117)) (q (w 0x682050c8ff0001 0x2cc00040038006 0x29659280008147 0x2053c0c10001) (w 0x14fc1c24001817a 0x5643ff82850bda 0x4c3bc86170b5a 0x1c1cd877515c6)))) (q (q (q (w 0x2b60028d528027 0x2b543ba8013100d 0x1d740564013800a 0x1abc04480b4815f) (w 0x20146f281988113 0x1c443bc83c3014a 0x2bc03586af016a 0x1c00b8005015a)) (q (w 0x11bc010406b8eea 0x1ac002807f002e 0x5c3fa8009100e 0x4a002c775000a) (w 0x154002c00500d6 0x23405f8ad88013 0x2404e80990fea 0x232009c017000a))) (q (q (w 0x4c68a80310eb2 0x14004809d0132 0x1ec06f4005802e 0xdc50c8009800e) (w 0x5e5db80568027 0x1a44010c023143d 0x2862009c013006e 0x1afc01b80130016)) (q (w 0x151400740138eea 0x1de42dd8285004e 0x3e2d380070736 0x3a2c02686150091) (w 0x1401d804701ca 0x3c3ba4037800e 0x3c01b805e801f 0x1c009806108d6))))) (q (q (q (q (w 0x4450f40498862 0x1540198a1e80ab 0x1c3908021004a 0x2862012c0490d22) (w 0x234438e801d128a 0x1d1c0de8071050a 0x1c1cd87750ef2 0x27c439e85a51156)) (q (w 0x762188013004a 0x1da009c01313e1 0x215c3ff8185094e 0x1dd42a2805b070a) (w 0xf7c1ee80271a92 0xe6c00787790b76 0x4c012c5a7000e 0x10c400e87f50d22))) (q (q (w 0x1c64402808a8027 0x9e343801d8076 0x112019c013000e 0xeec40280750672) (w 0x17f4023806d077e 0x1263688082808b 0x4c01980210089 0x4e39080070d22)) (q (w 0x9444f803f13f5 0x4600880728043 0x13430a841b00b1 0x1c023803b01ca) (w 0xcc0088a1e8067 0x4401289f08023 0x10c46a986910026 0x463ba8ef1006a)))) (q (q (q (w 0x1dd4009c025175d 0x28c02980dc8067 0x3bcc0538dd50746 0x1c00886fb1706) (w 0xe8c00b83ba806b 0x1041778087022a 0x1c01d80050cf2 0xd601a8430802f)) (q (w 0x1c0308025006d 0xe8a01bc691006a 0x11c017804d041e 0x11ac00380210bce) (w 0x13c3488011006a 0x862188005006e 0xbe00380090089 0x1a44390802300d1))) (q (q (w 0x8e010802f0022 0x7dc040852900c5 0x1c3528dd50142 0xe6402480050732) (w 0x8400280230eba 0x1c00886fb1de6 0x1a43ae80508047 0x9406440358022)) (q (w 0x843ae8069006a 0x8e00880230d22 0x8c008802100f9 0x8644cd40218862) (w 0x8e00289d9129e 0x180403682e100dd 0xd635780010bfa 0xde00880070eea)))))) (q (q (q (q (q (w 0xfe0108ae10215 0xfa020c80b0175 0xde21880370d22 0x201fc75d0021) (w 0x10c400380459706 0x1c2358061001e 0x3382007c011006e 0x19a00cc019041a)) (q (w 0x6740f2852b0236 0xf0c0cd83bb02a2 0xdc04481490ef2 0x1c00880190042) (w 0x1044fd40198eea 0x943bb889707ba 0x6400980850046 0xdc3ae80390d22))) (q (q (w 0x3c00280110042 0x114008400f8862 0x5cc1a64013800e 0x1684132809f02a2) (w 0x1de41e181990336 0x1abc04487110292 0xfc1cc8011000e 0x3c00980050042)) (q (w 0xdc34880330eea 0x42007c4310042 0x34a007c00f0eb2 0x9c07286010bea) (w 0x1c01780090076 0x3c01840098016 0x4e10c809c8023 0x2400880198eba)))) (q (q (q (w 0x3c04b800b011a 0xa45ce4009800a 0x2fc3498b550712 0x25c5cc80ab011e) (w 0x2a4007808d000a 0x1743ae809d0fea 0x44004801701f6 0x31a004c00f000a)) (q (w 0x4400487f50eba 0x740034009801e 0x1d6400b808d0026 0x440078005012e) (w 0x1d7406240138012 0x4400d808c802f 0x1d6400780130012 0x2b9c19b40098022))) (q (q (w 0x244047800d0002 0xc43fa808d000e 0x25a000c00f0012 0x4400080050032) (w 0x443ac800f011a 0x63425286608003 0x1d3c2eb81a5006a 0x1e346428b990e9a)) (q (w 0xb407682ff0602 0x1c3ae809d018a 0x25c00080990156 0x440048091000a) (w 0x2fd2002c00f011a 0x23400280a9002e 0x3c00480910002 0x600887590022))))) (q (q (q (q (w 0x404980650021 0x6007801f001e 0x457940058136 0x2600088d6800f) (w 0x1fd2006cce910e1 0x22007c001031e 0x10cc41b40118eba 0x21c403c86eb0d02)) (q (w 0x3a009c0010022 0x44009800b11ea 0x411c800100f2 0x22007c0090eb2) (w 0x46407340138eb2 0x3200bc0050012 0x1a2400b88b70022 0x446686eb001e))) (q (q (w 0xd5c438400d800a 0x1a0400786890022 0x400688e70dd6 0x12c3ba8004801b) (w 0xac002800d0012 0x21c4466800f0d12 0x22da006c0010022 0x44438800d15e2)) (q (w 0x4c0008681119a 0x41f38870801b 0x3c01d8042801f 0x1a0400a89190172) (w 0x3434688cd0fea 0xf4344400f8002 0x1a340088871001e 0x10c2007c001001a)))) (q (q (w 0x3400788b7012a 0xa007c0050002 0x3c2d388cd0c36 0x1a04438800d0d1a) (w 0x1c00881830016 0x1dd42358001000a 0x34543404003800a 0x22dc0088871001e)) (q (w 0x243ac80010006 0xc000884e8007 0x457080048003 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h43 h44 h50 h51 h52 h58 h59 h61 h64 h110 h112 h114 h123 h125 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460678 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z903,Z4135,Z903,Z903⟩,Z1518,(R u110 Z2362 110)⟩,⟨⟨(R u71 Z308 71),Z3901,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1074 6),Z1616,Z2690⟩,⟨⟨(R Z524 u107 107),Z3976,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u57 Z1232 57),Z1833,Z2836⟩,⟨⟨(R u7 Z697 7),Z4049,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1412,(R u71 Z2004 71),(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3524,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z963,Z4158,Z963,Z963⟩,Z1537,(R u43 Z2388 43)⟩,⟨⟨(R u1 Z370 1),Z3918,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),Z1639,Z2736⟩,⟨⟨Z567,Z3992,Z567,Z567⟩,(R (R Z1318 u89 89) u122 122),(R Z1874 u5 5),Z2859⟩,⟨⟨(R u71 Z732 71),Z4068,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1434,(R Z2061 u112 112),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z990,Z1561,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z433,Z3938,Z433,Z433⟩,(R u71 Z1153 71),(R u50 Z1699 50),(R u50 Z2765 50)⟩,⟨⟨Z613,Z4012,Z613,Z613⟩,(R u123 Z1367 123),(R u6 Z1918 6),Z2907⟩,⟨⟨(R Z791 u112 112),Z4087,(R Z791 u112 112),(R Z791 u112 112)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2142 u46 46) u58 58) u170 170),Z3321⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3756,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1035,Z1582,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z473,Z3956,Z473,Z473⟩,Z1193,(R u43 Z1748 43),(R Z2804 u114 114)⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z4030,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,Z1388,(R u7 Z1967 7),Z3052⟩,⟨⟨(R u50 Z849 50),(R Z4107 u51 51),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1499,Z2269,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3473,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z4139,Z925,Z925⟩,Z1523,(R u110 Z2374 110)⟩,⟨⟨(R u71 Z312 71),Z3905,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),Z1621,(R Z2694 u114 114)⟩,⟨⟨Z532,Z3980,Z532,Z532⟩,Z1269,Z1841,Z2840⟩,⟨⟨(R u7 Z704 7),Z4054,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,Z2016,Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3550,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4162,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1541,(R u43 Z2393 43)⟩,⟨⟨(R u1 Z382 1),(R Z3924 u112 112),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1126 7),(R u1 Z1649 1),(R Z2750 u125 125)⟩,⟨⟨Z577,Z3998,Z577,Z577⟩,Z1322,Z1884,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z749,Z4073,Z749,Z749⟩,Z1445,(R u57 Z2072 57),Z3299⟩⟩,⟨⟨⟨Z163,Z3644,Z163,Z163⟩,Z999,Z1565,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z442,Z3943,Z442,Z442⟩,Z1163,(R u50 Z1707 50),(R u50 Z2770 50)⟩,⟨⟨Z622,Z4016,Z622,Z622⟩,Z1376,(R u70 Z1938 70),Z2911⟩,⟨⟨(R u1 Z800 1),Z4091,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1484,(R u110 Z2161 110),Z3327⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3820,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1045,Z1586,(R u123 Z2625 123)⟩,⟨⟨Z480,Z3962,Z480,Z480⟩,Z1200,Z1773,Z2809⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4034,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1393,(R u7 Z1974 7),(R u123 Z3088 123)⟩,⟨⟨(R u50 Z860 50),Z4111,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1504,(R (R Z2274 u107 107) u112 112),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R Z4144 u112 112),Z931,Z931⟩,Z1529,(R (R u110 Z2379 110) u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3909,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1097 70),Z1628,Z2700⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3984,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1280,Z1848,Z2845⟩,⟨⟨(R u71 Z717 71),Z4059,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1420,Z2028,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z88,Z3598,Z88,Z88⟩,⟨Z979,Z4166,Z979,Z979⟩,Z1546,Z2398⟩,⟨⟨(R u65 Z396 65),Z3930,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1132 u151 151),(R u1 Z1659 1),(R u50 Z2754 50)⟩,⟨⟨Z581,(R Z4004 u51 51),Z581,Z581⟩,(R (R Z1346 u59 59) u155 155),Z1895,Z2892⟩,⟨⟨Z760,Z4077,Z760,Z760⟩,(R (R Z1453 u61 61) u157 157),(R u57 (R u43 Z2080 43) 57),Z3308⟩⟩,⟨⟨⟨Z189,Z3663,Z189,Z189⟩,Z1003,Z1571,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z453,Z3947,Z453,Z453⟩,Z1178,Z1721,Z2782⟩,⟨⟨(R Z631 u69 69),Z4020,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1380,(R u110 (R u70 Z1946 70) 110),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R u1 Z808 1),Z4097,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1488,(R u43 Z2188 43),Z3353⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3825,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1056 u69 69),Z1595,(R u123 Z2640 123)⟩,⟨⟨(R u43 Z490 43),(R Z3968 u51 51),(R u43 Z490 43),(R u43 Z490 43)⟩,Z1210,(R Z1798 u107 107),Z2820⟩,⟨⟨(R u70 Z676 70),(R Z4040 u112 112),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1402,(R u71 Z1988 71),(R Z3104 u122 122)⟩,⟨⟨Z873,(R Z4117 u51 51),Z873,Z873⟩,Z1509,(R (R (R Z2301 u46 46) u61 61) u173 173),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,(R Z4154 u51 51),Z949,Z949⟩,Z1533,Z2384⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3913,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1103 70),Z1635,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z560,Z3988,Z560,Z560⟩,(R (R Z1292 u58 58) u154 154),Z1852,Z2854⟩,⟨⟨(R u71 Z726 71),Z4063,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1426,Z2040,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3611,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z984,Z1552,Z2424⟩,⟨⟨Z421,Z3934,Z421,Z421⟩,(R u71 Z1146 71),(R (R Z1687 u105 105) u113 113),(R u50 Z2760 50)⟩,⟨⟨(R Z601 u5 5),Z4008,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u123 Z1355 123),Z1905,Z2902⟩,⟨⟨Z771,(R Z4082 u112 112),Z771,Z771⟩,(R (R Z1476 u89 89) u125 125),Z2126,Z3317⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3689,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1025 u5 5),Z1576,(R u50 Z2547 50)⟩,⟨⟨Z463,Z3951,Z463,Z463⟩,Z1187,(R Z1743 u114 114),Z2793⟩,⟨⟨(R u6 Z641 6),(R Z4026 u51 51),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1384,(R u110 (R u70 Z1951 70) 110),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u65 Z830 65),Z4101,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1493,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3376⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3896,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1067 6),(R (R Z1610 u64 64) u160 160),Z2680⟩,⟨⟨Z503,Z3972,Z503,Z503⟩,(R u57 Z1225 57),(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2832 u51 51)⟩,⟨⟨(R u7 Z688 7),Z4045,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1406,(R u71 Z1999 71),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R Z895 u114 114),Z4121,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1513,(R u110 Z2311 110),Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,Z4136,Z909,Z909⟩,Z1519,(R u110 Z2363 110)⟩,⟨⟨(R u71 Z309 71),Z3902,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1076 6),Z1617,Z2691⟩,⟨⟨(R Z526 u107 107),Z3977,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u57 Z1234 57),Z1836,Z2837⟩,⟨⟨(R u7 Z700 7),Z4050,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1413,Z2005,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3525,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z965,Z4159,Z965,Z965⟩,Z1538,(R u43 Z2389 43)⟩,⟨⟨(R u1 Z373 1),Z3921,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),Z1640,Z2742⟩,⟨⟨Z569,Z3993,Z569,Z569⟩,(R (R Z1319 u89 89) u122 122),(R Z1875 u5 5),Z2862⟩,⟨⟨Z735,(R Z4069 u112 112),Z735,Z735⟩,Z1439,(R Z2063 u112 112),Z3291⟩⟩,⟨⟨⟨Z141,Z3639,Z141,Z141⟩,Z992,Z1562,Z2444⟩,⟨⟨Z434,Z3940,Z434,Z434⟩,(R u71 Z1155 71),(R u50 Z1701 50),(R u50 Z2766 50)⟩,⟨⟨Z616,Z4013,Z616,Z616⟩,(R u123 Z1368 123),(R u6 Z1921 6),Z2908⟩,⟨⟨Z792,Z4088,Z792,Z792⟩,Z1481,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3322⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3813,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1037,Z1583,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z474,Z3957,Z474,Z474⟩,Z1194,(R u43 Z1751 43),(R Z2805 u114 114)⟩,⟨⟨(R u70 Z661 70),Z4031,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,(R u7 Z1968 7),(R u123 Z3083 123)⟩,⟨⟨(R u50 Z854 50),Z4108,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1500,(R (R Z2270 u107 107) u112 112),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R (R Z4141 u51 51) u112 112),Z926,Z926⟩,Z1525,(R (R u110 Z2376 110) u112 112)⟩,⟨⟨(R u71 Z313 71),Z3906,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1091 70),Z1622,(R Z2695 u114 114)⟩,⟨⟨Z538,Z3981,Z538,Z538⟩,Z1274,Z1843,Z2841⟩,⟨⟨(R u7 Z706 7),(R Z4055 u112 112),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,Z2019,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3559,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4163,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1543,(R u43 Z2394 43)⟩,⟨⟨(R u1 Z383 1),(R Z3927 u51 51),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),(R u1 Z1650 1),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z578,(R Z3999 u112 112),Z578,Z578⟩,Z1334,Z1886,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z752,Z4074,Z752,Z752⟩,(R Z1449 u157 157),(R u57 Z2074 57),Z3301⟩⟩,⟨⟨⟨Z164,Z3645,Z164,Z164⟩,Z1000,Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z443,Z3944,Z443,Z443⟩,Z1168,(R u50 Z1710 50),(R u50 Z2771 50)⟩,⟨⟨Z625,Z4017,Z625,Z625⟩,Z1377,(R u110 (R u70 Z1940 70) 110),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z802 1),Z4093,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1485,(R (R Z2167 u105 105) u122 122),Z3328⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3821,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1048,Z1587,(R u123 Z2628 123)⟩,⟨⟨(R u43 Z481 43),(R Z3963 u112 112),(R u43 Z481 43),(R u43 Z481 43)⟩,Z1202,Z1775,Z2810⟩,⟨⟨(R u70 Z670 70),Z4035,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1394,(R u7 Z1976 7),Z3096⟩,⟨⟨(R u50 Z863 50),Z4112,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1505,Z2276,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,(R Z4145 u112 112),Z933,Z933⟩,Z1530,(R (R u110 Z2381 110) u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3910,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1099 70),Z1629,Z2703⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3985,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1281,Z1849,Z2846⟩,⟨⟨(R u71 Z720 71),Z4060,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,Z2033,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3602,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z4167,Z980,Z980⟩,Z1547,(R u43 Z2399 43)⟩,⟨⟨(R u65 Z399 65),Z3931,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u65 Z1670 65),Z2757⟩,⟨⟨Z590,Z4005,Z590,Z590⟩,(R (R Z1347 u59 59) u155 155),(R Z1900 u69 69),Z2896⟩,⟨⟨Z761,Z4078,Z761,Z761⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2081 57),(R Z3311 u112 112)⟩⟩,⟨⟨⟨Z190,Z3665,Z190,Z190⟩,Z1004,Z1572,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z457,Z3948,Z457,Z457⟩,Z1181,Z1724,Z2783⟩,⟨⟨Z633,Z4021,Z633,Z633⟩,Z1381,(R u70 Z1947 70),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u1 Z811 1),Z4098,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3372⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3854,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1057,Z1599,(R Z2643 u113 113)⟩,⟨⟨(R u43 Z493 43),Z3969,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1212,Z1799,Z2821⟩,⟨⟨(R u110 (R u70 Z677 70) 110),(R Z4042 u51 51),(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1403,(R u71 Z1991 71),Z3158⟩,⟨⟨Z876,Z4118,Z876,Z876⟩,Z1510,(R (R Z2302 u61 61) u173 173),Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,(R Z4155 u51 51),Z950,Z950⟩,Z1534,Z2385⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3914,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1105,Z1636,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z561,Z3989,Z561,Z561⟩,(R (R Z1293 u58 58) u154 154),Z1860,Z2855⟩,⟨⟨(R u71 Z727 71),Z4064,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,Z2043,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z985,Z1553,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z424,Z3935,Z424,Z424⟩,(R u71 Z1148 71),Z1693,Z2761⟩,⟨⟨(R Z602 u5 5),Z4009,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u123 Z1357 123),(R u6 Z1909 6),Z2903⟩,⟨⟨Z777,(R Z4084 u51 51),Z777,Z777⟩,(R (R Z1477 u89 89) u125 125),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3318⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3690,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1027 u5 5),Z1578,(R u50 Z2548 50)⟩,⟨⟨Z466,Z3952,Z466,Z466⟩,Z1189,(R Z1744 u114 114),Z2794⟩,⟨⟨(R u6 Z644 6),Z4027,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1385,Z1958,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4102,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1494,Z2263,Z3378⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3897,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1069 6),(R (R Z1612 u64 64) u160 160),Z2681⟩,⟨⟨Z506,Z3973,Z506,Z506⟩,(R u57 Z1226 57),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2833⟩,⟨⟨(R u7 Z691 7),Z4046,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1407,(R u71 Z2000 71),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨(R Z896 u114 114),Z4122,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1514,(R (R Z2328 u105 105) u125 125),Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3471,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z921 u51 51),Z4137,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1520,(R u110 Z2365 110)⟩,⟨⟨(R u71 Z310 71),Z3903,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1077 6),Z1618,Z2692⟩,⟨⟨Z527,Z3978,Z527,Z527⟩,(R u57 Z1235 57),Z1837,Z2838⟩,⟨⟨(R u7 Z701 7),Z4051,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1414,Z2011,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3545,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z972 u148 148),Z4160,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1539,Z2390⟩,⟨⟨(R u1 Z376 1),Z3922,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),(R u1 Z1644 1),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z574,Z3994,Z574,Z574⟩,(R (R Z1320 u89 89) u122 122),Z1879,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z739,(R Z4071 u51 51),Z739,Z739⟩,Z1440,(R u57 (R u43 Z2067 43) 57),Z3292⟩⟩,⟨⟨⟨Z161,Z3641,Z161,Z161⟩,Z997,Z1563,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z437,Z3941,Z437,Z437⟩,(R u71 Z1156 71),Z1704,Z2767⟩,⟨⟨Z618,Z4014,Z618,Z618⟩,(R Z1369 u89 89),(R u6 Z1924 6),Z2909⟩,⟨⟨(R u1 Z795 1),Z4089,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1482,(R u110 Z2154 110),Z3323⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3817,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1039,Z1584,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z477,Z3958,Z477,Z477⟩,Z1196,(R u43 Z1757 43),Z2806⟩,⟨⟨(R u70 Z664 70),Z4032,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R u7 Z1971 7),(R u123 Z3085 123)⟩,⟨⟨Z856,Z4109,Z856,Z856⟩,Z1502,(R (R Z2271 u107 107) u112 112),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R Z4142 u112 112),Z928,Z928⟩,Z1526,(R (R u110 Z2377 110) u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3907,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1093 70),Z1623,(R Z2697 u114 114)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3982,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1275,Z1846,Z2843⟩,⟨⟨(R Z709 u143 143),(R Z4057 u51 51),(R Z709 u143 143),(R Z709 u143 143)⟩,Z1418,Z2022,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3582,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4164,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1544,(R u43 Z2395 43)⟩,⟨⟨(R u1 Z385 1),(R Z3928 u51 51),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1129 7),(R u1 Z1653 1),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z579,(R Z4000 u112 112),Z579,Z579⟩,(R (R Z1344 u59 59) u155 155),Z1890,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z755,Z4075,Z755,Z755⟩,(R (R Z1450 u61 61) u157 157),(R u57 (R u43 Z2076 43) 57),Z3303⟩⟩,⟨⟨⟨Z187,Z3651,Z187,Z187⟩,Z1001,Z1569,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z450,Z3945,Z450,Z450⟩,Z1170,Z1715,Z2777⟩,⟨⟨(R Z627 u69 69),Z4018,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1378,(R u70 Z1941 70),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z804 1),(R Z4094 u112 112),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,(R u43 Z2183 43),Z3351⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3823,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1051 u69 69),Z1589,Z2630⟩,⟨⟨(R u43 Z484 43),(R Z3964 u112 112),(R u43 Z484 43),(R u43 Z484 43)⟩,Z1204,Z1778,Z2814⟩,⟨⟨(R u70 Z673 70),Z4037,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,(R u7 Z1977 7),Z3097⟩,⟨⟨Z866,Z4114,Z866,Z866⟩,Z1506,(R (R (R Z2297 u46 46) u61 61) u173 173),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,(R Z4146 u112 112),Z945,Z945⟩,Z1531,Z2382⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3911,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1100 70),Z1633,Z2706⟩,⟨⟨Z554,Z3986,Z554,Z554⟩,Z1286,Z1850,Z2847⟩,⟨⟨(R u71 Z721 71),Z4061,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1423,Z2034,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3603,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z981,Z1549,(R u43 Z2401 43)⟩,⟨⟨(R u65 Z405 65),Z3932,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),(R u65 Z1673 65),(R u50 Z2758 50)⟩,⟨⟨Z596,Z4006,Z596,Z596⟩,(R (R Z1348 u59 59) u155 155),(R Z1901 u69 69),Z2898⟩,⟨⟨Z763,Z4079,Z763,Z763⟩,Z1457,(R u57 Z2083 57),(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3668,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1019,Z1573,(R u57 Z2505 57)⟩,⟨⟨Z459,Z3949,Z459,Z459⟩,Z1184,Z1730,Z2787⟩,⟨⟨(R u6 Z635 6),Z4023,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1382,(R u110 (R u70 Z1949 70) 110),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u65 Z821 65),Z4099,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3373⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3866,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1060 6),Z1601,Z2678⟩,⟨⟨Z495,Z3970,Z495,Z495⟩,(R u57 Z1220 57),Z1800,(R Z2829 u51 51)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4043,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1404,(R u71 Z1993 71),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z882,Z4119,Z882,Z882⟩,Z1511,(R u110 Z2304 110),Z3422⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3519,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,(R Z4156 u51 51),Z951,Z951⟩,Z1535,Z2386⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3916,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1110,Z1637,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z565,Z3990,Z565,Z565⟩,(R (R Z1295 u58 58) u154 154),Z1866,Z2857⟩,⟨⟨(R u71 Z729 71),Z4065,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1430,Z2049,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3632,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z986,Z1555,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z425,Z3936,Z425,Z425⟩,(R u71 Z1150 71),(R u50 Z1696 50),Z2762⟩,⟨⟨Z609,Z4010,Z609,Z609⟩,Z1365,(R u6 Z1912 6),Z2904⟩,⟨⟨(R Z787 u112 112),Z4085,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1478 u125 125),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3319⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3691,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1032,Z1579,(R u50 Z2551 50)⟩,⟨⟨Z469,Z3953,Z469,Z469⟩,Z1190,(R Z1745 u114 114),(R Z2802 u114 114)⟩,⟨⟨(R u6 Z647 6),Z4028,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1386,(R u7 Z1962 7),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z845,Z4104,Z845,Z845⟩,Z1496,Z2264,Z3380⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3898,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1071 6),(R (R Z1613 u64 64) u160 160),Z2682⟩,⟨⟨Z512,Z3974,Z512,Z512⟩,(R u57 Z1229 57),Z1828,Z2834⟩,⟨⟨(R u7 Z694 7),Z4047,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1408,(R u71 Z2002 71),(R u110 Z3198 110)⟩,⟨⟨Z898,(R Z4132 u112 112),Z898,Z898⟩,Z1516,(R u110 Z2360 110),Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z924 u51 51),Z4138,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1522,(R u110 Z2372 110)⟩,⟨⟨(R u71 Z311 71),Z3904,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),Z1620,Z2693⟩,⟨⟨Z528,Z3979,Z528,Z528⟩,Z1237,Z1839,Z2839⟩,⟨⟨(R u7 Z703 7),Z4052,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,Z2013,Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3546,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4161,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1540,Z2392⟩,⟨⟨(R u1 Z379 1),(R Z3923 u112 112),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),(R u1 Z1647 1),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z575,Z3997,Z575,Z575⟩,(R Z1321 u122 122),Z1881,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z746,Z4072,Z746,Z746⟩,Z1442,(R u57 Z2070 57),Z3294⟩⟩,⟨⟨⟨Z162,Z3642,Z162,Z162⟩,Z998,Z1564,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z440,Z3942,Z440,Z440⟩,Z1158,(R u50 Z1705 50),Z2768⟩,⟨⟨Z619,Z4015,Z619,Z619⟩,Z1375,(R u70 Z1935 70),Z2910⟩,⟨⟨(R u1 Z798 1),Z4090,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1483,(R u110 Z2156 110),Z3325⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3818,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1043,Z1585,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u43 Z478 43),Z3961,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1198,(R Z1769 u51 51),Z2808⟩,⟨⟨(R u70 Z667 70),Z4033,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,(R u7 Z1973 7),(R u123 Z3087 123)⟩,⟨⟨(R u50 Z858 50),Z4110,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1503,(R (R Z2272 u107 107) u112 112),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,(R Z4143 u112 112),Z929,Z929⟩,Z1528,(R (R u110 Z2378 110) u112 112)⟩,⟨⟨Z315,Z3908,Z315,Z315⟩,(R u70 Z1095 70),Z1627,(R Z2699 u114 114)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3983,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1277,Z1847,Z2844⟩,⟨⟨(R u71 Z714 71),Z4058,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,Z2025,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3586,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z4165,Z978,Z978⟩,Z1545,Z2396⟩,⟨⟨(R Z391 u137 137),Z3929,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1130 7),(R u1 Z1656 1),Z2753⟩,⟨⟨Z580,(R Z4003 u51 51),Z580,Z580⟩,(R (R Z1345 u59 59) u155 155),Z1892,Z2890⟩,⟨⟨Z758,Z4076,Z758,Z758⟩,(R (R Z1451 u61 61) u157 157),(R u57 (R u43 Z2078 43) 57),Z3305⟩⟩,⟨⟨⟨Z188,Z3661,Z188,Z188⟩,Z1002,Z1570,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z451,Z3946,Z451,Z451⟩,Z1172,Z1720,Z2781⟩,⟨⟨(R Z628 u69 69),Z4019,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1379,(R u70 Z1944 70),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z806 1),(R Z4096 u51 51),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,(R u43 Z2185 43),Z3352⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3824,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1053 u69 69),Z1590,(R u123 Z2638 123)⟩,⟨⟨(R u43 Z487 43),(R Z3967 u51 51),(R u43 Z487 43),(R u43 Z487 43)⟩,Z1207,(R Z1797 u107 107),Z2815⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4039,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1396,(R u7 Z1978 7),Z3098⟩,⟨⟨Z872,(R Z4115 u112 112),Z872,Z872⟩,Z1508,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,(R Z4153 u51 51),Z947,Z947⟩,Z1532,(R u43 Z2383 43)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3912,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1102 70),Z1634,Z2712⟩,⟨⟨Z557,Z3987,Z557,Z557⟩,(R (R Z1291 u58 58) u154 154),Z1851,Z2853⟩,⟨⟨(R u71 Z723 71),Z4062,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1425,Z2038,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3610,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z983,Z1550,Z2422⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3933,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1144 71),(R u65 Z1679 65),(R u50 Z2759 50)⟩,⟨⟨Z599,Z4007,Z599,Z599⟩,Z1354,(R Z1902 u69 69),Z2899⟩,⟨⟨Z768,Z4081,Z768,Z768⟩,Z1468,Z2117,(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3670,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1022,Z1575,(R u57 Z2506 57)⟩,⟨⟨Z460,Z3950,Z460,Z460⟩,Z1186,(R Z1742 u114 114),Z2788⟩,⟨⟨(R u6 Z638 6),(R Z4024 u112 112),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1383,(R u70 Z1950 70),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u65 Z824 65),Z4100,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3375⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3868,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1063 6),(R (R Z1609 u64 64) u160 160),Z2679⟩,⟨⟨Z501,Z3971,Z501,Z501⟩,(R u57 Z1223 57),Z1812,(R Z2831 u51 51)⟩,⟨⟨Z686,Z4044,Z686,Z686⟩,Z1405,(R u71 Z1994 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R Z894 u114 114),Z4120,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1512,(R u110 Z2306 110),Z3427⟩⟩⟩,⟨⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨Z952,(R Z4157 u51 51),Z952,Z952⟩,Z1536,(R u43 Z2387 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3917,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1113 7),Z1638,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z566,Z3991,Z566,Z566⟩,(R (R Z1317 u89 89) u122 122),Z1869,Z2858⟩,⟨⟨(R u71 Z730 71),Z4066,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1431,(R Z2059 u112 112),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z987,Z1560,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z431,Z3937,Z431,Z431⟩,(R u71 Z1152 71),Z1698,(R u50 Z2764 50)⟩,⟨⟨Z612,Z4011,Z612,Z612⟩,(R u123 Z1366 123),(R u6 Z1915 6),Z2906⟩,⟨⟨(R Z789 u112 112),Z4086,(R Z789 u112 112),(R Z789 u112 112)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3320⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3696,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1034,Z1581,(R u50 Z2560 50)⟩,⟨⟨Z472,Z3954,Z472,Z472⟩,Z1191,Z1746,Z2803⟩,⟨⟨(R u6 Z650 6),Z4029,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1387,(R u7 Z1965 7),(R u123 (R Z3050 u107 107) 123)⟩,⟨⟨Z847,(R Z4105 u112 112),Z847,Z847⟩,Z1497,Z2265,Z3382⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3900,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1073 6),Z1615,Z2683⟩,⟨⟨(R Z522 u107 107),Z3975,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u57 Z1231 57),Z1832,Z2835⟩,⟨⟨(R u7 Z695 7),Z4048,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1409,(R u71 Z2003 71),Z3199⟩,⟨⟨Z900,(R Z4134 u51 51),Z900,Z900⟩,Z1517,(R u110 Z2361 110),Z3446⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
