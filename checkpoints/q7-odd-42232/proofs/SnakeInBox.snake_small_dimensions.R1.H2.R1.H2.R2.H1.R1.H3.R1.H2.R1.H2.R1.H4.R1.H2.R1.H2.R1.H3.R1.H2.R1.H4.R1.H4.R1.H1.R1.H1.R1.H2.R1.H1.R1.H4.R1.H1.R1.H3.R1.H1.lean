import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2469668 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3441003) (lf 286725) (lf 286725)) (lf 128105521160329) (lf 97926090784102505085681668) (lf 68726792478765)) (node (node (lf 1695903) (lf 16912523388) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 7449731143) (lf 132507057856689)) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 991305) (lf 141303956250849)) (node (node (lf 123705863938201) (lf 119860995244116) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401697964) (lf 1153045214564843680) (lf 3178801))) (node (node (node (lf 172037) (lf 3473779) (lf 172037) (lf 172037)) (lf 129205167038635) (lf 1035937878814244998) (lf 1135039063399415980)) (node (node (lf 5570256915) (lf 14227767303) (lf 5570256915) (lf 5570256915)) (lf 132504104607913) (lf 62128917192777) (lf 679987)) (node (node (lf 120409073868947) (lf 126455112319016) (lf 120409073868947) (lf 120409073868947)) (lf 1116998273120764072) (lf 12765570287955624935450) (lf 3293443)) (node (node (lf 93469629776035) (lf 128657893703776) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117023) (lf 195719646969892) (lf 3391803))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (lf 11879686315) (lf 58829979639883) (lf 132507192090831)) (node (node (lf 117110136283283) (lf 2080775) (lf 117110136283283) (lf 117110136283283)) (lf 33538930286629) (lf 745555) (lf 208915598639164)) (node (node (lf 12684861589) (lf 138550545711156) (lf 12684861589) (lf 12684861589)) (lf 35738222026805) (lf 68725987057741) (lf 3326221)) (node (node (lf 810742502202318980) (lf 17047617648) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115691421881) (lf 136904835915977) (lf 3342661))) (node (node (node (lf 1417373) (lf 12885991488) (lf 1417373) (lf 1417373)) (lf 4228243499) (lf 5436448837) (lf 9372022478413690945710)) (node (node (lf 83573018345606) (lf 15033573472) (lf 83573018345606) (lf 83573018345606)) (lf 1396149973103722518) (lf 14295793812) (lf 1153061708313116862)) (node (node (lf 14966579355) (lf 123158187999296) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 140202699612367) (lf 3277089)) (node (lf 1035923583015338118) (lf 9445602264933595480224) (lf 13355929156955920744490) (lf 3318163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 117111747322053) (lf 68727060930637)) (node (node (lf 270353) (lf 1105937) (lf 270353) (lf 270353)) (lf 91880723694654925561987088) (lf 16040730831) (lf 141303419314385)) (node (node (lf 50031738740763) (lf 128653061865496) (lf 50031738740763) (lf 50031738740763)) (lf 66524279021593) (lf 6510256153) (lf 9482770506747171700960)) (node (node (lf 8264866511433774596240) (lf 131955623329876) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 811075) (lf 3375413))) (node (node (node (lf 1220741) (lf 3375481) (lf 1220741) (lf 1220741)) (lf 129205167022243) (lf 128106595147973) (lf 1957999)) (node (node (lf 10403111059) (lf 15033171975) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497287824) (lf 123709085573321) (lf 2089191)) (node (node (lf 6241361947) (lf 138549740404776) (lf 6241361947) (lf 6241361947)) (lf 94902964506261946789871642) (lf 14899962058) (lf 3449251)) (node (node (lf 3557072931) (lf 17047486560) (lf 3557072931) (lf 3557072931)) (lf 1144019871287689390) (lf 1612349146651181126) (lf 3277117))) (node (node (node (lf 110512261243017) (lf 1089543) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 120410416455883) (lf 132507192058031)) (node (node (lf 117110136348821) (lf 11274616849) (lf 117110136348821) (lf 117110136348821)) (lf 11363446580124630417428) (lf 6107586579) (lf 17181941948)) (node (node (lf 2214846487) (lf 116560715481146) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 105180088500219139439820828) (lf 3260687)) (node (lf 3154452519) (lf 106115691389089) (lf 136905372803241) (lf 3342667))) (node (node (node (lf 253969) (lf 14630469637) (lf 253969) (lf 253969)) (lf 11879702699) (lf 14027432139) (lf 1657386792662171728)) (node (node (lf 3825410069) (lf 16107315312) (lf 3825410069) (lf 3825410069)) (lf 3825639449) (lf 14295793812) (lf 141304359002305)) (node (node (lf 8191210140627843104918) (lf 136352327729216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 1144036915530023070) (lf 3326245)) (node (lf 10920724715757726105608) (lf 5033730115) (lf 130857723322570) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 954875284611965060) (lf 139104396091627)) (node (node (lf 1319057) (lf 11275395112) (lf 1319057) (lf 1319057)) (lf 106114751783085) (lf 14966972615) (lf 9445818464107210014928)) (node (node (lf 102815008792731) (lf 17046896664) (lf 102815008792731) (lf 102815008792731)) (lf 101716973658265) (lf 6510157849) (lf 9482770504547611443392)) (node (node (lf 2617548835) (lf 123159932829786) (lf 2617548835) (lf 2617548835)) (lf 4362592287) (lf 6913024035) (lf 3506485))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (lf 3288703019) (lf 1044949476249747652) (lf 62129856897103)) (node (node (lf 46732801122323) (lf 15704342535) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 132505178579145) (lf 17249018089)) (node (node (lf 4093878293) (lf 109963242962996) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 122060489179290) (lf 3178761)) (node (node (lf 88253503491431971867082756) (lf 138553901154406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1581121) (lf 16040927463) (lf 3375425))) (node (node (node (lf 237585) (lf 10201636888) (lf 237585) (lf 237585)) (lf 15906218149) (lf 129207314784459) (lf 131407411994831)) (node (node (lf 1237015) (lf 12885426193) (lf 1237015) (lf 1237015)) (lf 103366442524836) (lf 51132995625029) (lf 17249067231)) (node (node (lf 6375596059) (lf 128655343566906) (lf 6375596059) (lf 6375596059)) (lf 68723839311925) (lf 53332690034719) (lf 3195157)) (node (lf 6912598055) (lf 106115557171377) (lf 1117024664621465768) (lf 3359063))) (node (node (node (lf 9961593105864873607174) (lf 15435874309) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 15906513101) (lf 141303419363565)) (node (node (lf 101715094446217) (lf 16912621692) (lf 101715094446217) (lf 101715094446217)) (lf 8120705081) (lf 1540282755110715414) (lf 141304358904001)) (node (node (lf 53330676293661) (lf 119860189937736) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138605) (lf 12986944728738600452128) (lf 3375401)) (node (lf 128104447402149) (lf 13624729795) (lf 130857655943338) (lf 3359079)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 6912860231) (lf 139104127639725)) (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 1712209) (lf 9445818464106941382832)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 51133398278219) (lf 3195139)) (node (node (lf 6644129827) (lf 136354072559706) (lf 6644129827) (lf 6644129827)) (lf 106115691405487) (lf 6644342821) (lf 3424567))) (node (node (node (lf 1122439) (lf 3375485) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 1044949476249747592) (lf 13503521126143666798638)) (node (node (lf 83418980732527781374738436) (lf 16643981319) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840803) (lf 8855378520966094717072) (lf 2072701)) (node (node (lf 10537361557) (lf 126455917625396) (lf 10537361557) (lf 10537361557)) (lf 104466222637210) (lf 68725718605909) (lf 3195149)) (node (node (lf 99517413531813) (lf 138554169589866) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568176) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 368669) (lf 12080685108) (lf 368669) (lf 368669)) (lf 3288719403) (lf 129207314768067) (lf 9372026984762366017742)) (node (node (lf 2080563219) (lf 14227767313) (lf 2080563219) (lf 2080563219)) (lf 846777897163456660) (lf 6241820693) (lf 17114718431)) (node (node (lf 12819112095) (lf 17047175226) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 140202833862875) (lf 3244315)) (node (lf 127005338443943) (lf 106115288670369) (lf 1925227) (lf 3440987))) (node (node (node (lf 1302663) (lf 16107044869) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 5436465227) (lf 132507192074417)) (node (node (lf 828750302635278484) (lf 98966247473176) (lf 828750302635278484) (lf 828750302635278484)) (lf 35737953542185) (lf 696345) (lf 141304224751809)) (node (node (lf 106113677910169) (lf 131954818023496) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472861) (lf 140752589668560) (lf 3162411)) (node (lf 128104447402121) (lf 5704818755) (lf 62129722712109) (lf 3506535))))) (node (node (node (node (node (lf 286727) (lf 3457387) (lf 286727) (lf 286727)) (lf 6789194545579406164104) (lf 112713432342723) (lf 8389533805)) (node (node (lf 1695919) (lf 2080773) (lf 1695919) (lf 1695919)) (lf 62125695672361) (lf 14027448523) (lf 141303419347153)) (node (node (lf 32437673631771) (lf 119856968712216) (lf 32437673631771) (lf 32437673631771)) (lf 35737953443865) (lf 598041) (lf 141303956250817)) (node (node (lf 123708011454621) (lf 123159530176596) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401697948) (lf 140752589553824) (lf 3211569))) (node (node (node (lf 303109) (lf 3506547) (lf 303109) (lf 303109)) (lf 102816082649251) (lf 1035941177416278150) (lf 1080994218401956012)) (node (node (lf 82814444134824463330082835) (lf 14228185172) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7084346957107568115856) (lf 101553310987325458780586000) (lf 203416228479026)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116994424494424216) (lf 12765561280206010400794) (lf 3326211)) (node (node (lf 1351717) (lf 131956428636256) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 1603340847549022244) (lf 3440955))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (lf 11611234469) (lf 58829979607107) (lf 132507192090799)) (node (node (lf 99516339658901) (lf 2080903) (lf 99516339658901) (lf 99516339658901)) (lf 33538661720085) (lf 680003) (lf 1711436585126035516)) (node (node (lf 846764701413228692) (lf 17047126068) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723839311931) (lf 68725987057693) (lf 3162383)) (node (node (lf 1368103) (lf 138555109113976) (lf 1368103) (lf 1368103)) (lf 106115691421857) (lf 136904835915945) (lf 3162443))) (node (node (node (lf 1679517) (lf 13422862408) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 6241787981) (lf 1974385)) (node (node (lf 86871620378758) (lf 15435874321) (lf 86871620378758) (lf 86871620378758)) (lf 1515577) (lf 1745044) (lf 141304359002361)) (node (node (lf 12819095703) (lf 126456722931776) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 140202699612319) (lf 3178789)) (node (lf 1384489) (lf 9445602264933327044768) (lf 131407546245323) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 918844288368394372) (lf 68727060930605)) (node (node (lf 401425) (lf 1187975) (lf 401425) (lf 401425)) (lf 91882494582086001678942224) (lf 13893198023) (lf 141303419314353)) (node (node (lf 50031738707987) (lf 131951596797976) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703145) (lf 8120868937) (lf 9482770506747171700928)) (node (node (lf 8265006124671624773776) (lf 136353669906516) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4362592315) (lf 811043) (lf 3391797))) (node (node (node (lf 1351813) (lf 3408249) (lf 1351813) (lf 1351813)) (lf 837765199746654370) (lf 128107132035269) (lf 62129856929895)) (node (node (lf 84672462880915) (lf 15033491552) (lf 84672462880915) (lf 84672462880915)) (lf 434227) (lf 132505178595529) (lf 17047683302)) (node (node (lf 2214830101) (lf 17047027752) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051498) (lf 122060489179290) (lf 3482023)) (node (node (lf 3020234789) (lf 128658296356966) (lf 3020234789) (lf 3020234789)) (lf 1144019871287689374) (lf 1612349146651181094) (lf 3162431))) (node (node (node (lf 6198790635083801870468) (lf 139269) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12685025453) (lf 129206509478091) (lf 140203907735759)) (node (node (lf 6641530511650192507012) (lf 12080021521) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464594523139899412) (lf 1744981) (lf 16980476092)) (node (node (lf 4228128799) (lf 119859250413626) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 1826911) (lf 3326223)) (node (lf 56628003282983) (lf 141300197744825) (lf 132506789159081) (lf 3178833))) (node (node (node (lf 385041) (lf 14630821978) (lf 385041) (lf 385041)) (lf 11879702695) (lf 13758980293) (lf 1657386792662171696)) (node (node (lf 84626873552489231146975240) (lf 16643981329) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 8120639541) (lf 778311) (lf 141304358969569)) (node (node (lf 1318945) (lf 138551351017536) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 1843297) (lf 3211559)) (node (lf 10920724719606218145800) (lf 5570601027) (lf 130857723322538) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (lf 58827831861283) (lf 1630279) (lf 132507057873101)) (node (node (lf 1450129) (lf 12080021511) (lf 1450129) (lf 1450129)) (lf 132503030849709) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 120407194837147) (lf 98967321215016) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 8120967193) (lf 9482761497348356702400)) (node (node (lf 2885984291) (lf 126458467762266) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 7181459523) (lf 3522869))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (lf 3020251173) (lf 936859236700815496) (lf 62129856897071)) (node (node (lf 29139004497941) (lf 15704580202) (lf 29139004497941) (lf 29139004497941)) (lf 483379) (lf 132506252353741) (lf 17249018041)) (node (node (lf 6241361941) (lf 116560312827956) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 53332555817045) (lf 3211529)) (node (node (lf 95119098552483) (lf 17047535718) (lf 95119098552483) (lf 95119098552483)) (lf 35738356260913) (lf 15638257831) (lf 3408193))) (node (node (node (lf 368657) (lf 11274616837) (lf 368657) (lf 368657)) (lf 15906349229) (lf 120410416439491) (lf 131407411994799)) (node (node (lf 1677910035) (lf 12886089792) (lf 1677910035) (lf 1677910035)) (lf 103366442524820) (lf 51132995624981) (lf 17249067199)) (node (node (lf 4228112407) (lf 131953878499386) (lf 4228112407) (lf 4228112407)) (lf 68723839311917) (lf 6376087631) (lf 3227925)) (node (lf 88859811084653856798556166) (lf 106115557171361) (lf 1080992019110232232) (lf 3490135))) (node (node (node (lf 1302673) (lf 15436128358) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 15906480325) (lf 132507192107217)) (node (node (lf 101715631349897) (lf 2080785) (lf 101715631349897) (lf 101715631349897)) (lf 3825541145) (lf 794709) (lf 141304358772929)) (node (node (lf 53330676293657) (lf 123158724870216) (lf 53330676293657) (lf 53330676293657)) (lf 106115557138589) (lf 123710025113761) (lf 3408169)) (node (lf 97318121824393) (lf 111063963566275) (lf 1941613) (lf 3408231)))) (node (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 113812943986883) (lf 139104396091597)) (node (node (lf 3422724115) (lf 12885426183) (lf 3422724115) (lf 3422724115)) (lf 106114751766697) (lf 62127843434573) (lf 9445818463007429755056)) (node (node (lf 102815008776339) (lf 116559507521576) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184537) (lf 51133398278171) (lf 3219847)) (node (node (lf 11208532131) (lf 138553095848026) (lf 11208532131) (lf 11208532131)) (lf 106115691405471) (lf 7315431461) (lf 3473719))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (lf 4094042157) (lf 1044949476249731208) (lf 13503516619794991923246)) (node (node (lf 99516071190675) (lf 16644104312) (lf 99516071190675) (lf 99516071190675)) (lf 3959840787) (lf 8855446076609906966672) (lf 68726792364093)) (node (node (lf 12684861595) (lf 128654940913716) (lf 12684861595) (lf 12684861595)) (lf 103366643761306) (lf 68725718605901) (lf 3244301)) (node (node (lf 774711505958748292) (lf 17047568490) (lf 774711505958748292) (lf 774711505958748292)) (lf 11806208975238779568160) (lf 136905372803303) (lf 3178821))) (node (node (node (lf 630829) (lf 12482723845) (lf 630829) (lf 630829)) (lf 3288719399) (lf 981897982156300482) (lf 9372026984762366017710)) (node (node (lf 188435) (lf 14228267092) (lf 188435) (lf 188435)) (lf 1396149973103820838) (lf 5704818709) (lf 17114718399)) (node (node (lf 14966595743) (lf 109964048269376) (lf 14966595743) (lf 14966595743)) (lf 95507501207548606221221916) (lf 123710025195679) (lf 3277083)) (node (lf 127005338427555) (lf 7121298999747529801888) (lf 59930565173291) (lf 3490139))) (node (node (node (lf 1433735) (lf 16107217008) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 5436465223) (lf 141303419363537)) (node (node (lf 828746454143238280) (lf 102264782405656) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953542169) (lf 794697) (lf 141304224686305)) (node (node (lf 123705863954585) (lf 136352864600136) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971885) (lf 123709957996704) (lf 3244331)) (node (lf 128104984289445) (lf 5167980613) (lf 8389501035) (lf 3539303))))) (node (node (node (node (node (lf 286739) (lf 3539307) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 117111478853827) (lf 7584194637)) (node (node (lf 927837191354318982) (lf 2080901) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446957) (lf 14027448519) (lf 141303419347121)) (node (node (lf 50029859676187) (lf 123155503644696) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023593) (lf 991257) (lf 141303956119745)) (node (node (lf 123708011454617) (lf 126458065109076) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401632412) (lf 843875) (lf 3244337))) (node (node (node (lf 565253) (lf 3539315) (lf 565253) (lf 565253)) (lf 129204361715875) (lf 1035941177349128326) (lf 1135037413930401964)) (node (node (lf 10134659219) (lf 14630469639) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 114912858317001) (lf 2089209)) (node (node (lf 981871590655615122) (lf 131952670539816) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116998273120665752) (lf 12765570287405265141786) (lf 3350935)) (node (node (lf 2751766563) (lf 136354475212896) (lf 2751766563) (lf 2751766563)) (lf 140200551866527) (lf 195720318058532) (lf 3522875))) (node (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992683) (lf 12175256455500821782594) (lf 140203907735783)) (node (node (lf 117108525703317) (lf 10200743953) (lf 117108525703317) (lf 117108525703317)) (lf 11363464596172608782372) (lf 679955) (lf 17181941996)) (node (node (lf 1302559) (lf 105565599039546) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 68725718556749) (lf 3211535)) (node (node (lf 2751782947) (lf 17047683192) (lf 2751782947) (lf 2751782947)) (lf 141300197744829) (lf 128108608430249) (lf 3244363))) (node (node (node (lf 1679533) (lf 14227767301) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 6241755205) (lf 62129856946257)) (node (node (lf 86871553228934) (lf 15436226662) (lf 86871553228934) (lf 86871553228934)) (lf 4362543157) (lf 14295793812) (lf 141304359002353)) (node (node (lf 14966579351) (lf 128655746220096) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 1008928926708908190) (lf 3227941)) (node (lf 26940786663461) (lf 9445602263833815416992) (lf 130307900137643) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 954873085387358340) (lf 8389501005)) (node (node (lf 663569) (lf 10200743943) (lf 663569) (lf 663569)) (lf 91882494649641645491191824) (lf 14966972619) (lf 132506789224625)) (node (node (lf 10404224882845128286226) (lf 136349643374616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703129) (lf 5704851481) (lf 9482770506747171569856)) (node (node (lf 8265006124671624741008) (lf 138552693194836) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356244511) (lf 7181492323) (lf 3424565))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (lf 1053937981860438178) (lf 114912455598217) (lf 62129856929871)) (node (node (lf 1220629) (lf 15435874311) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 132506252353743) (lf 2039929)) (node (node (lf 4093911069) (lf 102266661453876) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051482) (lf 14899962010) (lf 3547567)) (node (node (lf 3557105701) (lf 131956831289446) (lf 3557105701) (lf 3557105701)) (lf 1144019871287591070) (lf 1612345298024710182) (lf 3277119))) (node (node (node (lf 7379382255801213173892) (lf 1089553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906250925) (lf 120410282221763) (lf 140203907735727)) (node (node (lf 7822122132367603810436) (lf 12080783412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464596172608667668) (lf 5704933445) (lf 140754468831420)) (node (node (lf 6375612447) (lf 123157785346106) (lf 6375612447) (lf 6375612447)) (lf 35738221977645) (lf 6510338139) (lf 3391763)) (node (lf 6912548903) (lf 106115691323553) (lf 136904835670185) (lf 3211601))) (node (node (node (lf 647185) (lf 15033171973) (lf 647185) (lf 647185)) (lf 12819243183) (lf 15906480331) (lf 1657386792661942320)) (node (node (lf 88520954912905) (lf 16644186232) (lf 88520954912905) (lf 88520954912905)) (lf 4362543145) (lf 581655) (lf 141304358969537)) (node (node (lf 35736342749213) (lf 17047224384) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021037) (lf 6510338129) (lf 3227943)) (node (lf 10920724719606218129416) (lf 13356277955) (lf 1071986469458493610) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (lf 10994520702001000833058) (lf 6912811079) (lf 132507057873069)) (node (node (lf 1712273) (lf 12080701492) (lf 1712273) (lf 1712273)) (lf 106114751783081) (lf 16040845519) (lf 8892402629997261095088)) (node (node (lf 102814874558611) (lf 102265856147496) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 8120770585) (lf 3162371)) (node (node (lf 3422855203) (lf 128657491050586) (lf 3422855203) (lf 3422855203)) (lf 4228341791) (lf 7181459491) (lf 3359031))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (lf 4094009387) (lf 8560226109437932765320) (lf 61030076833871)) (node (node (lf 46732801155093) (lf 16107044871) (lf 46732801155093) (lf 46732801155093)) (lf 417827) (lf 132506252353737) (lf 16712016057)) (node (node (lf 6241624093) (lf 119858847760436) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 68725987057755) (lf 3227913)) (node (node (lf 99517145063587) (lf 131957099724906) (lf 99517145063587) (lf 99517145063587)) (lf 35738222010417) (lf 131407143297191) (lf 3440961))) (node (node (node (lf 630801) (lf 11275378728) (lf 630801) (lf 630801)) (lf 8707709976289488486564) (lf 129206509461699) (lf 140203773485263)) (node (node (lf 2080579607) (lf 13422362641) (lf 2080579607) (lf 2080579607)) (lf 101167217803412) (lf 46734814781461) (lf 141304358887647)) (node (node (lf 10805829787) (lf 136351925076026) (lf 10805829787) (lf 10805829787)) (lf 68723839311901) (lf 6376087583) (lf 3277077)) (node (lf 96218610196643) (lf 106115557105825) (lf 1117020816129196200) (lf 3359067))) (node (node (node (lf 1433745) (lf 15704342533) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 1062963875027697860) (lf 141303419363561)) (node (node (lf 6789122479188201341064) (lf 2080913) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639529) (lf 696393) (lf 141304224751857)) (node (node (lf 87046200935750735069642768) (lf 126457259802696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472885) (lf 141302345490593) (lf 3457321)) (node (lf 128104984289447) (lf 1613893) (lf 7584194667) (lf 3424615)))) (node (node (node (node (lf 873787397950718084) (lf 3391859) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 127007083520195) (lf 139104396091565)) (node (node (lf 5570207763) (lf 12886007872) (lf 5570207763) (lf 5570207763)) (lf 132503030833321) (lf 62128917192783) (lf 811091)) (node (node (lf 120407194820755) (lf 119858042454056) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 12765570287955625001034) (lf 3227907)) (node (node (lf 11476967587) (lf 17047437402) (lf 11476967587) (lf 11476967587)) (lf 140200686117051) (lf 195720318304324) (lf 3522871))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (lf 4094009381) (lf 1663051) (lf 132507192090855)) (node (node (lf 117108257235091) (lf 16912449543) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 696403) (lf 208915598770268)) (node (node (lf 10805813397) (lf 131953475846196) (lf 10805813397) (lf 10805813397)) (lf 104466155389082) (lf 68725718605853) (lf 3260685)) (node (node (lf 810740302977712260) (lf 136355548954736) (lf 810740302977712260) (lf 810740302977712260)) (lf 11806208975238511067168) (lf 132506789404873) (lf 3195205))) (node (node (node (lf 9887797121271134814212) (lf 12483338298) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228259887) (lf 1053955576194228418) (lf 8855513644349823500462)) (node (node (lf 253975) (lf 14630469649) (lf 253975) (lf 253975)) (lf 1396149973103820822) (lf 51132995510293) (lf 17114587327)) (node (node (lf 10671579287) (lf 116561118134336) (lf 10671579287) (lf 10671579287)) (lf 95509714830349899919622172) (lf 140202833862863) (lf 3178785)) (node (lf 1035920284480454790) (lf 9445602264933595545776) (lf 13355938164705535475786) (lf 3277149))) (node (node (node (lf 1695879) (lf 16643981317) (lf 1695879) (lf 1695879)) (lf 8781505959783715651750) (lf 7449747535) (lf 141303419347177)) (node (node (lf 828750302635278472) (lf 105563317338136) (lf 828750302635278472) (lf 828750302635278472)) (lf 66524816023605) (lf 991329) (lf 141304224686273)) (node (node (lf 123708011454623) (lf 138551887888456) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971869) (lf 140752589668512) (lf 3260715)) (node (lf 101716705222793) (lf 5704851525) (lf 7315742765) (lf 3359083))))) (node (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (lf 8560081976655523119240) (lf 117111747289283) (lf 7584194605)) (node (node (lf 139273) (lf 139271) (lf 139273) (lf 139273)) (lf 62126769446953) (lf 14966989007) (lf 132507057660081)) (node (node (lf 50031738724379) (lf 126454038577176) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023577) (lf 8120967253) (lf 141303419248833)) (node (node (lf 7084274890716363292816) (lf 128657088397396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808193998979228) (lf 876643) (lf 3309873))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 1646665) (lf 1135039063399170220)) (node (node (lf 10403094675) (lf 14630838362) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 123709085573325) (lf 2040039)) (node (node (lf 2214830107) (lf 136350717116456) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 122610245001371) (lf 3416479)) (node (node (lf 3020202019) (lf 138553498501216) (lf 3020202019) (lf 3020202019)) (lf 864796144299262110) (lf 1892455) (lf 3178813))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218155) (lf 12175328513094859710530) (lf 132507192058063)) (node (node (lf 117110136316053) (lf 10201735192) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608782356) (lf 6107586627) (lf 140754468831420)) (node (node (lf 2214846491) (lf 109963645616186) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 68725718556701) (lf 3244303)) (node (node (lf 56627600613411) (lf 17047715964) (lf 56627600613411) (lf 56627600613411)) (lf 106115691389105) (lf 136905372803273) (lf 3293515))) (node (node (node (lf 918828892453732484) (lf 14228168788) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449600047) (lf 7315628109) (lf 62129856946225)) (node (node (lf 1253401) (lf 15704662122) (lf 1253401) (lf 1253401)) (lf 3825639465) (lf 14295793812) (lf 141304359002337)) (node (node (lf 14966841503) (lf 131954281152576) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 1144037465621381278) (lf 3309861)) (node (lf 10920724719606218145828) (lf 4765294659) (lf 131407411765419) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 954875284410613892) (lf 8389500973)) (node (node (lf 1187977) (lf 10201653272) (lf 1187977) (lf 1187977)) (lf 97318524526761) (lf 16040714443) (lf 141303419117745)) (node (node (lf 10404368998033204142098) (lf 138548666662936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184565) (lf 8120967241) (lf 9482770506746634698944)) (node (node (lf 1335331) (lf 17047388244) (lf 1335331) (lf 1335331)) (lf 4362592303) (lf 6913024067) (lf 3473717))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 128106595131529) (lf 62129856929839)) (node (node (lf 29138736029715) (lf 15436144742) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 123709085556937) (lf 25233924152)) (node (node (lf 6241394717) (lf 105565196386356) (lf 6241394717) (lf 6241394717)) (lf 11584825526706189451290) (lf 14698496154) (lf 3383707)) (node (node (lf 3557138469) (lf 136354877866086) (lf 3557138469) (lf 3557138469)) (lf 1144019321196232862) (lf 1612349146650951718) (lf 3350935))) (node (node (node (lf 7379454313395251101828) (lf 1187973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992677) (lf 129206375243971) (lf 140203773485287)) (node (node (lf 7822230220957683957892) (lf 12482723857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447573) (lf 5704933397) (lf 17249067247)) (node (node (lf 4228112411) (lf 126456320278586) (lf 4228112411) (lf 4228112411)) (lf 35738221977629) (lf 53332690034767) (lf 3178773)) (node (lf 6912532515) (lf 141300197744801) (lf 1117024664621465800) (lf 3342673))) (node (node (node (lf 385055) (lf 15033475168) (lf 385055) (lf 385055)) (lf 16040468655) (lf 14027432133) (lf 1657386792527724592)) (node (node (lf 101715631349909) (lf 16912449553) (lf 101715631349909) (lf 101715631349909)) (lf 4362543129) (lf 5570617367) (lf 141304358904033)) (node (node (lf 35736342732825) (lf 116561655005256) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021021) (lf 6510223393) (lf 3326247)) (node (lf 97318121824421) (lf 13624713411) (lf 129758144315562) (lf 3539301)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 6912794691) (lf 139104127639757)) (node (node (lf 1543675923) (lf 12482723847) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 8781650092566125297862) (lf 9445818464107209818288)) (node (node (lf 120407060603027) (lf 105564391079976) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 1794139) (lf 3187075)) (node (node (lf 2886000675) (lf 131956025983066) (lf 2886000675) (lf 2886000675)) (lf 11732417495893935505438) (lf 7315677221) (lf 3408183))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (lf 7315234859) (lf 1044945627757707400) (lf 61030076833839)) (node (node (lf 46732801187861) (lf 16107233392) (lf 46732801187861) (lf 46732801187861)) (lf 417811) (lf 8265082710607389065360) (lf 140754200363192)) (node (node (lf 10805813403) (lf 123157382692916) (lf 10805813403) (lf 10805813403)) (lf 104466222637226) (lf 53332555816989) (lf 3178765)) (node (node (lf 99517413499043) (lf 136355146301546) (lf 99517413499043) (lf 99517413499043)) (lf 96716463925156082222497824) (lf 15503777959) (lf 3522881))) (node (node (node (lf 368645) (lf 12080021509) (lf 368645) (lf 368645)) (lf 1433647) (lf 129207314800843) (lf 140203773485231)) (node (node (lf 204823) (lf 13422960712) (lf 204823) (lf 204823)) (lf 103366241058964) (lf 6241820741) (lf 141304358756543)) (node (node (lf 10805829783) (lf 138550948364346) (lf 10805829783) (lf 10805829783)) (lf 68723570810925) (lf 123710025195727) (lf 3490073)) (node (lf 127004935774371) (lf 141300197728417) (lf 1117024664621220008) (lf 3391835))) (node (node (node (lf 1695889) (lf 15704563818) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 1695823) (lf 132507192074449)) (node (node (lf 720660063086346376) (lf 92369177608216) (lf 720660063086346376) (lf 720660063086346376)) (lf 8120639513) (lf 991317) (lf 141304224751841)) (node (node (lf 123705863954589) (lf 128656283091016) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472877) (lf 141302345375905) (lf 3522857)) (node (lf 128105521160359) (lf 4899512387) (lf 68727060930667) (lf 3457383)))) (node (node (node (node (lf 73733) (lf 3424627) (lf 73733) (lf 73733)) (lf 129204227498147) (lf 127007486189767) (lf 1135039063399416012)) (node (node (lf 3422773267) (lf 13422878792) (lf 3422773267) (lf 3422773267)) (lf 132504104607917) (lf 62128917192781) (lf 811059)) (node (node (lf 120409073901723) (lf 123156577386536) (lf 120409073901723) (lf 120409073901723)) (lf 864792845361676440) (lf 12765570287955625000986) (lf 3260675)) (node (node (lf 11476983971) (lf 126458870415456) (lf 11476983971) (lf 11476983971)) (lf 140200686117039) (lf 195720318304292) (lf 3359035))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (lf 7315234853) (lf 58829979623499) (lf 140203907735787)) (node (node (lf 117108525670547) (lf 16912539772) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834789) (lf 6107603027) (lf 208915598770236)) (node (node (lf 12684894365) (lf 136351522422836) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 68725987057749) (lf 3293453)) (node (node (lf 810742502000967812) (lf 138554572243056) (lf 810742502000967812) (lf 810742502000967812)) (lf 11806208974138999439392) (lf 132506789404841) (lf 3227973))) (node (node (node (lf 1679505) (lf 12885426181) (lf 1679505) (lf 1679505)) (lf 7449485359) (lf 5167996997) (lf 9372026984762097385646)) (node (node (lf 87421443301523) (lf 14630920282) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674166186006) (lf 1745092) (lf 140203773386943)) (node (node (lf 12819095707) (lf 119859653066816) (lf 12819095707) (lf 12819095707)) (lf 106115557187765) (lf 140202833862815) (lf 3211553)) (node (lf 1035923583082487942) (lf 9445602264933595545760) (lf 13355938164705535475754) (lf 3342685))) (node (node (node (lf 1433759) (lf 16644087928) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 7449731147) (lf 132507057856721)) (node (node (lf 828750302635262088) (lf 109961363914776) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279119913) (lf 794649) (lf 141304224555201)) (node (node (lf 106113677893785) (lf 17047289928) (lf 106113677893785) (lf 106113677893785)) (lf 7084401006900703232156) (lf 1153045214564843680) (lf 3309867)) (node (lf 128105521225897) (lf 5704884293) (lf 68726792478797) (lf 3391851))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27264c584f31349 0x272427b84fd1305 0xbac178892e9393 0x13f428089729397) (w 0x273e06384e4939b 0x20a24e8c3ef0bd1 0x1a8c357881b108e 0x2756394883e93a7)) (q (w 0x1d1403849d78d7a 0x1c6441b874493b3 0x7444edc00900e2 0xd4435f49dd839e) (w 0xce24f0c60313bf 0x158429449e386be 0x19a4f3c45713cb 0x1f2a30bc6190c2e))) (q (q (w 0x167a4f4c779106a 0x211c3ca49eb8346 0xb6c4f7c82913db 0x1c5441a873693e3) (w 0x27d600489f380ba 0x224fbc4590bdd 0x18ac2d547158e2a 0x1c6e38d873893f3)) (q (w 0x1d163a2873980ba 0x19a4fdc2770341 0x17ac2f8825308da 0x27fe1b7861693fb) (w 0x27ce00481af13e5 0x2806393878b058d 0x1fb2501c0d705b9 0x28162ce87ed8e56)))) (q (q (q (w 0x4842964a079062 0xce40b3852c9413 0x1fde40c87f69417 0x36c4ee479b8f36) (w 0x20f44154a0d81ba 0x1682508c7e9141f 0x11b43624a1387ea 0x285e236852e942b)) (q (w 0x2866236824700cd 0x20e43fec8470ff9 0x161c2fd85dc9437 0x161c2fa85de943b) (w 0x1f0c41a87ba943f 0x288e12c82149443 0x167a512c4bf0d45 0xff42d04a278b0a))) (q (q (w 0x28ae42387f09453 0x28b615683470589 0x1df63ad880b0ef9 0x10642c686350b51) (w 0x283e507878a945f 0x28c601180210591 0x1e7a519c6e90d89 0x209c3b6479f8e5e)) (q (w 0x28d62c285a08edb 0x28de41587270fd2 0x205251cc5350d81 0x20a251dc82d105e) (w 0x1fb43c74a3d9456 0xb24520c5a1147f 0x1e2c1644a438b0a 0x19a522c82b107a))))) (q (q (q (q (w 0x1cb43c94a4786ee 0x292615083e48f27 0x1fca525c4b50b01 0xe744f14a4d8e4e) (w 0x293e41e883a93c7 0x101c26f4a519056 0x1e24423881a94a7 0x1cac3ba4a558d46)) (q (w 0x1dd61a186c08e57 0x295e41887f70b55 0x289a52cc2a107c5 0x20b43574a5b8c06) (w 0x20bc3da4a5d8e52 0x20a435747b5905a 0x2986394882c94bf 0x1e563ca88470f61))) (q (q (w 0x1d5a531c40909bd 0x187403347578fca 0x299e41e87e894cb 0x1aba534c83d0f15) (w 0x1e9c1ae4a45948a 0x1e9e13b808486bb 0x16b2535ca670ee5 0x16142d44a6d8b0a)) (q (w 0x29c64ea878c94df 0x28d2532c61b14c9 0x1b02539c0250046 0x1cb43bb4a7594e2) (w 0x29de1ba86c88eef 0x297c39787f114d9 0x29e6090833c94bf 0x21c253dc6030d79)))) (q (q (q (w 0x153428f4a7d94e6 0xd1c1964a7f8982 0x1c4392874a9503 0x1d2e1af82d08e4b) (w 0x2962524c30b1491 0x180c35f4a838616 0x16a2543c343150b 0x2a2e2c68a89882a)) (q (w 0x1eb63a4880b0f59 0x7b2546ca2b0fcd 0x31c2714a8f850e 0x1f4642387d09523) (w 0x1e34394883f13c1 0x2a4e41586ae8e53 0x21923c5c78b0e4e 0x9bc3484a9589ee))) (q (q (w 0x20c43574a978d36 0xc5c0c280fc9533 0x192c25586989537 0x19c1bc86c8953b) (w 0x2a7e362861d0c36 0x291a550c1830af9 0x1bf454f4a4786f2 0xe0c0308380953f)) (q (w 0xfbc235840e8703 0x1f0e41a87c28707 0x42c221843f13e9 0x84c28f851d020e) (w 0x275c3f54aa38422 0x2a9e1fe8aa58b3a 0x1b02554c0b5058d 0x17ec35e4aab86a2)))))) (q (q (q (q (q (w 0x1c5638b8714955b 0x20b238bc3fd0b39 0x1cdc02e482d93ae 0xab41a082c48e6f) (w 0xd041dd49d785fa 0x2ac62fd89de955f 0x1c2559c2ab05b9 0x20dc38c47458e8a)) (q (w 0x161c2fa859c8e33 0x2ade2fd86be956b 0x139a55cc1cd0b59 0xe2c16e4abb87ea) (w 0x1c5255fc0d7157b 0xfec2ce4ac18986 0x27564ea87ea87f7 0x2ada561c2b305b9))) (q (q (w 0x1f9c2cf4ac593aa 0x1cb639687b6958f 0x1b1a3dbc6e50d89 0x117429846c78dca) (w 0x2b2e2c3859e9593 0x20ac39387e90b3d 0x2b36143866a8fd3 0x28d2567c1ad0591)) (q (w 0x206c3514ad1835a 0x206e155872f8e5e 0x16aa569c3410659 0x1fd256ac585039e) (w 0x20bc3cc47f5905e 0x2936526881c8f33 0x2b5e0e686a30b56 0x167256cc1cd0b55)))) (q (q (q (w 0x6b45134adb8be6 0xc84063832495bb 0x2b8606082d695bf 0xb12571c0ad1575) (w 0x16342d44ae58556 0x6b41624ae78c56 0x1c9c41d8a7a95d3 0x297652e883e94f7)) (q (w 0x20b43574aeb8d82 0x2bbe423881095db 0x6b442287930589 0x161455c4af18d82) (w 0x1abc301882c95e7 0x1c9c41d86bc905b 0x2bd636c85e88e4f 0x1b0257bc2fd0d5d))) (q (q (w 0x29d41624af9868e 0x2bee301866a94eb 0x177a57ec6030b39 0x2b42724a1b9436) (w 0x2c062fb86bc95ff 0x1c23f1c7e50fc5 0x283416d47478e8e 0x17d45654a0d85ba)) (q (w 0x2c1620a8a6e9607 0x2b3a40bc819102d 0x13dc4764b078556 0x29ee53d87f29613) (w 0x2c2e2c286030e2d 0x1e72586c6030cd1 0x1e6416e479d8f72 0x18a45374b0f907e))))) (q (q (q (q (w 0x1fae41787ea9623 0x1c9e33487271025 0x19ba57ec58515f9 0x68c5134b13850e) (w 0x2c5e15682c4962b 0x139a403c835100d 0x299258cc029005a 0x167258dc0290282)) (q (w 0x1172546c5a9151a 0x28fc1624b1d87de 0x28165028820963f 0x16a23a1c8350e85) (w 0x293620a86a3149a 0x2c862c285871355 0x2b72591c8bb0109 0x289258fc1ad163e))) (q (q (w 0x1a62502c3fd140a 0x1e9a512c2970c9a 0x207435147a7807a 0xacc1c582da903b) (w 0x2592593c2ed164b 0x19a2594c9510686 0x2cae250862b0bee 0x2cb6031806506fd)) (q (w 0xea2597ca0f0589 0x19a1d4c3ab00fe 0x14a4129813b142a 0x2cc636483ab8a5a) (w 0x2cce03180610c45 0x167c2d285890801 0x187c0328620966b 0xcdc09d89fc8c3f)))) (q (q (q (w 0x293c4094621867a 0x2ce63358b378d7e 0x1a6259dc5850b55 0x260259ec707096a) (w 0xd8c0674b3f8982 0x2bbc3f84b4186be 0x2ce2577c6690fe3 0xcfc35f4b438c06)) (q (w 0x2d1e2828900968b 0x2a6a5a4c50112dd 0x14144808b4b8092 0x6225a6c98b1392) (w 0xf7a5a7c155026e 0x8a419b4b5186be 0x2d56228852896a7 0x18cc03887ad072d))) (q (q (w 0x12bc2bd47ad8c62 0x1bb437989c896af 0x2d060528b408ddb 0x1af2376c6ed131d) (w 0x12407e4b598a6a 0x2d760cf833696b7 0x19ba5afc4130871 0x1a944c74b6188fa)) (q (w 0x2d163018b4496c7 0x33a5b2c19d037d 0xf7a067c0a70272 0x2d060c280ff1682) (w 0x1ada5b3c5051315 0x6144e44b698b9a 0x27245a08b4c96d7 0x1bb45b4804910ce))))))) (q (q (q (q (q (q (w 0x1bb63768b689683 0x2d9a3dec8370f79 0x1bb65a089010dda 0xb6a5a0c227066d) (w 0x1efa5a6c25d04b6 0x100439d87bf904e 0x1c6c3c14b6780ba 0x2238dc28900ba)) (q (w 0x60c1f047198e32 0xc5c5a3898a96db 0x19a2376c6ed0632 0xd943644b37966e) (w 0x2dc627d896e96df 0x2dce34984710d31 0x260a5bac5351301 0x1afa5bbc96f0a1e))) (q (q (w 0x20ec5424b798bee 0x1cfa41dc82b107a 0xb1a39fc05d0fc2 0x1bb45a44b7b8266) (w 0xb6a376cb631316 0x1b025bec26704ca 0x2e062a18b7f86b2 0x1c25c1c2470459)) (q (w 0x88419b47438e86 0x184c30a8066970b 0x2e26259857e970f 0x1ffa5c5c13707bd) (w 0x20bc3c647ff907a 0x2e3602480fe8f1b 0x280a401c8191005 0x115c24b481985d2)))) (q (q (q (w 0x2e460248438971f 0x2e4e22b86510bd1 0x2e5634984890d35 0x2e5e24a84870d31) (w 0x17a25ccc17f07c9 0x6142c14b9b88ae 0x1bb41ce898e973b 0x1c0c2e486b68ddb)) (q (w 0x2e8622b8528973f 0x167a5d1c065070d 0x2e9634f82b50362 0x2c721c1c02d0705) (w 0xa40674b1d88d6 0x2d3e0488b4e819f 0x6ea0dec02b0379 0xac0df41bb8056))) (q (q (w 0x10460168410837f 0x103a205c02d0815 0xf40f0440f805a 0x77601e81dc83c3) (w 0x7020c5c0910315 0x24c15341c18056 0x39601d80e4854f 0x3820efc03d03bd)) (q (w 0xec07140e18076 0x626048818881c7 0x132511c2311445 0xe4025404d8072) (w 0x636048818c8097 0xaa20c3c091030d 0x24c15142a98126 0x24e04982a48547))))) (q (q (q (q (w 0x32a066c0290199 0x25425c40298052 0xa9604a84ba8197 0x13a25bc095096d) (w 0xb4206404f8072 0x103601f8422805b 0x1092210c03f0841 0xc3c3a5403f807e)) (q (w 0x10961218b648847 0x112023c01f008d 0x2342514045803e 0x100601284008947) (w 0x6c20e9c03503a5 0x22c14441b18046 0x2e601080b88513 0xa2a044c08902e9))) (q (q (w 0x22c14641758116 0xa3618e8b5a8517 0x2a2a25cc31d16d1 0xd44ee44bb8c56) (w 0x2a362c28a8c93bb 0x22502c5871409 0x1c7c004471d8e3a 0x1c8639080088e3f)) (q (w 0x172004c7230011 0x1cec02e47238e7a 0x1763a0805c8e77 0x28a038c74900e1) (w 0x208435140a38e9a 0x1d0640f86a28e7b 0x1a8a3a4c8230d45 0x1f943e946a3904a)))) (q (q (q (w 0x1f4e3f287da8e9b 0x1f523d2c7b90f49 0x20f43d047b9908e 0x1f5641e87d68f43) (w 0x2072051c83d0145 0x20bc3a047d7907a 0x1de641a87788e83 0x1d423d5c8350f55)) (q (w 0x209c39a4751906e 0x1d4e41387528e6b 0x1c723b2c8270ec9 0x202c38f471d904e) (w 0x1c8e40587228e3f 0x1f1a038c80b00e1 0x1f8439047c78fc2 0x1dbe3d7876e8e43))) (q (q (w 0x223b4c7af0ed1 0x1ebc02e40098f5e 0xee01d801c80bb 0x7203ec07d0039) (w 0xe400e402f805e 0xf601e801c8073 0x7203cc0790039 0x222400e407b80f6)) (q (w 0x1f6e445801c8f5f 0x723f0c8a70039 0x224400e47e59132 0x2076457801c9017) (w 0x7240fc88f0039 0x227c00e4821912a 0x2096459801c9047 0x72413c8c30039)))))) (q (q (q (q (q (w 0x22ac00e482f9176 0x20de45f801c906b 0x7241ec89d0039 0x22dc00e48479146) (w 0x460088084803b 0x212009c0130109 0xc40234015802a 0xc60188044808f)) (q (w 0xc2022c087008d 0x9c0264031810e 0x12e013804a808f 0x1092026c027009d) (w 0x2124017402b8056 0x9e0138038805f 0x1f6a01cc84d0f5d 0x21ac3f0404f909e))) (q (q (w 0x109642e87e4810b 0x20723d7c8551015 0x214440f47db90e6 0x1f9642c88208fc3) (w 0x2092405c8631045 0x2214413481d90ee 0x208643f882e903f 0x20da411c86f1069)) (q (w 0x218441e48259102 0x20be4338846904f 0x2e9200ec87b0039 0x6ac51348358556) (w 0xb6c3ca83b8906f 0xacc1c582ed039a 0x5cc18183be8f2b 0x17a412385f0907b)))) (q (q (q (w 0x212622c83f2908f 0x21361c582ed0771 0x213e15682f915d1 0xb54169824f0375) (w 0x28b242ac0c110a3 0x211c3134859835a 0x13bc16f485d8bd2 0x218e3eb85ad10c3)) (q (w 0x48a435c585039a 0x29c435f486f80c6 0xd1c301885910e7 0x24dc27e893e90ef) (w 0x269427f890c90f7 0x215600b88549103 0x22261f7840710b9 0x17aa445c4fd1045))) (q (q (w 0x1414482488f8482 0x23c026489189fa 0x22064488880809b 0x25ea44ac4050865) (w 0x14464d2890d0a22 0x22664b9851311fd 0x226428785151209 0x1e42b345118a22)) (q (w 0x1fc2b3489980fa 0x26ca44ec4950cbe 0x26d244fc92b15e6 0x1672451c6030bf6) (w 0x22ae40e88a78b0e 0x22be59085fb0b39 0x48a459c8a71375 0x18ac2ee48b782c2))))) (q (q (q (q (w 0x26ec4e089b31177 0x230e2fd89ba917f 0x59407148b39166 0x17c4423822a94e3) (w 0x17a2574c083091a 0x9e40d04af3970e 0x56c0c44b5b84ea 0x26a429a899c96cb)) (q (w 0xbdc17a88f6974b 0x3241b982d2974f 0x2eae11486209753 0x2eb61c583430771) (w 0x2ebe24384910871 0x2ec64d285351331 0xb6a5d9c21b0bd9 0xd044274bb58566))) (q (q (w 0xbd41758912909f 0x24ba5dcc6af176f 0x244a5ddc91705fe 0x2eee5dd830505fa) (w 0x1f125dec5850fad 0x16144c24bbf8e3a 0x26a25e1c7d71783 0xde430b4bc589e6)) (q (w 0x263a5e3c6c50d92 0x2f2e3528bc9978a 0x193c4ca4bcd9392 0x2f3e2c285871326) (w 0x2123cac2870f29 0x237c00a80110026 0x237e5e38b20810b 0x23d44dd8bc712d9)))) (q (q (q (w 0x1d4c39d4bd1910a 0x2c6447288de97a7 0x27d246fc5850d4e 0x27e44e0410b8216) (w 0x1fdc2e389b3039a 0x2f4439e86b70d4e 0x24441d888df0636 0x239635389b291bf)) (q (w 0x213c3c4872f0b0a 0xab44bf88df12da 0x26a427d84ff1256 0x237e4e389430982) (w 0x2f4605c871f0ea9 0x1f5a46fc8df1339 0x2f1c4db4bd58b0e 0x271243fc87f11da))) (q (q (w 0x1aba5ebc9a909fa 0x237c5eb4bd985fe 0xc6c35b48df979a 0x2dc62798b7097b7) (w 0x2dc44c184f512e5 0x131c08489da96e3 0x131c3eb4bdd8992 0xb225f0c59317bf)) (q (w 0x29a42d08be395c6 0x1d125f2c1ad14ce 0x1aba3a2c8e3115a 0x2b427148e39776) (w 0x2fa6264871c97cf 0xb2434e84d50b41 0x1a7605388b689ab 0x5040338a150a5e)))))))) (q (q (q (q (q (q (q (w 0x94c58c8b3109c6 0x2c72598c6c90d8a 0xeac3624beb891a 0x2cc44c743ab8d92) (w 0x237c4e3832711ea 0x2fb65f382c691bf 0x11cc297869d09cd 0x1a761bc8a47142a)) (q (w 0x299c5f7c1ad0b49 0x1e2c58b4bf19056 0x127c334478b835a 0x10c0f54bf38c0a) (w 0x54008803c97eb 0x2fde05b82c6807b 0x1d025fcc2ad068a 0x87c2f54bfb897a))) (q (q (w 0x43c3be821697fb 0x2ffe1fe85a48efb 0x300619681010a59 0x300e12f826503cd) (w 0x2b1a602c587136d 0xe2c4b64ac78e5e 0x237e27988de980f 0x26a23b9c77303cd)) (q (w 0x161c49d48df91be 0x1b2434e83aa9813 0x1fdc39e469d8d8a 0x303617f878a9817) (w 0x2e2607c5db042d 0x4c4104bd397a6 0x304e00987ae9823 0x1f723c5c3470f15)))) (q (q (q (w 0x2fb23eec5490e46 0x2b444d94bed855a 0x2b4626f83f50d4e 0x7aa60ac4fb12fd) (w 0x2b444c74c1784ba 0xd1c5f6878f0fda 0x263c495878b138a 0x24ac1738bc511be)) (q (w 0x237e29f8b748f17 0x4400a80130fc9 0x27c435748cd919a 0x183c35f49f1839a) (w 0x2dd6307883695a3 0x2b3a3c5c78b1285 0x83c2f54acf815a 0xab41a28b7a97db))) (q (q (w 0x2b3e56784e2868b 0x73435789ef1769 0x4e4053802893df 0x306e21e85e89833) (w 0x2b3a60ec1ad03d1 0x1abc4158a69055a 0x5842974acf85fe 0x147e083851e983f)) (q (w 0x147a610cc1909c5 0x1de410b451f8a6e 0x307e60f85288a6f 0x1f5a242c4850549) (w 0x30962c28c238982 0x19aa542c3471509 0x21da141c2830c16 0x664607487785ce))))) (q (q (q (q (w 0x303e2c289b28333 0x2b3e4e28acf1255 0x27145678507131d 0x5cc05c4acf9352) (w 0x181c39a873a984f 0x13ec33780310c0a 0x20f41df81710ade 0x205c39587b303da)) (q (w 0x6b4427878f14d2 0xbe41a088f31106 0x25b437a89c1050e 0x271c567892b0df2) (w 0x30322b7c9a90f16 0x28d4472478b868e 0x14fc4c784df07ea 0x1fb44228af91352))) (q (q (w 0x6b442c878f0f26 0xb9c495878b138a 0x2cd22b7c92b0ade 0x20f63de87390356) (w 0x2b3e1f7846b0815 0x71e2c881c70b55 0x30a618181730779 0xd24615c60b0d7d)) (q (w 0x15be2b789428693 0x256a616c4f712b9 0x1743e74c2f8a02 0x12a42c047cf8946) (w 0x30ce27b89889863 0xa2a61ac58d0fad 0xa2e0f681e904b6 0x1d0c398c7310061)))) (q (q (q (w 0x24404a8582986f 0x30ee3f6873c9873 0x2c0a61ec5870e81 0x13d44be4b03835a) (w 0x3106129837e987f 0x15f2554c2fb1551 0x1e944224c43830a 0x20e43dc851c988b)) (q (w 0x64c1198216988f 0x283e50782c69893 0x1b22509ca1309c1 0x6141ef4c4b8df6) (w 0x284e0568a12989b 0x160a627c29f0d2d 0xfd426f4c518966 0x4c00a803a98a7))) (q (q (w 0x27e62c689f898ab 0xb7a62bc049086d 0x1d2a62cc2dd04c6 0xabc3eb4c5b861a) (w 0xd5c5684c5d8b16 0x27ce0d489f295a3 0x238400980111045 0x318661d859c98bf)) (q (w 0x61a631c45f0801 0x1a7c1624c6582b6 0x1e34634c59f18cf 0x118c3e74c6b8fd6) (w 0x1afc35e835506a6 0xd540b783be8f9f 0x128c41e87cc98db 0x161c61d8b02907b)))))) (q (q (q (q (q (w 0x31be53388129877 0x6b46354c71959a 0x15ea639c35105f2 0x28ec3574c7582aa) (w 0x35c5874a3b8cd2 0x25b4488838b13c2 0x2c7c4958319063a 0x1a9c4d982e3068e)) (q (w 0xd0c3ca4b0f8566 0xc4c3cac96d1256 0x26cc5878943061e 0x54c3d64b0f8d4e) (w 0x27b42d582df05b6 0x7343f383511456 0xaac2c28add163e 0x2d4271898e8f5b))) (q (q (w 0x1e4c1638c77815a 0x13944c74c798fde 0xb1a63dc0ad016a 0x16741fa8c7b0e52) (w 0x25b4488835118f2 0x1eb44958319063a 0xb8c47988c1161e 0xaac35389b30b0a)) (q (w 0xcf412283868e53 0x137c4c74b0f8672 0x1e5a63cc91109f2 0x31ee16e8a019402) (w 0x31e263ec4f9131d 0x1acc3644c7f863a 0x320419f8b1e9903 0x1a9c4d982e30be6)))) (q (q (q (w 0x1b1463f892b0556 0x18a43494c7f8d66 0x79c2d589c104fe 0x161458f85f30c06) (w 0xb143c7872b0fee 0x25b40e681ad06a2 0x31e418e831b1256 0x1acc1718c7f138e)) (q (w 0xaac35389b30d6a 0x37406b8c3698f3 0x7a420a841916fa 0x1ddc44f85ab05be) (w 0x1f9c3f78a2b13da 0x24ac0e681ad146a 0x161415588f31182 0x5d41df41e99366))) (q (q (w 0x1cd439c878502de 0x3aa39ac3510e66 0x10e2059c0b302de 0x101434d803f03fa) (w 0x13e44d4898f096a 0x5be17180eb02e6 0xaac1718a410589 0xd444d9858507ea)) (q (w 0x1e5a520c9c712da 0x13043a04c378fae 0x320625a858298ff 0x320e35987291382) (w 0x1ce40b7847713b1 0x17cc301860d1382 0x5ac0b989a91906 0x230444180b301d6))))) (q (q (q (q (w 0x1d5c35a86b311e6 0xb741c88c590f22 0xd44163878913da 0xc7448880d70556) (w 0xfd40f4831912da 0x2ce17186a718f2 0x1ca2075c3ed007d 0x114059416f8c06)) (q (w 0xfd40f481e3084e 0x11617186a718f2 0x1cd4022850312fd 0x78c47988830c1a) (w 0x316453487b3035e 0x31dc163878913da 0x35c15583511482 0xc644b6831d1222))) (q (q (w 0x1a9c63c83f503d2 0x1164e3816f05c6 0x1672059c4b50871 0xb1c3c787ed008a) (w 0x25b4488835118ee 0x16140f48319063a 0xaac35389b305c6 0x1164e38c7907ea)) (q (w 0x1a9c171831903d1 0x19a0b7cc7907ea 0x1b141b6836f08e6 0x2cc439ac6c90e53) (w 0xe2c61b82dc8eaf 0x1e4439a89588f23 0x22143ab899d0982 0xaac63e858511ea)))) (q (q (q (w 0xb8c0b7896d01ae 0x31e435389b30d66 0xfd40f44045808a 0x31e40228911063a) (w 0x19a022c6a705c6 0x276a0b7c37b06fa 0x10ea0f4c4170832 0x184312437b8b8e)) (q (w 0x31c169473580c6 0x1c72598c3151483 0x7342c782df01b6 0x2b2e0d78aca98b3) (w 0x14ba63bc15b0315 0x1cbc41c4c79891a 0x320e301801c98fb 0x32161ff83f913e9))) (q (q (w 0x121421d4c87816e 0xa1c4264485886e 0x322641f86be909b 0x79a439c873058d) (w 0x6b45214c8b850e 0x16242c587149487 0x1fa63f486ae991b 0x6141f14c8f835a)) (q (w 0x137626e82c89923 0x17aa649c88b1041 0x6144454c95844e 0x326637f86c8992f) (w 0x326e1408b7d0cd5 0x4b61de812d0771 0x2b5e315858d15ad 0x1aba64ec35f066d))))))) (q (q (q (q (q (q (w 0x295e0e682f514ae 0x14a264fc72f1051 0x1ea41ad4ca18ac6 0x1e7416f435b8e46) (w 0x328e1f484448f53 0xf0416b447f88fe 0x144c3f04ca585aa 0x15162a286bc994f)) (q (w 0x432654c3571855 0x119435e410d8132 0x32b63068bef1957 0x32be38185c70d6d) (w 0x2aba0abc15701c9 0x2fda557c2e50716 0x37416e4bf7869e 0x32c615582e50722))) (q (q (w 0x2c659c4f71041 0x2c64433800f001a 0x89c1d1833c8017 0x2c3528884801b) (w 0x3e13d83ac8017 0x2082433c53f15f1 0x8e41dc488589fa 0xcda58cc34d058a)) (q (w 0x14e43604cb58746 0x32e608f852c996f 0xee265dc76d0f09 0x19aa131c26304b6) (w 0x293c3d94cbd8c56 0x14a424a85e8997f 0x330e25686909983 0x33161fb85890b41)))) (q (q (q (w 0xf7c1ed868b0e11 0xd041568b1e998f 0x332e339857e9993 0xb22666c6531929) (w 0x27d2667c1a9055e 0x6ae0d58cd1834a 0x16aa669c6ff178d 0x3342601c1cb1806)) (q (w 0x16e241bca27106e 0xfe44f945b98c7a 0x1b9c36249f387fe 0x334e0058cd299a3) (w 0xdf440f86e30d91 0x3356005804f0c2e 0x68c16b80c3194d 0x208c35487db144e))) (q (q (w 0x299c1be86c90dce 0x207c17886af1056 0x208402786170be6 0x207a66ac00b19aa) (w 0x30a43f04cd78dd2 0x33544134c29850e 0x185c1be86c919ae 0x1aba027c00b009e)) (q (w 0x2cbe17582ab165e 0x20ba66ac13d07c1 0x90c1154cd78a0e 0x336e37d86c499b3) (w 0x116a66ec13b0245 0x14044054cdf88d6 0x3386239840a9017 0xfac2a0853f16cd))))) (q (q (q (q (w 0x293c3eb86bd1702 0x1eb617387ac96cf 0x27fa671c5850e5d 0x2c30b49ff8016) (w 0x27f600589fc8c2f 0x2862033c00b00cd 0x2c54f4a198016 0x291e0058a46953f)) (q (w 0x2e1a532c00b14c9 0x2c3104b878016 0x1f6005807c8c43 0x1e201dc00b0075) (w 0x2c57940798016 0x2266005889895e7 0x2eaa03dc00b00f5 0x2c5e34bab8016))) (q (q (w 0x1a76005869c978f 0xeaa01ec00b0079 0x2c62a43ab8016 0x5be005816e98ab) (w 0x1d5a394c00b0e51 0x18ac49d400b8016 0x5400887e08eaf 0x14b2672c8c70026)) (q (w 0x3240924c7998f2 0x284455a4ce78182 0x165c6334ab58d5e 0x9401185a499d3) (w 0x12d4383858299d7 0x33be30683fa99db 0x1682678c4b50af1 0x33ce3f5878d18ce)))) (q (q (q (w 0xdf630b837d0d91 0x1b24362836f14c9 0x2fa62638be899eb 0x12a67bc5970fad) (w 0x17aa67cc313062a 0x188267dc2270cae 0x27ee2f1825113f6 0x19a67ec725101d)) (q (w 0xda40334cff84a6 0x3406168836986ce 0xb54168814119fd 0x340e11485ee99ff) (w 0x1772430c6a110c1 0xdac19b4d058bea 0x342615086929a0f 0x342e01f83f10bd1))) (q (q (w 0x343621c80eb0875 0x3fc07e80a501c9 0x1f5c3cb8a029a1f 0x2a9e29f8aa69a23) (w 0xff43348c6f0b39 0x4842974d138942 0x345e29f8b009a2b 0x34663f6884113c1)) (q (w 0x167a552c6031549 0x48419d4d1b8bf6 0x347e50885a09a3b 0x14a2690c6e70d91) (w 0x1b9c47a4d2388b2 0x33416b4d259872 0x34a61a186be9a4f 0xc0e0218303151d)))))) (q (q (q (q (q (w 0x2a3e4ef8c73107d 0x2c2661c86eb1611 0x182e30582850cd5 0x2332615c3531855) (w 0x2c2447a4d2b93c2 0x34b62a386c09613 0x14044764d2f86aa 0x277a698c8f50dd6)) (q (w 0x34c461c4d3394ba 0x217455a88e69a63 0x10cc44a83f508b6 0x3494047807700be) (w 0x235c2bd85590daa 0x25458488db1a62 0xbc437788e90122 0x17e61c86f311a6))) (q (q (w 0x231c07b80c71a55 0x1f44278850501a2 0x1abc4158829149e 0xbc4260805f0826) (w 0x156447488d3010a 0x1cc03b86ef0de6 0x152c61c808f00ea 0x25458488db0af6)) (q (w 0x23d469288f10122 0x23b437588f480bf 0x1b1202fcc3900be 0x66c0df40738c22) (w 0x1cda03ac20d0416 0xc1435740778c0e 0x23e0d182d0810b 0x161c55b859f067e)))) (q (q (q (w 0x7040d040918bf6 0x1f461f6840e812b 0x167240cc2ab1031 0x2256415858514ce) (w 0x23b402f84fd11c1 0x231e67e863a80bf 0x234e2c581910b3d 0x137a46bc2ab05bd)) (q (w 0x1ba453b48db880a 0x239e629859c91c3 0x9740ba48e98b0a 0x220212ec3bb077e) (w 0x180c3d648ed8d4a 0x299c5348c688f5b 0xc440638b8c91e3 0x2b0e1c58ac29613))) (q (q (w 0xb7a61cc7ed1531 0x8a42f54c6981b6 0x34961b586ca99fb 0x2c5a695c19d0375) (w 0xb9c0d68bef147e 0x23d4352805e9a63 0x23d62c28aa680bf 0xb52553c3470d7d)) (q (w 0x213269ac0c70622 0xba4163484d8686 0xb945724d37816a 0xb7a69cc35115cb) (w 0x4c01e4d3b8566 0x1e9e02f87a6807b 0x4c0088015104d 0x543ed482780be))))) (q (q (q (q (w 0x34f602f80130022 0x66266cc19d19b1 0x1a940224199846e 0x8de1f48c62808b) (w 0x3322574c49515d1 0x161c6824c6385f2 0x1d1643887449993 0x7a2647c2ff191d)) (q (w 0x8c4f941e9806e 0x6ae01181aa93e7 0x196a41ec08d1079 0x19a32cc6590106) (w 0x2b2a32dc05f0272 0x176445745fd8bfa 0x2b2e46f86bc915f 0x9e401ec05f0079))) (q (q (w 0x34fe024820a9a0b 0x103a6a0c0490419 0xfc21b843908de 0x5400888249a87) (w 0x280a6a2c05f0026 0x302c5734a019402 0x302e1c185289407 0x351e24184690549)) (q (w 0x1d5e49e87571271 0x31526a4c5850b39 0x48a62ac05f0022 0x180c4a94d4b8152) (w 0x353e0d689149a9b 0x12f46a8cc7d0d79 0x2af61728abc9aa7 0x2a326aac2b31259)))) (q (q (q (w 0x35661fe8d57882a 0x48403389fb00f5 0x17c22c84510232 0x1cdc3bc821493f7) (w 0x357612783369ab7 0x2872248c4910f4d 0x75c1044d5f887a 0x358e10785de9ac3)) (q (w 0x15cc0c18b870d2d 0x9041514d6580be 0x35a60be857c9acf 0x2e326b5c0df00f1) (w 0xe7c4664d6d863a 0x1242194d6f8742 0x35ce2e5869a9ae3 0x148c28e81510219))) (q (q (w 0x98c0cb8536821b 0x119c09485f70e6e 0xd245da832d0656 0xd0c15987751a52) (w 0x27b441587a1149e 0x4a6419872d1052 0x1d9a29bc1850b01 0xa141dc4d758e42)) (q (w 0x84c5df4d7786a6 0x1abc2c38c9e9af3 0x35ee52e8d28993f 0x34fa6bec0491a1d) (w 0x57c2964d3f8b96 0x24ea6c0c1671aff 0x4f40c34d838bee 0x15f4341857a9b0b))))))))) (q (q (q (q (q (q (q (q (w 0x352e0ae8d4a8d07 0x114403381130a59 0x11541164d8780be 0xfc422d44558036) (w 0xc645cf4d898916 0x17c37c8bc6973f 0x17c1be86c49b17 0x3636139822a86fb)) (q (w 0x10926c7c6db0bd1 0x17c0098011002a 0x17a413a822a9b23 0x1d0c1ae4d938bde) (w 0x54c11d83b30262 0x79c16282c90902 0x16b416d82df1806 0x27b43bb87931676))) (q (q (w 0x16843f387ef1456 0xb9c0e68585035a 0x17c00a8c128477 0x19c63388cca86bb) (w 0x1dde02f86170bd5 0x1d7a601c53f1559 0xc341694c138ea2 0x32fc6944ccb8186)) (q (w 0x94c12882d8997f 0xda602f83689b2b 0x4a617881290d5d 0x27b455c869f05bd) (w 0x158c5914d979456 0x3042591c05f0ac2 0x6fa608c05f002a 0x161c68d41bf849e)))) (q (q (q (w 0xab417e89d29a37 0x27fe02f89fe9b33 0x27f230bc05f0c2d 0x17c03349fd80be) (w 0x11e02f804680cf 0x2862025c05f0095 0x17c54f4a1980be 0x291e02f8a46953f)) (q (w 0x2c6a532c05f14c9 0x17c5c34b1b80be 0x188602f8620970f 0x4200ac05f0029) (w 0x17c009401180be 0x2bce02f8af28027 0x2f1a5d5c05f1755 0x17c34e4bc780be))) (q (q (w 0xeae02f83aa8d3b 0x1ca20b7c05f02dd 0x17c005472980be 0x334e02f8cd28017) (w 0x340267ac05f19e9 0x17c67f4d0180be 0x17e02f8cf899ff 0xcda67cc0bd09c5)) (q (w 0x1bec67a4d9b843a 0xb4456f82d69b3b 0x36863728cf49b3f 0xdbc6d1c36d00cd) (w 0xd8c1b080669b4b 0xcec0af81249b4f 0x1a26344857c9b53 0x4a6d5c58d13a5))))) (q (q (q (q (w 0x297435f4dad844a 0x4a61c581289b5f 0x29526d8c04b0865 0x5ba52ac84f0b0a) (w 0x1b243628db38c36 0x36de0da82d09b6b 0x31962c18c650af1 0x36e617b82f111f9)) (q (w 0x19a6ddc36d1709 0x14b4294811908a2 0xdcc1b880669b7b 0x1a2c33e825486e3) (w 0x370630f82549b7f 0xcda291c5390a45 0x61407c4dc3848e 0x371e14b86949b8b))) (q (q (w 0x24a6c3c55b1b0d 0x9241534dc98492 0x61a153c20b0412 0xa1c59c4dcb827e) (w 0x191437886e09b9b 0x37463b2873a9b9f 0x1a64348824d0545 0x4400a881e9ba7)) (q (w 0x1b146d98c4a9bab 0x36ce13686969897 0x9726ebc0cb0b05 0x37660b9835113c2) (w 0xcb26edc34716f1 0xd1c5538c45988a 0x20ac5338b029bbb 0x2c0c2fa8c709bbf)))) (q (q (q (w 0x37863728db498e3 0xb62085c1070215 0x29744f04de38372 0x6d46b04de585fa) (w 0x31e458e852e9ac3 0x280e2c68a029bcf 0x31426f4c46f0b05 0x4c6ea4c518e0e)) (q (w 0x37ae31b85aa9bab 0x27626f6c7ff0fe5 0x1aba1c9c393072a 0x14da51ecb3b147a) (w 0x14e44c94def8e0e 0x161c6304df19362 0x2a40724df38bea 0x114457940a982ba))) (q (q (w 0x277416d4df580ce 0x4640a0833a9bef 0x1b2c358870a9bf3 0x2ad26fdc52d0662) (w 0x24fc49e893b1396 0x9540fa81a09bfb 0xcd408c80670366 0x173c6058c790812)) (q (w 0x7d62b086a90ba2 0x7d60fa833118f1 0x24126ffcda50d95 0x260a482c4f309f2) (w 0x2416482890109fe 0x3320fac6a503e9 0x380616882d70622 0x14a4701c5571391)))))) (q (q (q (q (q (w 0x27344e24e058706 0x38262ab8bd69c0f 0x2f5a705c1f50a52 0xf3c6fd4e0d83ea) (w 0x120c70685790af6 0x7d463c8e0b0a4e 0x340c32c84969bf7 0x38360ef81a09c17)) (q (w 0x155c5e44e0f8106 0x11bc21485c11c16 0x6c2078383005a 0x2442705cdfb03ea) (w 0x384e4bf8e118a06 0xf342118d0f0051 0x20412a82a9078e 0x1eb44a140298106))) (q (q (w 0x23cc460892b1366 0x38564e089c70553 0x24a44a082ab0475 0x8ee45e88ef1362) (w 0x8ec45ec2a91381 0x138c014c029036e 0x102c033842f0b9a 0x5c1fa85290892)) (q (w 0xcd40fa83270036 0x31e419886cb0232 0x23be6fd8e0b0d4e 0x26cc4598c6f1655) (w 0x2cae4d4897f1376 0x2702637c31305a1 0xc4c6db4b2b9656 0x2cae59589c69b6f)))) (q (q (q (w 0x1024271802900cd 0x340c595842f0b9a 0xfd4477848d0aae 0xcd40fa8327002e) (w 0x31e419886cb0232 0xa66fd8e0b0d4e 0x24ac4618c8f1285 0x1c3434b41f5938a)) (q (w 0x7d44e3470d8546 0x38142e3802c83eb 0x3402477c0290036 0x2b7c6878c19036e) (w 0x19c1ce818b09c6 0x381637785789bf7 0x102c21785cb1bf6 0x15844f284490906))) (q (q (w 0x31e408c80810036 0x347e68f86ae9bf7 0x7d2705ca111165 0x16f43554e179642) (w 0x6c29484490816 0x386601488ef1bf6 0x1a5a70dc30d1481 0x38621e3c3cb078e)) (q (w 0x23bc0148dfb1c12 0x37ee27d89a891df 0x6b44914e0992fe 0x38662d088af1276) (w 0x171c7044e1d9642 0x1f9a70fc5290aae 0x73406b82f31b2e 0x26cc4888415115e))))) (q (q (q (q (w 0x25fc49589bb138e 0x387a598cb311b2f 0x171c205846b13ca 0xa6014801b11de) (w 0x18c477c1230a5d 0x6c00b840f0706 0x252270fc0290102 0x291c3654e21897a)) (q (w 0x261c2c689849c47 0x389e25e89889c4b 0x34c2714c58d0b55 0xab45404d31868e) (w 0x38765338e1c9503 0x38ae091813909c5 0xa4040801718f2 0x13ec4d240299c3e))) (q (q (w 0x387e4e68c7992f6 0x33c2716c1390245 0x15bc4ac4e2f8e0e 0x23be00b88ee9c63) (w 0x38ce0b3815f0a55 0x1abc4e248ef91de 0x271271ac7ed1062 0x20c4495896d010a)) (q (w 0x38de59085a10fda 0x271471cc4f7131d 0x38f638386969c77 0xa1c31583431685) (w 0x25644dd896d1382 0x38fe49589c71366 0x103c1c1806311dd 0x9cc2f548ef8036)))) (q (q (q (w 0x2144b64e4184f6 0x28ac4fc40859256 0x270445981cd0fce 0x24ac4e389b31376) (w 0x39162e08e3a9c87 0x382e4e38e0b0109 0x340c71b81a30341 0x27041788ab49c8f)) (q (w 0x172c724c9bb12da 0x391e68189c51c8e 0x1aba725ce491389 0x13e44864e4d9b72) (w 0x88c3d38e469c9f 0x59c00983a30732 0x26e42fa89be9c8f 0x349404a4e519146))) (q (q (w 0x391c2e685c71c86 0x1e9c11183a31c8a 0x340c29481670026 0x103c1c1802d00ca) (w 0x23bc014801b07ea 0xe8c1d28012812b 0x391611181a091df 0x38ac6f3427784ee)) (q (w 0x390403f8095002e 0x391e280897e9c57 0x2442729c1851a1d 0x2ad2289c9a90a26) (w 0x39564dd89c105d6 0x395e4bd85031219 0xa46c08e2b0025 0x382e70589c49c57))))))) (q (q (q (q (q (q (w 0x382a4bec50112f9 0xe641fa8e4b0b7e 0xe8c6f383310d96 0x38ac0148d810026) (w 0x36e471a88b29c97 0x391c4e24e59938e 0x396c2e58e169cb7 0x19c0d982549c2f)) (q (w 0x385c72185cf0812 0x392c4e28e591522 0xe64136827307ea 0x4646c080130746) (w 0x379c19886cb0052 0x102a70bce2b012a 0x392e2e3869708de 0x19c72cc1b704a9))) (q (q (w 0x392c6db85d30812 0x3976353801b0d62 0xaac1738351163d 0x24ac4d9896d1186) (w 0x398611d8e5f9286 0x27044b68d191165 0x17244e38d199286 0x1a9c72e8e619cc2)) (q (w 0x9cc13d83f51c2e 0x464193839904da 0xe8c6f383310d96 0xa404a8d810026) (w 0x36040098e411c56 0xfb401640298052 0x1941c240958852 0x11bc34b4e1780c6)))) (q (q (q (w 0x10ac23784109c57 0x104400c886e9cbb 0x22cc4e34e63805a 0x399627b898c9167) (w 0x399e4c68507134d 0x26cc46188f51351 0x23d64c7897f138e 0x1afa734c9d51a51)) (q (w 0xf242c14e6b9146 0x1b5c2e38e3a9cdb 0x9b413d8e5d0d2e 0x38b2737c07f1cc6) (w 0xf2c7364e2d814e 0x271472a89429cdb 0x39c62e68e429cab 0x39d671d8e738b82))) (q (q (w 0x14a41fa8e6f0dba 0x1fc1c1852f1cc6 0x39de36b86c49cdf 0xea273cc4f71389) (w 0xe0c2948e6f1cee 0xf161e286ca8753 0x1b1273bc3c30b05 0xea673783a9078a)) (q (w 0x54008886f081d 0x2524283894c878b 0xf161e2852e90df 0x38cc1d7838313ca) (w 0x22ca1d4c3a90706 0xbc44ae4e359c6a 0x38d44e28e6f89ee 0x12ea71ac6970d62))))) (q (q (q (q (w 0x26cc4bf87e71456 0x39ee4dd89c11166 0x38d671a8e3b0d4e 0x171c2de85cb1c6d) (w 0x19c12a81a31cea 0x39741fa8e350806 0x272c17289689c6b 0x1ec3658e349c6f)) (q (w 0x14bc09083310232 0xe641d1827304da 0xea41c1802904f6 0x39d60e689f89c6b) (w 0x173400e835d1a7a 0x13dc60885c70b82 0x17ec45587e71456 0x3514016882f103a))) (q (q (w 0xfd44f280150022 0x20ba455c3831c66 0x380c6ea4cb39966 0x22ac1c18e330a52) (w 0x33c07a8d969cfb 0xf3421183c70152 0x6ec35886970546 0x1942978529092a)) (q (w 0xb4208804d002a 0xfd42e385c90b76 0x22ac1c18e331cba 0xa41d48e351cfa) (w 0xfd4739802c81eb 0x1a9c73888f4878f 0x302c1e380150aae 0xfd44558e7d01ea)))) (q (q (q (w 0x38d41c18e330052 0x1b2c198852e81eb 0x3d61c183a901ea 0x57c1d4ce2d09c5) (w 0x12da1e3c0f51bce 0x254a25bc42b08de 0x22ae4a88955156a 0x26ca47ac3a91bcd)) (q (w 0x2b3c2944e359aae 0x39f617589429ce3 0x270c4de8ddb127d 0x24b26edc955136e) (w 0xfbc03e4d4f9a9e 0x101470f4e7f963a 0x3752741c8991d03 0x1b742944e858aae))) (q (q (w 0x172459881bc9d0f 0x174c0dc8e609663 0x95472d86a71662 0x1ec202840700ce) (w 0xfd474383ad04da 0x46419a83271b02 0x48473f83310d96 0x3d41e380291bce)) (q (w 0x39867428e829663 0x1a9c3588c4f1655 0x121c202840700ce 0xfd42b38899092a) (w 0xe641ce8e611d0a 0x1b2c73f85291662 0x379c09083310232 0xa407a8d81078e)))))) (q (q (q (q (q (w 0xf1e04183a681eb 0x23ea569c2ad15a5 0x17dc4e04b318a0a 0x13d44bf4e619376) (w 0x20ba742c98f1d07 0x540088e8789ee 0x3772744c9c90aae 0x123468a4e8b855a)) (q (w 0x39fc2944e8d8022 0x9ec2f44e7f9412 0xf161c183c49d1f 0x3a3c1e28ae90a51) (w 0x283a1e2c3831c66 0x25644a186af055a 0x39de3828e7695d3 0x14b2747ce4101e9))) (q (q (w 0x444454e918752 0x360436e8e909d27 0xebc01480f5078a 0x1ea1e2ce8f1b02) (w 0x197a74ac27b13a2 0x32cc74bc5c70b82 0x125400a802d00fa 0x14a474a85e90dbe)) (q (w 0xa41c18e331a2a 0x17aa719c3c501ea 0xbc435746db8db6 0x36f411086da9d2b) (w 0x1c2a36dc0f5078a 0x15ec2bc83cf0cea 0x1f474b8c111116 0x10ac36d85eb00f6)))) (q (q (q (w 0x8841988acf0d96 0x28246de852d0a52 0xf1407a80291a46 0x141448846db9b02) (w 0x2a443968c289d33 0x1eb42ce88cd0fde 0x173400e87af0c06 0x351444588210b8e)) (q (w 0xbc01c8c5f0712 0x1aa469e86c50b0a 0x209c4e885e9159e 0x1b5c36f85610ab2) (w 0x3d401483f5073a 0x1b6c7478e8d064e 0xbe7198d81078a 0x2b3c29783350bdd))) (q (q (w 0x1b7c202881e8dbf 0x3a3c74680f50052 0x38cc6c083c50db6 0xda416b4029805e) (w 0x3d627b8986805f 0xacc63043c58bf6 0x1b7e27e89a68db7 0x3a4a3f7c6a91641)) (q (w 0x274600a89a78026 0x20c1d74c299646 0x38ce70d88809b03 0x36ca747c37105a5) (w 0x27bc4944db384f6 0x27be4ab89b11386 0x3a4e1a38343125d 0x2b5a74dce4f1315))))) (q (q (q (q (w 0x1bcc29b4e9d8566 0x3a7e0d0807a8a6f 0x24ea6c0c0811b01 0x2442750c93d1602) (w 0x14264d4898f0a12 0x197a4f8c2f513e1 0x8842f585ef08ae 0x38744154ea39c82)) (q (w 0x3a9635485d09c3b 0x3a9e7288a070d5d 0x2e3a442c88518bd 0x102a5c7c5610caa) (w 0x9b412a4ea98b96 0x171c2054eab84e6 0x125e2ab84969d5b 0x2ca2757c30f05a5))) (q (q (w 0x387a758c6c1155a 0x2b3c2948eb38ab2 0x3ade2ac89c89d6b 0x2c8a75cc3830a52) (w 0x20458e4ebb934e 0x27ba75ec5291d22 0x24a44b582f50716 0x302a4f7c9571386)) (q (w 0x23d44e44ebf9d7a 0x381247acebf0ac6 0x440914e058ab2 0x15842b18c289d83) (w 0x3b1614c86969d87 0x3ad42158e0511e9 0x3b1e0d6894091eb 0x15e2764ca911101)))) (q (q (q (w 0x55c07d4ecb8856 0x271207fc0ff10aa 0x2a4471c41578a26 0x2c844e281f50a27) (w 0x387c2de85cb02ae 0xea429741f591ea 0x21562ab8b1d0ab6 0xb2766c50111fd)) (q (w 0x7d675f81f510aa 0x16b242ac18519d9 0x318451589ed10c2 0xacc3f381cd05ea) (w 0x22cc46189b31256 0x2c844ac89c5138e 0xfd40fa85bd0b96 0x29c27141f591ea))) (q (q (w 0x3b3e0b08e2c91eb 0x2724768cde709c6 0x7d466d8ed39d7e 0x35561558d5483eb) (w 0x1e276ace2d05ad 0x196c0538ed797fa 0x359a76cc52d1d22 0x3b64368869704d2)) (q (w 0x17ac228838309c6 0x10ac0fa863f0bd2 0x8aa76dceb50b96 0x158c14c85eb0026) (w 0x1bc43708c4f0d2e 0x279c75a842b1db6 0x3ad60fa863f0052 0x30444668e931819)))))))) (q (q (q (q (q (q (q (w 0x3b6e008835d1b22 0x22dc76ec0171b25 0x1942948edf8a5e 0x3b86207838300c6) (w 0x2b3c2ea863d0bd1 0x14a4767852e9dc7 0x19c5fe881e9d9f 0x1ea772c0c90182)) (q (w 0x8ae033822b017e 0x8ac10d8edb1a89 0x3b9e2f58ee51b5a 0x102477386431ba9) (w 0x3b842718ecf08ae 0x3b9e0fa8ee31d6a 0x2eec774ca370d5d 0x15bc4aa8d4f129e))) (q (q (w 0xfd476c855b1dca 0x3bae7648e309dcb 0x156c7754eed9d96 0x3b9c77286751dda) (w 0x16f4770840909c6 0x3b9675a81f51dc6 0x19a773c3830bd1 0x44c08e8eeb9dae)) (q (w 0x2ac76b870c9ddb 0x3bb429681650ab6 0x1c3660f845100fe 0x1942358edf1ce1) (w 0x3b9475485cb00c6 0x223c34b4ed783ea 0x3bbe10f85ee9dcb 0x17aa778c1650155)))) (q (q (q (w 0x86c6ea4ef39b5a 0x3b3c22b8ef30456 0x3b9c20485eb09c6 0x3bd60fa8ee31d6a) (w 0x3bd432186411ba9 0xcba77aceb503ea 0x3b3c2714ef7868e 0x172c235802d1df3)) (q (w 0x3bd677a8efb9d52 0x24b44a782ff1dd1 0x15bc4aa89151a9e 0x3240608eea9dd3) (w 0x14b4271855b1dd2 0xe0c75a83f51dda 0x2b3c2de84511d52 0x3bae0fa8ef5183e))) (q (q (w 0xdc40338e5900f1 0x33b272cc0c90182 0x39642714efd82fa 0x19e42f38efd1dd2) (w 0x2b3c75485bd1dd6 0x3bd460f84510706 0x3b5c75a81f507ea 0x396605e88808cf3)) (q (w 0x5041bf82450eed 0x3b9c20484e302de 0x1cc54f86cb0cea 0x3bec0fa8ee30cf2) (w 0x138c2b18e2c83eb 0x3a9233ccebd1bce 0x155c0094ea583ea 0x123c58e4eb58ab6))))) (q (q (q (q (w 0x3af67688ebc9daf 0x3ae2752cea51c76 0x171435546798cf2 0x37f233cc679005a) (w 0x6e41684dfd9c6e 0x3a9475e86789dcf 0x27564ea8aa68cf3 0x17bc60f8dad1b25)) (q (w 0x2e4c207838300ca 0x138c2d88ed89b27 0x175c2e88d930812 0x30e2752c67903ea) (w 0x24b46a685a505fe 0x15bc4e289151a9e 0x2ff4033456f938e 0x30406485b11132))) (q (q (w 0x3a94354856f09c6 0x17446c9840907ea 0x15be33c81f50bae 0x18c32981611d81) (w 0x102c73885e90a5e 0x5862e28b93159e 0x6840fb80fd1101 0x5742f380790366)) (q (w 0x3b6432d80a702aa 0x102421784e31d22 0x5840fa85cf1816 0x19e429685290ade) (w 0x26b454289389817 0x47403c4ea5929e 0x195c10d85ea9dd7 0x3b6403f865e9deb)))) (q (q (q (w 0x14a422b84e31d22 0x3ec18b818a9df7 0x6cc0d04eff81ee 0x4c57e801c9e03) (w 0x1ea57ecd451a7a 0x3144404f039de6 0x2bf60088afc9e0b 0x24f4783c2eb058d)) (q (w 0x4c0ea81a09e13 0x33e44458dad0366 0x138c78280671102 0x302c2b189c90812) (w 0x173c214842b171e 0x7d433c856f02c2 0x2104553893e9e17 0x138c41087ed0182))) (q (q (w 0x16143018ef30b3a 0x270c4d789bd0cae 0x3c362b189551646 0x3c32787c0131115) (w 0x2e3c1fa89c91e16 0x173c2148c0b0856 0x19e42b7816103ea 0x18c0328ede8853)) (q (w 0x159a5c7c40f0706 0x302c214889d1736 0x7d433c856f02c2 0x19c78284e29dbf) (w 0x138a782c40917fa 0x197c78288991cb2 0x2e3c76f808100fe 0x5842e78c0b0852)))))) (q (q (q (q (q (w 0x10a633c81f50ade 0xe0c2bd81551d21 0x39c4294852d0856 0x3a441c1456f8ab2) (w 0x8ac2714b8f8a52 0x194c77985eb0436 0x175c2048dd50457 0x155c0fa8d9302c2)) (q (w 0x19e4214856f171e 0x17a413a85ee8cf3 0x302e28288f8971f 0x10a42b786790d55) (w 0x14b42158c748cf3 0x10a433c855b1ce2 0x3dc19288508853 0x1b2c37f857506fe))) (q (q (w 0x48c6a580170d8a 0x18c032842f0b8a 0x3b44355840f005a 0x155c58e852f1d9e) (w 0x10a475f8ed30ab2 0x3a4435485668cf3 0x214633c8b931b26 0xea6a5c38b12b9)) (q (w 0x1b44388403b814a 0x10243628e911c46 0x7d442885cf1dc2 0x48a052c6790852) (w 0x18c032852f1dba 0x214633c840f0706 0x23346088c0d06b9 0x58411580111b22)))) (q (q (q (w 0x11440b78557067e 0x29474884e31d9e 0x10a442886cb0cf2 0xb8c57489c482c3) (w 0x17443bb8d050406 0x92c127824502c2 0x2b3c033816f085e 0x2b4767814108a2)) (q (w 0x3a4419f855709c6 0x2942b788510d96 0x29621481f50cf2 0x3b620b0ca0f0d5d) (w 0x2c7422885630d9e 0xe0c27186c50102 0x8ae21480a5183e 0x1c442ad8c750a59))) (q (q (w 0x291c21586c50456 0x2c742288acf0d96 0x7d40528081183e 0xacc3eb40a58852) (w 0x8ae6e881b083eb 0x2c7476b85610dc1 0xf8418b8b4e8853 0x2bd4294456f87ba)) (q (w 0x21460a08cd48cf3 0x2e2a507c4151571 0x18fc3704ab98276 0x45c77a806695d3) (w 0x18fc7764af58022 0x3284296846b163a 0x19a5a7c5630102 0x98410b4b8b8226))))) (q (q (q (q (w 0x2d1a130c32f065a 0x303674d8b4789ee 0x2c7266ac14f021d 0x364e296852f0ac2) (w 0x17ac6828e9f0cbd 0x115c2ab85289ba3 0x250c17e896c9cb3 0x36b66d68dd09d37)) (q (w 0x330274fc29104a9 0x3142714cc188ae 0x331c0ff83e09da7 0x3b6625e898e83ff) (w 0x3b764b485f71a51 0x271c4b68e611a51 0x14fc4a44edf92b2 0x25624a6c957129a))) (q (q (w 0x360c49e4c07980e 0xb541e882d69b07 0x3b862fb866a87a3 0x3b32097c12f077d) (w 0x2aac4a24f058a0a 0x3c2e3608e93125a 0x2522593c1cd164d 0xc540664f0d89ee)) (q (w 0x318a788c2d705a2 0x213c49c4c638c06 0x34c2789c92112c6 0x1a940524d318c06) (w 0x26cc3ca89c09e2b 0x204716479592b2 0x3c5e7678de7163a 0xb5278ccad91225)))) (q (q (q (w 0x3b646304f1b8d6a 0x27042c286030566 0xfd44ac89c71366 0xb42e085c71e2a) (w 0x1ac46324f1d814a 0x324548842b1e3f 0x3c860528f1d09c6 0x1c141ee824905a1)) (q (w 0x19c790830f06e2 0x29427180290192 0x25b2790cf1d0812 0x318e495894318c6) (w 0x27044958d311285 0x17347908959138e 0x34c60528f1507ea 0x34c4767cacf1d9d))) (q (q (w 0x3b3a698cf1d09c6 0x3c742718d310b8e 0x1fac4534d31814a 0x1e563ca89c69d9f) (w 0x3bec44c889d17f9 0x19c0608d311e2a 0x3c7420484e30192 0x227678e84e31e2e)) (q (w 0x1ad478d824f05a5 0x34c444e8e309df7 0x227605285cd1e2a 0x2274698cacf1df1) (w 0x171c698489d9e3a 0x1a9c0528f1d113a 0x1ac4362489d814a 0x296052889d1a63))))))) (q (q (q (q (q (q (w 0x27e44d78e9512c5 0x2de441f87f514c2 0x17a45c7865e913b 0x37d631f8df49e2b) (w 0x316e1af8c5b1a4d 0x4a693c50112e9 0x18ac6e64e459c8a 0x24ac4b689bb1cc2)) (q (w 0x37364e389b31382 0x14a278ec4f71309 0x7546ea4f218ab2 0x156c2954f239c8a) (w 0x125c791452b823e 0x207c68181b50cb2 0x397468a85d11e42 0x2941c1852b012a))) (q (q (w 0x32ce6818cb29e43 0x1982791ce051c15 0xb641ec8e3d04ea 0x3b2c19b80cd0aae) (w 0x33b4383835f030a 0x381465980631e46 0x3c8401685cb1cba 0xe0c6928d15081e)) (q (w 0x19861fa80a50052 0xcdc791c35f1c15 0x32cc33081bb033a 0xfd479085cb1c0a) (w 0xb401483831a2a 0x1940528d251cba 0x1a5a330c9c9081e 0x4c7228b5b04d6)))) (q (q (q (w 0x2b1656288ae9e43 0x2941c18d151965 0x3c962d8827c9967 0x3c9e00981db0446) (w 0x382e2e283f51c15 0xcdc68a819d18b5 0x1ec1164c5b86be 0x382c1af833718b6)) (q (w 0xe0c68a8cb31d72 0x18c0528d250052 0xb4330840f00ca 0xcfc1af8dcc8cc3) (w 0x125c6ea8223066e 0x14ac40f8d030cb2 0x316e68a8d250d4a 0x13ce41784f31045))) (q (q (w 0x32ce19b819d1e21 0x26e44b5862b1599 0x39ac49489b1137e 0x1fb453388411026) (w 0xd7c5908e510b3a 0x13cc6818cb3067e 0x171c2e685c118b6 0x397404a80630cc2)) (q (w 0x34941fa840f005a 0x29401483831a2a 0x207c2ac8e7e812b 0x19c19b8221043a) (w 0x3242e7840906d2 0x87440f44f38182 0x19861b48067066e 0x32421584091c0a))))) (q (q (q (q (w 0x316e27184f30182 0xa5c19b82cf0405 0x6d4009822303aa 0x32ce4058820859f) (w 0x39c460f8557059e 0x316c56785d5008e 0x138c0608a9109e6 0x208428287e0859f)) (q (w 0xda40338337043a 0x3040648a910812 0x75c72244f389c6 0x307c2ab8cb3036a) (w 0x13cc56785d71ce2 0x25416784e30182 0x3192279c029014a 0x3c9c009868b0532))) (q (q (w 0x3c1441047e18aae 0x39c460f846f0fc2 0x13cc2de8acf0816 0x2a440528029059e) (w 0x25427180c10192 0x20846538822859f 0xda40338337043a 0x13cc204851089e7)) (q (w 0x138c06480c1059e 0x29404a80291522 0x13ce2fd8964859f 0x1982288c35f1c35) (w 0xd7c78f46618812 0x207c0098223066e 0x39c460f846f0aae 0x2943308acf0816)))) (q (q (q (w 0x32401486a51522 0x25416784e30182 0x32435286608fc3 0x2d4415146618182) (w 0x172435886b51c96 0x307c2b38083092a 0x3245b2840b00ca 0x2b3c3528d031656)) (q (w 0xa427186611ce2 0x25469287e11522 0x226416783f5014a 0xa43308e710d4a) (w 0x3043f080a5059e 0xb3c353809509c6 0xb3e114833c812b 0x2fc2330c35116f1))) (q (q (w 0x3b1c49446b18c06 0x7c60f8827c8fc3 0x208e2fb8a1b16f1 0x270449582ab15ad) (w 0x286e10e81a09133 0x76e72281db0025 0x704354881f1c06 0x171468a8c1f0a52)) (q (w 0x103c016838300ca 0x3b0a016c0a5012a 0x286a5a8c55900f6 0x87419b824f0b66) (w 0x4642eb840900ce 0x7ec7924bf19bce 0x155c00981db0446 0x17147388e1f03ae)))))) (q (q (q (q (q (w 0x484354881f17e2 0xa40168de7023e 0xbfc68f402d814a 0x20743d78587035a) (w 0x7ee1fa88210fca 0x24ec49181ad165d 0x155c70f481d936e 0x1940e081db17e3)) (q (w 0x16fc68a81fb0816 0x39c45678c1f012a 0xb6052802d0b7a 0x1aba0e0cd15103d) (w 0x1ebc41282ff0d62 0x282441087e5003a 0x138c0a08338803b 0xe0c293822100ce))) (q (q (w 0x16c40e085eb08d6 0x25401483f5003a 0x7601686a9014a 0x171456785b10bd1) (w 0x1b2a00ec02d003a 0x2946de81fb86da 0xdbc23580668d63 0x16c43658dbb0bd2)) (q (w 0xb40528029003a 0x16f42df8ee2803b 0x4c08f833c8b63 0x33342d8801d0452) (w 0x294014802d1726 0x26f444e89c2803b 0x464033402d936e 0x16c6294852d08d6)))) (q (q (q (w 0x16c458e821d1c1d 0x12dc790489d8a52 0x22742b085590da2 0x2d4225bc0a5169e) (w 0x29473f8beb1a2a 0x39fc5f58d15103e 0x3a9c016489d814a 0xcfc1b683611bfa)) (q (w 0x6cc50d83370386 0x2c841fa85b1043a 0x26dc56289c2805b 0x80c1718ea7169f) (w 0x102403381b3051e 0x46459083f51d72 0x88c19b833f03aa 0x47c01685610026))) (q (q (w 0x10244e44b939b26 0xcdc5c9836d00ce 0x15842ac80130446 0x17442e7842f005a) (w 0x227400e80950052 0x2946c98119023e 0x8746ae84b6805b 0xdb605280290b62)) (q (w 0x12de32686f11d89 0xcfc11d8ac51039 0xfd47618223066e 0xdb43db8e05064e) (w 0x25401485d50856 0xb4052889d003a 0x75414b827c86db 0x2794009864d0446))))) (q (q (q (q (w 0xb41b685cb159e 0x2940148d93023e 0xb600e86ab113a 0x2c8470c87e10b41) (w 0x2d3c471882b14ce 0x26ec56289c686db 0x238c0d68a36913b 0x20843f287db0f5e)) (q (w 0x2eac5ad80128fb7 0x28241b0824f0fb6 0x7401483f5066e 0x14b408f852908ae) (w 0xb40528dbd0442 0x30e457e47e5812a 0x47c67d8c111396 0x28241b0824f1ba2))) (q (q (w 0x3aa419b8221023e 0x11ac22b82210fca 0x14a42968dbd0d62 0x29404a802907ea) (w 0x3a32358c02d003a 0x1f962b18121001a 0x28de29783330bdd 0x50440f8ef11d19)) (q (w 0xcf4110822700ce 0x2d6e51b8527059e 0x7045c9c5270671 0x18fc5c985e89873) (w 0xb405280291872 0x2940148b530d62 0x1c347464c5b805a 0x19c1b181410fb6)))) (q (q (q (w 0xcf411082270bce 0x19a386ca370a4e 0x17ac3ed822106c6 0x3694386863f0fca) (w 0x1c361fa8a3708d6 0x1f6e6818527059d 0x2542ea842b0e19 0xb435887db003a)) (q (w 0x1c3662d8029014a 0xccc2f6863f103d 0x3aa42358d150a5e 0x1ac43ed8c5b0e1a) (w 0x17b601480a5005a 0xa40528b930d61 0x34545a88f148e1b 0x1ac43ed8cc10e1a))) (q (q (w 0x17b401480a5005a 0x1f94649401d803a 0x11ac3ed8b5b0ab2 0xa4358801d146e) (w 0x30e200ec02d014a 0x1a9401480a516a6 0x3a5c567402d803a 0xb45c28dbc8bdb)) (q (w 0x2c3a016c0a50052 0xe0c6d384e30282 0x29404a846b0a4e 0xb40528a370052) (w 0x17aa04ac01d1a62 0x17b622b807b0bda 0x2942f681db1b59 0x1a942358ead08ae)))))))))) (q (q (q (q (q (w 0x36f408f8333049e 0x25450485290a5a 0xb600e80a5005a 0x88c00985571c11) (w 0x307c2e381c1066e 0x2fac0e0409597d6 0x2cac2048bc88bdb 0x19c00985570d4e)) (q (w 0x17b419b821d0446 0x46460f83f5012a 0x2a3204acbeb0a5e 0x2522f6c4150c52) (w 0x366c2d840958d4a 0xa436580951cfe 0x256016801d014a 0xcfc35383f51139))) (q (q (w 0x1a9400e8095005a 0x7600e8d31003a 0x307c6608b8f0029 0x9d47158066805b) (w 0xcfc44e40958432 0x254358c337014b 0xfd42ea870d852e 0xb429781190052)) (q (w 0xdb23edc01d07de 0x9541b6c33f1b4e 0x19c0de82190526 0x543ed84030b96) (w 0x46400d83f50aae 0xfbc2978c1f005a 0x125434b47db803a 0x86419b4487890e)))) (q (q (q (w 0x387a5a8c015146f 0x90419b47db8fb6 0xa4c12a4b5b890e 0x6f45ad80150432) (w 0x172c033836d0036 0xa41fa87db0806 0x14bc60f802d0232 0x521b6c01d07de)) (q (w 0xfd42ea8bf10e1a 0x121c00a470d8052 0xda419b82190482 0xdb4386840300ce) (w 0x307c01681190052 0xdb600e83ef0a5e 0x952243cb5b0029 0x1c362438293012a))) (q (q (w 0x1f6e00d822d066d 0x192434b8269066d 0x1c34033846f0fb6 0x9f2386c01b037a) (w 0xccc033824b0b66 0x1c345f880150c92 0xb42de85bf0052 0xfbc60f852f0232)) (q (w 0xe1a2d9c36d003a 0x16cc032846f1d8a 0x1c345f880150c92 0x307c01681190052) (w 0x16f400e83ef0a5e 0x8b22d9c36d0b7e 0x252243c01b090e 0xcdc243809584d2))))) (q (q (q (q (w 0xbc417a8916890f 0x16cc79184868e1b 0xa41fa836d0b7e 0xb42978119183e) (w 0x521b6c01d07de 0x19c6df82191c06 0x17540de8403080a 0x7c412a44038036)) (q (w 0x101c71d41f18432 0x2fc400a81f100ce 0x19d401484030b96 0x142c4b944038d16) (w 0x90c03344878a0e 0x38e4171840705a2 0x22cc3f688310d5e 0xfd42018337138a))) (q (q (w 0xfd405244038052 0x396a201c1190806 0x14bc1b684030b7a 0x741f7802d183e) (w 0xd8410c8e9e86db 0xa45f88b508807 0x4642038067080a 0xda46d38d188b67)) (q (w 0x101c1fa89c70b66 0x14bc60f836d1c76 0xdb600e83ef005a 0x15642d9ce811391) (w 0x368a1b6c01d06da 0x38ec33ac6cb080e 0x741f7852f0232 0xdb433a8eb706da)))) (w 0x741f7852f0232 0xf8414c801486db 0x345c7070aae 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,1153060607526346949),(6,1148547110146531482),(7,1144045709878091934),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1062977619862528194),(19,106663500726409),(20,1062977619862528191),(21,12080996517),(22,1062978719374196931),(23,918837140468826260),(24,145140366901257),(28,106663500726289),(29,106663500767381),(30,113261375971486),(31,126457663250626),(34,16711622709),(35,13423018121),(37,11275534473),(38,13423149193),(39,76473302905768810835624082),(46,15089778950057228369924),(47,136901614280841),(51,13691617436),(56,14794640053176776130566),(57,140754468872427),(58,70124486750212318741995656),(59,117269973957713831009583108),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,1693493110754312313),(68,10625756950164884652056),(71,103366442524709),(72,14021128878653820608619),(73,1080961229026328744),(74,633898146602496996889710649500),(81,126033542186047456325828627),(82,9372081025208846622788),(84,1269911),(89,8892375602350102462600),(92,10182981046451145187346),(101,1080978823360118984),(102,954848893111279762),(103,116560313409685),(112,10201784466),(113,10604445847),(114,10604437650),(117,126457663250629),(122,128657088520298),(127,64382089111542030467760264),(133,15121510078609214046209153087049875460),(134,7018411948854286449054533474811925),(148,37783396483965495401381892),(150,11806208975238511067165),(151,96717496956335008839499805),(171,139654621560984),(176,4464382312605236477972),(183,139101912670389),(186,11216124826914795126824),(195,864779649745649816),(196,1008894837821505688),(197,1008911880453079196),(198,1008911880453079192),(204,1342132618984276011),(213,188186834760201105790816354310),(216,10773132750418941878306),(221,94569275629730),(222,98967322140834),(223,103915929772194),(224,9371932388826541416610),(227,1612349146650714147),(233,10847144907794660253730),(237,8523323606392395554974),(238,126455112851618),(239,126455515512999),(240,126455515504802),(244,255037108223340089959562477572),(248,39549320100205198233345256197312585897),(250,229254751731771),(253,139104060137645),(255,348491351827688466473360792531717449916576),(277,1541591888941272553707278082113540),(283,1459212463790161989),(285,76170812948735844625711162),(302,6491123774564741343056225133461536),(304,6369414459848786694579663816376346),(305,11806208974138999431207),(315,860290344910356643),(321,13577366650333440614441),(324,11215908654132681343016),(325,6166585413865649138679527527186440),(326,9187383865151929393302),(337,864788446912544936),(338,1080987069898670284),(339,594281343638898662748470952072),(340,76775275858543159280541754),(359,1058450378587398298),(385,89464679944441726964629529),(418,11363613216609780801565),(420,1711436585461309485),(429,1541621604640814286542195166150660),(430,7600842277073078861864),(436,112162871140533),(438,74962108728771123162423483),(440,112163139592373),(445,9187564030580252770440),(446,140754468823221),(448,1135012671898730676),(449,14228742341),(457,14462598669197799194630),(468,117110471901339),(469,140754468716763),(482,1053958869426839661),(483,932350688801276062),(488,869294245764432020),(509,1603340847549096009),(512,11953868503918762827842),(513,8707732500335073534116),(517,112163609419970),(518,126457663258823),(519,116561924366530),(520,116561924391109),(528,126457260597442),(529,1121502422638174372),(530,873800593164091450),(532,77380661348776582005170366),(554,7637866384454172639403),(575,12175351037690066329669),(578,72544109475046431921832072),(579,123158725075029),(584,1004412131129745566),(587,71939388288306286689861830),(593,12396644407632502292552),(603,9408924974858399916207),(604,1153058407294771353),(605,1612350796187099209),(618,881506398395621404264207106084),(622,762599174861357561160967536676),(633,1053947874310463552),(644,139653010849944),(648,959372836052836505),(649,139650124685433),(655,104575662488404121520398365),(657,104576695492558151838416922),(661,1013430326239125663),(667,9408852909567780593817),(674,1711436585125978189),(695,633893007081312119729128022171),(728,999919527021469868),(729,136354475843779),(732,8892389116999288537254),(758,1076419691482259524),(766,195720250826797),(773,13577366650333440778285),(779,139104127639708),(783,138554573168874),(784,1071985916682657962),(812,1144046262788374758),(813,112161730027669),(816,14020088508102268690485),(824,8892407134146174632096),(826,76473265913203121821540508),(828,1148547663123931338),(833,1085497817425494176),(836,8892380105951139209376),(837,40047557467368865702075567315839352990),(846,9445872496855834173626),(849,237501088940082),(856,628949710917721060163282354244),(867,1148557009375559868),(877,486442641329258555),(879,138553498501241),(886,954869236425367636),(902,105564391546937),(906,14351864145614343290884),(907,1603340847549161545),(908,14499438098204019703812),(909,1541621601013594069809542570573828),(910,14647012050793696116740),(911,14794586003383372529668),(912,14942159955973048942596),(913,14794631044877875544068),(914,15089787958356128956422),(915,4612194985665668808784),(916,1153060606049755323),(917,3481897),(918,3547457),(919,227055728476210),(920,213310087823369),(922,138554371817629),(923,14315015698961427202052),(924,14499483139698522718212),(925,14610163604140780027908),(926,233103042428978),(927,14942204997467551956996),(928,231453774987314),(929,14351918195407746891782),(930,569483248557709473859642834972),(931,14610172612439680614406),(932,235302065684530),(933,869297544769216676),(934,3514711),(936,3219733),(937,3252501),(939,8855491124149307170868),(946,3252517),(948,3350821),(950,3252519),(951,3350823),(953,15347943297296510533668),(954,1711436584052072507),(955,1139541563380416668),(956,3186987),(958,17614096474918247351157474233877225490),(965,563016477834649641),(966,3449141),(968,29621708139352918277373974),(969,3547445),(970,76776087785532469500395688),(972,3449143),(973,2941239),(974,3547447),(975,3383611),(976,3416379),(978,3547451),(979,113262516822174),(980,1950089428332757014),(981,3187007),(982,309519165776039699101331357702),(983,873790697559441448),(986,3088705),(987,140204713058540),(988,3383643),(990,3219781),(991,3252549),(993,3187019),(995,3318091),(999,63140865368408026115770579546793967620),(1000,116561924382917),(1001,3514715),(1002,3416411),(1003,229254751731762),(1006,1947341606001797778061369811271684),(1008,1135006073419169829),(1009,3514721),(1010,9408897946114548261011),(1012,544994935116857380),(1013,3449189),(1014,3481957),(1015,17114677347),(1016,3023207),(1018,3449191),(1019,3481959),(1022,3383659),(1023,3416427),(1025,3481963),(1027,3187055),(1029,900826588974825593),(1035,3481969),(1036,170428463489049),(1037,227055728476213),(1038,9150639001840063955004),(1039,139650997174418),(1040,1116999371088609400),(1041,37783101322572609528234026),(1042,1135013769598091388),(1043,927847088032825408),(1046,563016481458847800),(1047,954869784503271508),(1050,107605171330657843182632964),(1051,484580037162635844347011856612615077806084),(1053,207266331369532),(1054,484580037020678788696915828548167222394884),(1059,130857655943341),(1060,1058466322244468931),(1062,11806479219254303875113),(1063,1387144423317872681),(1064,9445602264932790018197),(1066,1085491218744877209),(1068,11363757331797856657449),(1070,9298240007917838893258),(1072,1396161518982594598),(1073,1032550203062307908918375235622),(1075,14020088499304699224117),(1077,126043725959754380594266153),(1079,1008922877246775354),(1081,37782916629923850497703956),(1083,563012079788138537),(1085,136354475704372),(1087,9445872512797410001002),(1088,16644833432),(1090,614085966932379387948178849938),(1092,76171182144862936817508547),(1093,1008912980031717497),(1095,1071986469458288813),(1096,15033630841),(1098,207265190436932),(1100,76775644739347901361831989),(1102,9372081025208845631548),(1103,1612428320011780166),(1105,131957099831405),(1107,195720318378052),(1109,74962256307206961366515768),(1111,1603407919570575428),(1115,1004404981955256466),(1117,109411956125732189210689610),(1118,76775645018611214795644986),(1119,896345364087651972124035006538),(1121,139653681225837),(1123,274854729019061305799199555590),(1126,927840490963058740),(1129,195720317820963),(1131,1396146674367512598),(1133,14295834819),(1135,981901275388715101),(1136,140204712665269),(1137,1693459025088544889),(1138,17047691366),(1139,195727364816994),(1140,195727364816999),(1142,17114595480),(1143,1148531167496462499),(1144,15385070979222629425188),(1146,14295457939),(1154,15034122392),(1190,9298167936026860560442),(1214,138551887888505),(1235,8265069193209423577209),(1252,16644833492),(1253,105565196853305),(1254,15034024057),(1255,117111143178393),(1256,1008919577906888825),(1257,544989436484976690),(1258,1607853793696243765),(1259,11363739320698083385380),(1260,14462598659850004201478),(1261,1582191371073917402547305542893572),(1262,255039224581416696507137130500),(1263,1711436585125814325),(1264,1711436585461358645),(1265,1148524020402397338),(1266,140202431078602),(1267,140203504918735),(1268,2761003),(1269,195724143591522),(1270,3383607),(1271,76171477256715677839196284),(1272,544992183921819689),(1273,210470662604424519479910858758),(1274,1541626551262151142884897198227460),(1275,1062978719374139562),(1276,1612350796187099174),(1277,586854611093760847591421329563),(1278,1071985916615409820),(1279,1139541013624758459),(1280,18740564065546316900671508),(1281,4169446102448839639090),(1282,3984978655114875707442),(1283,207265190395972),(1284,122060489056403),(1285,986391685037809818),(1286,51509674117993261889267648626373476356),(1287,1612345298024734761),(1288,3088741),(1289,1603398571909218325),(1290,140754468577483),(1291,130306826412186),(1292,130305752391836),(1293,842268249215500451),(1294,1630371791967707210),(1295,1630365194897940522),(1296,2711877),(1297,1342104578082299938),(1298,77380661380308926557708457),(1299,195720318345252),(1300,1603335349118509092),(1301,3383655),(1302,11363757331797856657444),(1303,196819762864207),(1304,1387139475112869893),(1305,140204713017537),(1306,195719982514212),(1307,855787295844196525),(1308,1711436584387829820),(1309,4464621033075992297528),(1310,544996034964029478),(1311,2924853),(1312,959370087072440473),(1313,31132348864501445294366740),(1314,4464364296557258113044),(1315,139101912703165),(1316,77380144655277889508679840),(1317,9445818456959444656288),(1318,4058747620859293802546),(1319,3416445),(1320,3121529),(1321,14295867587),(1322,31132865413871204544430121),(1323,544996034964373545),(1324,77380144655278989221634208),(1325,1603350194404778020),(1326,25569468472),(1327,544992184458739750),(1328,3449209),(1329,14295867593),(1330,139104396091548),(1331,3416421),(1332,3416373),(1333,2924841),(1334,196819494158374),(1335,196819964190790),(1336,14966522007),(1337,23891599365),(1338,37782326334113491792052260),(1339,140754468479157),(1340,986392784549527699),(1341,197370726719580),(1342,23892639749),(1343,1558298803558899738),(1344,11585118262331840045082),(1345,77380144655278989020307616),(1346,1711436585461309493),(1347,1711436585461358651),(1348,1612349146651181129),(1349,1612349146919657545),(1350,495455339551440964),(1351,563009331411722281),(1352,14295670937),(1353,27918278712),(1354,14228070405),(1355,9445818463007429755055),(1356,28455149624),(1357,8301904120816382165128),(1358,77380661380308926490812592),(1359,16980517057),(1360,1153045214564720797),(1361,470968576149796767899684002923542193684484),(1362,563012082405703748),(1363,1711436585125765173),(1364,93090424349585941761245209),(1365,1711436584052072501),(1366,208915598762076),(1367,1441187618846318624),(1368,1711436585058705461),(1369,1396149973103845398),(1370,544997684500004920),(1371,208915598762044),(1372,9445602264933326889115),(1373,14295400517),(1374,11437274092114851282966),(1375,11437274092115052609561),(1376,14351940706808008589316),(1377,1396151622572638230),(1378,1035896640953155644),(1379,486442641329111076),(1380,70730351788226115544826010),(1381,14020507397294648033377),(1382,13577312605488510672937),(1383,13624737989),(1384,208915598319661),(1385,11584848046354197815322),(1386,196819964190755),(1387,4169446102448839475241),(1388,1612349146651181097),(1389,195728975347780),(1390,1603340847884443689),(1391,9150544432846100299925),(1392,959370086870974611),(1393,14294753301),(1394,1387144423384981540),(1395,1612350796187099206),(1396,9445881516151193452734),(1397,563016480049299512),(1398,563016481123303480),(1399,1616854396015837264),(1400,37782326334113491792052265),(1401,1085498367852232860),(1402,5172598827662191161713734290989203),(1403,206716306726965),(1404,1711436584052023349),(1405,1657393389933281328),(1406,7221161813223830109583615036997700),(1407,14295793685),(1408,1711436585461702748),(1409,1603343596931948585),(1410,196819964190793),(1411,1387139475112796180),(1412,7859218298442515480729),(1413,13134644792563941941321),(1414,1657393389933281360),(1415,76169411041232688092774554),(1416,196828621234246),(1417,13577312604387119996969),(1418,195724143591527),(1419,11363464597822077575204),(1420,792374714829109685930913316909),(1421,1139543212782231701),(1422,128656686538949),(1423,32644797429120939409686569),(1424,15705358435),(1425,9408956492909703970936),(1426,1396151622572638246),(1427,1396172513696243753),(1428,8633941019887496151101),(1429,628949711139100025439022284868),(1430,923343489412317364),(1431,66524480446500),(1432,102264782921786),(1433,131957302050973),(1434,881511234947454604767563907076),(1435,4612194985665668710460),(1436,4612194985665668546608),(1437,196819964190758),(1438,72846562326919315621159088),(1439,119860995194963),(1440,1058450378654703791),(1441,563012083210747952),(1442,208919893876849),(1443,14228324473),(1444,116561655308372),(1445,8301940162808614428822),(1446,1396146674166276143),(1447,76171477274750962639601724),(1449,1058450378654703779),(1450,129207516225741),(1451,1013431975708008608),(1452,1711436585126076507),(1454,855787295844130979),(1455,1044949476249239623),(1456,13577312606038266601520),(1457,16711843924),(1458,1008928922883293336),(1459,4649875533023661253661581927060078501000511492),(1460,1153058407294894249),(1461,1117009268773757081),(1462,77379554359468630784475293),(1463,140754468479163),(1464,15034122440),(1465,9445818464106941358256),(1466,1603350193733214249),(1467,1008922878186299476),(1468,1711436585461702716),(1469,93090719474970923953963037),(1470,1396176911138701359),(1471,1711436584051974173),(1472,1711436584387518493),(1473,1067481766225600674),(1474,1058450378654703789),(1475,132507057873052),(1476,9445818456959444689056),(1477,986400480124199067),(1478,7416419872882147139732),(1479,129758144315567),(1480,8560226109437932544153),(1482,9445818463007429746864),(1483,9445818460807802511536),(1484,77378373745326615895974041),(1485,1071986469458632911),(1486,1153045213625196697),(1487,136905372475561),(1488,129207516225743),(1489,9298082356639026282652),(1490,1144037465285173341),(1491,92369178271801),(1492,959372835851509917),(1493,1071985916682657955),(1494,11806479192865622130736),(1495,1044957722989633672),(1496,9150593986731625611357),(1497,8781713157803979694253),(1498,1396149973305196582),(1499,98967321780281),(1500,206720266993785),(1501,864790095776915513),(1502,229255087276082),(1503,12212041833064035303428),(1504,126458065084500),(1505,15385620501941931622450),(1506,17047486549),(1507,140754468823233),(1508,17047486676),(1509,16711942356),(1510,1835220),(1511,1148549311249539162),(1512,1703885825068828578298268649308164),(1513,1703910586891928834940339568640004),(1514,229255355711538),(1515,17047683296),(1516,206716306628649),(1517,1153058409375342745),(1518,15121652085187000624538223610226065412),(1519,1878054926790713394),(1520,1878059874593038386),(1521,93095146734081010892685348),(1522,126038375449184045097173033),(1523,1744917),(1524,14647124667723489001476),(1525,128657827389637),(1526,130857723322411),(1527,1603340845535633449),(1529,1657386792662081613),(1530,89463204128345290686382105),(1531,93090424349583742737989661),(1532,11363577187812761837597),(1533,231453775011890),(1534,1071986469458256035),(1535,1603340846676647972),(1536,94908868180439524536967218),(1537,1711436585058967637),(1538,136355146301539),(1539,139650863153215),(1540,128654940856372),(1541,98966248038452),(1542,16644735128),(1543,17047535715),(1544,9150512897751291936888),(1545,2367765),(1546,17047289953),(1547,89462835193463266739535880),(1548,98966449619093),(1549,130857723322443),(1550,10920724722354997215240),(1551,14698496159),(1552,117110069223576),(1553,229254751805490),(1554,229255087349810),(1555,683372221236001323004608028690),(1556,631424381701505815356516974750),(1557,1711436585461358637),(1558,116561118437440),(1559,109964048670784),(1560,9445746397715132653728),(1561,131955623403632),(1562,1878059875398467634),(1563,170980635459634),(1565,4169446090902021226537),(1566,231454378967090),(1567,138551887888469),(1568,8744621485983115149468),(1569,1153045214564720793),(1570,14056698240332883968026),(1571,14056842373115293614154),(1572,1342130966160039973),(1573,1153060609002840245),(1574,77379554359468630784540825),(1575,77380144857966262831554733),(1576,1085491219013312672),(1577,1744965),(1578,113261375897751),(1579,8560194582591139291289),(1580,65969227092849153283767186494712758276),(1582,229253677752355),(1583,8265069193209423577184),(1584,486442641329258546),(1585,628931575037899221849038708795),(1586,9445746390017544257688),(1587,11363640238757300838436),(1588,1396146674166186003),(1589,15532644931812305838116),(1590,96718677547953526690521113),(1591,1121499673456353444),(1592,4169459615445604016169),(1593,15532721519394854182953),(1594,1013431975908991131),(1595,1008928924963709084),(1596,136354475868280),(1597,18740564065546316900646932),(1598,209463542431794),(1599,231453775061042),(1600,1153054010859135136),(1601,8855310942778535420013),(1602,1724175665335251888982071854546948),(1603,14124447072712326717601454937149063172),(1604,230905831325756),(1605,89464679908407982143356964),(1606,1751954682080706564),(1607,544994935116832809),(1608,77379554359468630516039833),(1610,1071986469458370735),(1611,58640023424193627449081977),(1612,139103321989308),(1613,911217564834510601242796245039),(1614,869299194237984938),(1615,544994384287301682),(1616,140202431037599),(1617,12175256455500821782597),(1618,869299743591006356),(1620,1711436585461260333),(1621,1711436585125912645),(1622,14021128846211247677481),(1623,1121528811856863416),(1624,170428664815647),(1626,1148521271623278762),(1627,1711436583985127484),(1628,122060489056415),(1629,2498855),(1630,13577312604388932247600),(1631,1445724207110955067),(1633,77380144857966264442429647),(1634,195717969240100),(1635,42208100647479886865194521586801508512),(1636,1630365194897940554),(1637,869298094323507353),(1638,1062978720179380399),(1639,1387139475112747028),(1640,140204713017569),(1641,139103993340097),(1642,10404369016175146000402),(1643,7822293274650800496737),(1644,102266259726501),(1645,139104396083425),(1646,851282594758877330),(1647,981897982089142466),(1648,130305551278274),(1649,227056064020530),(1650,927837191354384408),(1651,8043739782374401204373),(1652,11363685296194319745077),(1653,23891640325),(1654,1085491218744877216),(1655,1603350193397932105),(1656,1153054010859307209),(1657,15532464787827211018276),(1658,140754468872379),(1659,1878060973500547109),(1660,14295441555),(1661,1148547663123669167),(1662,1071986469458370723),(1663,1067465274222354596),(1664,918837140670292132),(1665,1062978718233223331),(1666,131405465313438),(1667,1139515171880214698),(1668,77380144857966264442167465),(1669,8781713157805858996423),(1670,8560325192478562525320),(1671,828750302970847368),(1672,3615931167705135464473),(1673,34156213174252132622835785),(1674,120410080764051),(1675,14020088508102268952661),(1677,195721459228708),(1678,986391685037899923),(1680,140204712927420),(1681,129207516225731),(1682,139104060137653),(1683,126457259958374),(1684,1711436585125814331),(1685,94569476980901),(1686,1711436583582269469),(1687,1711436583582310429),(1688,139104932954345),(1689,4612231013360290168885),(1690,959366237774971033),(1691,11363577188362316300313),(1692,1387177409069359140),(1693,1396148323836280854),(1694,1035941175671111782),(1695,72845197051658138817970329),(1696,70125113957525223174865049),(1697,70126183994798782717378696),(1698,1135020367473262716),(1699,131956429430987),(1700,195720318345284),(1701,954868679756472379),(1702,1080966173539803194),(1703,837768498012176421),(1704,4612172461069388365874),(1705,4612172461069388390450),(1706,12483723315),(1707,495455339551465540),(1708,495455339551563849),(1709,1541606744826354489052078899593220),(1711,1630414673927848043),(1712,70126220762172394527023240),(1713,13356212885382383886434),(1714,5192893617573520432040601749684385),(1715,864788446912536744),(1716,1153045214564720799),(1717,873787398823288983),(1718,9187383865151929393300),(1719,9408767325230800994356),(1720,7674750867053080813721),(1721,77380144848943669944123561),(1722,10810089283462109380612),(1723,96718677764131257546375213),(1724,819548647207832387062027304964),(1725,4612231013360290193464),(1726,7416419872882147180697),(1727,122060489089183),(1728,139651869827258),(1729,8855491096657825472564),(1730,864779649745617045),(1731,8670983144969795371167),(1732,119860459299015),(1733,139104932946113),(1734,860289794953273506),(1735,1148547663123792063),(1736,927843789497942074),(1738,1067454278904684692),(1739,628949710917721065659565277252),(1740,4464553463685533098037),(1742,139104395993275),(1743,74961259993876903796998308),(1744,140204713058491),(1746,139101912670395),(1747,112163139592379),(1748,65893504672012992762839186),(1749,4464594007628192350258),(1751,563016481123041336),(1752,7674750867053080805528),(1753,9445818463005819003055),(1754,140754468872373),(1755,1121499673456353443),(1756,105563317805113),(1758,1058467972921122988),(1759,77682376290325531360313508),(1760,623994323982931536294291259556),(1761,1067457577909444781),(1762,8301904129062719373460),(1763,72846562344937562890952873),(1764,1080961229026295973),(1765,864795043109781656),(1767,9408924972110560370878),(1769,633898146676441610717519790248),(1770,139651802579102),(1771,77380107905914827313840288),(1772,517282373005819894938024164142446939537433),(1773,940910601334190783687191593080),(1774,37782916638932699019886618),(1775,1697919189106729001),(1776,140204713058485),(1777,6936804533563641110676),(1778,563016481458626613),(1779,128657558904986),(1780,1153045213423902880),(1781,13208350698567593484326),(1782,2974055),(1783,8892344075503913148569),(1784,9298194960917522522197),(1785,508965587268436018),(1786,9408924974309382127772),(1787,421967250374600801396880577554948905107460),(1788,986391134141128853),(1789,17047486537),(1791,139104060276923),(1792,64080005230591513344573586),(1794,1148550411231912144),(1795,139654621561032),(1796,17047486664),(1798,8486285993711320203427),(1800,17046896713),(1801,17047290008),(1802,76776087785532468694941754),(1803,1135019818925662394),(1804,881484038617951225741583335492),(1805,959372836119945369),(1806,113949892610832177403240516),(1807,16644833480),(1808,116560715472954),(1809,139104060276929),(1810,1053968770869780564),(1811,131955623329875),(1812,1612349146919657510),(1814,102265185853589),(1815,1085491220154228929),(1816,1144037463138140328),(1817,9150593983987410501813),(1818,9371981877839135318084),(1819,1116998272784212021),(1820,17047388281),(1821,17047683284),(1822,72846562344933714600403120),(1823,628949711139100025436874686632),(1824,129758144225455),(1825,76776087785534671073640516),(1827,17047289977),(1828,9372026982010767482948),(1830,206721072169081),(1831,136349643374677),(1832,138554573144173),(1833,8301904129063054942344),(1834,9372063014109140385860),(1835,136352864862328),(1836,129207717552335),(1839,76775423657688928156450941),(1840,1144046262451937389),(1841,7822320315492702863515),(1842,138552693194873),(1843,1135030265627771001),(1844,1607853793696292923),(1846,1013424278321225913),(1847,116561118437433),(1848,122060489162949),(1849,628949711471168442563185680452),(1850,1612350796187099177),(1851,9187491972985677930685),(1852,17047683157),(1853,76776087785534671073902660),(1854,139650057314361),(1855,8634076146023091626146),(1857,17047289941),(1858,17047388360),(1859,954869784503271545),(1860,614085665180620895000626184313),(1861,4612172441275964235802),(1862,8228234248008869593235),(1863,918840439205175444),(1864,999919528095203486),(1865,864790092890742843),(1866,25233924161),(1868,17046896761),(1869,1144019870548959289),(1870,4169446102448839548969),(1872,114856808354486429422420020),(1873,5152326321881675633140641840980141),(1874,114856808336475333139079270),(1877,8707723493685574607012),(1879,1121502422705283220),(1880,14020579443897663463516),(1881,1148554259388391624),(1882,1013432526403125411),(1883,1148554259388391636),(1885,5172628534898735639400588399460510),(1886,1053962723623739578),(1887,1053964373293834426),(1888,7600896323567142273179),(1892,136354475974837),(1893,9445782428162425692357),(1894,109961364316184),(1895,231454446280772),(1896,8634080649623792820410),(1897,14295474329),(1898,6936813540762291781787),(1899,131407344656581),(1900,17047388243),(1901,5030547671037102182853398811099261),(1902,940909390341817856168337170491),(1903,114857324944418279247052986),(1904,13577366650333441122352),(1906,77380144857966264643616941),(1907,846777897163530409),(1908,628948501844300469147173978180),(1909,986394981894971547),(1910,589330793994154389098380648603),(1911,1062978718233108643),(1913,8781713157804248031390),(1914,1148547663123570861),(1915,94905288791508336031121434),(1916,120410819084474),(1917,1121524412468011156),(1918,1085491218744877215),(1919,554648220545602854194234163336),(1920,779216205366214819),(1921,589330793994095836804391616658),(1922,13423018105),(1923,11363739317948901638164),(1924,762643606390343990755371401236),(1925,14020390289414376366172),(1926,116560715784250),(1927,67707446830771597944701049),(1928,75263454537274165730443410),(1929,93095774477390448622878779),(1931,1053962722549907605),(1932,108205502440041064025571380),(1933,1121524412467937428),(1934,126458065264742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2469668,get4 s2469668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2469668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172c774830d02ad 0x1a2c6638e070b7a 0x22741a1896c82af 0x1042345c959138e) (w 0x6445b80631d7a 0xdb41f7802d0a5e 0x16f434547db803a 0x33741fa81570fb6)) (q (w 0x6445b8137183e 0xdb41f7802d0a5e 0x39520abc029003a 0x5414a83db0616) (w 0x1c240ff468b8aae 0x101471d41ff8d16 0x33741fa81ff0bae 0x7fe00c88b7026e))) (q (q (w 0x1c2c70f85571bad 0x10142c189c88baf 0x7fc38585d70856 0xb460f802902ae) (w 0x6445b813700c6 0x741f7852f06da 0x15642d9801c82af 0x121c5bb415782ae)) (q (w 0x307c66e86ca83ff 0x641b681570a5e 0x15fa0abc01d07de 0xdb612a8dbf0d1a) (w 0x3b52243c6890af5 0x55c29445b399ba 0x1ac20abc01d07de 0x1a945c785bb07ea)))) (q (q (q (w 0x14bc08c80950052 0x540ab870107de 0x25600e855b0aae 0x23fa2ebc2ab163d) (w 0x3be2344c4f509f2 0x398c297468b87de 0x171c1f7868b0d1b 0x740ab80950ab6)) (q (w 0x2560ab87010d8a 0x369c14f86b507b9 0x397a345c0670e06 0x1a2c4e38d971522) (w 0x17242e3802907ea 0x55c352802d0b76 0xfbc2978119080e 0x55c2e38b71003a))) (q (q (w 0x1bd43624095812a 0x2560ab80950b77 0x14ba345cab9116d 0x1ac62088063116e) (w 0xfbc01680951d79 0x171c00c86b1003a 0x741f7809502ae 0x1ac614c83e0812b)) (q (w 0x1c2619b826907b9 0x1c2e4538bef1245 0x7c23edc6a70ba5 0x170c1478659014a) (w 0x101420380670fb6 0x229c49d40a587ea 0x1a9c72141f18e16 0x1c2e352828f87ea))))) (q (q (q (q (w 0x29438585cd1d09 0x1a942978119012a 0x54016802902ae 0x741f78c1f0aae) (w 0xd7c18787088053 0x262427c890a814b 0x17342e18b2a8e17 0xb40ab83f5051e)) (q (w 0xa400e83ef012a 0x1f6e2e68b708053 0xa60ab86a50051 0x22762ab855b0029) (w 0x227475e87db051d 0x39cc03f868c851f 0x3af414783ef07ea 0x741f7802d02ae))) (q (q (w 0x55c3528029012a 0xfbc0ab8d310a52 0x2c9c4ad401d803a 0xa64a3891912ea) (w 0x256473a879b164d 0x26cc49589bb12da 0x55e0ea8f00812b 0x246a147c4ad092d)) (q (w 0xda4788468d839a 0x25a41a8893e9167 0x1b8247fcb4f116f 0x14dc60649738c9a) (w 0x2ae6767883e8a6f 0x14c600a811f0a61 0x8b258fc71d0ef5 0x2cae19c833b04e6)))) (q (q (q (w 0x1f25a8c4530029 0xe64358445388a6 0x115c32085e88d63 0x2d067208b4096b7) (w 0x202a5bbc6431929 0x202e00980150022 0x286a5c7c0111821 0x14a25aec36116ba)) (q (w 0x11340334b93887a 0x2fc629685290232 0x4a608cb930bb9 0x30e619e827d023e) (w 0x279262dc64b0d2d 0xa6413e445388a6 0x283c48949e58c9a 0xe1a507c2ab1262))) (q (q (w 0xd846e14c938232 0x72e0e58c16992b 0x305e1a382ad0655 0x24c2653c2eb1265) (w 0x163c2d44cb385d6 0x27244e788809983 0xc1418388f6998f 0x33766af852891ef)) (q (w 0x2ac649c8ab112c5 0x346a66ec7ff19b9 0x12d46f74d19835a 0xafc5b387dc9a3f) (w 0x2ab455b8465026a 0x293c2fe8e191a36 0x26825b3c5fb14ce 0x7426f4d3189fa)))))) (q (q (q (q (q (w 0x357e37d8cf09abb 0x364e0aa8137030d 0x2426cbc1851495 0x312a048ca67149e) (w 0x90c6954c4b8df6 0xfd456d801c9a57 0x34b61ac8d2c95b7 0x16b26cdc45108e9)) (q (w 0x35226d1c037006a 0x293c533860d1956 0x366e3098d9a9957 0x19a6d6c22100cd) (w 0x18546274aa19542 0x36ee25a87071542 0x16720f5c1cd03d5 0x746cd4dc388ce))) (q (q (w 0x4646d64d9b8c26 0xda46d6c339066e 0xe646b283e09b9b 0x1b2a6e8c6430532) (w 0x12c423a4def82de 0x11ec2d44dfd88a2 0x380e008835c88f7 0x36b2703c2210bd5)) (q (w 0x4f42714e0b9b4e 0x138a715c5831c1f 0x323c48a4e3b8192 0x5f42c04e43925a) (w 0x392e4ea8adc9c8b 0x2d2272ac16f0d91 0x11446814b4989ee 0x1c1c0be8a489cb7)))) (q (q (q (w 0x397e2e58b489cbb 0x398e18b818507c9 0x39ae0d9821f04a9 0x2922739c5cb1c3d) (w 0x190c7794a498e0e 0x1cda740cb5b0026 0x2b3c2734e9795a2 0x3a9e1b38ee69d3f)) (q (w 0x25ea754ce7109bd 0x19fc2bc4ead89ea 0x366e2598d9a9d73 0xc2c383837107b9) (w 0x262a761cd9b0542 0x6e41014ec59d5a 0x5c0664ec78616 0x1f5a76ac2d903c2))) (q (q (w 0x13565338a6909aa 0x3b8e6d3839907c1 0x139a6d8c1851b61 0x299458d813b1bce) (w 0x3ba636480730d8a 0x1e9c0c18ec700cd 0x366c7618a491cba 0x1e5c16d4a498542)) (q (w 0x17746f68a8a9cbb 0x26bc2c28529087a 0x190c6b24a8b92f6 0x9cc19c4d658532) (w 0x168451f8ae49d87 0x3b1e5c38e80947f 0x1c52778c1931ab5 0x13443eb82bb0572))))) (q (q (q (q (w 0x14544bf42b987f2 0x1b1278ac9c50577 0x12bc2bc4f1f9636 0x38046fc82d69e43) (w 0x3c8e27e899e9bf3 0x10ae2bd842b09bd 0x1aba792c505120d 0xae439b4f2785d6)) (q (w 0x1af411e854706b6 0x6c215cca4f0d7e 0xd4c39d81950eca 0x293c35f8d2f0fae) (w 0x3ca64238dbc8a8f 0xc4406181811719 0x1124226803e9e57 0x3cb630b86ca889b))) (q (q (w 0x30b2797c4f71265 0x80a798cf2f15ee 0x2722799c24f0496 0x78279ac01d09be) (w 0x34720cfc271033e 0x1c4436242718442 0x137c60c8de68e23 0x27cc2ce4f3789c6)) (q (w 0x27fc36449f3944e 0x27ce2c289f293ff 0x1e1a79cc4df1315 0x3cee65187c78f8e) (w 0x38e279ec1490111 0x96c3354f3f89be 0x1fdc40b86331676 0x3bb419a83a69e83)))) (q (q (q (w 0x17ac22c8f438a5a 0x15643708d8f1c82 0x14b26c7c6ef0c7e 0x8045244f45826e) (w 0x36ec66c85d505a2 0x17ac6c7839d06e2 0x1b8475c8b5b1c82 0x18fc2ac86ef1b36)) (q (w 0x1b747a142018d56 0x80610089c89493 0xe8466cc5630dc1 0x27961cf89e49b1f) (w 0x8026cdce3b00cd 0x2e1a6ddc01d09be 0x8061008dbb1c76 0x36ee355863f1c0d))) (q (q (w 0x18fc37784b51dc9 0x14b47768eda9c0f 0x1b445ad89ef1a46 0x1946df821b0c7e) (w 0xe0431f8bfd037a 0x3b6a0dec6ab1b76 0x27bc22c8a4919b2 0x19e45ad85eb1dea)) (q (w 0x36ec0de863f00ca 0x91436341bd8d56 0x6f4030863f0eee 0x158c74441bd8d56) (w 0x17ac5bb852d0452 0x1aac6fa81190c7e 0x27ba363c201037a 0x238c4158a4f1e16))))))) (q (q (q (q (q (q (w 0x13dc435891a8eef 0x29a43bb894d1e26 0x355441887f71056 0x2eec471882913da) (w 0x12d47a2857e8eef 0x19c3bb85590dde 0x175400e86ab1bfa 0x1edc10081bd0d8e)) (q (w 0xd8c6d641bd8d56 0x36ec2f48df508a2 0x1b1e355863f073a 0x116462f801119ad) (w 0x381c25586791dea 0x1bc46c78e81189e 0x3adc37046798c7e 0x363c74085eb1b1a))) (q (q (w 0x1b1c33c86f10c7e 0x397c35585d5037a 0xb622c802c837b 0x19e603180651be9) (w 0x387a363ce2d09cd 0x29223bbc6ab0dde 0x1b1c2964a4988b2 0x6f66ae81bc8d8f)) (q (w 0x317e29681131d21 0x390a66bce930d7d 0x27ba66cc94f0b0a 0x20ac5278cd919ae) (w 0x156470f85cb11c6 0x18442f9820118be 0x27240de8b870d56 0x27bc2ac8eb893df)))) (q (q (q (w 0x27be0de867d0d56 0x33661d18bab00f5 0x387c2e58a8f06b9 0x33644138d45119a) (w 0x14bc2b187e508b2 0x17cc1008dbd13ce 0x1aac31f86150c22 0x6f45c389ef0232)) (q (w 0x8042ac8dbc8403 0x6f430a86ab13de 0x1f9662f89c88403 0x138a4f7c31707c5) (w 0xe7c4e48d8d90a2 0x363c3f2856113a2 0x60c2bf47e58d56 0x382a6ddc5591b5b))) (q (q (w 0x8046dd87e5073a 0x1a0433f8b870c26 0x1aac31f81bd0cfa 0x80673988e2837b) (w 0x24ec4d08867130d 0x3ac44a68cd70bf6 0x20ac52784df1cce 0x7437781bd0402)) (q (w 0x80635586e50cfa 0x19f400e86ef198d 0x80635582010d03 0x24b44678b6712a1) (w 0x1f965338e19004a 0x17ec2cd8b171275 0x38643f28cd71d26 0x2eec4158a6914ce))))) (q (q (q (q (w 0x387c21385cb11c6 0x273c471459b9642 0x1f964488e1f0b96 0x11cc0638d950c49) (w 0x219e44882e3003a 0x166c4a6ca911121 0x6f428b882b149e 0x219c471459b8996)) (q (w 0x172c2cd86af0fca 0x272436f81bd1c3e 0x1f966788ea88b37 0x1aac2cd85590402) (w 0x12d470248679692 0x1aac2cd88671b2b 0x192c1d386e08b37 0x2722433c0810106))) (q (q (w 0x36fe100859b1dd2 0x36fc6fec5590755 0x80635582010b36 0x18dc0d488d11ab5) (w 0x11941ac83510bc2 0x17ec50e8d1b14e6 0x17f455888af156e 0x25941a8881c8b37)) (q (w 0x21aa40ec9b91276 0x26c44a089290556 0x2eec5278aad10d7 0x27b441887f71056) (w 0x3bc24dcc8e31052 0x178411e86371196 0x166c0128465026a 0x2adc2fd8d1b19ba)))) (q (q (q (w 0x299c5908e191562 0x238c41587ff149e 0x2eec4358529087a 0x27b441887f71056) (w 0xc9c4dc88e31052 0x1ddc2e5859b903a 0x1aac0de82010dca 0x2322340c6ab0d02)) (q (w 0x29cc43d8b67035a 0x299c5908ab11a36 0x34c45dd886b149e 0x1aac36886808eef) (w 0x177c23f85e08d03 0xcdc39b820f0f86 0x119419f8135047a 0x2adc2fd8d1b004a))) (q (q (w 0x3aa2012caad115e 0x1aac70f847f8ab2 0x8040de859a903b 0x20742e586811dd2) (w 0x6f428b87768b37 0x109c3408ee90996 0x27b441887f71056 0x20742e588e31052)) (q (w 0x166e355859b0ab2 0x166c4e447779692 0x166e35587771b2a 0x6e41b64777929a) (w 0x1b841b48067066a 0x15fc33f867708d2 0x47c08c85d5030e 0x14b46788a910a52)))))) (q (q (q (q (q (w 0x80435587770ab2 0x2724100c59b0d02 0x1f74268854686db 0x119411e813506b6) (w 0x8061008e5e88d3 0xdb41008d950ba9 0xbfc42c42018d56 0x151e0de8d3086db)) (q (w 0x33c42cdc50112ed 0x1bc40de85470ab2 0x1b1a2a3c6ab0402 0x19de66e86291b1e) (w 0xf845b280ef09cd 0xe7c14c8d8d07ba 0x2744077c6ab0de2 0x19dc19f85610ac6))) (q (q (w 0x2b6c5278547156e 0x1bc40de8b2114ce 0x3ba436f86ab0402 0x19de35582010de2) (w 0x20ac4488a911771 0x19de73986770d03 0x1dde66e86290dc1 0xd7401c81ad06b5)) (q (w 0x3bc74680150026 0x8f43bb85610ac6 0x33ac2328135067e 0x346c4578aad156e) (w 0xc9c37883b10bf6 0x293c53386ab073a 0x2c845338adb0dbe 0x151c3788ee9037a)))) (q (q (q (w 0x80435586771ce6 0x1f9201cce730d02 0x80437880390ab2 0xe2437040398d56) (w 0x7341598862837b 0x20c43fb882b05ea 0x27221aec82913da 0x12d429b45478072)) (q (w 0x151c2ac80391692 0x292201cc6ab0402 0x17ac2f48e410cf2 0x18fc3708c5f170e) (w 0x151e73989268403 0x2fb233bc797164e 0x1e84694832b0be6 0xacc33b8343149e))) (q (q (w 0x1aac4db863f0716 0x25a44e18955135e 0x331c49f46778072 0xfd47398927109e) (w 0x2adc41f878d158a 0x270c4aa89690686 0x249a33bc6770072 0x16ac4bd81cd0b96)) (q (w 0x19e637086291512 0x18a4370815f0d8d 0x26dc56785fb1516 0x14b467882010a52) (w 0x1bbc2ac80391386 0x3002100c6ab0cee 0xe2415987410f46 0x1ddc4db46818686))))) (q (q (q (q (w 0x1b8433c863f0fe6 0x262c25e86810cf3 0x19dc2ac86ef0402 0x26bc2c286ab12d2) (w 0x80601c89c312aa 0x3a4233bcb8716b5 0xe41d0839f1646 0x19e2340c6ab0402)) (q (w 0x3bd46fa46798b0a 0x1bc414c8d8d170e 0xcfc07747778d56 0x299c5278adb156e) (w 0x1aac59189af0b0a 0xbcc43040ef8072 0x20fc4e78741121a 0x16145a78ab707ea))) (q (q (w 0x26bc0e689b71386 0x1f9419f8e328fcb 0x73472585ad127e 0x1fcc70f85cb124e) (w 0x26dc2fd80ef0f2e 0x2c8c15985850eee 0x270c37886810cf2 0x25543558201135e)) (q (w 0x1a0433c85590072 0x80437889c3135e 0x2e6a077c0390d56 0x300c6a889b70be6) (w 0x20fc4c589a50a7e 0x3292340c9c30e82 0x68c49f852d1c5a 0x26dc2fd8d1b154e)))) (q (q (q (w 0x1a042568dbb0cee 0x1d04397883f0fce 0x2e3c59182b30c96 0x25544e183a1073e) (w 0x3adc33c46818de2 0x3bc4c584bd0d02 0x1aac4e182010de2 0x3be01c89af0b0a)) (q (w 0x3adc35586e50755 0x1aac07786e51dd2 0x80622b8f2881df 0x2d3c340cae310e5) (w 0x17ec49f88b71c6e 0xb423bbc9c3136e 0x6dc7068a1b03ee 0xcd422480670eee))) (q (q (w 0x14a422981190662 0xe945c78a090a5a 0x286a19ac6ab0746 0x6dc1688d9f03ee) (w 0x464198844900ce 0x2824296852908a6 0x80419a82ab127e 0x1aac1d183a5171e)) (q (w 0x25ec6ca89a48403 0x31846a883fd0a7e 0xb8219ac9b70bf6 0xbb40e685ad09da) (w 0x1e643fa85cb124e 0x2ab427a883f12f6 0x38023bbc9af0b0a 0x365403385d5036e)))))))) (q (q (q (q (q (q (q (w 0x269408c83310892 0x2824296852908a6 0xaac49f87770a7e 0x12f44f389b7066a) (w 0x2e3c32582011316 0x16141c483a3074a 0x1aac07789c3135e 0x92100c03912d2)) (q (w 0x965338a4f0ffe 0x19e433e86ef1e69 0x1aac4e189af0402 0xe7433c42018072) (w 0x26bc35582010de2 0x80601c89c301de 0x2ddc5c381190019 0x20fc6398546866b))) (q (q (w 0x26dc2fd893f13be 0x28da229c9691386 0x74239862506d2 0x156422989c909be) (w 0x80459183350746 0x114e01c86ab01de 0x1aac10085591e69 0x19e623984de8a8f)) (q (w 0x27242a38c950c4a 0x156407783350746 0x1aac1008b2308a6 0x1aac0778da10072) (w 0x139c0af8e2c8073 0x112403340ef8a5a 0xcd60aa8e2c8403 0x114e0aa81371d81)))) (q (q (q (w 0x1b822a3ca0900f1 0x263233ec64d073e 0x35f4448477789f2 0x7404086c68fcb) (w 0x207601c8ba10c3e 0x34a44b348619392 0x2ca42ee862b12a6 0x218e52787ff0d7e)) (q (w 0x122c435cd711819 0x187c00e85d10a52 0x2184254881d1742 0x1f9240ec0390b9e) (w 0x1c4c1d083cb079e 0x7e60fc84328797 0xa6c12981f707b5 0x19c776821f1e02))) (q (q (w 0x474089845100f2 0x348c2968c1f02aa 0x7e478041f79d22 0x179c03c8067003a) (w 0x44c6a384510bc6 0x14b4650803f023a 0x7dc32b89d11a46 0x7e614d83da83ef)) (q (w 0x207438983cb03ed 0x1aac01c85d10b9e 0x3a440aa842a83ef 0x173c0fb83cb8a5a) (w 0x187c6ae41f78072 0x7d20fbc03903ee 0x7dc4e443cf9c4e 0x10ce1858e8e8857))))) (q (q (q (q (w 0x179e00880131905 0xa22389cd551869 0xd0c4b347c78f8e 0x1af43608d4d0c06) (w 0x1afc2348d488fcb 0x254c4678d4d14b6 0x27842c28a4f14ce 0x293c3f28953128a)) (q (w 0x234415c895c88d3 0x35246948aa708ca 0x11a41e7860314b6 0x5640b180fc8573) (w 0xae2234cd0f079f 0x161453987e51b46 0x20c43fb8a4f14ce 0x9141c242b99056))) (q (q (w 0x2d54033438593fa 0x3cac1c282d10372 0x1abc72682e31396 0x17440f185170572) (w 0x15ac0fb80390b9e 0xe16355842b0de6 0x30b240ece95104d 0x1b3c1c248619d2a)) (q (w 0x2e4c43143858d56 0x21845908f1d1056 0xe478e83851ca2 0x1aac21586f303ee) (w 0xe140fb8e64870b 0xe160408e9083ef 0x7dc3708d7f1d21 0x178c6ae442b8d56)))) (q (q (q (w 0x3a42430c42b0a52 0x10ac430865d00fe 0xe164e48039070a 0x3b2c2be81550d8d) (w 0x14dc1d3442b8a5a 0x10ac04080830952 0x1b8401c85cf070a 0x338a1d3c6ab03ee)) (q (w 0x20bc15986bd09a2 0x4c00885e715fa 0x363c1cf80151b22 0x299c41485170572) (w 0xb42268c82b149e 0x19c79881b91e66 0xf3c0c081850f4e 0xb8c790804908d2))) (q (q (w 0x3c7426886af181a 0x17440f186e1074e 0x7dc1c2842b0ad6 0xe9e35580390b9e) (w 0x124c30f801d10d5 0x11a621586550912 0x20bc15984bd19c5 0x34f400a80130022)) (q (w 0xae478e44899b22 0x3d215cc56b0a2e 0x13465908e511822 0x134432b8d690911) (w 0x20ac41487ff0572 0xae6314842b03c6 0x9bc79981b91b81 0x2074033865704ea)))))) (q (q (q (q (q (w 0x343c0c281811e62 0x122635782e31a0a 0x124244817b0af9 0x11a415c8c0d1e42) (w 0xe1421585d1074e 0x1aac01c85cf03ee 0x7dc1c2842b1cca 0x22ea0fbc0390b9e)) (q (w 0x361c29442b98b1a 0xe9e32a8b9a870b 0x10ae040807f0cb9 0x38b41e183c905a5) (w 0x3bb21e4c52d0afa 0x14a408984510c2e 0x11a62968e911a46 0x13dc6a544899392))) (q (q (w 0x12240fb44d19e1a 0x14de2c289388913 0x2f1a32ec4651b85 0x51c3be48618dd2) (w 0x1df61dc83bb04b2 0xcb2431c6cf06f9 0x1b3c1d544d189a2 0x1226355848903ee)) (q (w 0x21ae374869d1391 0x1224448c6e70755 0x19a244c1f70d56 0x27ca45dc24f0276) (w 0x106457348e397ee 0xf1e04083c6929b 0x24b44a285f511c5 0x254c467894912a2)))) (q (q (q (w 0x134244bc897129e 0x1abc41587a11aaa 0x28a268c9cb10de 0x225c3f482c301b6) (w 0x3554590892d1c42 0x1abc4158a6914ce 0x3cbc1a08c2c8587 0xcfc36585f30586)) (q (w 0x40426f89cb09a2 0x3afc1d5852d0dd2 0xe424481f70d56 0xb0c75f8cc68587) (w 0x3cec14442c38912 0x7dc44882c28913 0x18cc5a141f78d56 0x28458f42c38502))) (q (q (w 0x1d040c98c4907d6 0xacc1c5832d0656 0x31121f5c8b910fa 0xacc1a18d290716) (w 0x2fec56d8f3889a3 0x1614553883f0fd6 0x270c3018955135e 0x21be0fb8039137a)) (q (w 0x7e244bc53f1aa5 0x3a446cd83a102aa 0xf22467c3710616 0x269437986e11b1e) (w 0x24fc467898b112e 0xacc268896910de 0x14b4294810108a2 0x26bc2c285d10d56))))) (q (q (q (q (w 0x26f44e1860312aa 0x2e3a1e4c1f70072 0x2722437c39f0742 0xf2435584691122) (w 0x11a63d1832c8793 0x225e06d80b118f5 0xe3408182b11bb9 0x17439280090362)) (q (w 0x11e465187c90ed2 0x19a415c846107d2 0x205c401821314b6 0x208c16182850fd6) (w 0x2d0c41f8841169e 0x21f44e18d290686 0x18ac2c288eb1172 0x40e4db85f5135e))) (q (q (w 0x283223cc38b12d1 0xacc20b832d076a 0x19a4335849d15ce 0x1e643fa87a51026) (w 0xae440088050ffe 0x14b42948101087a 0x18ac47588b910fa 0x26944db85f5135e)) (q (w 0x25a4081889108f2 0x26f42e881e30792 0xe40fb89550a2e 0x5541ed41038d56) (w 0xcfc16c8e2d0742 0x376c5bc81a30616 0x200c3f5884114b6 0x14a421e8a1d1002)))) (q (q (q (w 0x204c335827f0a5a 0x26dc2fa862b19ba 0x26bc1dac9c3137a 0x11e4448886a88f3) (w 0x174435583c90206 0x1672081c1f70072 0x1fac3cf8a5b07d6 0xd0c41f88390586)) (q (w 0x26f44e186031a52 0x26bc2c2803912aa 0xf260fb85d912d2 0xee459d8a2b0f61) (w 0x2b4a1f5c28103a2 0x262c5fd838b0f46 0xab4296810109be 0x26bc2c28955127e))) (q (q (w 0x17cc00e81f712d2 0x348c775852c88f3 0x1aac43184788e4b 0x1cea23cc3c90206) (w 0x1fcc38e8a6917f2 0x2a342d483f907fe 0xfac4c5889703d2 0x38dc11784df0716)) (q (w 0x178c0c78067003a 0x14a4392811308a2 0x23ac45c887d0a5a 0x2e3c0a286290b0a) (w 0xd0415686570caa 0x25544de8969127e 0x40c35589af0072 0x1aac431847903ee))))))) (q (q (q (q (q (q (w 0x2fea1e4c3c90206 0x262c15c88010566 0x16142948e91087a 0x17d4081842b135e) (w 0xf244de8955136e 0x7a21e4c1f70072 0x1d047a085a9098a 0x1afc41f88410fea)) (q (w 0xa6c1598e6b067e 0x178c4108067031e 0x14a408e811308a2 0x270c3018d230a5a) (w 0x25544de88eb10fa 0x26bc2c280390ba2 0x195c5c781450c52 0x1aac0fb81030caa))) (q (q (w 0xf2435588610792 0xae411c848887d7 0x3d041ff8a270cd6 0x1f9c40888010832) (w 0x1d04501873d18c2 0x262c15984bd0e5e 0x1aac28b86e90d3a 0x26bc2c285d103c6)) (q (w 0xf241d881030c52 0xfac4db85f512aa 0xed40fb8039137a 0x1aac2e883c907d6) (w 0x40e0fb89af0072 0x7de06b82f305bd 0x363a1dac2e7127d 0x3bc37043c98856)))) (q (q (q (w 0x5660ac858081df 0x14a21f5c6a50205 0x13d44ba44498892 0x121c19a84e288f3) (w 0xc5407f43358a5a 0x171c74240ff818e 0x1ea2243c1030d4a 0x24443fd82f301ae)) (q (w 0x3fc44f82b3039a 0xcd420a8e311256 0x1344bf8959090e 0x40c35285c70b92) (w 0xcd608186a51366 0x40a243c4f512f1 0x39a458544899796 0x115c0be80108b03))) (q (q (w 0xf741f2881f04f6 0x9244fb85eb0bde 0xb440db824304a2 0xc3c7908aa106e2) (w 0xcd42e987950e0a 0x2b6234ec1030912 0x1a723b4cacd0fe2 0x262234ec1030d4a)) (q (w 0xff436d4487890e 0x180c4c78ed912fe 0x1a742e68585090e 0x1a7619a89590206) (w 0x263c4bf858112d9 0x1a9434e45818c06 0x64564469d8206 0x6140be80cd1c5a))))) (q (q (q (q (w 0x9241ee83e51b02 0xdc40308efb05a2 0x1c141878f211542 0x122408185d31c7e) (w 0x39ea244c3350d3a 0x17344c7897f07fa 0x1a7419a81030912 0x1a944e3448987d6)) (q (w 0x122608184890d3b 0x1b6e4c783fd12fd 0x189c12886b519fd 0x40c26f801d0812) (w 0x26ea3d4c3350ba6 0x1ea424447fb8c56 0x40c2e68ea88f53 0x2442244c7a90912))) (q (q (w 0x20164c787a989f2 0x243a411c6031c95 0x30fc4c647778eee 0x271c631895890c7) (w 0x21dc4a1486b9382 0x25644e088979256 0x233e2448335138e 0x25fc76c83fd18c1)) (q (w 0x121c2c28603131e 0x122419a88631aaa 0x121e44b8958866b 0x40c46785cd0669) (w 0x307a19ac1030d4a 0xcd426f8e91159e 0xf2c3528e30912f 0x122419a88970b9a)))) (q (q (q (w 0xcd61f589b30206 0x29da1e5c6f51b69 0x3c840b743eb8df2 0x174c5e486f70d92) (w 0x122608183350796 0x1b140b7846d0a51 0x12222e9c6f70d92 0xcd408185d30fb6)) (q (w 0x291c50a85288913 0x4fc2be45d38d92 0x1b1412985d306fe 0x12245e486f70d92) (w 0x40c3528103066a 0x12262fa893a8207 0x4e400e86171e2d 0x40c271852d09be))) (q (q (w 0x174e35b8335866a 0x33605381390199 0xb4c16a8e171175 0x30dc59347db819a) (w 0x31f44f048978566 0x2f2c38085d29177 0x233e3808cf08ba7 0x13d401448e38d12)) (q (w 0x35543eb8797119e 0x12f44718315063a 0x2f2c2e9858516c6 0x238e35289b28053) (w 0xc6c34440298052 0x174c5b1802919e2 0x2702014cbcb0e02 0x20fc66b85d38c06)))))) (q (q (q (q (q (w 0x26e625e8d550e82 0x10c41f8848b007d 0x1f6c29643f18706 0xcd435b86eb1372) (w 0x1f6e5e58b630052 0x1e524dcc6a51371 0xa44dc83130d4a 0x16143ed858516c6)) (q (w 0xacc1778abe8fb7 0x1afc41f87991373 0x258c48386030686 0x1f6e01487db135a) (w 0xc7418a86a510d5 0x1f6c01483350d6e 0xa342bb843a90d7 0x14b41c180a90092))) (q (q (w 0x1bac3ca8a0d8a52 0x2f2c014833510d6 0x283435b4a158fb6 0x1cb44268921063a) (w 0x258c3018d29108a 0xcd43ed8a15135a 0x27023edc0291796 0x2f2c43586eb0b02)) (q (w 0x1f6c23c87db0052 0x1a944ac447996c6 0x249223cc4790b03 0x1a8c243879310b2) (w 0x35543528ed91286 0x1adc171830f0632 0x11e43828029066a 0x2f6a23cc5851796)))) (q (q (q (w 0x11e447144878e0a 0x1ada23cc69d0b02 0xc5435b469d863a 0x2d41748a008dd7) (w 0x21362628ac08fb7 0x11e242cc5f51a25 0x122c21c486b8756 0x285623686229403)) (q (w 0x3b641598c371371 0x29264ac891112da 0x29ce4ae89b91201 0x2dc42948d4707e1) (w 0x11e4014886b0dee 0x2c843eb4029866a 0x11e604c826087e3 0x18de31b81d11c51))) (q (q (w 0x3502435c63113b1 0xfbc66f4a89862e 0x2a2e22f8ca287df 0x38da22ac08308a9) (w 0x15644484aa1857a 0x19f6378867c9563 0x336255fc2ad1ded 0x1bcc6dd4ac18cae)) (q (w 0x2af61558abc9593 0x219a052c3990149 0x15d46b24adb8dca 0x179e00a85e695c7) (w 0x27ea585c70319e1 0xe6438449fb8bca 0x2ca62b98db08e13 0x2bd241acceb1069))))) (q (q (q (q (w 0x1a7c50743a7874e 0x2bd66758b34941f 0x137a57ec01515f9 0x2343e74b359d7a) (w 0x1f3e675883c811b 0x376241bcceb106d 0x36c6fb42fb85f6 0x148a41ec2dd01ba)) (q (w 0xdcc6654523897e 0x1f6e15587da9687 0x3bfa08ec11d074d 0x164462c43a78092) (w 0x181c0d78a268b23 0x2d6e01489c8969f 0x26f42d684b516bd 0x12410481c30c06))) (q (q (w 0xb8c17c81a3124e 0x13d416382cb12f6 0x243435f877509b2 0x20e43c487f71552) (w 0x26bc081872f0e7a 0x2d6c156898b097a 0x25544e189690682 0xa44d785850052)) (q (w 0xa455889c48207 0x3032081cb5b0206 0x1c1c27a897b1b2e 0x135c36144d99316) (w 0x13644de86030b3a 0xd1c39787e71072 0xab44c584bd1386 0x1dd6401873c89b3)))) (q (q (q (w 0x136437f8c431c9d 0x2d6c01489551316 0xf6434d41038206 0x26bc2c2810287b3) (w 0x18ac4c341038052 0xb1c0d48bd089b3 0x20ba5adc2e515ca 0x18ac42c4b5f8026)) (q (w 0x4400a8b5e90b3 0x2d8e18d8cae96bf 0x1c042e384b5152d 0x37542f9897f0ba6) (w 0x1cbc41c84f519ae 0x12f415682bd138e 0x25b45548910952f 0x2d9602286b69553))) (q (q (w 0x343a54bca97131d 0x32ba5b3c5c9009a 0x1c1425a8ced07b2 0x20e455385f312fe) (w 0xab425e84f50e5e 0xf642e3868887b3 0xc6c5b18b6687b3 0x34325b3c487030a)) (q (w 0x12d45cf8b778096 0x263c5b383d89737 0x174c55343d9952e 0xab476c872f1072) (w 0x156c2ab855907b2 0x40c5e58559138e 0x263c6408e8287b3 0x1b14129837f027e))))))))) (q (q (q (q (q (q (q (q (w 0x174e37b86c9057a 0x2a5e1568d6d1551 0x25b4554cb271255 0xc7e18f86b696cf) (w 0x1e243ce8a9716cd 0x263c156872f0d46 0x174c6eb898f097a 0x2cb41bf813f0282)) (q (w 0x1b24129833f057a 0x1a2a09fc6f70d8a 0x2ca4297803f0032 0x39dc1e986b70b9a) (w 0x263c74185570b06 0x291c50a847308e2 0x94c09f8d8b153e 0xf6437b86c50d92))) (q (q (w 0x40c5e585590aae 0x40c5e5855912b2 0xf4e2e4869c827f 0x2f2c2ac813f1365) (w 0x45c0a1413f8206 0xf662ac8c0e8287 0x4fa18cc31916d1 0x4fe0818bcb07b2)) (q (w 0x156435543d99392 0x40e081813f07b2 0x7821ecc4ef0b59 0x9ae106820904d6) (w 0x13be01485591285 0x14be0148559131d 0x1f5c2e487971551 0x25b452482b30dd6)))) (q (q (q (w 0xa42ac84bd0e02 0x31f435f45d38a5e 0xd0c30182b30d17 0x174c4e0896d138e) (w 0x14bc25e80290ab2 0x12e4524452f8b0a 0x1bdc4e08e85012a 0xf2c37b837d1642)) (q (w 0x13bc01485590a5e 0xf2e01485591366 0x12d435b805f1a19 0x174e2e3852f8e02) (w 0xf2c014855912b1 0x174c2ac8e848797 0x207a2e9c0290aae 0xb444fe80bb044a))) (q (q (w 0x68c4248b431e36 0x26ec48884130c52 0x13e444f8ad914b6 0x1fcc3f383f515ae) (w 0x1cbc63086b71256 0xacc30183190fae 0x271c4e08e850b0a 0x263c18787051db2)) (q (w 0x174c6ea89b307d6 0xa42ad85570ab2 0x2b0422c85f08053 0x14c21f5c657044e) (w 0x158c2a384f988b2 0x14c608f82cf00fe 0x361f581210019 0x19aa1f5c3a50a61))))) (q (q (q (q (w 0x2bbc25d42818502 0x8522a3c62b0942 0x105c66045d3963e 0x39d43f88acc9093) (w 0x26ec4958e610ff6 0x1fc64b689c71382 0xda403381191655 0x292635982d0942b)) (q (w 0x34ac0dd824f1a39 0x4c4778530952f 0x1fc44d94531801a 0x2aa615b871c8fe3) (w 0x1b12560c6f916dd 0x11cc20849ff93fe 0x2bbe12983868823 0x27044bf88591375))) (q (q (w 0x216659089b31352 0x24f2559c2e51565 0xbb448944898912 0x133c1634b1f85ca) (w 0x10dc23782a49657 0x17ec49d42a58872 0x1a4413782a2965b 0x3b0c19d42a38d36)) (q (w 0x189a5b3c1191687 0x227a5b4c06300c2 0x15e253dc9c114f6 0x1b243628da508e2) (w 0x20427c4b9f8dee 0xb3c03c44f980fe 0xb3e27c811f1412 0x13e64d98d5912fd)))) (q (q (q (w 0x250a5ddc2ab1a6d 0x177244cc9bb1132 0xc6c6e24bc79bda 0x2f6e3828c4297a3) (w 0x27fa5fcc78915c9 0xc6c7294bfb8dee 0xa461488ee29807 0xf2c277802912b1)) (q (w 0x2fc403d4029827e 0x4fe50482230432 0x2c3a10cc26d0d31 0x2824070816902ee) (w 0x116022894281c3 0x15e21e5caef066d 0x108414744ef895a 0x2e0c50c801b0026))) (q (q (w 0x108612888b2851f 0x18821e5c7350795 0x34ac7884621844e 0xce419b81190242) (w 0x22ce24785288e6b 0x15fa13ec20f04f9 0x12b42ab8699079a 0xb3e2ad82ce879b)) (q (w 0xdbc6d284af18c9 0x37521b7c6f70d92 0x2c3e5cf85570ab6 0xa9c5068eb503c1) (w 0x1734024869d063a 0x2f2c5878e151796 0x382153c3271d0a 0x3861b7855b023e)))))) (q (q (q (q (q (w 0x12a420d8b51092d 0x125e6e5857a8837 0x125c19c8d930af5 0x3846ea85570952) (w 0x3865e58e85054e 0x250c4958b1f0bad 0xcfc2f989b312da 0x1bdc36486c50972)) (q (w 0x343a153cbcb1d0a 0x1a7418e8d0d0aee 0x385424bc5cd0092 0xc9c7428bcb054e) (w 0x2014070807f0106 0xeb4041849681c3 0xa9e024831d079e 0x250c48883510fb5))) (q (q (w 0xdbc3bb898f12da 0x3841c48e851796 0x36941988a1686df 0x385437b86c90d8a) (w 0x2f2c070836f054e 0x271a070c3271d0a 0x173418986b70dee 0x396424b87a88663)) (q (w 0xdbe5e5898f059e 0x10c441f83f51d9d 0x104c20c8499011a 0x1fcc4098ae70cd2) (w 0x25b44dd87fb0122 0x39444d988831382 0x109c2b5833106de 0x173418986b70dee)))) (q (q (q (w 0x2460708bcb1d0a 0x3a8c1d6855b1b79 0xa9c3d443319c82 0x2f2c742898f0122) (w 0xa9e2c685de8123 0x345472d802d103d 0x188444e436f88a2 0x18a45d5881f1a46)) (q (w 0x25b449585850ed2 0xdbc2f989b31382 0xda43f884511a2a 0x3845e5873506d6) (w 0x9cc2f8436f8122 0x1144295800f075a 0x184138842084e7 0xcc413983690c4e))) (q (q (w 0x1b22138cbcb17f6 0x1fc437b827386d6 0x384048836f04e2 0x190c34c40919796) (w 0x3862e381fd1baa 0x9c618f80f31901 0x233c2ab8d0d01c2 0x1c0435b84b5059e)) (q (w 0x2f2c74280910b8e 0x3c10c83ac81c3 0x384467855b0433 0x2442e38701096a) (w 0xf2a070cbcb1d0a 0x375434c869b04ea 0x343413885c703fa 0x12d446785570ab6))))) (q (q (q (q (w 0x171c38086b71b3a 0x3845e58e850122 0x8642ad815881c3 0x14bc2ab88ce82b3) (w 0x171c25a815901c2 0x2f2c74280910e02 0x1c147908e0a8123 0x3865e58e850122)) (q (w 0xcf40678bd11009 0x37541138a7901ca 0x2f2c16780e10aae 0x106c6ea40cf8122) (w 0x19c5ae8403103e 0xcdc08f81190056 0x28247908da70a5a 0x2b04067861f0cb2))) (q (q (w 0x2445e587051d0a 0xa445b380668057 0x38625785731b4e 0x1c1418c848716ed) (w 0x160c2268b2882b3 0x1ad43848da708ea 0x37540708159003a 0x187c01585570ab6)) (q (w 0x3a1418c8ac1019e 0xae5e580910e0a 0x33e2ab84a90af1 0xac1cd83991baa) (w 0x2f2c04887051d0a 0x614066833a8057 0x37241f282d31a56 0x108c1af830f014a)))) (q (q (q (w 0x1c1474283190056 0x2c2a015cbcb0122 0x2d8c2e38b9b0aae 0x2f2c74280910056) (w 0xa65e586ad0052 0xcdc19e824b1925 0x1a94014402b9872 0x25fc28689108123)) (q (w 0x18c5d140e1931e 0x88430a85ea82b3 0x2704566892a83fb 0x92e079804a8433) (w 0x9c64a188191221 0x137a148c6a70121 0xc4c753400b8016 0xcc656785f0859f))) (q (q (w 0x21ca19ec0bd09c9 0x3084296436f95fe 0xf2e3158b368733 0x296a1e7ce0f0315) (w 0x158c00a44038fd6 0x17cc6a444218ac2 0x11d607582a4889b 0xeea1e7c3cf1a1d)) (q (w 0x22dc439449782e2 0x14364e1893f163e 0x270a295c35102c1 0x387a297c9b70bf6) (w 0x21dc49f45778d4a 0x175e4e1892712aa 0x25a232cc6e51dd1 0x1a764e1895509a2))))))) (q (q (q (q (q (q (w 0x3aca39ac7290d91 0x2ccc62047778d4a 0x88c47783368f53 0x1ba41d547db8026) (w 0xccc50c86ca8fe3 0xa740dc820c8667 0x15dc448897c900b 0x294433048198eee)) (q (w 0x25e44ad893115ee 0x166e2cd88190a02 0x11745a883a312e5 0x1bbc70284b3095a) (w 0x2066296811f0a52 0x20642cd8a911e09 0x137a2cdc7770aee 0x1ddc2948e9f1e2e))) (q (q (w 0x15f22cdc59b103f 0x2c74077864d08a6 0x2f1c25d40ef895a 0x114e2c6862b0bee) (w 0x1bbc702881901dd 0x26bc4e18453137a 0x1a942cd897b136e 0x10f429688910d52)) (q (w 0x3be3bb85770a52 0x14a41ce842909bd 0x1ddc077881f0de6 0x13444a740ef8aee) (w 0xcba214c9631362 0x18640fd445399aa 0x166e0fe8dbc83f7 0x3bb2363ce710d8d)))) (q (q (q (w 0x14b42288113170e 0x202a40ccd230a52 0x202e07789e7001a 0x14b44058e2d1d3d) (w 0x14b463a87770a52 0x1ddc29484510196 0x32e077857713ce 0x18fc40c859b0d8d)) (q (w 0x32e3bb80ef0196 0x31e2077c3eb171d 0x1b82065c6a50196 0x32a2cdc39f0cae) (w 0x1f6c03d40cb88fe 0x298c22e8da51a2a 0x158c2b080cb11b6 0x1b1e0f18d9e88ff))) (q (q (w 0x369223fc47f0c3d 0x11fc06586cb14c6 0x299c59088e688ff 0x39444e586af1056) (w 0x250223fc6a908fe 0x1dde49d893d16f2 0x369c3ed88db00f5 0x202e06585610ac6)) (q (w 0xce240fca630195 0x207c6d3880b0242 0x3b2223fc3a308fe 0x11fe23f880b8d4a) (w 0x158423f8421134d 0x26c2210cb350ac6 0x299c2d1447f9d4a 0x331a2d1c82b0346))))) (q (q (q (q (w 0x94c311481f8d4a 0x22761b487da90ef 0x233e11b8a211515 0x93c4e181db1589) (w 0x19c3ed833f1b4a 0x158468a81191042 0x35e422241db8ac6 0x204c15c82a717e6)) (q (w 0x131426184190ffa 0x18ac54687e714ce 0x1aa44d7859d18c2 0x379c0ed8955055a) (w 0x269445c887d0a2e 0x26dc4de85f50b0e 0xfd43528421127e 0x2fac0658409080a))) (q (q (w 0x254a0edc80b09be 0x93e4df893d068e 0x1b2c35785f3140d 0x298c3f88da51396) (w 0x32c26f87ef07ea 0x2ee42d18e0c8843 0x22022d1ce510fde 0x187c00e85a31722)) (q (w 0x20c24586a90842 0x39fc2d88b1d043a 0x32c35284df07ea 0x8760ed85291a8e) (w 0x2a344f684171079 0xaac2ce862b0fce 0x1aa45508389135e 0xccc6d28477066e)))) (q (q (q (w 0x298c08c83f5163a 0x14b43f884df0a52 0x161c475887d0196 0x24fc4db89bd0bea) (w 0x1fac47343338d4a 0x14a421e8a1d1002 0x270c35489af0c56 0x26f42c385f50666)) (q (w 0x76c352821d136e 0x4fe09f8cb483b7 0x76a10ec3a3146d 0x76e26f8ebd1016) (w 0x4dc0c380ed09c5 0x15e42bd84390de6 0x7404084a90916 0x14a430f84df163a))) (q (q (w 0x76c2ac852d1122 0xbdc47c40ed8196 0x1164781418785d6 0x18c030885d0c4e) (w 0x1ec10d815683b7 0x2a844e5893e82af 0x1fc00681228437 0x10862eb89bc8667)) (q (w 0x9a19ec33d1101 0x7436a84751de6 0x158476986170d8a 0x3b420286a90ac6) (w 0x1a9426f88810196 0x14c44458b228b47 0x2a622d8c561001a 0x352410187ed05c6)))))) (q (q (q (q (q (w 0x222c791801303aa 0x26bc4ea8d488407 0x175e49f89551386 0x17cc128824d0406) (w 0x158400e842f0ba2 0x1aa42d185b10ac6 0x1a9407683f5080a 0x137c2048ed300ce)) (q (w 0x352423f42038196 0x17cc4158a67149e 0x4c2108ef51772 0x10be23a80270092) (w 0x102476980670406 0x168c2d885630ac2 0xfd406584050d52 0x23b435280ed09be))) (q (q (w 0x19c0fd81228407 0x48c76983988247 0x137c065840901da 0x3bb2091c2030a5a) (w 0x48c08986170d9e 0x101407683ab0a5a 0x32c26f82030812 0x3429888848227)) (q (w 0x48c19a842e8247 0x1aa420283f501da 0x19c35281130406 0x32c26f84091da6) (w 0x11345fe412391da 0x353c1a387e083f7 0x161478c85a102c2 0x20ac5338bb71aaa)))) (q (q (q (w 0x2f9c5dc88310fee 0x293c23f81fb0c52 0x10845dc882b14ce 0x3b4c23a80670092) (w 0xe6619a840907ea 0x175a1d5cb8b0a59 0x10864de89c30c06 0x80c35486a50731)) (q (w 0x48c03c811307d6 0x3b406584df080a 0x80c5d086a51102 0x1a944408cf901da) (w 0x48e0248d0c8227 0xdf208ec11d0a59 0xf8456f42038da2 0x2a440ab82d70312))) (q (q (w 0x76c36886dd19fe 0x189c126825304a2 0x1a9432b807b1de6 0x44c10185630ac2) (w 0x32c26f84050812 0x3c3c591415781da 0x137c20286a502ae 0x55e2b185610196)) (q (w 0x33e40c681430c2d 0x3044308def02de 0x94c1288ae08287 0x45c0338bb30313) (w 0x33e453880ab0a4e 0x55c06080110cae 0x102407685610ac6 0x45e08980cb09be))))) (q (q (q (q (w 0xb5c16981b50649 0x2a4430b804f0192 0x1a943f88def02de 0x9442d9852c809f) (w 0x195c03d8ef30c4e 0x13c5d0807f001a 0x3b406584050812 0x2e847878b8e809f)) (q (w 0x1a9406580ed080a 0x137c0898117009e 0x383469a888082af 0x1e41d5821f036e) (w 0x1014076804f02ae 0x45c35481130812 0x13e35280cb09be 0x50e00b87250285))) (q (q (w 0x50c08e81890c4d 0x44c02780ed022e 0x13e06584df0812 0x1fc32b81db0665) (w 0x2bdc54d88268227 0x323c67288310f5e 0x2bf42c285050fda 0x179c01386a91a7a)) (q (w 0x31545c78d450026 0x93c7844117919a 0x178c735827f0cda 0x205c23f81fb0c52) (w 0x20c45338a4f14d2 0x3f435783211056 0x2b460c8d551396 0x5741c2852909c6)))) (q (q (q (w 0x15ec24c86a50842 0x5542be86f30702 0x3b44f383eb0a5a 0x10b402785591122) (w 0x1e40aa86a90af6 0x1a9426f83f5022e 0x22444f38d230226 0x13c2ac852d0196)) (q (w 0x284440e411781da 0x3734354839d15fa 0x44e0898b8f1c5a 0x1a7408ec8951c99) (w 0x1bcc77685f30852 0x554354857d0d9e 0x138c1fa811307d6 0x279c08b8a9109be))) (q (q (w 0x224429681011a46 0x156429484510d4a 0x14b447a80ed009e 0x25a2027c04f0ab2) (w 0xc8407c40ed8a1a 0x10b46874101874e 0xa4c0ea86950642 0xe1c63b802b003a)) (q (w 0x1f6c08c822315de 0x158432c86a50746 0x32c027864d0ac6 0xae47f89c2803b) (w 0x1ec5f5801d1df1 0x137c6f380cb080a 0x3be200ec6a51102 0xe43498625192a)))))))) (q (q (q (q (q (q (w 0x1aa43788299073e 0x102432c86a5003a 0x193426f8beb0196 0x15843528c29009e) (w 0x44e40f801d8ac6 0x101403d889d1da1 0x15842b180cb0812 0x1a946148113003a)) (q (w 0x56200ec5630ac2 0x1174258846d096e 0x48468a83a30672 0x6402786590196) (w 0x74352833c8227 0x45c0898ed0822f 0x15842b1801d0022 0xe62de8038803b))) (q (q (w 0x1a944408a910039 0x4060c58100803b 0x44e4e58e1d0d5d 0x24fc29782ab01d9) (w 0x2b4024823b0226 0x2a444081010872 0x1aa408f81190956 0x14a42968b1d0916)) (q (w 0x1a9402786590072 0xc9c06584df07ea 0x3b626f8ebd003a 0x2a74348829f0c49) (w 0x1bc476b8b1d0956 0x137c20480ed0a52 0x32c02780390cb2 0x1a94764801d0d4a)))) (q (q (q (w 0x3b4c763807a803b 0x74352888119f2 0x32c26f84050ac6 0x9a42f54039809e) (w 0x158475d40ed8d0a 0x137c20286a50ac6 0xea201cc0390196 0x14b400e800d00fe)) (q (w 0x27445c741018072 0xe4027863f1032 0x744f386a50202 0xe63778cf0803b) (w 0x32c0278d950039 0x1b243d486c4803b 0x32e13f827c809f 0x2ef2080c66b0bbe))) (q (q (w 0x744e44113855a 0x50e1a18c00822f 0x25820aace9512b9 0x5560aa85071d2a) (w 0x25ea08bc6a5022d 0x2ec192415787fa 0x5760e88b3a82b3 0x62614285f90cd5)) (q (w 0x8020c5c2430459 0x66c0f041198232 0x66e3788ae8831b 0xca20aec63302b9) (w 0x27ba0eac2ad0682 0x253404641db82f2 0x20c451d8a4f0fee 0x1abc280862b1056))))) (q (q (q (q (w 0x25744c485f705e2 0x21944c68987130a 0x1b9c35481fb89ee 0x45c2b586ef0de6) (w 0xcfc09f4201803a 0x4fe08b855916f2 0x38a440181c30201 0x4fc3f988131082)) (q (w 0x16344758517004a 0x18ac37389c30bee 0x26dc08b86ef137a 0x1b3c1d186a9135e) (w 0x31f469440258402 0x17dc01289550566 0x26f44b484bd0b1a 0x262c4db89af1386))) (q (q (w 0x1b9c37986ef0402 0x96354801d022e 0x219446c81291291 0x4fe6fe81168203) (w 0x45a101c01d1cc9 0x80c4e142239562 0x7478e423b8446 0xf2c24c8578849f)) (q (w 0xcfc08b85590bee 0x1aa400e824f01ea 0xe8c3708275066e 0x7461981170ab2) (w 0xe8c370864d0476 0x9f601281170ab2 0x21044018b930571 0x26f44d785f716f2)))) (q (q (q (w 0xcdc19f827d136e 0xe8c370864d04ea 0x45c2ac80250d52 0x297455342758476) (w 0x9f64a48933194e 0x3032142c5f709ee 0x246c185820b0092 0x18a42808a5712de)) (q (w 0x13dc00e82850b1a 0x9e413783351e3a 0x198c0fd839f0dc2 0x8ec35c801d04ea) (w 0x45c2ac856b0d52 0xa1600e80f5004a 0x140434c84b512dd 0x262432686e104da))) (q (q (w 0x1aa419a828509ee 0x45c2ac802504ea 0xe7c1ee4285803a 0xcfc4b482950616) (w 0x2b5c5bc8d29124e 0x50a149c2b30bee 0x19f437089690712 0x1e8c14989bd0c9a)) (q (w 0xacc39787411072 0x255425e858d127e 0x262c4db89af0206 0x7411d8275050a) (w 0x45c2ac80250d52 0x8ee27b8b5e804b 0x9d608b85591971 0x46629481190a59)))))) (q (q (q (q (q (w 0x2c4a101c2230405 0x18242a24285811a 0x245c18488fc8527 0x26242858978853f) (w 0x14a424185788643 0x9d411d81170ab2 0x22cc3704329803a 0x15646084333873a)) (q (w 0x180439d433d822e 0x80419443818bfe 0x156408c4329804a 0x7407a4119822e) (w 0x5ec525896e81eb 0x13dc5af8b470a02 0x156435c83b103f6 0x1aa400e81170ad6))) (q (q (w 0xe1e1018201004a 0x2d1c2808d9712dd 0x156400e8b5f0792 0x7461684f7022e) (w 0x23ec5dd892c8733 0x8041c38398874f 0x7ea1c3c6a9004a 0x742b586b910ce)) (q (w 0x8041c386a90406 0x7ee19481170ab2 0x6e47318ed50409 0xc2c56480670536) (w 0x25bc1b8891b0952 0x18ac280827d14ae 0x112400e89890bee 0x45c2ac86a9066a)))) (q (q (q (w 0x9412784f70b1a 0xe1c35482030652 0x1b82101c1fb0402 0x7ec101864b079a) (w 0x8041c386a9066a 0x3d419481170ab2 0x3d413a8b8e81eb 0xacc61e41fb804a)) (q (w 0x34a441f898b097a 0x1bbc4de85f7003a 0x25a437389c3136e 0x255407a81170de6) (w 0x3b720fdc0f503f6 0x20fc4e189bd0792 0x1aa44d7858d0e82 0x744c584bd136e))) (q (q (w 0x9d44aa82b3027e 0x3d40128b8f03f6 0x5ec5258eac8403 0x45c2ac89b9121a) (w 0x1aa44d78c350f2e 0x744c584bd136e 0x7ec13a89550566 0x80407a8025171e)) (q (w 0x18a456c89268407 0x21bc0be8d8f1506 0x1fcc100820312d2 0x40c2c68c35127e) (w 0x45c25e86a9135e 0xacc00e89b71316 0x2e3c0fd827512aa 0xcf20fdc0f5004a))))) (q (q (w 0x17dc100c7411002 0x80e315858d097a 0x20541538a231dc1 0x2b9c3f987f50ffe) (w 0x1c5420b862b0bee 0x34bc1a987370ef2 0x22e4127cb790526 0x80c15982b5056e)) (q (w 0x1b9c4e186a9135e 0x1bbc4de86f312d2 0x744c589b7022e 0x9d607a887d11d6) (w 0x35244248bbf1515 0x4fb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,15089733908562725355524),(5,140754468692181),(6,1148547112294113455),(7,1144045709878091934),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,17114554581),(18,1148554260126589103),(19,106663500726409),(20,1144051209986597076),(21,623996741834759925533552607300),(22,129758144454851),(23,918837140468826260),(24,145140366901257),(28,1148550411231936713),(29,106663500767381),(30,113261375971486),(31,126457663250626),(34,139654688350388),(35,13423018121),(37,11275534473),(38,13423149193),(39,77380587588830130530107572),(46,15089778950057228369924),(47,136901614280841),(51,13691617436),(56,14794640053176776130566),(57,140754468872427),(58,70124486750212318741995656),(59,117269973957713831009583108),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,1693493110754312313),(68,10625756950164884652056),(70,7707625167041995375460275823583236),(71,103366442524709),(72,136904634491092),(73,1080961229026328744),(74,76775423657688928559104113),(81,126033542186047456325828627),(82,9445854468161928601775),(84,1269911),(89,8892375602350102462600),(92,10182981046451145187346),(101,8781505959233354866731),(102,116558635663509),(103,1153045214363508937),(112,139652205445272),(113,10604445847),(114,10604437650),(117,126457663250629),(118,9482711952254561558703),(119,631424382107316163431516979320),(122,1148554260126589049),(127,9187437914945064476808),(128,64079931191387247671410753),(129,8486488678785503658037),(133,15121510078609214046209153087049875460),(134,7018411948854286449054533474811925),(137,1878057674965737525),(139,17114595547),(140,1148538315395784876),(142,7084234337975530217540),(145,70126183976784384207691929),(148,37783396483965495401381892),(150,11806208975238511067165),(151,96717496956335008839499805),(159,140754603188443),(161,777493448134444314532340260914),(170,1693476619422269561),(171,1117002666804420677),(172,74960485199096761440968851),(174,196820165517359),(176,4464382312605236477972),(183,139101912670389),(186,11216124826914795126824),(195,98966248038457),(196,13577312605488443564077),(197,1053937981793280162),(198,126455515504805),(204,1342132618984276011),(205,9408924974309583626430),(207,15436439719),(213,188186834760201105790816354310),(216,10773132750418941878306),(221,94569275629730),(222,1153061708313116735),(223,103915929772194),(224,9371932388826541416610),(227,1612349146650714147),(229,89464310964519309100261384),(233,10847144907794660253730),(234,94903075195733588503248922),(237,77378373754329416634458265),(238,126455112851618),(239,126455515512999),(240,126455515504802),(244,255037108223340089959562477572),(245,10920936393187220856840),(248,13135135721761327120452),(250,229254751731771),(251,1396143375027322905),(252,58337681405931763935813792),(253,1148554260126589134),(254,1085498367852109997),(255,123159531028601),(256,631415612782937984952175312946),(257,631415613336362825161934282802),(268,111230547431491605453701185),(269,136352328220729),(270,1148521271623278765),(273,17114833115),(277,1541591888941272553707278082113540),(283,1459212463790161989),(285,954876382378442873),(293,101716101177481),(295,34712057837009262833290328124634285713871142436868),(302,6491123774564741343056225133461536),(304,6369414459848786694579663816376346),(305,11806208974138999431207),(309,70126183868677649702600840),(312,1396255534542422078),(313,140754468430005),(314,14020683061327870902491),(315,860290344910356643),(318,3992317970906552656029504850837702878796234756),(320,13577312605488510672943),(321,13577366650333440614441),(322,517290344743213578144359533134091856977924),(324,11215908654132681343016),(325,6166585413865649138679527527186440),(326,9187383865151929393302),(327,2687563784619374850468086639337859646334681244),(328,16711901396),(335,7084306412612870471737),(337,633898146602654634422681567400),(338,72544109475047531433476232),(339,13355938164705535516714),(340,76775275858543159280541754),(348,13355951675504417628234),(349,139651399491609),(353,4612194981814492168239),(359,1121499123700572329),(381,63144820923561998893801776199548338201),(385,89464679944441726964629529),(396,1153058407294967977),(399,77380439978825653285093528),(400,1080980472224227440),(408,1071985917353828522),(409,77380661294733386745127099),(410,1049465171914481850),(418,11363613216609780801565),(420,1711436585461309485),(429,1541621604640814286542195166150660),(430,13909390023763339730985),(436,112162871140533),(438,11363757365882918445097),(439,527421698712905554112838803506),(440,112163139592373),(445,9187564030580252770440),(446,140754468823221),(448,119688268318817900818464772),(449,14228742341),(450,8670983146620136554655),(457,14462598669197799194630),(467,93094151109853367920721978),(474,1116991671687913513),(482,1053958869426839661),(483,113812339941562),(486,5192893617573409751573961408782527),(487,67707705076186928181878920),(488,869294245764432020),(489,1153058409979125913),(492,13208332681419298226199),(501,9408897943914652590239),(503,119860593516741),(504,1878129702909657138),(509,1603340847549096009),(512,11953868503918762827842),(513,1896084170183860260),(517,112163609419970),(518,126457663258823),(519,116561924366530),(520,130306356609221),(525,589327468857800593664715899038),(529,1121502422638174372),(530,873800593164091450),(533,1080995317913796767),(537,918840439003750548),(553,52177918696914427649436388845980712978),(554,932356736383549611),(564,15495544278082228994074),(570,594281345041031373929825476744),(572,52178243255081260601996605983754985491),(573,13208364209366475874383),(578,72544109475046431921832072),(579,1121523865665151129),(580,1080992565509857332),(584,1004412131129745566),(587,96717644530288698296041501),(593,12396644407632502292552),(603,9408924974858399916207),(604,1153058407294771353),(605,1612350796187099209),(616,563009331411771418),(618,126034132639500296744484900),(620,8634031051746929598548),(622,762599174861357561160967536676),(631,1153054010859307215),(633,1053947874310463552),(636,9371981927317293072469),(644,139653010849944),(648,959372836052836505),(649,139650124685433),(655,104575662488404121520398365),(657,12765709898993914953754),(661,37783396267787765082898452),(663,1135043461243666541),(667,126455917600820),(675,4169450608248899772489),(695,633893007081312119729128022171),(699,17114595528),(704,16711630906),(712,8052884166607562656709861632425988),(717,9445881512851785916591),(732,8892389116999288537254),(733,139104932995308),(745,1338782648789837784812605715562500),(758,1076419691482259524),(766,195720250826797),(773,13577366650333440778285),(779,139104127639708),(783,138554573168874),(784,1071985916682657967),(795,196819762864175),(813,112161730027669),(814,195719647174733),(816,14020088508102268690485),(824,8892407134146174632096),(826,76473265913203121821540508),(827,1085496717511090332),(828,15906545869),(832,527400239652242455553395564594),(833,1085497817425494176),(836,13423018069),(837,4612172461068717097010),(838,954855486892179495),(849,237501088940082),(856,77380144655277889911382176),(867,74961259993876903796965417),(877,139652205445189),(879,138553498501241),(885,1153058409375244441),(886,954869236425367636),(900,9445602263834016809135),(901,131955623657584),(902,105564391546937),(904,76776124715054914449703104),(905,15385422325967684952146),(906,14351864145614343290884),(907,1603340847549161545),(908,14499438098204019703812),(909,1541621601013594069809542570573828),(910,14647012050793696116740),(911,14794586003383372529668),(912,14942159955973048942596),(913,14794631044877875544068),(915,4612194985665668808784),(916,1153060606049755323),(917,3481897),(918,3547457),(919,227055728476210),(920,213310087823369),(922,140754468511931),(923,14315015698961427202052),(924,14499483139698522718212),(925,14610163604140780027908),(926,233103042428978),(927,14942204997467551956996),(928,231453774987314),(929,14351918195407746891782),(930,569483248557709473859642834972),(931,14610172612439680614406),(932,235302065684530),(933,869297544769216676),(934,3514711),(936,3219733),(937,3252501),(939,8855491124149307170868),(946,3252517),(948,34156213174254881468850217),(950,3252519),(951,3350823),(953,15347943297296510533668),(954,199567937781810),(955,114857251103395486720557108),(956,3186987),(958,29231214808626033813761762493379106538569716686866),(965,563016477834649641),(966,3449141),(968,29621708139352918277373974),(969,3547445),(970,76776087785532469500395688),(972,3449143),(973,2941239),(974,3547447),(975,3383611),(976,3416379),(978,3547451),(979,113262516822174),(981,3187007),(982,309519165776039699101331357702),(983,873790697559441448),(986,3088705),(987,140204713058540),(988,3383643),(990,3219781),(991,3252549),(993,3187019),(995,12212032834112997130280),(999,59152836550375828698353982977071194140),(1000,116561924382917),(1001,3514715),(1002,3416411),(1003,229254751731762),(1006,1947341606001797778061369811271684),(1009,3514721),(1010,14020606465495427686492),(1012,544994935116857380),(1013,3449189),(1014,3481957),(1018,3449191),(1019,3481959),(1021,1144042955796766823),(1022,3383659),(1023,3416427),(1025,3481963),(1026,72846340749793457857699976),(1027,3187055),(1035,3481969),(1037,227055728476213),(1040,1116999371088609400),(1041,4612194981814089457705),(1042,1135013769598091388),(1043,927847088032825408),(1046,563016481458847800),(1047,954869784503271508),(1050,13135396890949443747880),(1051,59152836567704570843141095777907113990),(1053,207266331369532),(1054,6287802016356599351717242263961604),(1059,130857655943341),(1060,196819964190787),(1062,1751945887061426180),(1063,1387144423317872681),(1064,9445602264932790018197),(1066,1085491218744877209),(1068,76775645036653104854532181),(1072,140204713009345),(1073,138552693817468),(1077,970579147049783329211019296774),(1079,9408956483562110443640),(1081,37782916629923850497703956),(1083,1080994218401956029),(1085,136354475704372),(1087,9445872512797410001002),(1088,16644833432),(1092,76171182144862936817508547),(1093,1008912980031717497),(1095,1071986469458288813),(1099,3800470677031989239849),(1100,76775645036625613304946770),(1103,1612428320011780166),(1105,131957099831405),(1107,195720318378052),(1109,74962256307206961366515768),(1111,1603407919570575428),(1115,9150449850652828827709),(1117,37783101268515667889791026),(1118,76775645018611214795644986),(1119,896345364087651972124035006538),(1121,139653681225837),(1123,274854729019061305799199555590),(1126,927840490963058740),(1127,3320792278522405650501),(1129,195720317820963),(1131,1396146674367512598),(1133,14295834819),(1135,981901275388715101),(1136,140204712665269),(1137,16711991398),(1138,17047691366),(1139,195727364816994),(1140,195727364816999),(1144,15385070979222629425188),(1147,756688308402659385),(1154,15034122392),(1244,170428664864793),(1252,16644833492),(1254,15034024057),(1255,117111143178393),(1257,544989436484976690),(1259,11363739320698083385380),(1260,14462598659850004201478),(1261,1582191371073917402547305542893572),(1262,255039224581416696507137130500),(1263,1711436585125814325),(1264,1711436585461358645),(1265,1148524020402397338),(1266,9408924951216685138086),(1267,140203504918735),(1268,2761003),(1269,195724143591522),(1270,3383607),(1272,544992183921819689),(1273,7220805245081456353340006162628614),(1274,1541626551262151142884897198227460),(1275,1062978719374139562),(1276,1612350796187099174),(1277,71637525768281353465749659),(1278,1071985916615409820),(1279,140754468823227),(1280,8560226112736803233928),(1281,4169446102448839639090),(1282,3984978655114875707442),(1285,986391685037809818),(1287,13208769575668834689075),(1289,1603398571909218325),(1290,70730241040197231972810914),(1293,842268249215500451),(1294,1630371791967707210),(1295,1630365194897940522),(1296,2711877),(1297,1342104578082299938),(1298,77380661380308926557708457),(1299,195720318345252),(1300,1603335349118509092),(1301,3383655),(1302,11363757331797856657444),(1303,196819762864207),(1304,1387139475112869893),(1305,140204713017537),(1306,195719982514212),(1308,1711436584387829820),(1309,4464621033075992297528),(1310,544996034964029478),(1311,3615868118959888179236),(1312,959370087072440473),(1313,31132348864501445294366740),(1314,4464364296557258113044),(1315,139101912703165),(1316,1157562006049824932),(1318,4058747620859293802546),(1319,3416445),(1321,14295867587),(1322,31132865413871204544430121),(1323,544996034964373545),(1324,77380144655278989221634208),(1325,1603350194404778020),(1327,544992184458739750),(1328,3449209),(1329,14295867593),(1330,139104396091548),(1331,3416421),(1332,3416373),(1333,2924841),(1334,196819494158374),(1335,196819964190790),(1337,11437936194384242049083),(1338,37782326334113491792052260),(1339,140754468479157),(1341,76775645018604614839926854),(1342,23892639749),(1343,1558298803558899738),(1344,11585118262331840045082),(1346,1711436585461309493),(1347,1711436585461358651),(1348,70125113998057619821199513),(1349,1486237360290619461),(1350,495455339551440964),(1351,563009331411722281),(1352,14295670937),(1353,27918278712),(1354,14228070405),(1355,8080516169785152913555),(1357,8301904120816382165128),(1359,16980517057),(1360,136352327213109),(1361,470968576149796767899684002923542193684484),(1362,563012082405703748),(1363,1711436585125765173),(1364,14647012060140618694660),(1365,1711436584052072501),(1366,208915598762076),(1367,1441187618846318624),(1369,1396151622773940246),(1370,544997684500004920),(1371,208915598762044),(1372,209464213725252),(1373,14295400517),(1374,1396151622572613654),(1375,11585118260682169860122),(1376,139104932602043),(1377,1396151622572638230),(1379,486442641329111076),(1381,14020507397294648033377),(1382,13577312605488510672937),(1383,13624737989),(1384,208915598319661),(1385,11584848046354197815322),(1386,196819964190755),(1387,4169446102448839475241),(1388,1612349146651181097),(1389,77078356138423476800716986),(1390,1603340847884443689),(1393,72846451614928575923609761),(1394,1387144423384981540),(1395,1612350796187099206),(1397,563016480049299512),(1398,563016481123303480),(1400,37782326334113491792052265),(1401,1085498367852232860),(1402,107606351922296704683540516),(1403,206716306726965),(1404,1711436584052023349),(1405,1657393389933281328),(1407,14295793685),(1408,1711436585461702748),(1409,1603343596931948585),(1410,196819964190793),(1411,1387139475112796180),(1412,7859218298442515480729),(1414,1657393389933281360),(1416,196828621234246),(1417,13577312604387119996969),(1418,195724143591527),(1419,11363464597822077575204),(1420,792374714829109685930913316909),(1421,1139543212782231701),(1422,128656686538949),(1424,15705358435),(1426,1396151622572638246),(1427,1396172513696243753),(1429,93090424430650735255265330),(1430,1053941277240696884),(1431,66524480446500),(1432,102264782921786),(1433,131957302050973),(1436,4612194985665668546608),(1438,72846562326919315621159088),(1439,119860995194963),(1440,1062978717293699247),(1441,103366643802266),(1442,208919893876849),(1443,14228324473),(1444,14228717689),(1445,8301940162808614428822),(1446,1396146674166276143),(1447,1603343596663513133),(1449,1058450378654703779),(1450,129207516225741),(1451,1013431975708008608),(1452,1711436585126076507),(1453,3434429106416450869538842444045957745015308292),(1455,954876382378442836),(1456,13577312606038266601520),(1457,1121528811856863385),(1458,140754200363061),(1460,138554573168797),(1461,1117009268773757081),(1462,77379554359468630784475293),(1463,140754468479163),(1464,15034122440),(1465,9445818464106941358256),(1466,1603350193733214249),(1468,1711436585461702716),(1469,93090719474970923953963037),(1470,1396176911138701359),(1471,1711436584051974173),(1472,1711436584387518493),(1473,1067481766225600674),(1474,1058450378654703789),(1475,132507057873052),(1476,9445818456959444689056),(1478,7416419872882147139732),(1479,1117005968963780728),(1482,9445818463007429746864),(1483,9445818460807802511536),(1484,77378373745326615895974041),(1486,1153045213625196697),(1488,129207516225743),(1490,1144037465285173341),(1491,92369178271801),(1492,959372835851509917),(1493,1071985916682657955),(1494,11806479192865622130736),(1495,1044957722989633672),(1496,9150593986731625611357),(1498,1396149973305196582),(1499,98967321780281),(1502,229255087276082),(1504,126458065084500),(1505,15385620501941931622450),(1506,17047486549),(1508,17047486676),(1510,1835220),(1511,1148549311249539162),(1513,1703910586891928834940339568640004),(1514,229255355711538),(1515,17047683296),(1516,206716306628649),(1517,1121520017173127321),(1518,15121652085187000624538223610226065412),(1519,1878054926790713394),(1520,1878059874593038386),(1521,93095146734081010892685348),(1522,126038375449184045097173033),(1523,1744917),(1524,14647124667723489001476),(1526,130857723322411),(1527,1603340845535633449),(1529,1657386792662081613),(1530,89463204128345290686382105),(1531,93090424349583742737989661),(1532,1855518784631513124),(1533,1139547610694820027),(1534,1071986469458256035),(1535,1603340846676647972),(1537,9187491964736991600776),(1538,136355146301539),(1539,139650863153215),(1540,128654940856372),(1541,98966248038452),(1542,16644735128),(1543,17047535715),(1545,2367765),(1546,17047289953),(1547,11585118262331840045098),(1548,98966449619093),(1549,130857723322443),(1550,10920724722354997215240),(1551,14698496159),(1553,229254751805490),(1554,229255087349810),(1555,683372221236001323004608028690),(1557,1711436585461358637),(1558,116561118437440),(1559,109964048670784),(1560,9445746397715132653728),(1561,131955623403632),(1562,1878059875398467634),(1563,170980635459634),(1565,4169446090902021226537),(1569,1153045214564720793),(1571,14056842373115293614154),(1572,1342130966160039973),(1573,139104395993269),(1574,77379554359468630784540825),(1575,77380144857966262831554733),(1576,1085491219013312672),(1577,1744965),(1578,113261375897751),(1579,8560194582591139291289),(1581,77380661380311125581226160),(1582,229253677752355),(1584,486442641329258546),(1586,9445746390017544257688),(1587,11363640238757300838436),(1588,1396146674166186003),(1589,15532644931812305838116),(1590,96718677547953526690521113),(1591,1121499673456353444),(1592,4169459615445604016169),(1598,209463542431794),(1599,231453775061042),(1600,1153054010859135136),(1602,1724175665335251888982071854546948),(1603,14124447072712326717601454937149063172),(1604,230905831325756),(1605,89464679908407982143356964),(1606,1751954682080706564),(1607,544994935116832809),(1608,77379554359468630516039833),(1611,58640023424193627449081977),(1612,139103321989308),(1613,911217564834510601242796245039),(1614,869299194237984938),(1615,544994384287301682),(1619,954862085169905721),(1620,1711436585461260333),(1621,229256563843149),(1622,14021128846211247677481),(1624,170428664815647),(1625,900818889641361465),(1627,1711436583985127484),(1629,2498855),(1630,13577312604388932247600),(1631,1445724207110955067),(1633,77380144857966264442429647),(1634,195717969240100),(1636,1630365194897940554),(1638,1062978720179380399),(1639,1387139475112747028),(1640,140204713017569),(1641,139103993340097),(1645,139104396083425),(1648,130305551278274),(1650,927837191354384408),(1651,8043739782374401204373),(1652,11363685296194319745077),(1654,1085491218744877216),(1655,1603350193397932105),(1656,1153054010859307209),(1657,15532464787827211018276),(1658,140754468872379),(1659,1878060973500547109),(1661,1148547663123669167),(1662,1071986469458370723),(1664,918837140670292132),(1665,1062978718233223331),(1667,1139515171880214698),(1668,77380144857966264442167465),(1669,8781713157805858996423),(1670,8560325192478562525320),(1671,828750302970847368),(1672,3615931167705135464473),(1675,14020088508102268952661),(1676,1603350194001715241),(1677,195721459228708),(1678,986391685037899923),(1679,8892344075503443386521),(1680,140204712927420),(1682,139104060137653),(1683,126457259958374),(1684,1711436585125814331),(1685,11476992165),(1686,1711436583582212125),(1689,4612231013360290168885),(1690,959366237774971033),(1692,1387177409069359140),(1693,1396148323836280854),(1695,72845197051658138817970329),(1697,70126183994798782717378696),(1700,195720318345284),(1702,1080966173539803194),(1704,4612172461069388365874),(1706,12483723315),(1707,495455339551465540),(1710,129758010237141),(1711,1139543211977195721),(1712,70126220762172394527023240),(1713,13356212885382383886434),(1715,864788446912536744),(1716,1153045214564720799),(1717,873787398823288983),(1719,9408767325230800994356),(1721,77380144848943669944123561),(1722,10810089283462109380612),(1723,96718677764131257546375213),(1725,4612231013360290193464),(1729,8855491096657825472564),(1730,864779649745617045),(1731,8670983144969795371167),(1732,119860459299015),(1733,139104932946113),(1737,105563922063512),(1739,77380144799411770624581785),(1740,4464553463685533098037),(1742,139104395993275),(1743,74961259993876903796998308),(1744,140204713058491),(1747,112163139592379),(1748,65893504672012992762839186),(1749,4464594007628192350258),(1750,9445746397715199697053),(1751,563016481123041336),(1753,9445818463005819003055),(1754,140754468872373),(1755,1121499673456353443),(1756,105563317805113),(1763,72846562344937562890952873),(1764,1080961229026295973),(1765,864795043109781656),(1767,9408924972110560370878),(1768,5192893616666457123424463413010607),(1769,633898146676441610717519790248),(1770,139651802579102),(1775,1697919189106729001),(1776,140204713058485),(1777,6936804533563641110676),(1778,563016481458626613),(1779,128657558904986),(1780,1153045213423902880),(1781,13208350698567593484326),(1783,139104060276917),(1784,9298194960917522522197),(1785,508965587268436018),(1786,9408924974309382127772),(1788,4442372646602786243497146228965522),(1789,17047486537),(1791,139104060276923),(1793,927837192025522216),(1796,17047486664),(1798,8486285993711320203427),(1800,17046896713),(1801,17047290008),(1805,959372836119945369),(1807,16644833480),(1809,139104060276929),(1810,1053968770869780564),(1813,1153045213960863901),(1815,1085491220154228929),(1818,9371981877839135318084),(1820,17047388281),(1821,14295670941),(1822,72846562344933714600403120),(1826,9445746397715199697055),(1827,17047289977),(1828,9372026982010767482948),(1832,138554573144173),(1834,140754468569269),(1835,136352864862328),(1836,129207717552335),(1838,1873531533605093414),(1841,77379554359467530467483801),(1842,138552693194873),(1846,1013424278321225913),(1847,116561118437433),(1850,1612350796187099177),(1852,17047683157),(1854,139650057314361),(1857,17047289941),(1858,17047388360),(1859,954869784503271545),(1861,4612172441275964235802),(1866,25233924161),(1867,960756323050346804231322861572),(1868,17046896761),(1869,1144019870548959289),(1870,4169446102448839548969),(1872,114856808354486429422420020),(1875,842274297536159913),(1877,8707723493685574607012),(1879,1121502422705283220),(1886,1053962723623739578),(1890,136353670561912),(1892,136354475974837),(1894,109961364316184),(1897,14295474329),(1900,17047388243),(1903,114857324944418279247052986),(1904,13577366650333441122352),(1907,846777897163530409),(1911,1062978718233108643),(1916,120410819084474),(1918,1085491218744877215),(1922,13423018105),(1923,11363739317948901638164),(1926,116560715784250),(1930,139654621364249),(1931,1053962722549907605),(1932,108205502440041064025571380),(1933,1121524412467937428),(1935,1153060609002545301),(1938,126454038732902),(1939,25233924149),(1941,8301940156211544694937),(1942,139103993036956),(1947,1053962723623600280),(1950,10625756950164750401559),(1951,17047257209),(1952,1914091971288031279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2469668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212431b860b0ba5 0xa9c40b883f0fea 0x17dc31588411006 0x7468e8df88527) (w 0x200c13e82b88653 0x20fc42087eb0fea 0x11dc45c851704ea 0xad415b862b0bee)) (q (w 0x270c35489af0406 0x45c37789bd0dce 0x744c589b703f6 0xa9a13ac0f510fa) (w 0x21f4127427d841e 0xc9c4d788eb1172 0x26dc4c589c30d52 0xa4c00e822301ea))) (q (q (w 0xad415b83271172 0x270c35489af0406 0x744c589b70446 0x25a2101c0f510fa) (w 0x45c2ac82030666 0x80e07a81fb04ea 0x80c4aa82b30401 0x17dc4d7862b0b1a)) (q (w 0x1aa44db82231386 0x7407a898b097a 0x3184155893e8403 0x94412981570652) (w 0x1a6434b85cb051e 0x16340408025053a 0x262c25e86a9135e 0x14bc03089b7003a)))) (q (q (q (w 0x45c2568119027e 0x8044de81fb0c96 0x3972101c0f504ea 0x564410424f986a) (w 0x19450d802f1a02 0x6dc54b8820805f 0x93c155893f005e 0x17540e682ed0836)) (q (w 0x80c0ef89271ba6 0x941ce811912d2 0x1aa44d78081136e 0x744c584bd095a) (w 0x26f432586e10712 0x15640fd80f50402 0xf1a012c275022e 0x1b840128335079a))) (q (q (w 0x1aa410089bd0c96 0x156407a81fb04ea 0xfac11d4025822e 0x402017c01d001a) (w 0x3d67328c2d09ee 0x45c37986e7005e 0x1bbc0128c33003a 0x944f3801d022e)) (q (w 0x166c6b48b5e8203 0x45c2ac802f01ea 0x94080801d0446 0xec066816881eb) (w 0xf441868e0d13ee 0xa6c1248241049a 0x741b883e107be 0xe140be859b0d52))))) (q (q (q (q (w 0x3d201dc1170ab2 0x223c34940f589ee 0x4dc2be41198c2a 0x18fc08c8df50a5a) (w 0xbc19a801d1866 0x3d408b85590d52 0x15645d080250202 0x3ba017c025022e)) (q (w 0x360178025001a 0x1a2a077c2ef1219 0x12f415985850c06 0x25541a186a9135e) (w 0x26f44b489c3001a 0x45c37786f30dce 0x3d600e802f1316 0x161435187a50285))) (q (q (w 0x12f44d789690716 0x255415989c31316 0x1aa400e813f001a 0xbc08b855901ea) (w 0x166c01d8b8e8203 0x40c49f8b5510de 0x3d4354801d001a 0xbc08b8559004a)) (q (w 0x15640128ba10202 0x262a006c6a5022e 0x35d441a401d82ae 0xbe6298ab4804b) (w 0x39f417b8a911221 0x52c0a482dc8077 0x252c553893481eb 0x74c65d82888203)))) (q (q (q (w 0x40e0c8825b0472 0x3404064825100cd 0x13fc488411785a6 0x4de18980448233) (w 0x267209fc6f70d89 0x11c42c14143897e 0x2fa43ee41578d8a 0xafc1ac87d70e76)) (q (w 0x161c5568ab70cba 0x346c0d485fd149e 0x64072415994ce 0x9e45b982a5007e) (w 0x10e201fc1e10106 0x7642db803d094a 0xf5c07d8049007e 0x10cc024818502f2))) (q (q (w 0xb540f781b505a6 0xf618b8b8d062e 0xf410583d51719 0xf618b804905a6) (w 0x11bc1b88de300cd 0x2e3421c843702fe 0x82a01fc3170092 0x19a0b4c1d9052a)) (q (w 0x11bc0bfc37103f2 0x10740618439086e 0x58c0bc8079171a 0xc5c0248d6101be) (w 0x2ec07240df8b8a 0x315420f803f03b3 0x1242e2816901be 0x76401e403f862e)))))) (q (q (q (q (q (w 0x19c2578bcc807b 0x204686826b0372 0x30c584803f0092 0xc5c01e8179171a) (w 0x37c00d8d4281bf 0xf404081791612 0x272201ec03f0092 0x5fc0b285cd16ae)) (q (w 0x5e45c680c302c6 0x1aaa01fc03d062e 0x2dac68740df801a 0x173418b8049007e) (w 0x26da01eca91007a 0xfe4de89af13f2 0x5a62b2800d0acd 0x3ec54d80c71799))) (q (q (w 0xf601e8049062e 0x8aa0bfc40909d1 0x19ac469823903ca 0x180c63541d9944e) (w 0x181403b41df835a 0x78663f899c80ef 0x25720f7cee700cd 0x2cfa0fcc96b0a72)) (q (w 0x230c4e341fb897a 0xcdc0af800e8403 0x340fd400f8676 0x2e944e342039db2) (w 0x88e148899c8417 0x3f211dcc6b1911 0x11cc523424982ca 0x237400688f2849f)))) (q (q (q (w 0xb601681c084b7 0xc620e0c30b1d4d 0x18d42ee426b8e0a 0x2ebc2bc42758882) (w 0x32fc5d642799a1a 0x34fc0c6820c851f 0x20403f8d0d0d1e 0x12425c831d079e)) (q (w 0x130c2c987d6831b 0x339464b80fc8527 0x440138c550612 0xb561718013002a) (w 0x222c2828a9b19c9 0x4c008802718aa 0xb543d782ef802a 0xb5600980150022))) (q (q (w 0x339407d80c71d0d 0x209c17e8307119a 0x9c62a82e305aa 0x3ee00980150022) (w 0xeb430b8b83066d 0x20942128d210d96 0x584295833f0682 0xaac27180ad018a)) (q (w 0x13dc417888b01f6 0x339400980150022 0xb564138b8f0a0a 0x3dc53480ad160d) (w 0xbbc0c2882b1c06 0x2a4446682d50d5e 0x13dc282882f19ca 0x540138c551116))))) (q (q (q (q (w 0x2e3c07d80130022 0x34841298cd08023 0x562e380b28027 0x4600886a51ba9) (w 0x2952013c1ad0475 0x16fc2dc40b3855a 0xa842e58b3c81f7 0x12d42e584388477)) (q (w 0x6a45f487d685ab 0x1c5439881ca85df 0x140406b80db03d2 0x163c2d781c70e56) (w 0x1a7c16f82db02a6 0xbd441887f70b56 0x71e41489ed039a 0x341a0e5c60316b1))) (q (q (w 0x4218cc36b1b52 0x1e603e807b00f2 0x4945a183ad0671 0x17a4353865e80f7) (w 0x19c04086f5089e 0x1fc116861700f2 0x90c37c86e300f6 0x2ec18c82d1033a)) (q (w 0xb4c0618a410522 0xdac364836b062a 0x194359811680f7 0x1f6692827306d6) (w 0x188a08bce3b0c2d 0x349437a81170cf2 0x1ec482807d04e6 0x26a203dc2730dee)))) (q (q (q (w 0x19e4365407d8232 0x2544e0411780ce 0x169c36586190233 0x36dc0db82d1061e) (w 0x30403d88db00f2 0x1a9427180c9022e 0x6de26c8988822f 0x8b618787050d6d)) (q (w 0x90e25085350e4d 0xf7a18ac31714b1 0x287a18cc30d06ea 0x1ffc4fc862b032e) (w 0x65e41887f71056 0x333c162813117a5 0x3542098c1a9000a 0x12416a4329897e))) (q (q (w 0xcce2c289d285ab 0x2c4a120c2410125 0x291c1ef433588c6 0x191c008433d8dfe) (w 0x14e44cc436b8c92 0x14e44ce43759316 0x361c6c44385931e 0xe6669a8910870f)) (q (w 0x1a641d4c4b51c8d 0xeae2df863d138a 0x2e1c34381770b05 0x5dc1d4869082ef) (w 0xeac2df89c50c7a 0x184c259869082ef 0x160c0c08910878f 0x5dc00884ad0a0a))))))) (q (q (q (q (q (q (w 0xa7414b83c700ce 0x16fc31e89c50756 0x17a4246857a82ef 0xa5e14b80110c7a) (w 0x391a07dc38701f5 0x16dc6c383ef086a 0x2042f480fb03e6 0x16fc31e8063052e)) (q (w 0x11ac79f40fb853a 0x3ec03381f38bd2 0x7ca07dc29d0c7a 0x60474c41f38c7a) (w 0xa7407d81f300ce 0x244207dc68f0d0a 0x13dc282898f1da6 0x16fc31e8695170e))) (q (q (w 0xea44e2817701f6 0x271a07dcbd7138a 0x11c10441778d7a 0x2ea41b881ee808f) (w 0x7ce33c81ef8616 0x3e2104c2f71215 0xe6c19b416382c6 0xa760b28d0e852f)) (q (w 0x395a1c3c5f51475 0x1414485439b9e0a 0xeae2c78bde8753 0xdc21e3c7071b59) (w 0x5fe70d80c702fe 0x25621e4c2290675 0x26cc4b6892b164e 0x2fe05f80788797)))) (q (q (q (w 0xe961d283a30021 0xeb21e6cc5d0e39 0x57e19d833702be 0x7665a7860703b1) (w 0x2f121d6c6f716c9 0x298c0b743d18dee 0x1a9c4d9811707af 0x1adc37a83d1131e)) (q (w 0x2f2208bc5cd0626 0x173408b8943075a 0xc7403e43d18996 0x45c4a185cd075a) (w 0x250c1d6807c87d7 0x137a20dc5cd022e 0x1241e7808108ea 0x1be41f586a70836))) (q (q (w 0xf444c78b650dea 0x173408b8943075a 0x267208bce090103 0x306419c43cf8a66) (w 0x296c5358c8a87a3 0xacc61b8bb487d7 0x24ac23e8b128837 0x74a210c6630432)) (q (w 0x19a2212c5850b16 0x1af2214c63108f6 0x190c008442d988e 0x1c045b2442f8c82) (w 0x10d62af80108867 0xf7c1f2826d0125 0x10d62ae84348883 0x248a224c6ff0d99))))) (q (q (q (q (w 0xe7c1f1444d8bf6 0x1c1c1f244518532 0x50c4c7445d830a 0x11ae1d083e08287) (w 0x1e21d3c3a71291 0x1a2453940ab8156 0x29941bc833f074e 0x7ec351879d0f26)) (q (w 0x138c3538b210052 0x36d46aa86c91636 0x184437a8cf50d4a 0x20437a83d30b76) (w 0x1e741e543a78d4a 0x1a9401481fb0d46 0x138c6aa86a71642 0xde46da8cf50c22))) (q (q (w 0x299437a86c91636 0x138a014c3a70b76 0x26ca1d3c6c91e3e 0x25644b6892b0166) (w 0x13044ce40b39286 0xf4e1c5841a8797 0x246c4c38ad71309 0xf3c4c7446d9312)) (q (w 0x195432b8010879f 0x90e2fb824288df 0x27841a881df107d 0x2c14841df85f2) (w 0x11fe37b811688f7 0x24ac63887fb11c9 0x1ec006894308fe 0x344e0447b88f6)))) (q (q (q (w 0x26ea23dc47b0052 0x25b223dc47b001a 0x3af4560847b001a 0x151c4d9447b89be) (w 0x11ec148447f92fe 0x18c5998dee88f7 0x270461d892a8917 0x37ca252c9bb1286)) (q (w 0x271a258c9c10db6 0x233a261c47b001a 0x22fc25d8d490852 0x200c4dd89c11366) (w 0x21043f587f5102e 0x132c28b86bf107e 0xcfc7288b210522 0x130c23d800d0d4e))) (q (q (w 0x120c0248a0089b3 0x355a283cacf163a 0x27044d9897f0c56 0x14a42ba828d1376) (w 0x138c7288c190a0e 0x11ec353800d07ea 0xa4426f8de70152 0x285420380788153)) (q (w 0x29c0548ee71b6e 0x137c35b8f171bce 0x2a626c829109c6 0x7bc0608a5300f1) (w 0x2a43878db705a6 0x1364006847b0522 0x11fc4e0428d8d6e 0x11ec4d48e511376)))))) (q (q (q (q (q (w 0x6cc106447f801a 0x1e414d804909b3 0x101432d80a71832 0x137c27184091bce) (w 0x3423f86b70e1e 0x1a9c054847b051a 0xc4c79b40a98522 0xa44054828d863a)) (q (w 0xa4423d861f1aba 0x1adc14682908153 0xa3605485c90e02 0x288c2a884c90a3d) (w 0x1de43a1871500ba 0x2bc223fc7bb0f82 0x2b1a286c3510556 0x2fe228fc2ab035a))) (q (q (w 0x149e15581ad0e5e 0x14ae26085870a3d 0x29b2298c6a51381 0xb32276c2df09da) (w 0xbb42864545990e 0x9763c2825c8a1b 0x1d2c0528dc907c9 0xb9c60e454786be)) (q (w 0xb9c5f24559839a 0x17a22b0c2ab0b0a 0x158e567888919c2 0x19a07fc04d01fd) (w 0x9245ed45659da6 0x92618d81851806 0xf941ef826d1b91 0xc6e6f8898484db)))) (q (q (q (w 0x3922b3c1f912bd 0x5c09240e5802e 0x6600c8124802f 0x1e2053c0a700f1) (w 0x2ec03c41218242 0x2f605e80788177 0x1e208dc11b00f1 0x30403c4115822a)) (q (w 0x3060068bce80f3 0x3b2092c64f0bd1 0x163413a40ed84de 0x9d62c2876884df) (w 0x10a2016c00d0059 0x1a7c2c844298b0a 0x6365b1818c8aeb 0x2e7202dc05b03b1))) (q (q (w 0x18ac15341d98de6 0x163e71187108b17 0x1b2436281410c2d 0x14044aa459189c6) (w 0x28922c9c9470d4a 0xcfc690459b8b96 0x161c2cd89150a4e 0x12d44968d5f086a)) (q (w 0x13044a286e71896 0x288a293c00d1296 0x287c33584a313d2 0x11843ff881704de) (w 0x28ec4158831032e 0x17d44aa88ab0d5e 0xbc44a889530c56 0x344a586a9129e))))) (q (q (q (q (w 0x149c213856b12aa 0x1a944a289510b26 0x614373857c832f 0x1a944aa850511f6) (w 0x2452293c197086a 0x24b418b85938a3e 0x16860c2831907c6 0x168449682950b25)) (q (w 0x141447d81850632 0xe7c4a885f50b0e 0x252c2608a9f12a6 0x65c29386e7001a) (w 0x65c3528954832f 0xc6625a859a832f 0x1b12293c6f714ed 0x93e26f86c9049e))) (q (q (w 0x166426e45938dee 0x614383831489bb 0x296c15f86be8b33 0x16145338a4f0fae) (w 0x29a45f18bee857f 0x1abc34f882b14ce 0xd645bd8aea8b43 0x37a2d1c2ab05d6)) (q (w 0x27461345ab8b8a 0x16c625b84348b5f 0x1b82235c17d08d5 0x17ec48445b3886a) (w 0x16e622682f30b6f 0x16e449482f3121d 0x17ec17689648b73 0xbb44b545bb889a)))) (q (q (q (w 0x14ba2ddc5bb1252 0x3fc43145d38a02 0x394417a852f16c6 0x175e49485bb0b72) (w 0x24a42eb82e71281 0x178e2fd89768baf 0x175c22682e71659 0x3fc1248b70889b)) (q (w 0x16e47288b63009a 0xf122ddc44d0b76 0x17ec4d045e79522 0x14bc2f385b88bf3) (w 0x113622685d70b76 0xdac00882990d25 0x16ee1d08dce8b73 0x1c1c1b58cc30b71))) (q (q (w 0x175e3788c5a8b73 0x17e2255c4ab0871 0x14542db45e789fa 0x16ee2af85ba8bf7) (w 0x8022ffc44d0d5d 0x175a303c6b90d52 0x175434945d7895a 0x182e25b864d096a)) (q (w 0x10d414c839f062a 0x1ab430385f31186 0x310c0c288a30e0e 0x2dfa18ac8a30e0e) (w 0xc542fd46078a7a 0x17ee25a8d72862b 0x178a308c3150bc5 0xc5645183151c5e)))))))) (q (q (q (q (q (q (q (w 0x17ee38382a10bf5 0x230a30ace450021 0xc5430884b50b62 0xc562f388a30be6) (w 0x8022d8c6a50a5d 0x14be29786118d4a 0x184218ac6b9062a 0x174e35c85d30d72)) (q (w 0x2894308c43519e1 0x1ae410084b50dde 0x228c2e985e30b96 0x9fc34b45e78bce) (w 0x10d40b5864d077e 0x2cb41a885790b06 0x17e425a86ef1522 0x178c45185f309fa))) (q (q (w 0x1cb422682010ba6 0x13cc2f385ff1066 0x16dc1e286b9062a 0x80435c85b10a0a) (w 0x299c47342018d72 0xf160e683d2862b 0xf4e48180b51301 0x24aa226c63310d5)) (q (w 0x271c4b689c103be 0x154c2aa874683bf 0x2e4002847889e7 0x8e412f871a88f3) (w 0x282a2a9c6690cde 0x18f42f54555823e 0x16de51084468b63 0x88a2e9c0c509c1)))) (q (q (q (w 0x1a943fd42238a72 0x25aa298c53111c6 0x14c22f1c95f0a6a 0xaac25845318d4e) (w 0x132c11186bc8963 0x88e4dd89c10bee 0x24ac116851f1285 0x250a2f3c58704d6)) (q (w 0x17d4495851f0a4e 0x149e4dd85871382 0x149c2e185cd09f1 0x26ec4e085310bea) (w 0x17d42f380e089f3 0x26ec4e084f9090e 0x1ec08c40e18996 0x1a9c1d680811286))) (q (q (w 0x132c0a180e11d06 0x17042e68094875b 0x25603d84f512fe 0x17042e688991365) (w 0x12c44e080e1012a 0x26ec4e080951286 0x50c1d680e10996 0x132c11184c3138e)) (q (w 0x3a7403d8580812b 0x345c26140e19132 0x2544d489bb1382 0x270468b89c68447) (w 0x1a9c42c43ad9352 0x46403d8898890f 0x226203dc1431366 0x20403d86f914ee))))) (q (q (q (q (w 0x50c35389b3090e 0x384495407b8996 0xeb2070c9bb1382 0x26ec04a822300f6) (w 0xf2c0f180e080f7 0x305204ac9b308f6 0x1a9c04a892b0102 0xc9c77c40959352)) (q (w 0x1f2422280071446 0x1cfc02e849d0efe 0xa0c7708669087a 0x1ff44098a1d143e) (w 0xfd445387e714ce 0x1504054892b09be 0x72c556899d0a86 0x263c47988830a62))) (q (q (w 0x2544e385f71352 0x2564dd89c100f6 0x1b2409f847302dd 0x1ec4c786f709be) (w 0x1cd402740e1812a 0x38437b859309be 0x13e03d898f012a 0x129452685cd12fd)) (q (w 0x14c435383cb1366 0x2d946ae82ab0b0e 0x26ec330896d0e0a 0x2544a189c71382) (w 0x13c30f807b131e 0x1c5415b874081c3 0x1cdc3ee84430a32 0x346c32e8a1d034a)))) (q (q (q (w 0x205440987eb0ffe 0x2304298892b0432 0x15ac03d88f31106 0x1af409a8587012a) (w 0x26ec5bc83530bea 0x13c4e3896d1382 0x36dc20380788233 0xcfc03384df09c6)) (q (w 0x270476f8b79059e 0x38ec02789c71376 0x69603d898f01c2 0x6941358a911c25) (w 0x1ec4c7809501c2 0x68c2118580834b 0x299c1e58d1b1d3a 0x2b6411687f31aba))) (q (q (w 0x26cc0d2892b0232 0x271c30f80e10d4e 0x263c04a8587009e 0x26ec4e0853100f6) (w 0x64c15b8024809f 0x26740f084430466 0x2a450e82a714b6 0x24ac04089c71ca2)) (q (w 0x163425d8e7512fe 0x270429886a71366 0x1fac44188c11376 0x2104401883f0fea) (w 0x2b344b64025809e 0x35244d9404f9382 0x12c353827880f7 0x25625a87010b8e)))))) (q (q (q (q (q (w 0x3ac04184931ba5 0x5407884e28153 0x25435b84b50152 0x2a638085c70d4e) (w 0x2a427280f106f5 0x171c38086b7096a 0x3cc2c140a9812a 0x171c35b809506f6)) (q (w 0x52070c701096a 0x1adc64080f30fa2 0x2a404a85c70e02 0x11cc151401581c2) (w 0x12d4070801500ca 0x343200ac5c70e02 0x160c1258baf0d4e 0x6204ac6b70af2))) (q (q (w 0x211c03f80a713f6 0x3c0af833b04ee 0x94c16b8795066e 0x189c0308251048e) (w 0x1a9c18f8e550c3e 0x25425780150d4a 0x2e0058090801f 0x1adc37586a50089)) (q (w 0xfbc21b400f801e 0x2d0432f8d0b0bd2 0x1e54022836900be 0x1adc00a86a5004a) (w 0x3c04a84a9095e 0x2d04008405f8d4e 0x1e5402283690aaa 0x54352805f004a)))) (q (q (q (w 0x25425484af0d6e 0x3c09f86a7001e 0x1160a180b2801f 0x940ef86f70b21) (w 0x1a944a1805f8d4a 0x123c22d4015802a 0x10ca03fc5eb0bde 0x208c4e080958b8e)) (q (w 0x112053c5811256 0x2c0128cd300be 0x29c4e380290dee 0x9202fc5a7057a) (w 0x22f2053c02917f6 0x254054c9c7057a 0x169c02f8327014e 0x26cc007822d1286))) (q (q (w 0x208c054400f8d4e 0x1a9c4d9892b138e 0x171c0128cd31382 0x54022405f801e) (w 0x17c0ef800b17f6 0x171c01286a7057a 0x31b441b400b801e 0xfe415b87eb0e5a)) (q (w 0x354441f884507fe 0x50c29c8177154a 0x161447988c1133a 0xbb414389c70c06) (w 0x113c1f94015931e 0x29ec05d83f50826 0x5429c8911154a 0x1614048898f133a))))) (q (q (q (q (w 0x944e089b31256 0x2a446324015938e 0x12bc4fe8229002a 0x3c6c68082d10282) (w 0xfac31481a30d6a 0x25b43ca82ed04ea 0x24ac35389b3039a 0x941be89c70c06)) (q (w 0x171c4e0800b1286 0x33c0084015801e 0xa5c0c280cd19ce 0x151c6958eaf0676) (w 0xc3c21180a506be 0x7dc18a8796808b 0x296a02fca911222 0x1b0c3f3833f011e))) (q (q (w 0x78429c872f107e 0x2444c78143133a 0x1142c082b300be 0x271c3018015061e) (w 0x2c4a181cd06fa 0x3c2e389c1004a 0x1a9c4d9892b0b0a 0xd5417683be8017)) (q (w 0x1f343a1873902da 0x18cc23084a30f96 0x1cb4027866f0842 0x23044208845102e) (w 0x180c4d988f31106 0x27044b68287138e 0xcfc524400f9256 0x16740d1800f0d7e)))) (q (q (q (w 0x180c2c28a5b16ea 0x15ac21389c71382 0x1c140ef89431256 0x26cc00587010dee) (w 0x1084142400f8d4e 0x1fb453388411026 0x109c2b58883001e 0x180c382896d1256)) (q (w 0x1c044e086f7138e 0x194c71a400b8016 0x25fc11383310c52 0x17b44d9400f87ea) (w 0x944bf86a70ac6 0x1ae400ac4df07ea 0x3a1400586630c06 0x85c0ea40458016))) (q (q (w 0xdfc79e822f024e 0x1c840a0875d0efe 0x36c0b580f70e2a 0x7140e483b701a2) (w 0x79c4888c07157a 0x1e7c3d98cc50606 0x29a43f6872b13da 0xbe4427878f0f12)) (q (w 0xcfc4a18287035a 0x1b241be858112da 0x271c37b8bfb19a6 0x15ac44188c1008a) (w 0x2c4bf892b009a 0x11633180250bb2 0x34e2027c00b1d09 0x227c4b687f314d2))))))) (q (q (q (q (q (q (w 0x105428189110492 0x271c0268943035a 0x270435389b30052 0x2c4bf892b008a) (w 0x11407f8e10808b 0x2e005897f009e 0xb9c0d685610ee5 0x2c6fd4045839a)) (q (w 0x185c33a404d92fe 0x13e27184df018a 0x2f2202fc00b00f9 0x17e005805f1522) (w 0x33ca047c403107d 0xac4157878d0a8a 0x2a3c53a883f0c1e 0x6b417c83511556))) (q (q (w 0x23e04781ca812b 0x23c4e08b630a11 0x220c460809512da 0x263c4d981ad11e6) (w 0x26a404883cf133a 0x1fcc3338ad8811f 0x135428f877103ce 0x6b440d82ab039a)) (q (w 0xa44e089b30b0a 0x2c026808f138e 0x1a9c4c780910286 0xb9c495805f1286) (w 0x2e495805f1286 0x23e2e3870316c9 0x1fb44208aa70551 0x24ac0d6860314b6)))) (q (q (q (w 0x23c4e086a71366 0x256026805f1286 0x9404a8d8b138d 0x13402f8943011e) (w 0x27041438044812b 0x26cc495805f1286 0x2544b6800b0d4e 0x10420984368017)) (q (w 0x1cac3fb8559113e 0x34e451f878f07ea 0x26cc2c2892b035a 0xa42e389c706a2) (w 0x1a9c04a896d0016 0x2e026805f1286 0xa648589b912cd 0x271a020c01b00fd))) (q (q (w 0x14a2022c20b0d82 0x37a026cc1f02d2 0xfcc055405f8b7e 0x25609b800a80ff) (w 0x221c42585890799 0x2afa052c2ad0fae 0x1d643bd810f0332 0x1a402887a1014a)) (q (w 0x1f5c5278aa700d6 0x165c16540a5855a 0x29a43eb80a50162 0xd1c29c8a4f154e) (w 0x293c57c84bd055a 0x2a627188d8814b 0x2b478340a5814a 0x29a41a382ad014a))))) (q (q (q (q (w 0x2ae35288f2814b 0x23aa059ca4f1509 0x802052c0a50156 0xfbc26f40cf8bb2) (w 0x386037810e81a3 0xb944e0808f12d9 0x2a9c77c8603159e 0x138c26f80ad058e)) (q (w 0xd1c15683270122 0x1a9c0068a69149e 0x27042e48432811f 0x2c55380450c06) (w 0x23c52783470d72 0x28e44cb40458d4a 0xd1c55386031346 0x33a4177408f949e))) (q (q (w 0x22a453482eb165e 0x14f4436873b10da 0x2b4451c84671762 0xd1c1568aa70d82) (w 0x3402280a5149e 0x3ae085832e8123 0x34370848d01a1 0x3ce5f68c1681e3)) (q (w 0x17a407880ff8712 0x1b0446f85f30f42 0x2a9c100863f068e 0x23c52780911322) (w 0x1ed417d40f1801a 0xbf416384790d5e 0x1d4c07886f10bc6 0x1cfc39d87830efe)))) (q (q (q (w 0x2adc233853f0e72 0x2e0455386c115a2 0x2664434899106da 0x1ae4156808f0122) (w 0x1e845348a4f068e 0x23e0068045014a 0x146c5f48193157d 0x2f842ed80ea8123)) (q (w 0xbac4db40eb8f42 0x16cc571845081e3 0x46631f86ef0336 0x182c093c3170735) (w 0x46425b8299096a 0x18fc07f86a90b66 0x23c37780450f42 0x16fc2dd85b881ff))) (q (q (w 0x6bc39d809107e2 0x28b4491853b0a7a 0x21d4078836d0d86 0x26dc10089951162) (w 0x293c1a382ad01fe 0x11405287a114d2 0x3ca078c08f001a 0x276a079c7a10716)) (q (w 0x266207fc8b910fa 0x13043ee41198982 0x275c5188345047e 0x29453482ad05fa) (w 0xd1c3608aa708ce 0x340228119149e 0x466265808f0ad6 0x1f7439d88a10121)))))) (q (q (q (q (q (w 0xb1c1a2823f09a6 0xdd417e89d71462 0x1e8453482ad0232 0x15ac0068045014a) (w 0x1b045538467011e 0x257a08cca4f068e 0x46600681190982 0x19144b28c3512c5)) (q (w 0x180407541378c7e 0x157406840eb8b2a 0x25942f486b90ace 0x344af87d701d6) (w 0x1b04233885f1136 0x17cc08c8137014a 0xd1c0478a4f154e 0x6f419540d1855a))) (q (q (w 0x25942f5820f01a2 0x257c3eb813701d6 0x1e84156885f1136 0x23c377800d014a) (w 0x1b0455384670be6 0x34608c8a4f068e 0x2a9c2f9863f01e5 0x2a9c10080d1149e)) (q (w 0x114421a40d1949e 0x3ac04887d681e7 0x2943d08347055a 0x33c55340eb88ce) (w 0x33c0784119949e 0x293c55385f301a2 0x14f40758380819f 0x293c1a38aa70d82)))) (q (q (q (w 0x21e45348a2d014a 0x293c5bc8997116a 0xbac00680cf068e 0x39c2718c0c81a3) (w 0x1143d08cb708f2 0x1c8c3aa82c7015a 0x28c41a2873f0efe 0x119c0528a69055a)) (q (w 0x32a41a386c1154e 0x13dc2a440eb949e 0x1f7c047856b01d6 0x2a9c233834500ba) (w 0x32a405283470d82 0x29a41568a31149e 0x265c61289ac80bb 0x34417586a900ba))) (q (q (w 0x176067800d055a 0x344cc84c10225 0x1aa44d7805d008a 0x305a047c05d008a) (w 0x24467b40cf9892 0x1b0455387a1055a 0x662048ca4f068e 0x53c60b8a8101c2)) (q (w 0x134c05887d7021e 0x1b0455387a1055a 0x14e45278d2d068e 0x1d543bf847904c2) (w 0x3174391873f0eb6 0x2943d082ad15a2 0x4cc55384670042 0xb2c52783470d82))))) (q (q (q (q (w 0x8042ec8a69068e 0x3461568a4f154e 0x2bc45c8c8d1d2d 0x2943eb80d10602) (w 0x119c0108b17008a 0x293c3608133154e 0x29a415683470596 0x1d545688722815f)) (q (w 0x1b045538467014a 0x2e2068ca4f068e 0x134c04e80d101d2 0x4cc0108b17015e) (w 0xd1c1658a4f0d82 0x19c204eca69055a 0x12b45ca8699172e 0x24439d40af830a))) (q (q (w 0x119c01180a50a7a 0x2a9c11f83470d82 0x982048c09d149e 0x24428d80030232) (w 0x29a416384d30fba 0x1cfc3bf856b0f42 0x119c2cb87d7047e 0x293c1a386c1154e)) (q (w 0xab4052809d0046 0x1bc0a780ce8007 0x2adc13080a1021e 0x1c8c3ad87a1055a) (w 0x294011873f0efe 0x8fc1a386c108ce 0x24604e8a4f154e 0x305c54081930a36)))) (q (q (q (w 0xd1c360809d0f42 0x39f41a240a1949e 0x293c1a382bd0d82 0x23c02289c514d2) (w 0x33b478a8910819f 0xeac67789f481a3 0x342070c9b30b0a 0x3844bf40d18b32)) (q (w 0x17c2e585bf133a 0x17e460802314ce 0xe242cc82bb1221 0x26cc55d8d4881c3) (w 0x17ec11d85f306d6 0x263c068817d01c2 0xe242cc8911016a 0x27143d08a67065a))) (q (q (w 0x23c05989c1008a 0xd1c15682c7015a 0xdac03d40d194d2 0x263c2708efd07ea) (w 0x17cc5448911016a 0xa842fd85cb0476 0x68c4e282bb015a 0x29a41a382c714ce)) (q (w 0x23c04e80b31382 0x1e9a03dc2ad008a 0x1664057820502c6 0x1ec4888185062e) (w 0x2940d781a900be 0x2b438382a1019e 0xab416380d10132 0x11405989c114d2))))))))) (q (q (q (q (q (q (q (q (w 0x23c1a3809d0346 0x1144e282bd1cfa 0x64c229405f811e 0x1f5c0508091000a) (w 0x119c39185970eb6 0x28e455386c1047e 0x293c1a382ad1352 0x27401180a50f42)) (q (w 0xa002c0cf011e 0x33c002805f1d36 0x23c02289c5057a 0x1624183ee8007) (w 0x2714001836d1255 0xe5348045011e 0x26a4353818d1829 0x2f2403e800b0b92))) (q (q (w 0x4142a88520808b 0x1e043e18743088e 0x17e11c85530512 0x12405e84d900cd) (w 0x1ee2e6831d1da6 0x1ec033829b0e1d 0x102403e8ed30972 0x138c27d897f080a)) (q (w 0x2f244d4800b09be 0x1160058117008a 0x3c2f98d030059 0x396477c8c1f0022) (w 0x137c005828d159e 0x314c630400f808a 0x26cc2c285f30556 0x140c0d18398805b)))) (q (q (q (w 0x1ee39787e70b3e 0x11cc27480c71c21 0x256405382cf0c4e 0x114005807b0566) (w 0x31ba03dc5850be6 0x167c35f81a3067e 0x26ca03ec7e71072 0xf2c016894300f6)) (q (w 0x3e353897f001e 0x1c042e480950d6d 0x52016c0450016 0x3c09f89c70c06) (w 0x3a1401689c1008a 0x561488142801f 0x13cc21484470859 0x210438e88170f8a))) (q (q (w 0xadc15a83ff07f2 0x1cbc55286bd02ba 0x267403e85391456 0x23cc4c78291002a) (w 0x180c2c288831182 0x26cc4e08081138e 0x1c0401285d90d4e 0x17344a183130d6e)) (q (w 0x96022800b001e 0x26e203dca6300cd 0x34d403e891113da 0x1ec75381b912b2) (w 0x270430180251c76 0x1adc4d987010b0a 0x17344a183130d4e 0x271c022826b12da))))) (q (q (q (q (w 0x96005800f0102 0xaac1a88be710e5 0x9ac4b6802505ca 0x271c4e08603008a) (w 0x3c005802d0102 0x1a9c607881a805b 0x544ce8cb71072 0xd44016898f0522)) (q (w 0x2044b689c7004a 0x2c022800f04d6 0x3e4c78e790017 0x1cfa00ac29b00cd) (w 0x1b0435e83550c1a 0x14f429d873e804b 0x1e42714025804a 0x236406388c4805b))) (q (q (w 0x23ca022c4f70a0a 0x1cac0f540798d52 0x22c04386af1062 0x14402a80790e8a) (w 0x1a4035805300da 0x23ac17a80ab11d6 0xbac46540798156 0x140446288d5007a)) (q (w 0x1e603c88c90a0a 0x2a203eca6303dd 0xbf446584f7008a 0x15fa022c07911a2) (w 0x12cc3838451086a 0x20637f8b6e80f3 0x19a043c3171899 0xaac199408b822a)))) (q (q (q (w 0x231446c8a911196 0x1d1428284f70982 0x14c479825b0d52 0x1ac034805500a2) (w 0x34fa022c04500da 0x5946214051862e 0xc5c0c28b4b1a1e 0xa8402840538092)) (q (w 0x8ec325861480a3 0x172c25a8a25086a 0x1a63158a3a80ab 0x23cc02286a511d5) (w 0x4442278066808b 0x1ae11482210236 0x160c03380c51b09 0x2aa2036ca6309c6))) (q (q (w 0x2a44446408f856a 0x24627b85051142 0x226c04ac6f31885 0x13c42a588c115ee) (w 0x1fe43fb874d1062 0x1414454888d14da 0x1304048889309fa 0xdc35680df114a)) (q (w 0xce2d380350066 0x22e401ac6a50015 0x1ca41bf40338066 0x348454884df1da6) (w 0x2302009c6e70026 0xce01988ad0d52 0x110201bc1670ad1 0x365a048c3e5049a)))))) (q (q (q (q (q (w 0x276379818501e6 0x15f2050c5391059 0x2441ef8eab086a 0x762048c44104da) (w 0x2740488371095e 0xf418681850de6 0x27613482408123 0x5fc35680911391)) (q (w 0x1b22052c5130123 0x1bc422840a78dd2 0x2ae78689548153 0x2552057c5cb0861) (w 0x225c49340b38566 0x2d64d7895512d2 0x2772063c4950ad1 0x11455140cf808a))) (q (q (w 0x11439b40d18066 0x386022873881bf 0x1cfa074c0450e75 0x11439140eb808a) (w 0xcc022807081e3 0x114019874280e3 0xcc022874681e7 0xcc02289d8820b)) (q (w 0x44e01987148223 0x2f7208ac0330e39 0x1c6208bc033008a 0xcc38f41198066) (w 0x2601980088237 0x1f7209bc0330e41 0x1143d6413f808a 0x1140f441438066)))) (q (q (q (w 0x57e0198574829f 0x58e01980450355 0x4a20b2c03317d1 0xcc6464129808a) (w 0xcc022810a82d3 0x11401983928217 0x5b6022835a82d7 0x5de022803313e5)) (q (w 0x2d6a0bfc0450e35 0xcc426418d8066 0x696022883c8333 0x5620d5c0450455) (w 0x32120acc0450066 0x231a0dec033008a 0x71a0e2c0450066 0x4c20e3c033008a))) (q (q (w 0x11403b4131808a 0x16e022805a80ef 0x726019804508fd 0x75601980450899) (w 0x17a07fc04501fd 0x9202fc033008a 0xcc0474025808a 0x11633c80668067)) (q (w 0x28a42ce823f0355 0x44c06f408f87fa 0x77e1a7849683b3 0x71c0af8b7d0209) (w 0x1a7c41489ed05ea 0x57e3748b6e820b 0x7865db83b5124d 0x27142a6800d1331))))) (q (q (q (q (w 0x2cc39741e9934a 0x7be10086bc83d7 0x7de4db82eb1275 0x8f4105c135027d) (w 0x8667698616842f 0x1122111c1670921 0x35ac07b4229948e 0x2d340bf40f782f6)) (q (w 0x8b631085b28457 0x2602119c6a91325 0x72411b423989ee 0xae41538bf30cd6) (w 0x243e0423f8c56 0xb346338a128483 0x6b4522424986a2 0x96e20f84aa8497))) (q (q (w 0x9863568ec91391 0xddc36486e917ad 0x1edc5eb42698d5a 0x268a135c6ad0c3a) (w 0x13f44e4826b005e 0x1ab4130887b05fa 0x138c20280bc805f 0x185c122804109be)) (q (w 0x10603080651e5a 0x2204020802f1341 0x9a44b089cd1392 0x3432017c6ad09fa) (w 0x163c33b85b10cf6 0x185c10f8bfd0d8a 0x106006806100ca 0x141c0268baf0a51)))) (q (q (q (w 0x138c20280bd0082 0x12401785ab09be 0x273435689c91102 0x1ab40068bd6805f) (w 0x211c32a89a88083 0x1ab427189c8809b 0x11d42da8206843f 0x2e1c1268485054a)) (q (w 0x1940d98eef108e 0x2f410f406180c2 0x272427e804d00c2 0x273435688810092) (w 0x273435689c911b6 0x315c0028438809b 0x2734024804d1b12 0x10403286ad1102))) (q (q (w 0x1364158f26800b 0x268c4cf8603057e 0x21ec00285cb0b8a 0x1b7c4e686ad04c2) (w 0x1044c884c1005e 0x564026400589fa 0x13dc00289a110da 0x1b7c356826110f6)) (q (w 0x1627e891f005e 0x144e684090ac9 0x137c35688811392 0x92a002c6ad1392) (w 0xaac43d402f85fe 0x87a020c6ad04c2 0x14020802f015a 0x16356826110f6))))))) (q (q (q (q (q (q (w 0xea455a85051211 0x7c40eb8b208083 0x20ac53381a10b3a 0x2f412882470d5e) (w 0x17cc02086231522 0xfd400286c90df6 0x9c2020c40508e6 0x1abc41489ed180e)) (q (w 0x31405f81390792 0x101402086171c76 0x1436486ff1a42 0x2ad44bc404189be) (w 0x2994629850112ee 0x1041cd80c51e5a 0x112020c6ad0d96 0x692026c14104a6))) (q (q (w 0x20ac41483ab13da 0x1961d081da80c3 0x2de05880b703b1 0x25d448c8e9d12ed) (w 0x25e04b82dc817b 0x184205fc3171731 0x420d0c4b5096e 0xe7c1d0843509de)) (q (w 0x26ba0ebc6ef0367 0xc245fa41d9806a 0x3cc1a980de83b7 0x7c6332847d0d7e) (w 0x2240f8826503b5 0x1cac4158a4f050e 0x76e18286af1062 0x14e4434850b0509)))) (q (q (q (w 0x2c4c23e882b149e 0xa1c1dc86bb159a 0x20c440b88330e5a 0x18ea103c3050d5e) (w 0xcc0e685250886 0x51c07a82e10d42 0x76c0378149029a 0x38407488070ebe)) (q (w 0x21944c0828501be 0x2c4c231847d040e 0x4b41de86bb159a 0xa1c46f83b91aee) (w 0x205c41587d5149e 0x1cb441489ed1062 0xce18286af1066 0x18c418d86a90709))) (q (q (w 0x30ac06f406f8d72 0x20ac527806f01e6 0x1be13383050d5e 0x7e00f802303d9) (w 0x1ba07ac6090669 0xa1c395801f0722 0x1abc418881701ea 0xd54097406f860a)) (q (w 0x2240738b46825b 0xa0c070875f11be 0x52c07a872b003e 0x1bc56686bb077e) (w 0x1cb44188817025a 0xc1414386af1066 0x36bc4cc401f8066 0xb6a019c603006a))))) (q (q (q (q (w 0xa7a037c1d1071e 0x12fc61a412d91ee 0x110c11f412f9316 0x8e20a4c2b904de) (w 0xc1c49a89031522 0xd44cc86af05fa 0xd427b89988297 0x26642b58004829b)) (q (w 0x46c3b041db806a 0x64406d812b1e7a 0x2c945618aaf1372 0x1bec03989950526) (w 0x27b443481db1322 0x275c419872d1052 0xab41a08a69058e 0x266c01a899905fa))) (q (q (w 0x46e4a5882b0006 0x76e01a8af71331 0x46e4cb83270236 0x1c424d862d070d) (w 0x1df4087875b01e2 0x64c0a3809904b2 0x1e84434832b15a6 0x46c1dc8b1913ae)) (q (w 0x20ac53482c70256 0x20cc39683bb055a 0xd44cc82fd03b6 0x144cc40718682) (w 0xe2c0384099806a 0x6f432e820a80e3 0x65415b882d0b3a 0x8f430188690d3e)))) (q (q (q (w 0x2664357882b14ce 0x234c0e9410f806a 0x3843b782db01ea 0x714404880f0722) (w 0x3d63018c9b0c76 0x68c0f18d9f003d 0x167c32e801f8356 0x180c07a869f056a)) (q (w 0x205c4158a670762 0xcfc41489ed1062 0x20ec1a9835506a2 0xbc441682f11d2a) (w 0x17840c9821481eb 0x37c3bc87c31516 0x229c2c3862f08ca 0x3d43018b011a36))) (q (q (w 0xd441aa8353126a 0x299c43481291076 0x3a5441587ff149e 0x2b2a07ac0351332) (w 0x68c08781ab0d8e 0x24d409a833f06a6 0x20b435f859f0cba 0x180c434869f0556)) (q (w 0x293c53382f10762 0xd44cc8e951056 0x7e1d8801e821f 0x2b34589847d01e9) (w 0x3a5441888170c06 0x19ba07ac0351332 0xecc1c8866b03e2 0x289c07a81d305b6)))))) (q (q (q (q (q (w 0x299c070876b003e 0x20a44f6810f1936 0x20b409a8831102e 0x1afc1a9833f05e2) (w 0x293c30189df126a 0xd44cc8e951056 0x1614119401f90d2 0xbc4416801f0cba)) (q (w 0x267474a882b14ce 0x267200fc0351332 0x43e4c980f58d52 0x19ba08dc8310295) (w 0xd541d980e108c2 0xb6c1c881d50066 0x289c56a89ed034e 0x73c15a88291a92))) (q (q (w 0x1abc3f688170fee 0x180c08d810f003e 0xd44cc82f110d2 0xce06d814e803f) (w 0x1afa087c50112e1 0x24d208dc59f0582 0x4a601a899905d6 0x386a0a3ca911205)) (q (w 0x52e0c28c5106e2 0x51a0caca530059 0x260401a899905ee 0x25c2094c129029a) (w 0x1abc4cc41478a2a 0x60c5c341a7806a 0x71638b8216837b 0x2940e9c5051205)))) (q (q (q (w 0x240a0edc0351332 0x14044cc41ed8a2a 0x76c4b881f1806a 0x2adc0e28d1a83b7) (w 0x21a44ca820103de 0x20ac5338cef149e 0xd44cc81290d5e 0x20ac0d341c58b0e)) (q (w 0x76c49a899b00ba 0x1b220f7c0351332 0x10d4379857f0786 0x291c6904207873e) (w 0x440f78207094e 0xe741d0839f1296 0x29940c1858283df 0xbac0f7899c840f))) (q (q (w 0xd44cc81db126a 0xf740c1801483df 0x5637f8a47067a 0x334464c815710ed) (w 0x26743708cd30ae6 0x55e33181ef0dfe 0x1a20d3c129034d 0x18844c989950bee)) (q (w 0x20ac02e894b0d52 0x24d437985b3034e 0x4a424c81ef03b6 0xd44cc81571336) (w 0x83c2c54069933a 0xcfc35483371326 0x293c3ff8b790202 0x76c4ce81a71056))))) (q (q (q (q (w 0x4064ca85f703de 0x4422584550115 0x1ae113822100d6 0x1884415805d1295) (w 0x24d437985b3034e 0x7bc01a899903b6 0x266a02ec99d0202 0xf4a045c05d19a6)) (q (w 0x5841f184df030a 0x326414a8473067e 0x26644ce85b30d8a 0x1bfc0ed8935006a) (w 0x1744cd81ef002a 0x76c49a894b055a 0x5418b81d2802b 0x1aba00ac0351332))) (q (q (w 0x24d400a891d1bbe 0x265401a899903b6 0x2e7448140158116 0x24d401a89990602) (w 0x266c37f806903b6 0x266c040801500ba 0xf1c532401580ba 0x8a202ec7070d9a)) (q (w 0x1a1c5b640698966 0x1c1c02e806914ca 0x15fc1ea869680bb 0x17452384b30c36) (w 0xf542c1405d8e0e 0x12cc30d808b8d2e 0x544cb8707148e 0x1c1c10386cc8203)))) (q (q (q (w 0x55e0808015132e 0x1a42b9868707c1 0x174383810102ae 0x1760f78015132e) (w 0x544cb87070115 0x76c013893480d3 0x9e02e899b0252 0x166411d81471205)) (q (w 0xd44cc8027123a 0x17cc00a899703de 0x69a013c33f00d2 0x369c4a580031056) (w 0x76c49a80270966 0x1744cd8015132e 0xd45ec8998804f 0x16ca034c1db126a))) (q (q (w 0x22e38386e11ba2 0xa6435881bd1c79 0x112c57941018e0e 0x2e1c0088c4f00ce) (w 0x12d4383818302fa 0x17a20a3c015132e 0x7344c9415780d6 0x82a0dec6910b7a)) (q (w 0x2fbc35e869f09ba 0x6f42f988f10b3e 0x51c1f0827f03ce 0x26546568ad10202) (w 0xc3958d191296 0x20c45338a4f14d2 0x24740d680691056 0x15ac43484b50476)))))))) (q (q (q (q (q (q (w 0x1c1c0f781db126a 0x265c02e899b0252 0x82a034c027002a 0x24740d68cad17fe) (w 0x1af40c183e10542 0x21a42f98b870d7e 0x2b4453387070ad6 0x69c4158a4f004e)) (q (w 0x1744cd806912e2 0x24d40f78015132e 0x1ac19c401583b6 0x5419b8b530bd2) (w 0x20ac001894b004e 0x1744cd81ef034e 0x265200ac1db126a 0x25c400a8027838a))) (q (q (w 0x1744cd856b00d2 0x264c31e8026802b 0x1abc41887f7160a 0x54314856b0252) (w 0x8a2013c0351332 0x8a202ec7071712 0x5f4013899b18a2 0x1b32034c01506d6)) (q (w 0x9c4cd87070786 0x1e40b383ae80d7 0x9ec035805d0782 0x1b341b28229002a) (w 0x176013899b0e0e 0x266402e859903d9 0xf54628405d806a 0x1b3411484b30d36)))) (q (q (q (w 0x1754013899b0e0e 0x1740348035084e 0x33c40be80c6804f 0x1c1c00a81a119da) (w 0x10d2013c02712e2 0x15e400a899d0c9a 0x5438380270ce6 0x176669842a804f)) (q (w 0x10a47a087c71515 0x17d455a85dd0cd6 0x1fdc40b87ff1606 0x20ac5338b4f1062) (w 0x13143eb40698d5e 0x212420c82ab019e 0x1a44ca846f028a 0x1fdc0608a3d14de))) (q (q (w 0x21a4357882b1062 0x18a40ed89350762 0x3d44c9899d002a 0x9c4cb80351332) (w 0x24d401a899905d6 0x3a544af401583b6 0x9e01a8999002a 0x2672034c6d91339)) (q (w 0x20c01b406b886a 0x27c44c9403780d6 0x12d42cd86a9123a 0x252c15981f112e2) (w 0x266401b86d70746 0xde0358389006a 0x2a444ca81fb17a9 0x27b44dc890306fa))))) (q (q (q (q (w 0x1abc4cd882b1052 0x24d415982f1003e 0x544af894b00e2 0x1b5c1d180351332) (w 0x15a401b899700d6 0xde0b3806b0106 0x2eb419581c30195 0x1ae1598343164a)) (q (w 0x14144c080131205 0x5401a899909ee 0x334402684e28027 0x4c4ce40719a42) (w 0x7e00f899a8027 0x544af89970026 0x1e841c5806a8027 0x1cb441489ed1056))) (q (q (w 0xda410e406b9066 0x1bbc25a8a6300da 0x157c21a894b021e 0x260401a80151332) (w 0x1aba036c013029a 0x266c036807980d6 0x10d401b80691896 0x544af82f10026)) (q (w 0x1cba036c0351332 0x18844ca858d07b2 0x27b459288d71296 0x9c41888290fee) (w 0x1aa448e8993039a 0xdc03484b50b36 0xbc400986ef086a 0xd44cc801512be)))) (q (q (q (w 0x43c03689350556 0xb2009c0351332 0x4c4ce402791b6 0x4c01c899c8027) (w 0x257c038801e8027 0x265a00ac99d002a 0x4e4c080150026 0x314270804f0815)) (q (w 0x4c087401580c6 0x2640a680351332 0xb4c18581ba8027 0x45200fc35f05ae) (w 0x26c04b402d8562 0xe63178280806f 0x2552005c00b1389 0x1d04234404f8b02))) (q (q (w 0x2492031c2ad0212 0x1a649e89b50a56 0x2a1a036c19d0315 0x4a041c58518fa) (w 0x7940814097801a 0x26e15987908133 0xce2060c64d0021 0xd8c150808b0ade)) (q (w 0x8b2045c6f1073a 0x1bcc2d940c78dde 0x33e0ab85ea8197 0x1472015c0350055) (w 0x13040f489c31762 0x3d601a800d0026 0x1a4c25a81270ba9 0xd414c86ef096e)))))) (q (q (q (q (w 0x40e02a839a8203 0x279400d81dd062e 0x40430985e508b6 0x2a42ae86a9001a) (w 0x18fc2d9819b15c6 0x1fa00dc0350dde 0xc5c02a80e3081a 0x2d24762407f8dde)) (q (w 0x139c03f832310aa 0x138c208407f806a 0x40c19140e390aa 0x214409d807f01c6) (w 0x17a4579822506e6 0x2a41f0801b0be2 0x2b8c2ae855f0532 0x18fc354819b0b66))) (q (q (w 0x3b1200dc0350dde 0x35545de407f806a 0x6cc00d40a99056 0x1574277401b8dde) (w 0xd41cd40e38dde 0x36e407789688203 0x2a444c540ef806a 0xcb40e78107011e)) (q (w 0x1f9c3d18a6d19de 0x1f5c39787410fe6 0x10541a182ed0b0a 0x25a44aa89c30982) (w 0x40443e80b312f6 0x2a8410d800d0026 0xbc4617408f806a 0x7d4549408f811e)))) (w 0x1304081c501128e 0x10f8b0a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,229256563482677),(2,1835129),(4,1842008533760098308),(5,2080888),(6,2089179),(7,2080980),(8,13825851550),(9,1785946),(10,76473229019716623132762265),(11,981874339568910491),(12,981891931754954907),(13,1148550411903049921),(14,1117009269243183173),(15,7121285485099551572116),(18,122417759324477208761040900),(19,117111478722722),(20,11438062295173808652347),(21,76170960747881613568704580),(22,14647012061241271402500),(23,544964695325745172),(24,145140366901257),(25,31132459499919444575182852),(26,249),(27,1396149973103583251),(28,13577312604388931936303),(29,139652271906873),(30,905329640121639065),(31,108208011521562439939194918),(32,9335011871381756256312),(34,130306423488668),(35,70125077064033227263738008),(37,11275534473),(38,130306423627925),(39,12483231802),(40,8892235973167320187033),(41,9445746386169320775833),(42,77380661380305077797396649),(45,7464808181607999058473310184767492),(46,76473413604267445764759711),(47,1240299888508299801068020814188795649823502200712427799913206678593540),(48,933437922818690540249880608772),(49,242663753787876050948525039647),(50,77380661164105355500970137),(51,13691617436),(52,72544183063844545973026907),(53,933478727717994744378093428792),(54,128654538793125),(55,11437445232199427571759),(56,140204712927445),(57,140754468872427),(58,70124486750212318741995656),(59,1747458785141817348),(60,589316889133196148014362091576),(61,117111478648988),(62,959377234502000809),(63,14228717688),(64,139103321989307),(65,37783101291033666026692658),(66,1693493110754312313),(67,77379554359468630784417945),(68,10625756950164884652056),(69,631422266597884352719930859677),(70,7707625167041995375460275823583236),(71,631425589741742084710329729081),(72,9408744807231992832121),(73,1080961229026328744),(74,1148541614937350297),(75,2089050),(76,459402349652533285),(77,3615931169354604281878),(78,131953275003048),(80,4612231016110814306360),(81,126033542186047456325828627),(82,905329640121507961),(83,140204712665276),(84,1697959326180499538),(85,136353670447162),(87,8892267502764704694441),(89,136351925076019),(90,614087779804563943729700552786),(91,210472778704296257388619669508),(92,10182981046451145187346),(93,873797844385079445),(94,579425458999640106179465117755),(95,77378373745322217379700889),(96,1148550412171329694),(99,77077913403062056922890427),(101,9408911458011197194414),(102,116558635663509),(103,8781713157802972954779),(104,7017978670445036409790575547867140),(111,1747438439814627332),(112,1769956437951479812),(113,140203907621071),(114,10940039319),(116,1783467236833591300),(117,1823999633479925764),(118,1157557611157397679),(119,12886147129),(120,1805985234970443780),(121,213860246470686),(122,12766295455465487663178),(123,68009235419694051460546696),(125,9372063014658963726505),(127,614054530138126393590352691218),(128,1638552),(129,7379535365541542379576),(130,933443363427695248237457031172),(133,225328059175747842285173432324),(134,7018411948854286449054533474811925),(135,7379535365541877997624),(136,215509513912350),(137,1751936541212688388),(139,225330175238654026754770034692),(140,1769950939722170372),(141,114861087508179586424184885),(142,7084234337975530217540),(144,986394983572717723),(145,70126183976784384207691929),(146,1148547663124029642),(150,864783497633407033),(151,1032516953986783234313620774962),(152,51176981748309780735544665969199874052),(155,1823994135250616324),(159,237712598388891330329757057028),(161,4612194981814022348841),(164,18482006821439823091943128905371548684303678125333748434354180),(165,8892344070555104092313),(167,31132459499919444575141892),(170,1693476619422269561),(172,126035128862781461175377924),(174,196820165517359),(175,140204712665275),(176,4464382312605236477972),(177,2804202359321729925138),(178,1787979085415464964),(180,213861655527428),(181,215509514051643),(182,188186231035255650212670308356),(183,139101912670389),(186,11216124826914795126824),(187,107598382906339412232339474),(191,188186230592479744849797677060),(195,98966248038457),(196,13577312605488443564077),(198,419241834279351912785503228032953826295812),(202,117111747158178),(203,9408979016955557527610),(204,213860581916676),(207,15436439719),(208,77380661380311126722027713),(210,767553957074780194301421174788),(213,188182603630526434778720468996),(216,10773132750418941878306),(219,8855491114249071943764),(223,103915929772194),(224,869297544567824553),(227,13909390027611965825028),(228,31608596910420216748407497223438236767691204739076),(229,1711436585461620827),(234,1765473183786131486),(235,1148550411231699135),(236,15436021862),(239,96717644530288698027581469),(240,136351522816057),(244,136354475212895),(245,15238127599854312767570),(249,1067470222628659369),(251,1117021362528796729),(252,9298113881829974696000),(254,1085498367852109997),(255,123159531028601),(256,15704498285),(257,1736787),(260,1080947481573720121),(261,237712598388891330330898038788),(268,1139541013624955033),(269,136352328220729),(270,1148521271623278765),(273,122608902725799),(277,51509126458268619436873131517131587588),(283,1459212463790161989),(285,8892402623947866644649),(287,1240306482227077372061270933445048130124329326200811916878740459896836),(288,1463706165060976644),(289,37783101322572609461379145),(292,881506403118177043266205556772),(295,140754468643009),(301,8892375605649040023688),(302,8032626518523525427445013003173920),(305,11806208974138999431207),(311,13355929156956256428111),(313,140754468430005),(314,4169459615997910065193),(318,13356212885382383886439),(322,517290344743213578144359533134091856977924),(324,11215908654132681343016),(325,6166585413865649138679527527186440),(327,4612172442925231702064),(334,8228076607177095307400),(339,13355938164705535516714),(348,13355951675504417628234),(351,126035128889809657284673589),(353,4612194981814492168239),(362,8892344063958369771673),(394,229262469464162),(396,77380661380305077797249193),(400,1080980472224227440),(404,37782916801080430097506354),(409,544992185264046130),(420,1711436585461309485),(430,13909390023763339730985),(437,132507192058014),(439,527421698712905554112838803506),(440,112163139592373),(446,140754468823221),(449,14228742341),(466,140201558532283),(467,140754468872405),(468,131951596871792),(482,31133455786246055852965929),(488,7010609527555993305237),(491,1139527817203523765),(509,1603340847549096009),(512,11953868503918762827842),(519,116561924366530),(525,3615931167705336840230),(530,1324112719359836199),(532,13578415989046484197455),(535,132507192090782),(538,140202833862830),(548,1139540463197888700),(558,72846082535912671599263897),(565,77380661308229890700869791),(566,594281949503887117150310776882),(567,140203773485214),(580,1080992565509857332),(581,1139542662825025693),(605,1612350796187099209),(616,563009331411771418),(630,13209264929289131147302),(646,563000535318700073),(648,959372836052836505),(649,139650124685433),(655,486442641329135657),(657,12765709898993914953754),(663,138554169557101),(667,126455917600820),(690,117111679975577),(699,17114595528),(716,8892344059559786389657),(717,77380661380295731948413097),(720,527399030726557946713817292836),(721,1387177412827455517),(727,683372221236082405390422343701),(729,9445881514501254660270),(731,11990861072357764194370),(745,117111142981785),(747,77077913394049358902075568),(765,8892393616748611903657),(766,195720250826797),(771,1711436583984865309),(783,138554573168874),(784,1071985916682657967),(795,196819762864175),(813,112161730027669),(814,195719647174733),(828,15906545869),(832,527400239652242455553395564594),(833,1085497817425494176),(838,954855486892179495),(849,237501088940082),(879,138553498501241),(886,954869236425367636),(900,9445602263834016809135),(901,131955623657584),(902,105564391546937),(905,15385422325967684952146),(917,3481897),(918,3547457),(919,227055728476210),(926,233103042428978),(928,231453774987314),(932,235302065684530),(936,3219733),(939,8855491124149307170868),(946,3252517),(950,3252519),(954,199567937781810),(955,114857251103395486720557108),(956,3186987),(965,563016477834649641),(966,3449141),(969,3547445),(972,3449143),(973,2941239),(975,3383611),(976,3416379),(979,113262516822174),(981,3187007),(987,140204713058540),(988,3383643),(990,3219781),(991,3252549),(999,59152836550375828698353982977071194140),(1001,3514715),(1002,3416411),(1003,229254751731762),(1009,3514721),(1010,14020606465495427686492),(1012,544994935116857380),(1013,3449189),(1014,3481957),(1018,3449191),(1019,3481959),(1023,3416427),(1025,3481963),(1026,72846340749793457857699976),(1035,3481969),(1037,227055728476213),(1046,563016481458847800),(1050,13135396890949443747880),(1066,1085491218744877209),(1072,140204713009345),(1079,9408956483562110443640),(1081,37782916629923850497703956),(1085,136354475704372),(1087,9445872512797410001002),(1088,16644833432),(1107,195720318378052),(1111,1603407919570575428),(1115,9150449850652828827709),(1117,37783101268515667889791026),(1129,195720317820963),(1131,1396146674367512598),(1136,140204712665269),(1140,195727364816999),(1154,15034122392),(1244,170428664864793),(1252,16644833492),(1255,117111143178393),(1257,544989436484976690),(1263,1711436585125814325),(1265,1148524020402397338),(1269,195724143591522),(1270,3383607),(1279,140754468823227),(1281,4169446102448839639090),(1282,3984978655114875707442),(1287,13208769575668834689075),(1295,1630365194897940522),(1299,195720318345252),(1303,196819762864207),(1305,140204713017537),(1306,195719982514212),(1310,544996034964029478),(1313,31132348864501445294366740),(1315,139101912703165),(1318,4058747620859293802546),(1319,3416445),(1323,544996034964373545),(1325,1603350194404778020),(1327,544992184458739750),(1328,3449209),(1329,14295867593),(1330,139104396091548),(1331,3416421),(1332,3416373),(1334,196819494158374),(1335,196819964190790),(1342,23892639749),(1343,1558298803558899738),(1347,1711436585461358651),(1350,495455339551440964),(1352,14295670937),(1353,27918278712),(1354,14228070405),(1359,16980517057),(1362,563012082405703748),(1363,1711436585125765173),(1365,1711436584052072501),(1367,1441187618846318624),(1369,1396151622773940246),(1372,209464213725252),(1379,486442641329111076),(1382,13577312605488510672937),(1384,208915598319661),(1386,196819964190755),(1387,4169446102448839475241),(1388,1612349146651181097),(1389,77078356138423476800716986),(1390,1603340847884443689),(1393,72846451614928575923609761),(1394,1387144423384981540),(1395,1612350796187099206),(1397,563016480049299512),(1398,563016481123303480),(1402,107606351922296704683540516),(1405,1657393389933281328),(1407,14295793685),(1414,1657393389933281360),(1416,196828621234246),(1417,13577312604387119996969),(1418,195724143591527),(1419,11363464597822077575204),(1421,1139543212782231701),(1424,15705358435),(1426,1396151622572638246),(1427,1396172513696243753),(1429,93090424430650735255265330),(1432,102264782921786),(1436,4612194985665668546608),(1438,72846562326919315621159088),(1442,208919893876849),(1444,14228717689),(1449,1058450378654703779),(1452,1711436585126076507),(1456,13577312606038266601520),(1460,138554573168797),(1466,1603350193733214249),(1470,1396176911138701359),(1474,1058450378654703789),(1475,132507057873052),(1482,9445818463007429746864),(1486,1153045213625196697),(1491,92369178271801),(1492,959372835851509917),(1493,1071985916682657955),(1496,9150593986731625611357),(1499,98967321780281),(1504,126458065084500),(1505,15385620501941931622450),(1510,1835220),(1515,17047683296),(1523,1744917),(1527,1603340845535633449),(1529,1657386792662081613),(1531,93090424349583742737989661),(1538,136355146301539),(1539,139650863153215),(1540,128654940856372),(1541,98966248038452),(1542,16644735128),(1545,2367765),(1549,130857723322443),(1553,229254751805490),(1558,116561118437440),(1560,9445746397715132653728),(1561,131955623403632),(1562,1878059875398467634),(1563,170980635459634),(1572,1342130966160039973),(1573,139104395993269),(1576,1085491219013312672),(1577,1744965),(1584,486442641329258546),(1586,9445746390017544257688),(1588,1396146674166186003),(1589,15532644931812305838116),(1599,231453775061042),(1607,544994935116832809),(1608,77379554359468630516039833),(1613,911217564834510601242796245039),(1614,869299194237984938),(1615,544994384287301682),(1619,954862085169905721),(1620,1711436585461260333),(1621,229256563843149),(1622,14021128846211247677481),(1624,170428664815647),(1625,900818889641361465),(1630,13577312604388932247600),(1634,195717969240100),(1636,1630365194897940554),(1638,1062978720179380399),(1640,140204713017569),(1641,139103993340097),(1645,139104396083425),(1654,1085491218744877216),(1655,1603350193397932105),(1656,1153054010859307209),(1661,1148547663123669167),(1662,1071986469458370723),(1668,77380144857966264442167465),(1672,3615931167705135464473),(1676,1603350194001715241),(1677,195721459228708),(1679,8892344075503443386521),(1680,140204712927420),(1683,126457259958374),(1684,1711436585125814331),(1685,11476992165),(1689,4612231013360290168885),(1692,1387177409069359140),(1693,1396148323836280854),(1700,195720318345284),(1702,1080966173539803194),(1704,4612172461069388365874),(1706,12483723315),(1712,70126220762172394527023240),(1713,13356212885382383886434),(1715,864788446912536744),(1719,9408767325230800994356),(1725,4612231013360290193464),(1729,8855491096657825472564),(1737,105563922063512),(1740,4464553463685533098037),(1742,139104395993275),(1743,74961259993876903796998308),(1744,140204713058491),(1749,4464594007628192350258),(1753,9445818463005819003055),(1763,72846562344937562890952873),(1765,864795043109781656),(1776,140204713058485),(1778,563016481458626613),(1780,1153045213423902880),(1781,13208350698567593484326),(1791,139104060276923),(1807,16644833480),(1810,1053968770869780564),(1813,1153045213960863901),(1820,17047388281),(1821,14295670941),(1828,9372026982010767482948),(1835,136352864862328),(1841,77379554359467530467483801),(1842,138552693194873),(1846,1013424278321225913),(1847,116561118437433),(1850,1612350796187099177),(1854,139650057314361),(1861,4612172441275964235802),(1866,25233924161),(1868,17046896761),(1872,114856808354486429422420020),(1892,136354475974837),(1894,109961364316184),(1904,13577366650333441122352),(1918,1085491218744877215),(1926,116560715784250),(1932,108205502440041064025571380),(1938,126454038732902),(1941,8301940156211544694937),(1942,139103993036956),(1950,10625756950164750401559),(1952,1914091971288031279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2469668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de40898c491989 0x22411883b6822b 0x41c08a875d01be 0x1e8c677832b065a) (w 0x37406d87b30fce 0x1cbc3a081d1039e 0x161420d809b0fae 0x25544e184c10686)) (q (w 0x21f4059897b12d2 0x39c2b5808f021e 0xd400680130202 0x172c09140898bb2) (w 0x10d45c38db2811f 0x1bbc2c185790302 0x2c5416c4107896a 0x1abc41580a914ce))) (q (q (w 0x166c6d983250be6 0x56c6e58435027a 0x1bbc2c1857918ca 0x3400984c1096a) (w 0x224083803501de 0xe2407183a500e6 0x10d2054c6ef0036 0x2432087ccf10b36)) (q (w 0x2d43cb89b9011e 0x255426085850fae 0x12d405480b312d2 0x38c1d280730112) (w 0x1bbc00680130b4e 0x2a601a83890036 0x26bc79281071a4d 0x2a635480350152)))) (q (q (q (w 0x1e2071c6ef00e5 0x26c44b1894f05e2 0xd437785b3135e 0x18e4012880c80f3) (w 0x2b645ba8a5f0902 0x12d42cd8915039a 0x216c26085850206 0x1ac5338a4f0fee)) (q (w 0xbc474a882b1062 0x95c00680130cc6 0x1e42ec86ef0b66 0x38c05480c70d52) (w 0x2d2035c63f0036 0xe2c2c280890632 0x3400989550982 0x31c35480790b66))) (q (q (w 0x1bbc00d80e30152 0x1ac05ac0350c7e 0x12d42cd892880d7 0xbc42c28089078a) (w 0x1ac4ab838b0982 0x16cc0068013016a 0x2a406386a900f2 0x18fc377801b01c6)) (q (w 0x245c0e684ec80d7 0x256c25a859b0e1a 0x1f5c28087970fe6 0x251415985850982) (w 0x1aa403c806b12d2 0x38c05480c70b66 0x3400986ef0036 0x1400dc0350c7e))))) (q (q (q (q (w 0x33c09c8b8680d7 0xe745d589e3003e 0x1ca03cc63f03fa 0x306c07a40738dca) (w 0x6c05987490fa6 0x3400984c10c7e 0x1ac35489af0b0a 0x1472044c03500e6)) (q (w 0xaac21e87490fa6 0x2ec403c893f0bd2 0x6c0f4863f1386 0x161400680130982) (w 0x1ac4b486a9135e 0x226044803500e6 0xd45d880b31aa1 0x24fc28f89268153))) (q (q (w 0x2e1c05480790116 0x13042c280890be6 0x25a44e186a9135e 0x18fc006801300d6) (w 0x1e601a80730036 0x6bc0b9816504b9 0x143469c818d0352 0xec445b893f0436)) (q (w 0x132425f86a110fa 0x3542044c035098e 0x5c412e408b8982 0x6a40d7808902ca) (w 0x86c1558ae50e82 0x24fc4d7858510fa 0x22dc360883f0f1a 0x3b22044c0350762)))) (q (q (q (w 0x2d600d80a9806a 0x1b04422872d0111 0x26944e188b71762 0x1aa41d8866300d6) (w 0x4c00d807300f2 0xd40f180b5001a 0x24fc5d8850c80d7 0x1ac00289c3124e)) (q (w 0x6c03c800d016a 0x6c4e4803500e6 0xd42ea400d806a 0x1ae01a85d08037) (w 0x1aaa039c0350b9d 0xd44864079806a 0x2d601a893e8113 0x25ea063c0351315))) (q (q (w 0xd44e140cf806a 0x40e01a89bc81c7 0x25a2083c035136d 0xd443e4115806a) (w 0x49e01a89a48247 0xc92094c035124d 0xd443f4139806a 0x4f601a88808277)) (q (w 0x387a0a2c03510f5 0xd45eb4147806a 0x55e01a8d9e829b 0x395a0adc0351819) (w 0xd445b4173806a 0x60e01a886e82fb 0xfa00ec0350039 0xd407d403f806a)))))) (q (q (q (q (q (w 0x62e01a8c0481f7 0x3fa055c0350155 0xd405940ff806a 0x63601a81ea8167) (w 0x86a0cdc03503c1 0xd40fb419d806a 0xd601a812e834f 0x2a097cbb70251)) (q (w 0x329c06341b39cfa 0x6f665980ce8377 0x4520e1ce6501c5 0x1b7c07141c5985a) (w 0x3ee00680fa83a3 0x7620e9ca950245 0x2a45e641db9e4a 0x786379846a83bb))) (q (q (w 0x96a02ac6f100a9 0x21400541e58b7a 0x6ae01181aa810b 0x2a010c021016d) (w 0x1bec1d340b79c92 0xce06e803283cf 0x4c2026c04d1a41 0x15c02d40018002)) (q (w 0x16e11881c880af 0x532011c02300bd 0x15ac3158243012e 0x4c622c801280bf) (w 0x4a0e4c4570025 0x156c00941e98aae 0x47e08f801283d7 0x4a090c1210025)))) (q (q (q (w 0x145c00c40138a5a 0x5e28b80168033 0x2026c04d19a1 0x16402b4001855e) (w 0x16612c805a80af 0x3e2011c0230cdd 0x16e18b83e50282 0x3e617882ed0251)) (q (w 0x5061718c91030d 0x2d41f181851815 0x7b621a839f0de6 0xa540f683171815) (w 0x24ea0f6c435016a 0x17423780810e26 0x1aa449c86f30dc2 0x41202ec0970982))) (q (q (w 0x24b469d835d01ba 0x24ec31486310c42 0x215c73a81cd038e 0x27b441887f7016a) (w 0x1aa449c40819052 0x66c21a8081020b 0x71c08240819226 0x244c04086e10c52)) (q (w 0x20637980b510ae 0x4d411a853b02fd 0x3a8431b82a71dc2 0x215c49d8d830eee) (w 0x205c41587ff149e 0x198c4a088310fee 0x78413f8afa838f 0x71c2378b451282))))) (q (q (q (q (w 0x1b8431486a91272 0x25c04081e303da 0x20ac52786f30762 0x2064a08831102e) (w 0x24e478c8cd30ead 0x174354853703da 0x1fdc41586630102 0x3024611405d9062)) (q (w 0xe7c14a81408103 0x2d20a0c19b0de6 0x140405a41c78d5e 0x4120f6c0551262) (w 0x35bc6aa847700c2 0x71c02e8389073a 0x17604b8857127a 0x18604b800d0101))) (q (q (w 0x283c282885511f1 0x1fdc03086a91272 0x7b40e3882b1062 0x61a02ec05d016a) (w 0x2d40a08435012a 0x16202ec14500ba 0x19ac22182370326 0x177450f826f17e6)) (q (w 0x1f543ff88150b3e 0x2a343f987f514ce 0x1740ce405995ce 0x16341318dea80c3) (w 0xdc06c80a28103 0x4241c684c9056e 0x1de40798113042a 0x2b340d884430ec6)))) (q (q (q (w 0x15c6648a1f04de 0x1ffc40b8f4113da 0x20c4414819114ce 0x1abc51e87e91056) (w 0x215c49e87570912 0x24ec05a89390a6e 0x2566ce800480af 0x24b206cc3271aa9)) (q (w 0x24bc02b80d9012a 0x24ec04b8c3500ba 0x24e403086af1056 0x1e140ba4095816a) (w 0xcac1dc81650422 0xe2c5938b25039e 0x1b24496833f0102 0x1cb404a86a11b42))) (q (q (w 0x20cc3d087f713da 0x1abc41588311052 0x24ec05a893910ae 0x18402b86e50cc6) (w 0x15e04b805d125e 0x299c4998c53115d 0x1abc576882b0a72 0x18402b89410402)) (q (w 0x15e05a80971276 0xa1420080070355 0xd4c28080e90f7e 0x16743fb84290d7e) (w 0x293c418881714ce 0x14ec29e86af1056 0x25c41685350a72 0x250430185370fd2))))))) (q (q (q (q (q (q (w 0x24e402b800d127a 0x215c02e892f016a 0x27fc02b400780c2 0x25a003c0070dce) (w 0x1c6aa87d70982 0x184357882b0a6e 0x1aa4003c145016a 0x41c2fb810280af)) (q (w 0x41c2fa810280bb 0x14bc2f987b680c3 0x3a2030c00b00c2 0x5c05d408182ca) (w 0x13ec09340178032 0x25617480888033 0x4a06cc4f5019d 0xbfc09741058242))) (q (q (w 0x1bfc2c14109857a 0x3f414e857c8243 0x4be28781bc81fb 0x137c0c286ff1bd1) (w 0x51631485e88283 0x17a20bac50b0375 0x2e5406041918392 0x30637882a11a12)) (q (w 0x51a05fc379017d 0x94c73141b18ad6 0x15c4a141c78536 0x11c409041c985d6) (w 0x48637f81c70c46 0x46e5338a4f0235 0x4860c281210c3d 0x1240c286f301f9)))) (q (q (q (w 0x1aa42c281d881fb 0x20e404b84c10e5e 0xaac08180e30396 0x3f40938097016a) (w 0xb8c0ce819b0366 0x6740d988610392 0x29c5318a4683db 0x6740cd80fd179a)) (q (w 0x6cc0f6861f05c6 0x7b635481d881fb 0x1cf43fb81ef8976 0x1ba4430813b0316) (w 0x2d41558103033a 0x72426080fd019e 0x13d40dd413b812e 0x51c37981c7008a))) (q (q (w 0x66c0ce813b16d2 0x6cc0e480fd019e 0x37406d80fe808b 0x61c04a80b481bb) (w 0x1d4128820c812b 0x51c03ac0490b96 0xb8c0cd819d0542 0x2fa07ec095008a)) (q (w 0x2fe1508a650dfa 0x71c62885d300cd 0x7407e8707030a 0x674150807507ea) (w 0xb8c0cd8095008a 0x6146288564803b 0x81407281be81fb 0x12b433f805b0f4e))))) (q (q (q (q (w 0x1a0c2c1806702ce 0x71c2cc818518a2 0xb8c150845d0e0e 0x6740cd8095008a) (w 0x69c55c8b5880b7 0x49c0d98097001a 0x17cc071801d00b6 0x66c04a8045017e)) (q (w 0x1d4097401d833a 0x25402282e30542 0x16e00e819b033a 0x1c1c0e380fd02e9) (w 0x6f4175805b126e 0x1141508075003a 0x2540cd819d05c6 0x1163288190803b))) (q (q (w 0x3a2a02dc6a90365 0x132408b80ff072a 0x35240c681a907ee 0x5742148585144e) (w 0x20e43f5805b03b2 0x48c3018aa7107e 0x6cc04b80cf0206 0x13c00188130fe6)) (q (w 0x16e0e480e3016a 0x33ec1ce80cb0031 0x46c3f981ee8033 0x33c05a81a70316) (w 0x38c08186030366 0x18a459c40bf8392 0xf7c13f833f0032 0x15dc0c286f307c6)))) (q (q (q (w 0x16c1ce8603017e 0x7404a819d05c6 0x72407180cf0206 0x1bfc36240198366) (w 0x6c4093819d003a 0x291a00cc1c90032 0x1bfc2248b9d095e 0x2fe00e86c480b7)) (q (w 0x67405f86e90365 0x10f409281d8817f 0x22c07a818b0b0a 0x25c07181270a6a) (w 0x180c0e588390f72 0x40c05a82ab003a 0x25c05f80e3024e 0x14a05fc1c90016))) (q (q (w 0x66c0ce80bf0de6 0x7240058019012a 0x14e09885e88033 0x51c2eb81830b31) (w 0x1bc403280c10b96 0x7400c81b30542 0x7240ce819b012a 0x7629c83288033)) (q (w 0x2a032c6a90015 0x18ac02c409590c2 0x49c083806103b2 0x44202ccb210246) (w 0xdc05c40bf8aa2 0x3e43868114806f 0x32e54880ee8183 0x3192072c19500cd)))))) (q (q (q (q (q (w 0x5bc2398471139e 0x334469086e70916 0x2a60058de10152 0xb5c16981b50271) (w 0x9c1eb8f2d0192 0x2a654880a902e6 0x254a064c3151055 0x32c02040298052)) (q (w 0x2562020c4e30152 0x2a64b689111372 0x1040b78a630201 0x3a6400540419522) (w 0x12d47158c6481f3 0x2de62980b681fb 0x3cb419f8be702c1 0x304c01b4015802a))) (q (q (w 0x2abc0b0812b1e7a 0x301c4ac8ab30682 0x250c4b682ab002a 0x20a441989ed0e5a) (w 0x642b584cb0d5e 0x2dc07c80e70082 0xcfc0b040158016 0x560f38014806f)) (q (w 0x39e53182191bfd 0x2b406280371e59 0x250c15580b709c6 0x2c07c80410032) (w 0x6045328cda806f 0xdc37d84b50b06 0x5603880f9002a 0x540024037828e)))) (q (q (q (w 0x2de00a814c80e3 0x8fa062c60507f5 0x1f6401f818911a6 0x204c3f688031e82) (w 0x1cf43a08c610fe6 0x106420b82ab186a 0x18408380590c56 0x130408181270246)) (q (w 0xfe0ec8585012e 0xfa02cc6a9016d 0x45409e805901ce 0x132c01b842700e2) (w 0x36840208057002a 0x1e6c0374037816e 0x5c42d7403f82ba 0x3e62098b1081cf))) (q (q (w 0x1b243db8b1b09c5 0x1d440ea411b8dca 0x77c1638a6f0172 0x73c3f9803301b6) (w 0x26c03187b10f12 0x34440c6841b0fae 0x16141a081230982 0x13c156803f0716)) (q (w 0x6408d810303b2 0x5409380970996 0x2dc02b8115006e 0x5603880590082) (w 0x42016c2af0059 0xffc6a4403383d6 0x44407980e100ee 0x3e00a800e806f))))) (q (q (q (q (w 0x4e08f81eb0025 0x1065348b2b0fad 0x55202cc0151799 0x1b9c139406394c2) (w 0x13dc64f898680e3 0xbc403881970566 0x545e681c50406 0x6dc52b409b801e)) (q (w 0x2de4c2891b1c4a 0x2e65e686e706f9 0x26e00780150136 0x3a05fc54f017d) (w 0x1c45e640db8d52 0x342038c015001e 0x2b9c50f84d709d6 0x312c081862b1a92))) (q (q (w 0x1f9c02780610246 0x76401a87f3031a 0x1cf440187490fa6 0x62c08380710166) (w 0x26c06384bf01b6 0x3ce0078097002a 0x287c334856d01a1 0x76409181030c56)) (q (w 0x3cc09385331bc2 0x1cf440887d31006 0x13c059818d0e92 0x41c0c580db00e2) (w 0x5406384bf00c2 0x2e404d800f012e 0x36aa038c015001e 0x26e4c389850556)))) (q (q (q (w 0x26a05cc6e713fd 0x2b6a04dc20309ee 0x26a068c00f0aba 0x3c02b819d002a) (w 0x252204dc0db00e2 0x80c27b8bc11b32 0x36c04d80b9038a 0x3c0388057002a)) (q (w 0x6bc1a68ae48137 0x34425a808e81e7 0x32c401b81031b3a 0x3c038805702b6) (w 0x5406381150246 0x3cc137812903b2 0x200c0378add17ee 0x1e5c06787e70f12))) (q (q (w 0xd4502872f0e7a 0x41c0c580db03b2 0x31c25f811500c2 0xaac00c8097002a) (w 0x3c03880570136 0x5dc3bc8076806f 0xcac5fb80b11892 0x1e243d182c7162e)) (q (w 0x1d041c583410fce 0x13c01f85850e5e 0x1aa405c810303b2 0xaac01b85d9001a) (w 0x48c03880570032 0x26c06384bf022a 0x1640078097002a 0x18465e8106801f)))))))) (q (q (q (q (q (q (q (w 0x7641558034802b 0xde3ba85de806b 0x16a01fccd3001d 0x1bfc12740598242) (w 0x1640ad405b801e 0x38e202cc00f1692 0x24ca02dc00500b6 0x1002037c9010602)) (q (w 0x13427040718942 0x143648a4708e6 0x16c00786e91466 0x1401f8058809b) (w 0x10ec05e404d809a 0x11c426085010096 0x65c523814108e6 0x25c519815f0d92))) (q (q (w 0xfc026806b0dd2 0x3c02d80050d52 0xaac27b846c80b3 0x13402b80590406) (w 0x16c00286a9007e 0x1a42f98cd080b3 0x25c002803f00b2 0x16c470805b009a)) (q (w 0x2a7c007403f801e 0x16601f8064809b 0x16e01f8095001d 0x29a034c8e1001d) (w 0x17f401082c7067e 0x1fb43c983ff15aa 0x1a8c63087f3082e 0x31c01a8a030e7a)))) (q (q (q (w 0x7643158585001e 0x6404b84c10206 0xfc03480b50556 0x5ac3de82368043) (w 0x200c02781a51992 0x57c20c84170f2e 0x1f5c39e8c610996 0xaac0108a03149a)) (q (w 0x130403480b50032 0x41c315800b012e 0x40c007805b00c2 0x1640ec85850246) (w 0x2d22007c04d007e 0x1aa471c402190aa 0xfe354800b006b 0x1662026c00f0385))) (q (q (w 0x347c16a80510446 0x582028c19d0212 0x1661ac8aeb0266 0x146499805100dd) (w 0x20ac02dc2ab0fad 0x40cc40698d5e 0x1a8402c80df0a0a 0x29a46558ad100d2)) (q (w 0x2194357882b149e 0x1444c2800f131a 0x13dc499803f1782 0xc5c03a40519692) (w 0xaac05a40598542 0x133c397406980a2 0x6b451a8a430fce 0x1642fd406b8b0a))))) (q (q (q (q (w 0x11cc0a285a880b3 0xac020840f0fe6 0x104c0be838307da 0x12416a80590876) (w 0x56c03581290b96 0x161406380b501c6 0x12d401f805103b2 0x2ba015c00f00d2)) (q (w 0x6b4094823b01f2 0x1e2455582c9022a 0x1f5c39787f31072 0xfd426684db09ae) (w 0x31c05a80e30056 0x14401f81d90b0a 0x3640078069096a 0x2f3400c8051018e))) (q (q (w 0x2a9c63f883e8057 0x246c3768949055a 0x2f044c78c8f012e 0x3794301895d006a) (w 0x13dc499898d1312 0x31aa01ac00f0056 0x2a01fc357035e 0x62c40d4041806a)) (q (w 0x106354804080a3 0x3c07182ab0039 0x7642c28603016a 0x3c07180c7012e) (w 0xd4020800b0206 0x16f4348402b8056 0xa640084035896a 0xdac0f28b3d0083)))) (q (q (q (w 0x16f442a8efd0096 0xc628280308097 0xb140b286bb0219 0x10c0168001005e) (w 0x29a43c581ad198a 0x3c43ad80e90faa 0x293c6568ad10c0e 0x6357882b14ce)) (q (w 0x25fc02584fd1351 0x132c1d8828b0002 0x1e1c418872b035a 0x2b44441860701d6) (w 0x17a421e8a4f195a 0x26ec4e0863d0be6 0x1abc4158a671a32 0x600789c71256))) (q (q (w 0x4021c24912d9 0x20ac5338a69035a 0x3c4e3892b0d5e 0xfd457f802e8003) (w 0x1684647402f8d3e 0xac49581ad0002 0x398c08040019286 0x1abc0ac882a80d3)) (q (w 0x271c01584cb0ad6 0x250c07d89bb1106 0x44e08005001e 0x33f401981048003) (w 0x18f40228053199a 0x1a540768d668067 0x17ac2de84b5006a 0x32b410540358c7a)))))) (q (q (q (q (q (w 0x17cc49586bf15da 0x25644dd803301f6 0x293c001815915a2 0x15ac357882b14ce) (w 0x44a1802b0996 0x3c44189c1138e 0x14ec5764001800a 0xbc64740338c12)) (q (w 0x2d8431d402f97de 0x3ac4068b7d02fe 0x114115866a808b 0x169c01782ab008b) (w 0x15ac0ac8de50c06 0x299c2658883029a 0x20a44f68831102e 0x1abc4158a4f1952))) (q (q (w 0xe5a017c00f138e 0xb6c46b87ab02a6 0x97c04c82890f02 0x2c3433785a50d3e) (w 0x118c2328cad0cba 0x32a435f8359005e 0x293c001881713da 0x20ac418882914ce)) (q (w 0x3794301882d0d5e 0xac4a18001138e 0x6354800f0b4e 0x271a017c00f03a1) (w 0x5644914053801e 0x1abc647882b10a6 0x132c4a182011642 0x14c000856b0056)))) (q (q (q (w 0x7a4571801080d7 0x1c1c0098cf119da 0x1a4c256804080df 0x106383842f0d22) (w 0x1e0c1fb80310515 0x384074802d0e66 0x2b4426086070fae 0x296c2c28a4f195a)) (q (w 0xb653381ad146a 0x1bc009801b0081 0x20c439583b1005a 0x17cc001895914fa) (w 0x6b452d89c115ba 0x20ac53389b31256 0x24ac0d680430d5e 0x1abc4158a6714d2))) (q (q (w 0x1ac02980010056 0x299c47440139286 0x25fa00dc6af1056 0x1414280891100b2) (w 0x1afc11e859e805b 0xb400940318c1e 0xb600089b28027 0x20ac2c284c100b5)) (q (w 0x168c09f40418d5e 0x277c555860d0082 0x29f4018894312da 0x20ac5338a4f14d2) (w 0x4c01685850d5e 0x15ac000802b0996 0x204105401380a6 0x1afc32e81a9026a))))) (q (q (q (q (w 0x180c41682bf14b6 0x20ac5278ad114ce 0x26cc4e085850d5e 0x1abc4158a6714fa) (w 0x132c02980131286 0x4e2b580010056 0x25c49084c10a3d 0x344d882011642)) (q (w 0x1454483402d801e 0x1542cc804192ea 0x258a016c1d7005a 0x34100802d1a66) (w 0x11ba016c00f1362 0x78c2d9809303c2 0xcdc02282270442 0x26ac19f839d0556))) (q (q (w 0x1bcc56886bf129e 0xc0ac881713da 0x20a44b1853d149e 0x20b4019882b1062) (w 0x26b43578de50c06 0x132c4d88871005a 0xe00780970ad6 0xcca016c4b5021d)) (q (w 0x15c15580970982 0xac00080570006 0x187a000c0050026 0x3c3124003801e) (w 0x10e007890e8027 0x7e2022c00f01c5 0x3c07a4057801e 0x13041558d50801f)))) (q (q (q (w 0x400540598a6a 0x2d402c809680b7 0x62c0068061008a 0x4093805b001a) (w 0x3141fb802280b3 0x27c12040238942 0x29fc11b83e90e82 0x1764011800f0982)) (q (w 0x1ee429a81230996 0x3d042c283b11072 0x180c2148add1a92 0x6a43fa8841102e) (w 0x72c41f87eb14b6 0x8e0228127012e 0x8c083805f0291 0x3d0452d8d490352))) (q (q (w 0x205c3f581230996 0x20e43dc88411006 0x25c0e5883f007e 0x7b40228603024e) (w 0x2d402d80590206 0x8da011c0010056 0x13ec22f83e90b6e 0x180c6a48429001e)) (q (w 0x205c41f87f50fd6 0x72c41c87b91082 0x17640938097008a 0x1c2007c10303da) (w 0x2fc0738571093e 0x44c08c874f0f76 0xe443984c9098e 0x41c1558051114e))))))) (q (q (q (q (q (q (w 0x5f463581a9001e 0xac2658023022a 0x180c29a80b50246 0x205c41f87eb1072) (w 0x72c42187e31082 0x25c02280590206 0x3e000812700b6 0x25a011c1510a39)) (q (w 0x2d40c582ab18fe 0xe6000805b001a 0x20fc35f833f00d1 0x11402a82a10072) (w 0x34030800f0dde 0x2b1a01cc00100b6 0xaac04b81ad0982 0xfc01c8128807f))) (q (q (w 0x34030818b016a 0x318201cc00100b6 0xac01fc4c10d02 0x62c05a82ab012e) (w 0x5f402d800d00c2 0x6400080450072 0xb7c06a81d48073 0x10a028c1cf15aa)) (q (w 0x14e44c140598a0a 0x202fcb590d7a 0xd1c01f40018032 0x180c2c28097055a) (w 0xcfc1b7403f808a 0xf442734069810e 0x1d0441f86bf067e 0x4a41ce86f300d2)))) (q (q (q (w 0x180c63083f50286 0x25c26082ab008a 0x2d401f804f0b0a 0xe4000810300b6) (w 0x40ec802b001e 0xae1b08b84801f 0x6402d86a9001d 0x66000800a801f)) (q (w 0xa9c31b8ad50429 0x22ea01fc62b0bee 0x11404b84c10b0a 0xe4081800f022a) (w 0x1c00082ab03b2 0x600080650032 0x2a440004007857a 0x6630188e8801f))) (q (q (w 0x40dc81b501c9 0x9e01380008073 0xc6003803102d9 0x1e400682010035) (w 0x52c02a81008037 0x1b0a02dc001000a 0x14d457640658696 0x52c0ed4069933e)) (q (w 0x6c100809700d2 0x1a60008079001a 0x1e40ff80911209 0x56a035c00100d2) (w 0x86034806b0042 0x3c345768d2900ad 0x841008097149e 0x2a4c00d8079001a))))) (q (q (q (q (w 0x253c6bd89628037 0x1e400682010036 0x244000401b8042 0xb6377802c8043) (w 0x6c034c00f0099 0xea400dc01b00b2 0xc2035c001014a 0x161441686bf0a7a)) (q (w 0x29f4527894f1a9a 0xcc357882b14ce 0x1be00d8079012e 0x1c64158a670031) (w 0x28a03ac6af00d6 0xb5c08580d3015a 0x274c0d1858902d2 0x63c3df816515ea))) (q (q (w 0xcfc01380df01d2 0x20b415986bf0a7a 0xd2403a89070c06 0x294035803300de) (w 0xec42658097084e 0x299c53e8a4f00f2 0x1ae00086af1056 0x1aba03ac50112f1)) (q (w 0x1ac00d807500e2 0x106035800f0082 0x472035ca8711f9 0x274a038c94f18a6) (w 0x258c028858502ca 0x2a1c15980e101d2 0x180c038834900d6 0x14ec29e800f0052)))) (q (q (q (w 0x1fdc4f68a7d0fca 0x20c44148a67149e 0x1e404b86af1056 0x56a014c01b0082) (w 0x10601480790042 0x80c05082b31785 0xc8403786af1056 0x6c0148079012e)) (q (w 0x2622020c0410762 0x14e402b8949150e 0x1abc4158a4f0fca 0x6c03c80970082) (w 0x164034801b8052 0x7cc2fd401b8036 0x2940ad80010096 0xa6000801b000a))) (q (q (w 0x42020c539131d 0x3a62008c36b1b8e 0x212025c0011522 0x3da028c83f14c2) (w 0x79420e80110176 0xc4402482d51ac2 0x56c00084b50b7a 0x4602580050036)) (q (w 0x145c38f2b02b5 0x1ae00080110096 0x201421d84730025 0x425a83110092) (w 0x16f4008806b02b6 0x4602580050036 0x1a5413f828f0155 0x3c32009c1eb06d6)))))) (q (q (q (q (q (w 0xdac34a827f051e 0x714009857b02f6 0x10457640138036 0x10410080128083) (w 0x12c25a85bd0402 0x140148011006a 0x4e025815b0036 0x71478680511a51)) (q (w 0x12c00880130be6 0x35ec78640118052 0x1aa40084013838a 0x29400040118036) (w 0xd603e80008053 0x6c35480291d31 0x4600889c08053 0x2a2009c0290025))) (q (q (w 0x1abc41489ed1522 0x4e00980010052 0x1aa400986030021 0x3c08040118036) (w 0x445a480110027 0xa629e80648023 0x14a020ce3b0001 0x4600d86a90022)) (q (w 0x200dc2f7120d 0x32c000404983ba 0x12c73780108097 0x10e17b80428097) (w 0x2d2201dc03b0021 0x56c000803b007a 0x3c5d3403b8076 0x2d2201dc03b0022)))) (q (q (q (w 0x56c000803b014a 0xbd448d403b8076 0x14e17a891880a3 0x3c008803b1cdd) (w 0xee008803b01de 0x3b32032c07b0201 0xea035c01105ee 0x63c0d5405b80b6)) (q (w 0x14f429d8349004e 0x1cbc5638d511072 0xec04b82b30982 0x161403580070c06) (w 0x6c0218b310412 0x78c008805b001e 0x2d2400dc03b0d52 0x56a013c001007a))) (q (q (w 0x14a00dc0270036 0x3c01080510a16 0x2e9c00d803b0022 0x4402580110036) (w 0x2942888b488023 0x5a00dc0010022 0xb641ed80c302f2 0xe7464e8d2b013a)) (q (w 0xc341af809713c6 0x144c00040178002 0x17c031883e8043 0x6c04b800f0402) (w 0x9e0178021001a 0x9c007802d1691 0xf9c0b140278042 0x346c45782b714da))))) (q (q (q (q (w 0x246c4c289870d1a 0x14f453387d70fee 0x20ac41885390a76 0x80459086af15da) (w 0x6c013870d005f 0x80c354800d012e 0x3c0268021001e 0x9e18680008043)) (q (w 0x201dc30b0001 0xd9c000404386be 0x13616b80008097 0x2028c2d10001) (w 0xdc400040539752 0x17e0ab800080b7 0x2003c0070355 0x704000403d807a))) (q (q (w 0x1ae4f1800080c7 0x2037cc9d0001 0x7c00040718296 0x60ca8000803f) (w 0x180c010c0211865 0x14043e74075801e 0x3c04b898e80ef 0x1094634407d89ee)) (q (w 0x20d44e98c9b02d2 0x20c440b8a6705e2 0x1afc1a9882913da 0x20674a882b149e) (w 0x2b34589847d00ed 0x1304002856b0102 0x37c418881714ce 0xd4c074876d0eca)))) (q (q (q (w 0x3a544158a4f0d7e 0x14f40e980210066 0x13dc4ae82f115da 0x1f400d8075001e) (w 0x341d4400580d2 0x180c100800500f2 0x8606486ae8037 0x14c031800500c9)) (q (w 0x76a019c0110076 0x1407780210b0a 0x56a00dc0330036 0x1ba00dc01b000a) (w 0xec401840219cda 0x80435f8011064e 0x27ac02f4031801a 0x14f429d8b210062))) (q (q (w 0x299c53e809715da 0x20ac52786bf067e 0x6c0028ba70d5e 0xc603c800d0402) (w 0x2e9c01884c1005d 0x25c00d8005001a 0x432d402f80f2 0xe745a9802b003e)) (q (w 0x6008804300d6 0x141d4801903b5 0x66357882b14ce 0x1e40028001025a) (w 0x7a000c01b005e 0xe74066802b16a6 0x1400fc04300d6 0x180c38540118022))))))))) (q (q (q (q (q (q (w 0x14541424031800a 0x24044c2891b0852 0x2d6429c80571312 0x1fdc53e803115da) (w 0x20c45338a4f102e 0x4409686af1056 0x25c00d80050002 0x2da000c02f00f2)) (q (w 0x2e9c57685390032 0xbc04b8201000a 0x600d800100f2 0x3340378d2b0099) (w 0x660028e988023 0x16400c86a90001 0x160228001800a 0x4f200cc0010245))) (q (q (w 0x200c6b1401b801e 0x14401080b2805f 0x16c123825118c2 0x137c33c807b07ea) (w 0x33c25a81a10082 0x18403880890a06 0x76400681070b1a 0x12404b84c10de2)) (q (w 0x34ea010c00100f2 0x402780b3186e 0x1ac1ce80108063 0x73417980310086) (w 0x154044812901ae 0x124010807f10aa 0x41c2c680970982 0x40ec8079001a)))) (q (q (q (w 0x12437780fd0023 0x86007810100f2 0xb82019c6bd0009 0xfe406e814f0722) (w 0x28bc2d682b7056a 0x1fd43a088a70c6e 0xcc41f87eb0f32 0x18409480c1039a)) (q (w 0x4540ec81070b1a 0x25c06385390982 0xb400280010032 0x44006802100fe) (w 0x1aa400080790092 0x46000800a801b 0x4081400d801a 0xd40ad4021801a))) (q (q (w 0x4c063402d807a 0x401680cf09ea 0x22400b80b28027 0x49c29a84ff0116) (w 0x40068603012e 0xaa019c021000a 0xbcc06b8031073a 0x10400780670112)) (q (w 0x404b84c114c6 0xac00781728057 0xae0008129039a 0x68c361833f00a1) (w 0x2cc0c68ac71072 0x13043018017004e 0x161401580c70a72 0x1e404b81d90026))))) (q (q (q (q (w 0x840068001000a 0x35c00f8030802f 0xac00b808905e6 0x1e404b85850982) (w 0x7640098129039a 0xf404440138002 0x49c0a3803309fe 0x10fc00340178002)) (q (w 0x84c10880290572 0xdc56388391002 0x13c059818d0e82 0x41c315858d00ba) (w 0x25c26081d90026 0x4002802100f2 0x1ffc13e4007801a 0x2cc3f9839d00de))) (q (q (w 0x18ac2c68ad715b2 0x11a00fc0210002 0x1cc043819f00da 0x10c1ce806f0e12) (w 0x4a4003803b005a 0x130400b86f3003e 0x163402e8079012e 0x340ec8013020e)) (q (w 0x45a003c0050002 0x289c214832b0326 0x1fac3fa88170f3e 0x20fc42088390586) (w 0xd0c1c584d10106 0x76402780b3150e 0x25c3018007022a 0x1401080190016)))) (q (q (q (w 0x1b4c61840138002 0xcdc21a8d93074a 0x884025821d0676 0x1c007804100f6) (w 0x400d80130016 0x210200bc00f0202 0x9fc0468255005e 0x204c2148015161a)) (q (w 0x15ac00185850fe6 0x5c083862b0036 0x180c003811503b2 0x1400c80130096) (w 0xe00680010042 0x1f5c41a80250ecd 0x8bc0018a67149e 0x1614020803900f6))) (q (q (w 0x109c00580970982 0x41c31582750252 0x1c08a81d9002e 0x400280190c06) (w 0x400781730042 0x12fc01185228007 0xfa006c0050a72 0x34223862b0312)) (q (w 0x1dfc3e4842901fe 0x205c4018f410f72 0x20e409b80090fea 0xfe41ff883f1082) (w 0x2a9435e82b7056a 0xc0638539003a 0x161404b8013064e 0x4540ec800b0c06)))))) (w 0x40028021000e 0x1aa400840018032 0x2 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  intro h27 h43 h44 h50 h52 h58 h59 h61 h63 h64 h107 h110 h114 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469668 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R u1 Z6 1),(R u1 Z6 1)⟩,Z997,Z1715,Z2762⟩,⟨⟨(R u71 Z312 71),Z3936,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1172,(R u7 Z1977 7),Z2898⟩,⟨⟨Z580,Z4021,Z580,Z580⟩,Z1391,(R u44 (R u43 Z2231 43) 44),Z3307⟩,⟨⟨Z778,Z4114,Z778,Z778⟩,Z1529,(R Z2486 u108 108),Z3545⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3839,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1039,(R Z1796 u107 107),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z386 1),Z3957,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1207,Z2028,(R u57 Z2928 57)⟩,⟨⟨Z625,Z4042,Z625,Z625⟩,(R Z1423 u91 91),(R Z2300 u61 61),Z3325⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4142,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1570,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3591⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,(R u70 Z1086 70),Z1866,Z2835⟩,⟨⟨Z457,(R Z3977 u63 63),Z457,Z457⟩,Z1280,(R u57 (R u43 Z2076 43) 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4061,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1482,Z2343,Z3380⟩,⟨⟨(R Z897 u114 114),(R Z4164 u63 63),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1614,Z2681,Z3641⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3914,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1124 7),(R u6 Z1918 6),Z2858⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z4000,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R (R u27 Z1347 27) u59 59),(R (R (R Z2165 u105 105) u108 108) u110 110),(R Z3261 u125 125)⟩,⟨⟨(R u71 Z727 71),Z4094,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1509,Z2422,Z3472⟩,⟨(R Z950 u91 91),Z1637,(R Z2725 u61 61),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,Z1730,Z2767⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3941,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1184,(R u71 Z1994 71),Z2902⟩,⟨⟨Z596,Z4027,Z596,Z596⟩,Z1395,(R u44 Z2236 44),Z3311⟩,⟨⟨Z787,Z4119,Z787,Z787⟩,Z1534,(R u57 (R u50 Z2496 50) 57),Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3858,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1048,Z1828,Z2806⟩,⟨⟨(R u65 Z405 65),Z3963,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1214,Z2042,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u6 Z642 6),Z4046,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1449,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3333⟩,⟨⟨(R u50 Z854 50),(R Z4146 u63 63),(R u50 Z854 50),(R u50 Z854 50)⟩,(R Z1582 u91 91),(R (R Z2615 u52 52) u59 59),Z3602⟩⟩,⟨⟨⟨Z187,Z3897,Z187,Z187⟩,(R u70 Z1095 70),Z1880,Z2839⟩,⟨⟨Z466,Z3981,Z466,Z466⟩,(R Z1293 u58 58),(R u57 Z2083 57),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4079,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,Z2351,Z3386⟩,⟨(R u27 Z903 27),Z1619,Z2691,Z3670⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3921,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1139 71),(R u70 Z1935 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u44 Z543 44),Z4008,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u27 Z1378 27),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3294⟩,⟨⟨Z735,Z4099,Z735,Z735⟩,Z1513,(R Z2434 u107 107),Z3496⟩,⟨(R Z975 u52 52),(R u1 Z1647 1),(R (R Z2747 u113 113) u125 125),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1013,(R Z1745 u114 114),Z2781⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3946,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1191,(R u71 Z2002 71),Z2906⟩,⟨⟨Z609,(R Z4031 u63 63),Z609,Z609⟩,Z1415,(R u44 Z2241 44),Z3315⟩,⟨⟨(R u1 Z795 1),Z4132,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1540 27),(R u57 Z2503 57),Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1060 6),(R Z1846 u108 108),Z2812⟩,⟨⟨Z431,Z3969,Z431,Z431⟩,(R u57 Z1226 57),Z2049,(R u123 Z3083 123)⟩,⟨⟨(R u6 Z650 6),Z4051,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,(R (R Z2328 u105 105) u125 125),Z3351⟩,⟨⟨Z866,Z4156,Z866,Z866⟩,Z1587,(R u123 Z2625 123),Z3614⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3904,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1102 70),Z1886,Z2844⟩,⟨⟨Z474,Z3989,Z474,Z474⟩,(R (R Z1317 u89 89) u122 122),Z2122,(R u123 Z3243 123)⟩,⟨⟨(R u7 Z701 7),Z4085,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1494,Z2386,Z3413⟩,⟨(R u27 Z916 27),Z1624,(R Z2695 u114 114),Z3716⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3927,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1148 71),(R u70 Z1947 70),Z2887⟩,⟨⟨Z567,Z4012,Z567,Z567⟩,(R u27 Z1382 27),(R (R u43 Z2196 43) u59 59),Z3299⟩,⟨⟨Z755,Z4104,Z755,Z755⟩,Z1518,(R Z2459 u64 64),Z3508⟩,⟨Z981,(R u65 Z1679 65),(R (R Z2752 u113 113) u125 125),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,(R u43 Z1763 43),Z2788⟩,⟨⟨(R u1 Z373 1),Z3952,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1198,Z2011,Z2910⟩,⟨⟨Z616,Z4036,Z616,Z616⟩,Z1419,Z2281,Z3319⟩,⟨⟨(R u1 Z811 1),Z4137,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1562,(R u50 Z2551 50),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1069 6),(R Z1850 u108 108),(R Z2830 u63 63)⟩,⟨⟨Z443,Z3973,Z443,Z443⟩,(R u57 Z1234 57),Z2060,Z3158⟩,⟨⟨(R u70 Z664 70),Z4057,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1477 u89 89) u125 125),Z2335,Z3373⟩,⟨⟨Z882,Z4160,Z882,Z882⟩,(R Z1609 u64 64),(R Z2643 u113 113),Z3620⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3908,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1113 7),Z1895,Z2853⟩,⟨⟨(R u27 Z486 27),Z3993,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1321 u122 122),(R u44 Z2130 44),(R u123 Z3254 123)⟩,⟨⟨(R u71 Z720 71),(R Z4089 u63 63),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,Z2411,Z3445⟩,⟨Z931,Z1630,Z2700,Z3737⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3931,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1155 71),(R u7 Z1962 7),Z2892⟩,⟨⟨(R Z576 u108 108),Z4016,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1386,(R u44 (R u43 Z2227 43) 44),Z3303⟩,⟨⟨Z771,Z4109,Z771,Z771⟩,Z1523,(R (R Z2482 u108 108) u110 110),Z3517⟩,⟨Z987,(R u50 Z1701 50),Z2757,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3806,(R u1 Z10 1),(R u1 Z10 1)⟩,Z998,Z1720,(R u50 Z2764 50)⟩,⟨⟨(R u71 Z313 71),(R Z3937 u63 63),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1176,(R u71 Z1988 71),Z2899⟩,⟨⟨Z583,Z4023,Z583,Z583⟩,Z1392,(R u44 (R u43 Z2232 43) 44),Z3308⟩,⟨⟨Z781,Z4115,Z781,Z781⟩,Z1530,(R (R Z2487 u108 108) u110 110),Z3546⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3840,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1041,(R Z1797 u107 107),(R Z2802 u114 114)⟩,⟨⟨Z391,Z3958,Z391,Z391⟩,Z1210,Z2033,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1425 u91 91),(R Z2301 u61 61),Z3327⟩,⟨⟨Z845,Z4143,Z845,Z845⟩,Z1575,(R (R u50 Z2566 50) u58 58),Z3593⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,(R u70 Z1089 70),Z1869,Z2836⟩,⟨⟨Z459,(R Z3978 u63 63),Z459,Z459⟩,Z1286,(R u57 (R u43 Z2078 43) 57),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z682 u110 110),(R Z4062 u63 63),(R Z682 u110 110),(R Z682 u110 110)⟩,Z1485,Z2345,Z3382⟩,⟨⟨Z898,Z4165,Z898,Z898⟩,Z1616,Z2682,Z3661⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3916,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),(R u6 Z1920 6),Z2859⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z4003,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1375,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),Z3291⟩,⟨⟨(R u71 Z729 71),Z4096,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1510,Z2424,Z3488⟩,⟨Z951,Z1638,Z2729,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1002,(R Z1742 u114 114),Z2768⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3942,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1186,(R u71 Z1997 71),Z2903⟩,⟨⟨Z599,Z4028,Z599,Z599⟩,Z1412,(R u44 Z2237 44),Z3312⟩,⟨⟨Z789,Z4120,Z789,Z789⟩,(R u27 Z1535 27),(R u57 (R u50 Z2497 50) 57),Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3859,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1051 u69 69),Z1837,Z2807⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3964,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 (R u27 Z1220 27) 57),Z2043,(R u123 (R (R Z3050 u91 91) u107 107) 123)⟩,⟨⟨(R u6 Z644 6),(R Z4047 u63 63),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1450 u61 61),(R (R Z2324 u105 105) u110 110),Z3335⟩,⟨⟨(R u50 Z858 50),Z4153,(R u50 Z858 50),(R u50 Z858 50)⟩,(R Z1583 u91 91),(R (R Z2616 u52 52) u59 59),Z3606⟩⟩,⟨⟨⟨Z188,Z3899,Z188,Z188⟩,(R u70 Z1097 70),Z1881,Z2840⟩,⟨⟨Z468,Z3983,Z468,Z468⟩,(R Z1294 u58 58),Z2117,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4081,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,Z2382,Z3390⟩,⟨Z905,Z1620,Z2692,Z3689⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3922,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1142 71),(R u70 Z1938 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z548,Z4009,Z548,Z548⟩,(R u27 Z1379 27),(R u44 (R u43 Z2175 43) 44),Z3296⟩,⟨⟨Z739,Z4100,Z739,Z739⟩,Z1514,Z2435,Z3500⟩,⟨(R Z976 u52 52),(R u1 Z1649 1),(R (R Z2748 u113 113) u125 125),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,Z1746,Z2782⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3947,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1193,(R u71 Z2003 71),Z2907⟩,⟨⟨Z610,Z4032,Z610,Z610⟩,Z1416,(R u44 Z2242 44),Z3316⟩,⟨⟨(R u1 Z798 1),Z4134,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1545 27),(R u57 Z2505 57),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1063 6),(R Z1847 u108 108),Z2813⟩,⟨⟨Z433,Z3970,Z433,Z433⟩,(R u57 (R u27 Z1229 27) 57),Z2051,(R u123 Z3085 123)⟩,⟨⟨(R u6 Z651 6),Z4052,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,Z2330,Z3352⟩,⟨⟨Z872,(R Z4157 u63 63),Z872,Z872⟩,Z1589,(R u123 Z2629 123),Z3615⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3905,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1103 70),Z1889,Z2845⟩,⟨⟨(R u27 Z477 27),Z3990,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1318 u89 89) u122 122),Z2124,(R u123 Z3244 123)⟩,⟨⟨(R u7 Z703 7),Z4086,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1496,(R u43 Z2393 43),Z3415⟩,⟨Z921,Z1625,(R Z2696 u114 114),Z3722⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3928,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1150 71),(R u70 Z1950 70),Z2888⟩,⟨⟨Z570,(R Z4013 u63 63),Z570,Z570⟩,(R u27 Z1383 27),(R u44 (R u43 Z2224 43) 44),Z3300⟩,⟨⟨Z758,Z4105,Z758,Z758⟩,Z1519,Z2470,Z3509⟩,⟨Z983,(R (R Z1687 u105 105) u113 113),Z2753,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1034,Z1773,Z2793⟩,⟨⟨(R u1 Z376 1),Z3953,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1200,Z2014,Z2911⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,Z1420,Z2283,Z3320⟩,⟨⟨(R u65 Z821 65),Z4138,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1563,(R u50 Z2560 50),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1071 6),(R Z1851 u108 108),(R Z2832 u63 63)⟩,⟨⟨Z450,Z3974,Z450,Z450⟩,(R u57 Z1235 57),Z2061,Z3178⟩,⟨⟨(R u70 Z667 70),Z4058,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1479 u89 89) u125 125),Z2337,Z3375⟩,⟨⟨(R Z894 u114 114),(R Z4161 u63 63),(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1610 u64 64),Z2678,Z3632⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3911,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1116 7),(R Z1900 u69 69),Z2854⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3994,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R (R u27 Z1344 27) u59 59),(R u44 Z2132 44),(R u123 Z3255 123)⟩,⟨⟨(R u71 Z721 71),Z4090,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1502,Z2412,Z3446⟩,⟨Z937,Z1634,Z2707,Z3739⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3932,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1156 71),(R u7 Z1965 7),Z2893⟩,⟨⟨(R Z577 u108 108),Z4018,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1387,(R u44 (R u43 Z2228 43) 44),Z3304⟩,⟨⟨Z772,Z4110,Z772,Z772⟩,Z1525,(R (R Z2483 u108 108) u110 110),Z3521⟩,⟨Z990,(R u50 Z1705 50),(R u50 Z2758 50),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3809,(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,Z1721,(R u50 Z2765 50)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3938 u63 63),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1178,(R u71 Z1991 71),Z2900⟩,⟨⟨Z584,Z4024,Z584,Z584⟩,Z1393,(R u44 (R u43 Z2233 43) 44),Z3309⟩,⟨⟨Z784,Z4117,Z784,Z784⟩,Z1531,(R u57 (R u50 Z2490 50) 57),Z3547⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3841,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1043,(R Z1798 u107 107),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z396 65),Z3961,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1212,Z2038,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R Z628 u69 69),Z4044,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1426 u91 91),(R Z2302 u61 61),Z3328⟩,⟨⟨(R u50 Z849 50),Z4144,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1576,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3596⟩⟩,⟨⟨⟨Z163,Z3879,Z163,Z163⟩,(R u70 Z1091 70),(R Z1874 u5 5),Z2837⟩,⟨⟨Z460,Z3979,Z460,Z460⟩,(R Z1291 u58 58),(R u57 (R u43 Z2080 43) 57),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z686,Z4077,Z686,Z686⟩,Z1487,Z2346,Z3384⟩,⟨⟨(R u27 Z900 27),(R Z4166 u63 63),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1617,Z2683,Z3665⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3917,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),(R u6 Z1923 6),Z2862⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4004,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u27 Z1376 27),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3292⟩,⟨⟨(R u71 Z730 71),Z4097,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1511,(R Z2430 u107 107),Z3491⟩,⟨Z952,Z1639,Z2736,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1003,(R Z1743 u114 114),(R u50 Z2770 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3943,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1187,(R u71 Z1999 71),Z2904⟩,⟨⟨(R Z601 u5 5),Z4029,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1413,(R u44 Z2238 44),Z3313⟩,⟨⟨Z790,Z4121,Z790,Z790⟩,Z1537,(R u57 Z2499 57),Z3566⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3860,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1053 u69 69),Z1838,Z2809⟩,⟨⟨Z421,Z3967,Z421,Z421⟩,(R u57 Z1223 57),Z2045,Z3052⟩,⟨⟨(R u6 Z647 6),Z4049,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1451 u61 61),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3339⟩,⟨⟨(R u50 Z860 50),Z4154,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1585 u91 91),(R (R Z2618 u52 52) u59 59),Z3610⟩⟩,⟨⟨⟨Z189,Z3901,Z189,Z189⟩,(R u70 Z1099 70),Z1883,Z2841⟩,⟨⟨Z469,Z3984,Z469,Z469⟩,(R Z1295 u58 58),(R u44 Z2119 44),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u7 Z695 7),Z4082,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1492,(R u43 Z2383 43),Z3403⟩,⟨(R u27 Z907 27),Z1621,Z2693,Z3690⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3923,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1144 71),(R u70 Z1941 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z564,Z4010,Z564,Z564⟩,(R u27 Z1380 27),(R u44 (R u43 Z2179 43) 44),Z3297⟩,⟨⟨Z742,(R Z4101 u63 63),Z742,Z742⟩,Z1516,(R u44 Z2440 44),Z3501⟩,⟨(R Z977 u52 52),(R u65 Z1670 65),(R Z2750 u125 125),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1025 u5 5),(R u43 Z1754 43),Z2783⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3948,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1194,(R u71 Z2004 71),Z2908⟩,⟨⟨Z612,Z4034,Z612,Z612⟩,Z1417,(R u44 Z2243 44),Z3317⟩,⟨⟨(R u1 Z800 1),Z4135,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1546 27),(R u57 Z2506 57),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1065 6),Z1848,Z2818⟩,⟨⟨Z437,Z3971,Z437,Z437⟩,(R u57 (R u27 Z1231 27) 57),Z2054,(R u123 Z3087 123)⟩,⟨⟨(R u6 Z653 6),Z4054,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,Z2332,Z3353⟩,⟨⟨Z873,Z4158,Z873,Z873⟩,Z1598,Z2639,Z3616⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3906,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1105,Z1890,Z2846⟩,⟨⟨(R u27 Z480 27),Z3991,(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1319 u89 89) u122 122),Z2126,Z3245⟩,⟨⟨(R u71 Z714 71),Z4087,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1497,(R u43 Z2395 43),Z3417⟩,⟨Z925,Z1627,(R Z2697 u114 114),Z3733⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3929,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1152 71),(R Z1952 u110 110),Z2890⟩,⟨⟨Z574,(R Z4014 u63 63),Z574,Z574⟩,(R u27 Z1384 27),(R u44 (R u43 Z2225 43) 44),Z3301⟩,⟨⟨Z761,Z4107,Z761,Z761⟩,Z1520,Z2471,Z3512⟩,⟨Z984,Z1693,(R u50 Z2754 50),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3835,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1035,Z1775,Z2794⟩,⟨⟨(R u1 Z377 1),Z3954,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1202,Z2019,(R u57 Z2926 57)⟩,⟨⟨Z619,Z4039,Z619,Z619⟩,Z1421,(R Z2297 u61 61),Z3321⟩,⟨⟨(R u65 Z824 65),(R Z4139 u63 63),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1564,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1074 6),Z1852,Z2833⟩,⟨⟨Z451,Z3975,Z451,Z451⟩,Z1269,(R u57 (R u43 Z2067 43) 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4059,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1480 u89 89) u125 125),Z2339,Z3376⟩,⟨⟨(R Z895 u114 114),Z4162,(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1612 u64 64),Z2679,Z3633⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3912,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1118 7),(R Z1901 u69 69),Z2855⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3997,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R (R u27 Z1345 27) u59 59),Z2135,(R u123 Z3256 123)⟩,⟨⟨(R u71 Z723 71),Z4091,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1505,Z2416,Z3469⟩,⟨(R Z948 u91 91),Z1635,(R Z2721 u61 61),Z3746⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3933,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1158,(R u7 Z1968 7),Z2896⟩,⟨⟨(R Z578 u108 108),Z4019,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1388,(R u44 (R u43 Z2229 43) 44),Z3305⟩,⟨⟨Z775,Z4111,Z775,Z775⟩,Z1526,(R (R Z2484 u108 108) u110 110),Z3522⟩,⟨Z994,(R u50 Z1707 50),(R u50 Z2760 50),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1000,Z1724,(R u50 Z2766 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3939,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1181,(R u71 Z1993 71),Z2901⟩,⟨⟨Z590,Z4026,Z590,Z590⟩,Z1394,(R u44 Z2235 44),Z3310⟩,⟨⟨Z786,Z4118,Z786,Z786⟩,Z1533,(R u57 (R u50 Z2493 50) 57),Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3854,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,Z1799,(R Z2805 u114 114)⟩,⟨⟨(R u65 Z399 65),Z3962,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1213,Z2039,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u6 Z635 6),Z4045,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,Z2317,Z3331⟩,⟨⟨(R u50 Z852 50),Z4145,(R u50 Z852 50),(R u50 Z852 50)⟩,(R Z1581 u91 91),Z2594,Z3598⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,(R u70 Z1093 70),(R Z1875 u5 5),Z2838⟩,⟨⟨Z463,Z3980,Z463,Z463⟩,(R Z1292 u58 58),(R u57 Z2081 57),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4078,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,Z2348,Z3385⟩,⟨⟨Z902,(R Z4167 u63 63),Z902,Z902⟩,Z1618,Z2690,Z3668⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3918,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1130 7),(R u6 Z1925 6),Z2863⟩,⟨⟨Z527,Z4006,Z527,Z527⟩,(R u27 Z1377 27),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3293⟩,⟨⟨(R u71 Z732 71),Z4098,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,(R Z2433 u107 107),Z3495⟩,⟨(R Z973 u52 52),(R u1 Z1644 1),Z2742,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1004,(R Z1744 u114 114),(R u50 Z2771 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3944,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1190,(R u71 Z2000 71),Z2905⟩,⟨⟨(R Z602 u5 5),Z4030,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1414,(R u44 Z2240 44),Z3314⟩,⟨⟨Z792,(R Z4122 u63 63),Z792,Z792⟩,(R u27 Z1539 27),(R u57 Z2502 57),Z3568⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,Z1057,Z1841,Z2810⟩,⟨⟨Z424,Z3968,Z424,Z424⟩,(R u57 Z1225 57),Z2048,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z648 6),Z4050,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1453 u61 61),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3341⟩,⟨⟨(R u50 Z863 50),Z4155,(R u50 Z863 50),(R u50 Z863 50)⟩,(R Z1586 u91 91),(R (R Z2619 u52 52) u59 59),Z3613⟩⟩,⟨⟨⟨Z190,Z3902,Z190,Z190⟩,(R u70 Z1100 70),Z1884,Z2843⟩,⟨⟨Z472,Z3987,Z472,Z472⟩,Z1307,(R u44 Z2121 44),(R u123 Z3242 123)⟩,⟨⟨(R u7 Z700 7),Z4084,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1493,Z2384,Z3412⟩,⟨(R u27 Z913 27),Z1623,(R Z2694 u114 114),Z3696⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3924,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1146 71),(R u70 Z1944 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z565,Z4011,Z565,Z565⟩,(R u27 Z1381 27),(R u43 Z2185 43),Z3298⟩,⟨⟨Z751,Z4102,Z751,Z751⟩,Z1517,(R u44 Z2453 44),Z3506⟩,⟨Z978,(R u65 Z1673 65),(R (R Z2751 u113 113) u125 125),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1027 u5 5),(R u43 Z1760 43),Z2787⟩,⟨⟨(R u1 Z370 1),Z3951,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1196,Z2005,Z2909⟩,⟨⟨Z613,Z4035,Z613,Z613⟩,Z1418,Z2276,Z3318⟩,⟨⟨(R u1 Z804 1),Z4136,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1558 u63 63),(R u50 Z2548 50),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1067 6),(R Z1849 u108 108),Z2819⟩,⟨⟨Z440,Z3972,Z440,Z440⟩,(R u57 (R u27 Z1232 27) 57),Z2059,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u70 Z661 70),Z4055,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1476 u89 89) u125 125),Z2333,Z3372⟩,⟨⟨Z876,Z4159,Z876,Z876⟩,Z1608,(R u123 Z2640 123),Z3619⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3907,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1110,Z1892,Z2847⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3992,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R (R Z1320 u89 89) u122 122),(R u44 Z2128 44),Z3247⟩,⟨⟨(R u71 Z717 71),Z4088,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1499,Z2410,Z3437⟩,⟨Z928,Z1629,(R Z2699 u114 114),Z3735⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3930,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1153 71),Z1958,Z2891⟩,⟨⟨(R Z575 u108 108),Z4015,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u27 Z1385 27),(R u44 (R u43 Z2226 43) 44),Z3302⟩,⟨⟨Z769,Z4108,Z769,Z769⟩,Z1522,Z2481,Z3515⟩,⟨Z986,(R u50 Z1696 50),Z2755,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3837,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1037,Z1778,(R Z2800 u114 114)⟩,⟨⟨(R u1 Z385 1),Z3956,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1204,Z2025,(R u57 Z2927 57)⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,(R Z1422 u91 91),(R Z2299 u61 61),Z3323⟩,⟨⟨(R u65 Z830 65),Z4141,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1569,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1076 6),Z1860,Z2834⟩,⟨⟨Z454,Z3976,Z454,Z454⟩,Z1274,(R u57 Z2070 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4060,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2341,Z3378⟩,⟨⟨(R Z896 u114 114),Z4163,(R Z896 u114 114),(R Z896 u114 114)⟩,(R Z1613 u64 64),Z2680,Z3635⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3913,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1120 7),(R u6 Z1912 6),Z2857⟩,⟨⟨Z501,Z3998,Z501,Z501⟩,(R (R u27 Z1346 27) u59 59),(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z3257⟩,⟨⟨(R u71 Z726 71),Z4093,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1508,Z2418,Z3470⟩,⟨(R Z949 u91 91),Z1636,(R Z2722 u61 61),Z3749⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3934,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1163,(R u7 Z1974 7),Z2897⟩,⟨⟨(R Z579 u108 108),Z4020,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1390,(R u44 (R u43 Z2230 43) 44),Z3306⟩,⟨⟨Z777,(R Z4112 u63 63),Z777,Z777⟩,Z1528,(R Z2485 u110 110),Z3524⟩,⟨Z995,(R u50 Z1710 50),Z2761,Z3803⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
