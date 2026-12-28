import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s1801139 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 118760544960648) (lf 3539287) (lf 141841429446674)) (node (lf 14832345243) (lf 122610110881991) (lf 14832345243) (lf 14832345243)) (node (lf 12819226791) (lf 1925347) (lf 12819226791) (lf 12819226791)) (node (lf 846779546229620890) (lf 8523833435) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 1812127763) (lf 981897982156300482) (lf 3391869) (lf 1812127763)) (node (lf 14966841503) (lf 52232909840411) (lf 14966841503) (lf 14966841503)) (node (lf 12282388643) (lf 130307900137643) (lf 12282388643) (lf 12282388643)) (node (lf 1135011022429913260) (lf 139104060407996) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 98966516703378) (lf 14966972615) (lf 119858981978166) (lf 98966516703378)) (node (lf 1368227) (lf 1810525) (lf 1368227) (lf 1368227)) (node (lf 11437260579666835947542) (lf 138554371817676) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 140200551833759) (lf 3227907) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 10404224882845128286226) (lf 14698569923) (lf 139652339056726) (lf 10404224882845128286226)) (node (lf 837765199746654370) (lf 52232909938719) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1515703) (lf 811059) (lf 1515703) (lf 1515703)) (node (lf 8338874188302428700867) (lf 3506487) (lf 8338874188302428700867) (lf 8338874188302428700867)))) (node (node (node (lf 13020446866) (lf 58829979623499) (lf 3514795) (lf 13020446866)) (node (lf 14832345237) (lf 999917878962176150) (lf 14832345237) (lf 14832345237)) (node (lf 11879694508) (lf 15772442787) (lf 11879694508) (lf 11879694508)) (node (lf 8389107771) (lf 8255135803) (lf 8389107771) (lf 8389107771))) (node (node (lf 10403111059) (lf 13758980293) (lf 3539325) (lf 10403111059)) (node (lf 6644097059) (lf 104576584825607806998102042) (lf 6644097059) (lf 6644097059)) (node (lf 6863008549520194945170) (lf 1071986469458690250) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 4228341815) (lf 1720444884831944766) (lf 4228341815) (lf 4228341815))) (node (node (lf 1237015) (lf 14027440332) (lf 116560715481146) (lf 1237015)) (node (lf 11745419427) (lf 121510733455517) (lf 11745419427) (lf 11745419427)) (node (lf 105015777091751) (lf 1957999) (lf 105015777091751) (lf 105015777091751)) (node (lf 1144019321196232862) (lf 3383707) (lf 1144019321196232862) (lf 1144019321196232862))) (node (node (lf 120407060603027) (lf 12544200349672429731908) (lf 2064508) (lf 120407060603027)) (node (lf 15906218155) (lf 122610245099679) (lf 15906218155) (lf 15906218155)) (node (lf 105016045559979) (lf 1859763) (lf 105016045559979) (lf 105016045559979)) (node (lf 116561924366530) (lf 3522875) (lf 116561924366530) (lf 116561924366530)))) (node (node (node (lf 1679533) (lf 129206509478091) (lf 3482023) (lf 1679533)) (node (lf 6375612447) (lf 5973401685) (lf 6375612447) (lf 6375612447)) (node (lf 3959873587) (lf 15973531814) (lf 3959873587) (lf 3959873587)) (node (lf 103916399665325) (lf 1711436586065559612) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 14161240211) (lf 14832738501) (lf 3441023) (lf 14161240211)) (node (lf 12013854883) (lf 121510733373595) (lf 12013854883) (lf 12013854883)) (node (lf 103916265447573) (lf 1071985919098699946) (lf 103916265447573) (lf 103916265447573)) (node (lf 69823216705583) (lf 140203773386943) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 47832447049751) (lf 6107619411) (lf 128655343566906) (lf 47832447049751)) (node (lf 12416491657) (lf 139103053717661) (lf 12416491657) (lf 12416491657)) (node (lf 855785096552431766) (lf 16040943823) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6644392003) (lf 3326223) (lf 6644392003) (lf 6644392003))) (node (node (lf 120409073901723) (lf 990910679573217428) (lf 139654889193596) (lf 120409073901723)) (node (lf 8707709976289488486564) (lf 140202699579551) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103916399583387) (lf 2097368) (lf 103916399583387) (lf 103916399583387)) (node (lf 1695943) (lf 3244369) (lf 1695943) (lf 1695943)))) (node (node (node (lf 1695903) (lf 120410416439491) (lf 3539315) (lf 1695903)) (node (lf 12819095707) (lf 1777877) (lf 12819095707) (lf 12819095707)) (node (lf 12550840499) (lf 109412288176133265261609002) (lf 12550840499) (lf 12550840499)) (node (lf 139100906021021) (lf 141304224653501) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 46732801187861) (lf 14966989007) (lf 1474612) (lf 46732801187861)) (node (lf 1351717) (lf 999920078253867162) (lf 1351717) (lf 1351717)) (node (lf 846776247694688404) (lf 8389501035) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 140200551866551) (lf 140203706269886) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 117659959222418) (lf 14295916691) (lf 1736788) (lf 117659959222418)) (node (lf 129205167038635) (lf 1135028616763637916) (lf 129205167038635) (lf 129205167038635)) (node (lf 3825655861) (lf 17114718415) (lf 3825655861) (lf 3825655861)) (node (lf 13624729795) (lf 3424565) (lf 13624729795) (lf 13624729795))) (node (node (lf 1946378261) (lf 12617996333166656897094) (lf 1946378261) (lf 1946378261)) (node (lf 12819243183) (lf 1144036915530023070) (lf 12819243183) (lf 12819243183)) (node (lf 102816351084699) (lf 8389615723) (lf 102816351084699) (lf 102816351084699)) (node (lf 14430101703) (lf 3359063) (lf 14430101703) (lf 14430101703))))) (node (node (node (node (lf 1335443) (lf 118761216065672) (lf 3391835) (lf 1335443)) (node (lf 10805813397) (lf 122610110881943) (lf 10805813397) (lf 10805813397)) (node (lf 16040452263) (lf 1859779) (lf 16040452263) (lf 16040452263)) (node (lf 855786745484361882) (lf 8523833403) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 10134659219) (lf 1053955576194228418) (lf 3416479) (lf 10134659219)) (node (lf 8191210140627843104918) (lf 104576584825608357357961290) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12282388627) (lf 131407411962027) (lf 12282388627) (lf 12282388627)) (node (lf 1135011022429913244) (lf 2089087) (lf 1135011022429913244) (lf 1135011022429913244))) (node (node (lf 116558702747794) (lf 16040714439) (lf 1490998) (lf 116558702747794)) (node (lf 12282355879) (lf 68725718605909) (lf 12282355879) (lf 12282355879)) (node (lf 11437233557518980268054) (lf 138554371817644) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 860289795624386718) (lf 3350935) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 102815008792731) (lf 14698569875) (lf 1785946) (lf 102815008792731)) (node (lf 1053937981860438178) (lf 12913148743045081579550) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1515701) (lf 679987) (lf 1515701) (lf 1515701)) (node (lf 1613893) (lf 3522871) (lf 1613893) (lf 1613893)))) (node (node (node (lf 147339658756124) (lf 58829979639883) (lf 3359083) (lf 147339658756124)) (node (lf 14832607389) (lf 972895731106496662) (lf 14832607389) (lf 14832607389)) (node (lf 1466419) (lf 15973761222) (lf 1466419) (lf 1466419)) (node (lf 68723570860085) (lf 2072701) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 12013723795) (lf 14832738507) (lf 3359103) (lf 12013723795)) (node (lf 11208532131) (lf 122610379350171) (lf 11208532131) (lf 11208532131)) (node (lf 11363464596172608782372) (lf 1071986469458690218) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8523341883) (lf 141304358887647) (lf 8523341883) (lf 8523341883))) (node (node (lf 3691241495) (lf 1728595) (lf 117660227125306) (lf 3691241495)) (node (lf 12282290339) (lf 139103053766861) (lf 12282290339) (lf 12282290339)) (node (lf 855785096552530086) (lf 8523735147) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1144019320927797406) (lf 3195149) (lf 1144019320927797406) (lf 1144019320927797406))) (node (node (lf 120409073885339) (lf 12544200349672429731860) (lf 2080894) (lf 120409073885339)) (node (lf 12684992677) (lf 140202699612367) (lf 12684992677) (lf 12684992677)) (node (lf 105016045559963) (lf 1728691) (lf 105016045559963) (lf 105016045559963)) (node (lf 1630279) (lf 3408193) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13691617436) (lf 120410282221763) (lf 3359091) (lf 13691617436)) (node (lf 2080595991) (lf 14564384981) (lf 2080595991) (lf 2080595991)) (node (lf 3691405347) (lf 130857051930790) (lf 3691405347) (lf 3691405347)) (node (lf 103916399665309) (lf 14020088513050138345532) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7748434236364146507923) (lf 15906480325) (lf 3506559) (lf 7748434236364146507923)) (node (lf 12013887651) (lf 122610245066907) (lf 12013887651) (lf 12013887651)) (node (lf 846777897163571364) (lf 1941613) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69823216672799) (lf 140754603065566) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 118208171532435) (lf 14430150867) (lf 139650460008506) (lf 118208171532435)) (node (lf 101166882275464) (lf 1135028616763703500) (lf 101166882275464) (lf 101166882275464)) (node (lf 855784546461073558) (lf 16040943791) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 13356277955) (lf 3244315) (lf 13356277955) (lf 13356277955))) (node (node (lf 120409073868947) (lf 972894631594852500) (lf 120409073868947) (lf 120409073868947)) (node (lf 7449485359) (lf 1144036915530088654) (lf 7449485359) (lf 7449485359)) (node (lf 105015911276715) (lf 2097336) (lf 105015911276715) (lf 105015911276715)) (node (lf 1761479) (lf 3375445) (lf 1761479) (lf 1761479)))) (node (node (node (lf 1695919) (lf 129206509461699) (lf 3252619) (lf 1695919)) (node (lf 14966579355) (lf 52233044189259) (lf 14966579355) (lf 14966579355)) (node (lf 12148170915) (lf 131407546245347) (lf 12148170915) (lf 12148170915)) (node (lf 139100905971885) (lf 140754468831452) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 99516339626131) (lf 13893198023) (lf 128654940913716) (lf 99516339626131)) (node (lf 12148056227) (lf 999920078253801626) (lf 12148056227) (lf 12148056227)) (node (lf 846777897163456660) (lf 1024109) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 140200551866543) (lf 17249067261) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 117659959279767) (lf 14698602707) (lf 139652204838996) (lf 117659959279767)) (node (lf 102816082649251) (lf 1135028616360984732) (lf 102816082649251) (lf 102816082649251)) (node (lf 466999) (lf 17114718383) (lf 466999) (lf 466999)) (node (lf 14161600707) (lf 3359031) (lf 14161600707) (lf 14161600707))) (node (node (lf 6241394717) (lf 12617996333166656897046) (lf 6241394717) (lf 6241394717)) (node (lf 11745452199) (lf 1144036915261587614) (lf 11745452199) (lf 11745452199)) (node (lf 855787295844221098) (lf 8389615707) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14564253833) (lf 3408215) (lf 14564253833) (lf 14564253833))))) (node (node (node (node (lf 1597587) (lf 118761216049288) (lf 3490139) (lf 1597587)) (node (lf 14832378013) (lf 122609976533143) (lf 14832378013) (lf 14832378013)) (node (lf 16040583343) (lf 1859747) (lf 16040583343) (lf 16040583343)) (node (lf 1548349) (lf 8255266907) (lf 1548349) (lf 1548349))) (node (node (lf 10403094675) (lf 7315628109) (lf 3441021) (lf 10403094675)) (node (lf 1319070) (lf 104576584825608357357961242) (lf 1319070) (lf 1319070)) (node (lf 12550824099) (lf 131407411765419) (lf 12550824099) (lf 12550824099)) (node (lf 1135011022027194524) (lf 1720444884832075870) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 116560313360530) (lf 16040845519) (lf 128655075131446) (lf 116560313360530)) (node (lf 1433767) (lf 121510733455565) (lf 1433767) (lf 1433767)) (node (lf 11437260579666835849238) (lf 130307833036972) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1144019321196298414) (lf 3416479) (lf 1144019321196298414) (lf 1144019321196298414))) (node (node (lf 120407194837147) (lf 8043744303020015894674) (lf 128657491050586) (lf 120407194837147)) (node (lf 7315267629) (lf 122610245099727) (lf 7315267629) (lf 7315267629)) (node (lf 1531963) (lf 1666398938913718322) (lf 1531963) (lf 1531963)) (node (lf 14295802051) (lf 3359035) (lf 14295802051) (lf 14295802051)))) (node (node (node (lf 1417373) (lf 58829979607107) (lf 3457387) (lf 1417373)) (node (lf 8117414157133615939732) (lf 999917328870719638) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3691421747) (lf 15973761190) (lf 3691421747) (lf 3691421747)) (node (lf 4094074909) (lf 1711436586065690716) (lf 4094074909) (lf 4094074909))) (node (node (lf 14161207443) (lf 15906480331) (lf 3383707) (lf 14161207443)) (node (lf 11476967587) (lf 121510733439179) (lf 11476967587) (lf 11476967587)) (node (lf 11363464596172608782356) (lf 1071986469458493610) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8523341879) (lf 141304358887615) (lf 8523341879) (lf 8523341879))) (node (node (lf 5838921751) (lf 5839167571) (lf 119859250413626) (lf 5838921751)) (node (lf 12282355879) (lf 139103053766813) (lf 12282355879) (lf 12282355879)) (node (lf 855785096552530070) (lf 8523735087) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1441185969646010416) (lf 3211535) (lf 1441185969646010416) (lf 1441185969646010416))) (node (node (lf 102815008776339) (lf 121510330671253) (lf 138554169589866) (lf 102815008776339)) (node (lf 15906218149) (lf 140202699612319) (lf 15906218149) (lf 15906218149)) (node (lf 103916399648939) (lf 15168323762) (lf 103916399648939) (lf 103916399648939)) (node (lf 13893165251) (lf 3440961) (lf 13893165251) (lf 13893165251)))) (node (node (node (lf 148439304618014) (lf 129206375243971) (lf 3391859) (lf 148439304618014)) (node (lf 12819112095) (lf 14564384981) (lf 12819112095) (lf 12819112095)) (node (lf 3691405331) (lf 1925227) (lf 3691405331) (lf 3691405331)) (node (lf 139100906021045) (lf 1711436585126035516) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1220629) (lf 15906611405) (lf 100067638165556) (lf 1220629)) (node (lf 15235113123) (lf 122610245001371) (lf 15235113123) (lf 15235113123)) (node (lf 846777897163571348) (lf 893035) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 105015911309487) (lf 140754603065534) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 100066162565266) (lf 14698586323) (lf 117661971955796) (lf 100066162565266)) (node (lf 102816082665643) (lf 995415378645057692) (lf 102816082665643) (lf 102816082665643)) (node (lf 1515577) (lf 140203773485263) (lf 1515577) (lf 1515577)) (node (lf 13624713411) (lf 3375413) (lf 13624713411) (lf 13624713411))) (node (node (lf 837756402579759250) (lf 990909030104334484) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 7449468971) (lf 1004422578034032798) (lf 7449468971) (lf 7449468971)) (node (lf 105015911276699) (lf 1769656) (lf 105015911276699) (lf 105015911276699)) (node (lf 13893165251) (lf 3391829) (lf 13893165251) (lf 13893165251)))) (node (node (node (lf 13825851550) (lf 129207314800843) (lf 3449251) (lf 13825851550)) (node (lf 12819095703) (lf 52232909905995) (lf 12819095703) (lf 12819095703)) (node (lf 12148170899) (lf 131407546245291) (lf 12148170899) (lf 12148170899)) (node (lf 139100905971869) (lf 140754468831420) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 117110136283283) (lf 14966972619) (lf 102266795671606) (lf 117110136283283)) (node (lf 12148121765) (lf 990912328639266970) (lf 12148121765) (lf 12148121765)) (node (lf 1499191) (lf 139104127639757) (lf 1499191) (lf 1499191)) (node (lf 140200551866527) (lf 17249059068) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 2214780949) (lf 14430134467) (lf 119861129461846) (lf 2214780949)) (node (lf 129205167055019) (lf 1826911) (lf 129205167055019) (lf 129205167055019)) (node (lf 466997) (lf 1144045712696787118) (lf 466997) (lf 466997)) (node (lf 14161633475) (lf 3408183) (lf 14161633475) (lf 14161633475))) (node (node (lf 10537361557) (lf 12617969311018801217558) (lf 10537361557) (lf 10537361557)) (node (lf 12819226795) (lf 1859683) (lf 12819226795) (lf 12819226795)) (node (lf 855787295844221082) (lf 8389615675) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 118761216065732) (lf 3424599) (lf 118761216065732) (lf 118761216065732))))) (node (node (node (node (lf 1597603) (lf 1663051) (lf 3342687) (lf 1597603)) (node (lf 12684861589) (lf 999917878962176198) (lf 12684861589) (lf 12684861589)) (node (lf 401455) (lf 15772442819) (lf 401455) (lf 401455)) (node (lf 4094124085) (lf 8255266875) (lf 4094124085) (lf 4094124085))) (node (node (lf 14161191059) (lf 14027432139) (lf 3473789) (lf 14161191059)) (node (lf 1319068) (lf 104576584825608357357895706) (lf 1319068) (lf 1319068)) (node (lf 12550824083) (lf 129207851638955) (lf 12550824083) (lf 12550824083)) (node (lf 1564735) (lf 1720444884832075838) (lf 1564735) (lf 1564735))) (node (node (lf 116560313417877) (lf 184723389923404) (lf 139650191573046) (lf 116560313417877)) (node (lf 1499303) (lf 139103053766869) (lf 1499303) (lf 1499303)) (node (lf 101717107957927) (lf 138554371571884) (lf 101717107957927) (lf 101717107957927)) (node (lf 1144019321196298398) (lf 3449251) (lf 1144019321196298398) (lf 1144019321196298398))) (node (node (lf 102814874558611) (lf 1744981) (lf 1917034) (lf 102814874558611)) (node (lf 12684992683) (lf 140202699612375) (lf 12684992683) (lf 12684992683)) (node (lf 94905178124558541550665754) (lf 1859795) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 117111747289283) (lf 3391803) (lf 117111747289283) (lf 117111747289283)))) (node (node (node (lf 1679517) (lf 120410416455883) (lf 3457393) (lf 1679517)) (node (lf 4228128799) (lf 1777753) (lf 4228128799) (lf 4228128799)) (node (lf 3959857203) (lf 15168225446) (lf 3959857203) (lf 3959857203)) (node (lf 8389107765) (lf 1711436586065690684) (lf 8389107765) (lf 8389107765))) (node (node (lf 12013756563) (lf 14027432133) (lf 3408255) (lf 12013756563)) (node (lf 11476983971) (lf 121510733439131) (lf 11476983971) (lf 11476983971)) (node (lf 103916265447589) (lf 1062978719843958954) (lf 103916265447589) (lf 103916265447589)) (node (lf 69823216705591) (lf 141304358756543) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 47832446984211) (lf 6107603027) (lf 1523770) (lf 47832446984211)) (node (lf 12416508041) (lf 139103053717709) (lf 12416508041) (lf 12416508041)) (node (lf 828762948696850582) (lf 17114718443) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1441185969646010400) (lf 3244303) (lf 1441185969646010400) (lf 1441185969646010400))) (node (node (lf 120407194820755) (lf 990910679573217476) (lf 139653681234026) (lf 120407194820755)) (node (lf 15906349229) (lf 140202699579599) (lf 15906349229) (lf 15906349229)) (node (lf 103916399648923) (lf 17248755897) (lf 103916399648923) (lf 103916399648923)) (node (lf 1630403) (lf 3547567) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1433759) (lf 129207314784459) (lf 3424627) (lf 1433759)) (node (lf 10671579287) (lf 1777879) (lf 10671579287) (lf 10671579287)) (node (lf 12282405043) (lf 109412288176133265261609034) (lf 12282405043) (lf 12282405043)) (node (lf 139100906021037) (lf 141304224653533) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 5704687637) (lf 7449862223) (lf 102266661453876) (lf 5704687637)) (node (lf 8338730055520019054755) (lf 999920078253867210) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 828761849185206420) (lf 8389501035) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 105015911309471) (lf 140754602934462) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 117658348609682) (lf 14295916739) (lf 119860995244116) (lf 117658348609682)) (node (lf 129204227498147) (lf 1135028616763703452) (lf 129204227498147) (lf 129204227498147)) (node (lf 3825655861) (lf 140203773485231) (lf 3825655861) (lf 3825655861)) (node (lf 15235326147) (lf 3391797) (lf 15235326147) (lf 15235326147))) (node (node (lf 981871590655615122) (lf 1761367) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11879702699) (lf 1144036915530088606) (lf 11879702699) (lf 11879702699)) (node (lf 105015911211163) (lf 8523849851) (lf 105015911211163) (lf 105015911211163)) (node (lf 14430036163) (lf 3424597) (lf 14430036163) (lf 14430036163)))) (node (node (node (lf 1812111379) (lf 129207314768067) (lf 3375485) (lf 1812111379)) (node (lf 14966579351) (lf 52232909905947) (lf 14966579351) (lf 14966579351)) (node (lf 12550856883) (lf 130307900334251) (lf 12550856883) (lf 12550856883)) (node (lf 851282596235411612) (lf 140754468700348) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 117110136348821) (lf 16040714443) (lf 117659958689846) (lf 117110136348821)) (node (lf 1368103) (lf 999919527894007962) (lf 1368103) (lf 1368103)) (node (lf 11437260579666835947558) (lf 139104127639725) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 140200551833775) (lf 3219847) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1269787) (lf 14430134419) (lf 1753174) (lf 1269787)) (node (lf 129205167022243) (lf 69825364451415) (lf 129205167022243) (lf 129205167022243)) (node (lf 12416639157) (lf 1657385143260282928) (lf 12416639157) (lf 12416639157)) (node (lf 15235375299) (lf 3424567) (lf 15235375299) (lf 15235375299))) (node (node (lf 12684861595) (lf 12617996332616565440534) (lf 12684861595) (lf 12684861595)) (node (lf 16040452267) (lf 876643) (lf 16040452267) (lf 16040452267)) (node (lf 855787295844155546) (lf 8523833451) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 114362498449544) (lf 3490135) (lf 114362498449544) (lf 114362498449544))))))
set_option maxRecDepth 65536 in
private def p1801139 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3a09bc0bb026d 0x3041874473818e 0x75c0ea832888eb 0xf1e1e3842488ef) (w 0x7821e6c3cd0029 0xa1a23cc1ed0432 0x63c1c7447b83e6 0x11fe0d783a688fb)) (q (w 0x4a239c36908e5 0xe7a240c33f067a 0xeec1da44838776 0x121e1dd83b2890b) (w 0x221edc42d07b5 0xcba244c3070612 0x11a2245c307043e 0xefc1e5448d8902))) (q (q (w 0xd5400e400b8016 0xf2e23583bf86ae 0x1cc03684630702 0xcb418383090012) (w 0x85c009448f865e 0x11a423181970923 0xcaa249c3770702 0x741ab84958602)) (q (w 0x125e231838108d6 0xcaa24cc3bb076d 0x1b40048309069e 0x4c10a8211092e) (w 0x11ac247807f032e 0x118c1bd84690702 0x126e0358480892f 0xddc1c0846908c6)))) (q (q (q (w 0xd5411f846b091e 0x127604c8105003a 0x741c081bb08d5 0x127e10f821b08c6) (w 0x204235848308d1 0x118c03b838106f6 0x3b408080b68907 0x1ac10e8013003a)) (q (w 0x8b424f80090906 0x26424e832b0662 0xf2a24ec48902f6 0x1204198846906ee) (w 0x1c4035848b043e 0x128624c84688797 0xe041bd809b08d6 0x241e584630906))) (q (q (w 0x122424e812502ea 0x12761dd839c8797 0xdec23584690902 0x1cc03384630702) (w 0xdec24643cb8796 0xf2c03f8463092e 0x3bc1168012891b 0x123a24bc32b0662)) (q (w 0xddc24984690902 0x122424b83bf08d6 0x1fc246807100e6 0xdac15e43cb8796) (w 0x12040cc82cd0302 0x6642494489865e 0x22246c37708d2 0x124e092848f824e))))) (q (q (q (q (w 0x122410f848d0302 0xddc1c0846908c6 0x65c00944898796 0xdec23484a38332) (w 0x87c10a84a588c6 0x12a60cc8480894f 0xdec23182ed057d 0x129c19784a908d2)) (q (w 0xdac09281270012 0xf2c0de817f0306 0x60a255c48908d6 0x87400e81bb0926) (w 0x129c234837b08c6 0xcc419583cb0952 0x122423584ab077e 0x49c24f8008894f))) (q (q (w 0x129c0c0817f024a 0x11ac25583bf0662 0x1292244c3cb0912 0x6ec00e8211043a) (w 0x60c246846b037a 0xf2c24483690302 0x118c17582be8423 0xcb4254846906f6)) (q (w 0x6f40dd83bf003a 0xda40c0818306ce 0x127e10883cb0912 0xaf4252c2cb0025) (w 0x11a42318199032e 0x127c23583770702 0xd9c1b481810422 0x22108c3cb0912)))) (q (q (q (w 0x122613183cb84c2 0x4c24fc2cb057a 0xe0423484630332 0x5c406f80d906ee) (w 0xf241f944a78422 0xd9c1a783288957 0x12be180836c895b 0x12c61e283d70259)) (q (w 0x5b425484ad095d 0x12b6253846b0422 0x12ce17682eb0039 0xdec2318489057e) (w 0x129c23584ad08d2 0x84406e80df02e2 0x127c1668012894f 0x12cc235837708d2))) (q (q (w 0x5cc1b6449f857a 0x12b61948397076a 0xc7c1ce83af02f9 0xeac1ce44b586d2) (w 0x11ac24284b7863a 0xdec23484a70702 0x37c06e849f08c6 0xe7a25cc21101b2)) (q (w 0x12dc25684b9075e 0xdec2358469096a 0x36424f84630702 0x129c10880dd01be) (w 0xe8418f836c893f 0xc741dc44ad82e6 0x11aa256c4ad0742 0x12d62318381069e)))))) (q (q (q (q (q (w 0xca225bc49f057e 0xeca25cc4b70602 0x11a425684b9072e 0x118c1c0846b06f6) (w 0x844253849f057e 0x5e4257449f896e 0x12d224fc211093e 0x84406f849f0912)) (q (w 0xc40318482895b 0x12b41948481094e 0x118c1bd846906ce 0x84406f849f0912) (w 0x120e25583f88063 0xc2a255c04d0281 0x11ac1dd83b30482 0x741bd84690702))) (q (q (w 0x12b4018817d037a 0x1224231838108d6 0x129c24f836706d6 0xc610880dd01be) (w 0x2424fc0730571 0x11ac231821f0966 0x37406f837706f6 0xae2253c0310422)) (q (w 0x5f2256c17d0142 0x1cc09381bd0116 0x2400e8013094e 0x87c10e82170912) (w 0xddc1bd846b08c6 0x84406e80df01b2 0xc9424244a78062 0x84401884a708d2)))) (q (q (q (w 0x7411e8486896b 0xc9406e84b5037a 0x129c23482110062 0x49c16684ac864b) (w 0x2400e801300e6 0x87c10e82170912 0x3641c0848d08c6 0xc410880dd01be)) (q (w 0xdb2018c4a708d2 0xc94235421184b2 0xd413540318062 0x123601b8438864b) (w 0xeec253c3590765 0xde4234837f08d6 0x6f40dd801d0966 0xe14231837f08d6))) (q (q (w 0x127225ac03108ce 0x11ac25a817b01d2 0xb34009819706fe 0x11a41c284630596) (w 0x1276018846706f2 0x86415f81750931 0x11a41bf846b05d6 0x119c1c2846306f2)) (q (w 0x494004836b0062 0x11aa24cc49d024e 0x11a41bf849d8776 0x12d6018846706f2) (w 0x12de0de81bb0039 0xaac25cc0d502fd 0x12d41db44bb8966 0x65c24c84b70976))))) (q (q (q (q (w 0x118c16582cd0026 0x11ac1bc8469070a 0x1266018846706fe 0xdfc23583790941) (w 0xae2250c03108ce 0xe6a25ac36b02de 0x5ac1cf44bb845a 0xeb425b823f0576)) (q (w 0x11a41c284630942 0x119c1bf846b06f2 0x12ca24cc4990062 0xe14231849906b6) (w 0xc4233837f08d6 0x128611682bc8933 0x126425981bb0909 0xdfc235838508c6))) (q (q (w 0xc4233837908d2 0x12f424c8486897b 0xde4234837f08d6 0x72018c03108ce) (w 0x10b42054499820a 0x90c00e44bd883e 0x90c24c44bf86b6 0x94c14a82888933)) (q (w 0x12ee11584ba8513 0xa5c18783670515 0x57c0a744c183e6 0xa4c14544c3822e) (w 0x7cc18744c584a6 0x132620e8430898f 0x7cc26244cb87fa 0xf961e483e4898b)))) (q (q (q (w 0x10aa266c2e70519 0x58c1ba442b885a 0xfd621183f4899f 0xdc2268c3db07a9) (w 0xa541b844d3852e 0x135e211842089ab 0x1366172821d057d 0x136e08b815f0299)) (q (w 0xaf226ec19502f9 0xa641ba44df843e 0x138e08c817c89c3 0x8de1d48237074d) (w 0xf5a264c4c9074d 0x40400e43d78846 0x139e06384c289cb 0x129a274c1f30615))) (q (q (w 0x31c18644eb85de 0x13be1e383f689db 0x133a1e3c3c707b1 0x5841ba44f1851e) (w 0x13d608081c889e7 0xe3227bc0730305 0xda419544f98676 0x541e183d089f7)) (q (w 0x10b41fc43c3880e 0xff620e83fc87a3 0xea2203c4cb04f1 0x10ac20f44fd835a) (w 0x1406180830a89ff 0xd92281c1f10615 0x102c2098317053a 0xe4e1c9841f0792))))))) (q (q (q (q (q (q (w 0x7a2205c2cd0949 0xa5c22f44a58462 0x141e12a82b88a0b 0x6860d1800d0341) (w 0x68e0ea822903d1 0x4b226cc25b09b1 0x63c1c84509806e 0x143619c838c8a17)) (q (w 0x143e126803704d5 0x502288c187039d 0x7ac13e4513821a 0x4fc26483de8a2b) (w 0x4ca28bc1ad0993 0x6a40a04519830a 0xafa28ec04d0a37 0x32c187451f8446))) (q (q (w 0x148e0b183728a43 0xe92292c26300e9 0xf441ea45278696 0x9a6126826887a3) (w 0x9ea1e8c3d10259 0xfcc02683c907f2 0xfe6026827a8793 0x1052294c1850721)) (q (w 0xf82295c3fb0846 0xf7a1f0c3ff0812 0x4fc21883df883a 0xdd2296c1ad09fa) (w 0xdfc293452f852e 0xc8e19181828a4f 0x14c61c684ff0749 0xf161e284210719)))) (q (q (q (w 0x14ce1be818b0721 0xafa29ac16d065d 0xdac10f848b02f2 0x14039851e8a6f) (w 0x14361bc850c8a73 0x5229dc25308f5 0x1c1324015879e 0x6ac1d342658006)) (q (w 0x14f61298286879f 0xc32207c411081d 0x4a41b6453f8182 0x150601780748253) (w 0x147a2a1c37f074d 0xf8a28fc0050052 0xa4c29d43e387de 0x15161dd83708a77))) (q (q (w 0xffc20484330749 0x151e08f836c87ff 0xfda2a4c34f0765 0x14ac13c43f7883a) (w 0x754111427986ca 0xaec0ee82228a57 0xa54138454b8572 0x43421e454d84a6)) (q (w 0x10541b2454f821e 0x4440d4813e882b 0x154e05081c88aa3 0x15560078011033d) (w 0x4a068c0d10409 0x1482102c2d1059e 0x5c0e242cf860a 0x28414441c5838e))))) (q (q (q (q (w 0x341a241c7813a 0x32c0a94289801e 0x4440d7816682a7 0x1486063814a868b) (w 0xd061a080110685 0x60c0bd807f092d 0x115e12884568687 0x5ea2abc25b06d9)) (q (w 0x10841c7455981be 0x7cc28044218846 0x13ee27d817a8ab7 0xe3a2aec377071d) (w 0x3a4071455f866e 0x158e06c817a8ac3 0xf622b2c09b02f9 0xc8415e43d9883a))) (q (q (w 0x1036208840c8acf 0x87418083510651 0x15a600881a48823 0x14822b5c08b05b6) (w 0x2f4071456d823e 0x1454188456f8176 0x5140a080bf06c6 0x1456114852a828b)) (q (w 0x11d223ec37708f9 0xe0c23f4475860a 0x137608c84dc88ff 0x14e20a9c12102a5) (w 0x98c28f452b84c6 0xe4e1bc83928a3f 0xd92000c3c10001 0x105c1b243c18826)))) (q (q (q (w 0xd9620c83648827 0xfa2202c4090809 0x10b41e043e987de 0xf9e21183e68783) (w 0x10521f7c4230805 0x107420944038846 0x620d80008813 0x104e19480e90661)) (q (w 0x79c20ac329068e 0x474108441783aa 0x9cc044826e8423 0x106e181830a8833) (w 0x107612b830706d9 0xbce17b801905e5 0xbde184811b06d9 0xea2211c01705f5))) (q (q (w 0x6ac1d4442d835e 0x15c604f805a8a73 0x15ce07f8103016d 0x80a1a1c0df0685) (w 0x722bac2390482 0x15e6177857785e2 0x11ac23182df08bd 0x8cc118839a8af7)) (q (w 0x10ba25dc4bb03c2 0x41e9457d8806 0x160614c83708aff 0xe722c1c23d0a29) (w 0xe409645858902 0x161e02f82b88073 0x722c4c1f90039 0x96c2c4828d05ca)))))) (q (q (q (q (q (w 0x162e0d484468b13 0x3822c6c24d08c1 0xd2c23340e1815e 0x2e112800a8b1f) (w 0x102112c07d04e9 0xaf22c8c07d004a 0x7dc20d45938136 0x165e1f782a88b2b)) (q (w 0x12aa2ccc30906d9 0x164c15b459b835e 0x16762c8854c8b27 0x14e223dc29708f5) (w 0x9542bd45398706 0xf1c096459f84a6 0x168626b83dc878f 0x168e12a82c704e1))) (q (q (w 0xa4e129829304dd 0xe0c0d8834d074d 0xb8e1e182e28363 0x14220cfc0ef033d) (w 0xfa4214434d82ba 0xfa612782a48787 0x52a214c09700a9 0xc4227450982be)) (q (w 0x113a2d3c37d0b4b 0x15822d4c0310712 0x1586271818101fa 0x39e0be80e70305) (w 0x143a258c4b107b9 0x1ac15e45ab8522 0x16be119839a8b5b 0x4a1b2c3e306c9)))) (q (q (q (w 0xaf20cec19b033a 0xf0420f45b1847a 0xdc1e883f88b67 0x5fa1e8c24d0522) (w 0xf3a2dac0a10136 0x6b409f43cf8706 0x16e606e832a8b6f 0x16ee0d382dd0771)) (q (w 0x9d22dec3db0285 0x12c0a045bf84aa 0xf1c1c7404b8366 0x143c16f83c88283) (w 0x60a0d9c24f0522 0x8dc17143c981fe 0xd2c2a142e38752 0x55c0d485108697))) (q (q (w 0xe60c680388a1f 0x14b20e6c18f0399 0x60a288c38105be 0x72a2a1c0dd0376) (w 0x31418845c1820a 0x171614883f88b87 0x5161ef83fd0289 0xea2084c0f90211)) (q (w 0xca2047c08f0122 0xea2048c2b7048a 0x9ea2e3c38105be 0xed22e4c25105be) (w 0xd4c2dc45cb869e 0x63c1ca45b98602 0x17360b18134872b 0xe922e7c08100ed))))) (q (q (q (q (w 0x5fa2e8c38105be 0x4fa2e9c08b0102 0x141a09fc10d02ae 0xf322d8c2550b62) (w 0xe9c11b808f01e6 0x131404f8054811f 0x31418640f38a76 0x8d40458012846f)) (q (w 0x10162028432879b 0x10ce0c881930025 0xcba2eac1190266 0xcd418b45d781be) (w 0x65408c817a8bb3 0x17760b083728bb7 0xae016802b06d9 0xb6128857d0b8d))) (q (q (w 0xaf22b8c5710065 0x63c09645df80e6 0x178e03981808bc3 0x12aa2f2c21f056d) (w 0x6241c745e7835a 0x98c24f45e986fa 0x17ae130836c893f 0x14221e2c3c507f5)) (q (w 0xdbc0a64509822e 0xdbe0028040829b 0x13322f6c10d0285 0x6541d044cd84b6) (w 0x17c60c5838e8bdf 0x5061be818b0281 0x52a020c0030081 0x720c5c11f0372)))) (q (q (q (w 0xa421445038a06 0x38607d80e08853 0xd122ebc3090bad 0xe0c21643458706) (w 0x17c61be85f0885b 0x105a2ecc2ff0bb1 0x5641e841d783ae 0xb4c00782d687a3)) (q (w 0xb5e03e801285a7 0x179a1e8c10d07a1 0x40c00e441782b6 0x17ce04e84988bcf) (w 0x692255c4b10955 0x8c416d44b1810e 0x68c15f82b70102 0x116416184628347))) (q (q (w 0x17d601480748587 0x1d22fbc00d05b5 0x17e615f82b70102 0x88a28dc1570a35) (w 0x44421a45fb8456 0x13fc2f445fd886e 0xddc29844ff879e 0x1bc0a980088a63)) (q (w 0x17fe04e803282a7 0xc2a300c06b0301 0x25c2fa46038476 0x18161ad83b88beb) (w 0x17d22b2c0a10ac9 0x17cc18646078102 0xaea2f9c14f061e 0x5ac009840b042e)))))))) (q (q (q (q (q (q (q (w 0xcaa0b5c199032e 0x8d413a46098902 0x4e2305c3670466 0x4e60ce839d01da) (w 0x67616482c50025 0x3d608380f506bd 0x173a083c1f10621 0xb260c0817b0132)) (q (w 0xed21afc1970409 0x2ec09945cf86b6 0x183e0df86048c1b 0xe161c383850899) (w 0x158a226c29909e5 0xa5429e4563832e 0x23c03d800a8a7b 0x73c23e850b01ca))) (q (q (w 0xfb42128431039a 0x1242005c18f06ee 0x141c03dc2b700d6 0x1ec15c408f84aa) (w 0x21c119801280f7 0x53a072c54d0526 0x93413c414f818e 0x6e60dc83b8839b)) (q (w 0x73e06681bf0295 0xc1413cc3030011 0xfb604480428527 0x41a23ec1f70011) (w 0x7bc239410786b2 0x142e09080088923 0x14ea1e1c3c302cd 0x7cc18845798af2)))) (q (q (q (w 0x184e1a783b88c23 0x9542d885150579 0x179613085e48c2b 0x4a300c4330c01) (w 0xa4422c41998332 0xde4237461788be 0xc141b6461986ee 0x18760b181328c37)) (q (w 0x11b2306c1630c19 0x112230fc37706fe 0x1d2310c44b049a 0x6fc00e462380fa) (w 0x26415d46258382 0x187c23846278142 0xcd423644718c32 0x36c05b43358676))) (q (q (w 0x186619d838e88db 0x11ba30fc0250c45 0x1142237c453070e 0x11be237838306fe) (w 0xa32311c01b0385 0x98c2ef44298852 0x2413182b88bbf 0x26403a46298132)) (q (w 0x114203ac2bf0102 0x143421d462b8a1a 0x87c03a443b8a66 0x2203ac261000a) (w 0x124c1b64533824a 0x18be06c832e8c5b 0x3c607e80f901e1 0x17f207cc09b0c3d))))) (q (q (q (q (w 0x3e415e454f8a9e 0x35c19740f9856e 0x8c00440d78612 0x6b421e45fd8516) (w 0x18ce2f884388c63 0x17c231ac0bd0265 0x48c28545f18676 0x18de03780088a17)) (q (w 0x18e619480ff065d 0x15ce1b585730911 0x116a048c21d0121 0x162c229458d8b1a) (w 0x18ee01480088b17 0x15022dec5bd07e5 0x15061b582bd0b26 0x185428a80190c3d))) (q (q (w 0x108a07cc25501f2 0x11b400e44238036 0xc1405d846d8182 0x37c0c145158232) (w 0x157e0c7855e8c3f 0x11b6092830508d9 0x187a31ec0710305 0x5c4197461f824a)) (q (w 0x1566092855882e3 0x7231fc179065d 0x9842c980910c72 0x149c27e84448123) (w 0x149e08c836c888b 0x12e231cc24506b9 0x3ec18944b9832e 0xabc073464181fe)))) (q (q (q (w 0x6ac2c5464386d6 0x7403882be8c8b 0x3ac0d2464784c2 0x60407e80e281d7) (w 0x442fb44e389c6 0x192610c801c8bef 0x60a325c0e70339 0x11e4004464d86d6)) (q (w 0x22c11582da88f3 0x39c0be82bf033a 0x4a327c073093e 0xae415b806b0426) (w 0x49c2f1465184c2 0x6dc0da801c8bc7 0x5d410c82be836b 0x194e11185de8433))) (q (q (w 0x16fa32ac19d0a0d 0x102c03d45bf807a 0x195e06c801280f7 0x195a2d2c3830b49) (w 0x195e0be817b00d6 0x66632b85630331 0x193a047c19d011d 0x4941a14657824e)) (q (w 0x37400e43438612 0x193c26c818305d2 0xba612d8073024e 0x136608c86010025) (w 0x49c32785ff0039 0xc1c10f84128bff 0x2f408c81328c03 0x43c21c41338322)))))) (q (q (q (q (q (w 0x954137464f889e 0x196e093836c8cb3 0x149615b85250575 0x60207ec0fd02f9) (w 0x37c05b465d824a 0x104e209808e816f 0x1366035856709b1 0x222b3c2170945)) (q (w 0x3642f1465f80e6 0x19642c886148cc3 0x12a41cf466384e2 0x199e17686288ccb) (w 0x246183821f0121 0x19a60dd83430011 0x104a325c2ab0c95 0x8ac15f4413843a))) (q (q (w 0x195e13186568cd7 0x1492336c1bd0012 0x1052337c00f046a 0x10ec3154415843a) (w 0xafc11582b88877 0x188a28fc0290a3e 0x8fc11146238032 0x17a40d483c28c57)) (q (w 0xf0e088837d0312 0x102c156833f01ad 0xadc30382be81af 0x181e11a8346855b) (w 0x42c1b183250269 0x9403e8042864b 0x19c61de837286c7 0x1476088815b0a39)))) (q (q (q (w 0x110a339c6230771 0x564255447f88fe 0x3bc1e644ab806e 0x15ce1b38572879b) (w 0x191232cc2c70cb1 0x3bc072464582ca 0x183608d860c81cb 0x19a203ac0750bc9)) (q (w 0x3342c4466986ae 0x146e086851a819b 0x18a2087c10f0281 0x9b407c41418142) (w 0x11e6244847881f3 0x4e22b0c1190ac1 0x46427141398022 0x157e1bc855e89c7))) (q (q (w 0x4a2c4c0730bfd 0xf3407244d989b2 0x12ae08684aa81cb 0xe32016c3810059) (w 0x15a1c6c5ab09de 0x30c0a8814b0246 0x17740b083af003a 0x100c294832480af)) (q (w 0x1472061c3f509ae 0x22091c3f907c2 0x38a0a5c21f01be 0x16240a58223000e) (w 0x17dc16d81810112 0xae415f822b0ad6 0x17aa0a5c01700e2 0x12c40194151860e))))) (q (q (q (q (w 0xc96093856501ce 0x16ca1f0c5f70c0d 0x87c19843f5821a 0x37433483070807) (w 0x87c323435786ae 0x49c03985428963 0x6f41db435786ae 0x1ac0c144ef85da)) (q (w 0x150e07380e28a53 0x19b22b2c2b102fd 0x181c25045b385da 0xcf426c44a1868e) (w 0x2226cc40b0bde 0x13660ca84d90cc2 0x17ae1d2837708d1 0x22ffc3bd0a45))) (q (q (w 0xf1c1c84115822a 0x15962b2862e8c53 0x692250c0ef0941 0x4941b641a581de) (w 0x11e04380468cc3 0xae2289c1570a25 0x5fa2fdc2bf0bf6 0x157c21c466981c6)) (q (w 0xd32336c46908ce 0x113c22c8439030e 0x8041178248869b 0x4942cc42038406) (w 0x3f607e8180845f 0x1666007800d068d 0x12c233ac0190295 0x2233bc0170032)))) (q (q (q (w 0x19dc03886570c3e 0x4340ab86288cf3 0x35432880088c53 0xae206ac49f01b6) (w 0x3aa326c0d50c9a 0x49c27b45298a52 0x194612685c489ef 0x14ca2bec10d0af9)) (q (w 0xc3a299c0fd0bc6 0x180a121c30d0486 0x179c1854603847e 0x76403885e7861e) (w 0x14de24085368cf7 0xac418584b906b9 0x15b2158c40b03b2 0xcfc1d044b982c2))) (q (q (w 0x1ee1b6807b096a 0x85c1d081710575 0x1ec1b58199067a 0xae433d849280f7) (w 0x34a0b8c36d056e 0x12aa069c37503f6 0x117c21c8443035a 0x6140ccc45908d6)) (q (w 0x5c06a851502f6 0x24060830d06ba 0x1ec0b8836b04c2 0x159203dc4b9093e) (w 0x102c166848101b2 0x191a0b8c2cb0946 0x7bc158830f018a 0x190c1b681710926))))))) (q (q (q (q (q (q (w 0x2203dc07b0816 0x14ac00441fb893e 0xc1418081fb0596 0x1ee03d82b18606) (w 0x324057863d0039 0x163c23540c9861a 0xd0c1a9801c896b 0x195c33c85e50012)) (q (w 0xc2c081835c8a2b 0x4bc0754103861e 0x193406a806b02f6 0xdb4064835d0ae6) (w 0x40c0f784930012 0x195c1de851506e6 0x16e400e40d580f6 0xf241ae40eb8cf2))) (q (q (w 0x241b680c9055e 0x3ac08181ef0926 0x1ec32b80d507c2 0x4be182800881ab) (w 0x1ec32b829301a9 0x3560ec810280f7 0xabe07d80ff0619 0x641308649056d)) (q (w 0x11d400443c98036 0x7c424f83c90a2b 0x56c28b43c980f6 0xdfe233837f0886) (w 0x9a40ad804d0b79 0xdfc22d8461088e 0x49c23c861703c6 0x12e423a836d0216)))) (q (q (q (w 0x2fc0f8840b0c86 0x140c1a883490486 0xb0403d801b0032 0x68c23c41e38792) (w 0x78c32b84750912 0x102a03dc07b03e2 0x1cc32b849f01ce 0xda418183050012)) (q (w 0x11f4214407b80f6 0x78e1b68547024a 0x78a134c47d0205 0x96c24f82b90526) (w 0x14ac092826883c7 0x9a616581710aae 0x9a4180852b0525 0xa5c14342698596))) (q (q (w 0x78c12d826903f2 0x1904071426980f6 0x78411582db0ba6 0xb2e2fb800908fa) (w 0x78c1f080eb0cc2 0x9a432b82930346 0x152075c07b04b6 0x104414682cb059e)) (q (w 0xa4c075801903f2 0x9a432b83e10346 0x15603d825b03c6 0x1ee181830503f5) (w 0x22075c1250c35 0xae403885e703b2 0x29c05141a3856e 0x7e628481e380b2))))) (q (q (q (q (w 0xb3415f853701a9 0x9841b681a302ea 0x98c32d40d58012 0x60206ac0d50347) (w 0x35c06f83a10936 0x35206bc12502d6 0xd720b5c0550182 0x5ac1864269820a)) (q (w 0x49430d80d704d2 0x356158805501aa 0x22409380fd0b11 0x8ac10f82db0012) (w 0x149c15c82bf0ad6 0x139424c830c81af 0x98c06b416b8bce 0x35e03886770012))) (q (q (w 0x19d415f81d90925 0x40c24480710a4e 0x35402a816b01ae 0x52e293814a81af) (w 0x96c10b84330331 0xf341974199830a 0x37c0c081990c4e 0x5ac03881b5024a)) (q (w 0x664134853e8333 0x49406a816b0296 0x14aa06ac05501ae 0x1ec03980d78cd6) (w 0x3541b383010526 0xdb410c800880f7 0x15403d84890346 0x72c065824281ab)))) (q (q (q (w 0x35403d801b0032 0x31c18840d580aa 0x6402a814b8396 0xafc11d823f0036) (w 0xc14181800900e6 0x15603d80d506ce 0xb6c071808b0bc5 0x4fc21c407b8bee)) (q (w 0x3c2b440d58886 0x8662b5854b0333 0x35e03980d7093d 0x2b4186826902f5) (w 0xc2a055c1250156 0x2b602a8241048a 0x124c146c5430305 0x1c405081ef0563))) (q (q (w 0xb2e0568055003a 0xabc0b584f708f9 0x40c16580170846 0x11aa081c0ad00aa) (w 0xabe20f842b0bd6 0xabc27c837708d5 0x87c2c982c108d2 0x28419242af85ba)) (q (w 0xd2415742cb813e 0x87c2c983e10652 0x15403882cb0012 0x11f2157c1030a4e) (w 0xbec2f3816b05d2 0x2b402a8103055e 0xbec23e85e6855f 0x87c25085328597)))))) (q (q (q (q (q (w 0xd4c06e8331056a 0x14a405542b58b72 0x7423680db056a 0x322055c12502d6) (w 0xad6050861f06ba 0x494055801700e2 0x2b402a8527055e 0x60a157c4890157)) (q (w 0x36e00e80db02d6 0x2bc166c35d0619 0x5c05081830c3e 0xdac15982af01b6) (w 0x2ae05680550156 0xabe0d182cb00a9 0x24081817109bd 0x15415780710142))) (q (q (w 0xf2c05581a3015a 0x5c15a40ab8346 0x49430d82b301b6 0x2ae02a80ad0156) (w 0x22056c0170561 0x36e31c80ff09ee 0xc4400480fb09ed 0xc4206dc0db003a)) (q (w 0x36e06d84e504d2 0x24039814b0519 0x15406d801b048a 0xc04182830306d2) (w 0x4c402340db8156 0xa0407e803306ea 0x7417d8073050a 0x15406d82410012)))) (q (q (q (w 0xc14181836906ce 0xf7c28940478156 0x6642b5865281b7 0x1c405080ac81ff) (w 0xc0c1828301008e 0xc2a023c0550156 0x7202ac35903ea 0x2402a816b0c0a)) (q (w 0x90a055c04704f2 0x74081c3050182 0x6ec30240ab8156 0x83c243807a8263) (w 0x7415f8359043a 0xc1318073093e 0x4c405580470262 0x7bc20d407b808e))) (q (q (w 0x74055c35b0012 0x52e023807b05d6 0x7425b835b0191 0x34a064c305024a) (w 0x3ec07f831102c6 0x173c27b83bb01ee 0x3f41ad81bb06ae 0x140938073003a)) (q (w 0x1ec17580c90296 0x17dc334407b808e 0x98408c82b90432 0x5c00c85b3051a) (w 0x32603881bd05da 0x864057819303f1 0x186c0be818304b6 0xeec32b80c9024a))))) (q (q (q (q (w 0x6f403884ef0c26 0x11c03d801905da 0x18842e2843c80f7 0x179a057c44b0892) (w 0x1482064c60303b2 0x3de06381610be6 0x8da07dc3510829 0x63c09540ff86a6)) (q (w 0x1c0ef81288257 0x26415f85fb000a 0x4ca094c1c30762 0xe5421b413382c6) (w 0x178421c414b8bd2 0x52c2a7842507b2 0xf6409584388297 0x133a095c54f084a))) (q (q (w 0x168428e41718532 0x117c221844f0cda 0x62421083dc8333 0x110c22785a70a3a) (w 0xf1c1ca41a388be 0xafc183865e83bf 0xbac1aa821d0826 0x63c31441f584aa)) (q (w 0x486090861a83f3 0x77e086818f03bd 0x106a107c3590ce5 0x17ec15f821983b2) (w 0x10e2121c3b90132 0x12c20efc44303be 0x49c0fa80090966 0x954257822f06ae)))) (q (q (q (w 0x17ec00785f483eb 0x9ba134c2ad0446 0x49c039864b0c2a 0xbb41d7801d0156) (w 0x3ac14c837105d6 0x7f2055c1f504aa 0xb14004824903de 0x22093c25504de)) (q (w 0x35c093c12703ca 0x9b401940d784aa 0x33c039805b0402 0x106c1b481fb0012) (w 0x7c408385030372 0x4c406b801906b2 0x95407581f50156 0x11a202dc29909c2))) (q (q (w 0xd40b181610296 0x95413782730582 0x72039c1550532 0xda42b840ab846e) (w 0x9c4155844d0156 0x138419a807301f2 0xc32055c29904aa 0x24182861b0162)) (q (w 0xeac03981e50156 0x16c27082eb05da 0xa641b883bb066a 0x46c0cc40ab84aa) (w 0x954093861b0242 0x2e409540b18532 0x68423480f10876 0x183c30281710682))))))))) (q (q (q (q (q (q (q (q (w 0x674058806f003a 0x3e42fd82710582 0x13840aa807303ca 0xdc41dd833500b6) (w 0x1be05582550532 0x83c08381490771 0x1384055806f06b2 0xcec0d1406f80b6)) (q (w 0x12bc186814708d2 0x16c0378301069e 0xdc41dd825509c2 0xb9c29d405b8532) (w 0xc0c02a405b80b6 0x1be319844e80ab 0x90a039c5510885 0xa240cf40ab8032))) (q (q (w 0xcfc0cb83a08163 0x15541d040b9858e 0xc5c25e861881af 0x7642fd40eb86f2) (w 0x41a078c2bf0476 0xc040b54121818e 0x49e00b801b0c26 0x2c61cf80b10735)) (q (w 0x73a039c073089d 0x117a08bc15f022e 0xbf42e181eb039a 0xd6c062830d0a9e) (w 0xe1c30b82dd00ae 0x15e2338459089e 0x31619a81a308d1 0x15c08b85230776)))) (q (q (q (w 0x1ec17382eb05da 0xc0407f405780b6 0xbb400e8057022f 0x7642fc405785d6) (w 0x14181831304c2 0x113c0d484428257 0x119c19c83c2828f 0x52e22784690886)) (q (w 0x121c0df85fb00be 0x40400b807b0256 0x16c1ad80570c0a 0xd9c186412b8036) (w 0x49c095419986b6 0x15c30281010332 0x49e12d847a8203 0x2ac1b3853f0911))) (q (q (w 0x184c0e0801c8157 0x26407884cc8257 0x17ea0ccc25b013a 0xbfc1b2419f80e2) (w 0x119c08883870a3a 0x113c0d0c45f0886 0x70404c80f10496 0x121c1a784bf0332)) (q (w 0x1ec02b83bb076e 0x40400e40f180b6 0x66602b83bb094e 0x1ec08085230251) (w 0x16c243834f094e 0xeec1db81990382 0x98c28a412980ae 0x3c6078812904c2))))) (q (q (q (q (w 0xee4094c3590039 0x720ccc10100ae 0x4040e181218242 0x6660cc805b00f6) (w 0x2ae0cc80570155 0x16c078807b0189 0x6a6248850a8347 0x17ea0dcc30301ed)) (q (w 0x6a40dc826902a6 0x1ec02b81a30032 0x2ac1d6819900b6 0x3c042854a82a7) (w 0x6402c81e30146 0xeb402b814b00be 0x54c0cc82630156 0x3dc02d807b01e2))) (q (q (w 0x2ae0a9836706d6 0x2ac1db81c10189 0x3c402d807b00ae 0x2ae02b81270332) (w 0x874208866f01f5 0xc04309812b0382 0xf84070832a818b 0x30433340fb8bee)) (q (w 0x1d4180830d01f6 0xd3c07880c50386 0x40402b80ab0c26 0x2a02bc05b00f6) (w 0x5740d6841707be 0xfc07680128017 0x16e08c81350baa 0x1d6127824d08b9)))) (q (q (q (w 0x2ae17a805705f5 0x3161b4836b03c1 0x88a076c09f0155 0xc0407b40f18c06) (w 0x406161846881f7 0x15d412280cf0c21 0x8c02985a305f2 0x8e07984c50a76)) (q (w 0x10e422181ad0a25 0xdd40b0802280a7 0x8e14a84d50776 0x8c079c3bd09a9) (w 0x6b406d8430824f 0x1d422b40db89fa 0x52e0d684408257 0x54e2c586450c61))) (q (q (w 0x1d6095807508a9 0x6040bd80990b81 0x666199855c8257 0x68e2c6805700e9) (w 0x117c0dcc24d08b1 0xa0c11e80ec8387 0x7360a782b9057a 0x73e221851d089d)) (q (w 0x48a0f0c00d05b1 0x118422d84530522 0x8c42a641e3888e 0x43400541f184e6) (w 0x172416f83fe8017 0x7ee24083a083eb 0x5c04c80e30bb5 0xfc19e856100ee)))))) (q (q (q (q (q (w 0x18d409a805b007a 0x4640ca81630c1a 0x22604485cc80b7 0x46416480e90026) (w 0x6541ce839f046a 0x1584012813883fb 0xc04485850026 0xe741cf82350232)) (q (w 0xb1c0234139832a 0x4e40fe80570403 0x173209cc195073e 0x812044c0890086) (w 0x4640ca80890266 0x9c411982d68113 0xa6432c41fd84de 0x8cc32c805a841f))) (q (q (w 0x4c01f85cc80b7 0x4640ca829900b6 0xfe09980890bde 0x241b681db0835) (w 0x60418f831d01be 0x4d402183630512 0x2242f7803f02c6 0x110a01fc119032a)) (q (w 0x9ec1fc804909ce 0x118c2e3843107fa 0x173202dc61700ea 0x15ec02d8119007a) (w 0x137401285cc80b7 0x22601f8119032a 0x177c2df84d90b05 0x11c12a8201093e)))) (q (q (q (w 0x1400181390776 0x16c2354133807e 0xfc0ca8089034e 0x117c09c83bb0266) (w 0x4640ca85cc80b7 0x3a416a85ee8113 0xc0427140e98022 0xd8c01d818101d2)) (q (w 0xc0ca80230112 0xfc12f836d0266 0x72a01dc05b0232 0x8cc137403f8036) (w 0xed412283b680b7 0x70409040898c46 0x101c2e340e9837e 0x132c2e4412185be))) (q (q (w 0x2fc26441358b8e 0x13a40f98349061e 0x7cc2e1801c8273 0xaf20cac2ef05e2) (w 0x944090406580ca 0x46c08e80088243 0x110c216844e8237 0x76e06f865c8383)) (q (w 0xbf41a480bf0619 0xf6c1e083a7027e 0x4fe08681ad0856 0xedc08281bd0251) (w 0x173c2bb41058766 0x13ac25b84eb076e 0x10e40d9845e8253 0x6ce03d846b08c6))))) (q (q (q (q (w 0x117c2d584830b89 0x284281421d8872 0x152408b83010b96 0x12940ff4117869e) (w 0x90411c8055019e 0x6ec00e8107094e 0xa241ce41bb837a 0xdac25d82d50946)) (q (w 0x2b4146830303de 0x99430d423185a6 0x2ac04d8231024a 0xed41db85cf06b2) (w 0x134c0d981170376 0xb4c01d82c106e6 0x110a08bc45900f6 0x110a08bc1170bba))) (q (q (w 0x7442bf41b3843a 0xfbc1f482a300c2 0x2a41ea842f0072 0xb427e8051009e) (w 0x55c288813f035a 0x117c23580db021a 0x15ec23185a90886 0x5ec04c81ca805b)) (q (w 0x3ec25a40398302 0x16ac1f9842b0ba2 0x118c22f802d023e 0x11ac21c845902ca) (w 0xeec01d82c100ea 0xb603d82d3022e 0x12d2027c1610a5d 0x6b41d383490ab6)))) (q (q (q (w 0x9dc28284f30886 0xb423584630b52 0x1ec16981170776 0x2fc17e84c680a3) (w 0x110c08685b70812 0xf7c135828f09e6 0xdc028843107ee 0x16a4235824f02ba)) (q (w 0xeec160845908c6 0xb403d82d3022e 0x1ec169803b0872 0xde239814e805b) (w 0x14600c801b0391 0x6ee12f825d0011 0x8820e4c57d09f9 0x8761958331045a))) (q (q (w 0xfa118c1190301 0x584338403f8032 0x3f4059848e8467 0xe2423240b38a66) (w 0x2211bc38508a2 0xeec09440338066 0x90e24e84d28253 0x56c1a684d100e5)) (q (w 0x1ce2218439021a 0x5760ad815d0869 0x9161b5836701ed 0x38e0c080fd01c5) (w 0x198a11bc031046d 0xec03d824984aa 0x15c238846f0402 0x11bc03d8299046e))))))) (q (q (q (q (q (q (w 0x922100c23700ae 0x4ce14c82c70266 0x168a11bc04d01b5 0x83c09980f90532) (w 0x5c14980c881f3 0x32611f835d0c56 0x32410c812f01e1 0x3c602b822d0193)) (q (w 0x2408d8163026d 0x3c10985550086 0x11c07883a10192 0x1492021c0f900ae) (w 0x32602b80170846 0x122408180c10599 0x15042ab836d0192 0x10c07c8057008e))) (q (q (w 0x18e429f40f18526 0x96c13084230012 0xe8403f82bb057a 0x10c02b80f10512) (w 0x68c0f140438526 0x11c29180b081e3 0x35a058c0f900ae 0x2fc03940d7845a)) (q (w 0x3e402b80470622 0x88c11d8311018e 0x10c00280d70c56 0x1ce02b80f9008e) (w 0x111421881b90811 0x35e2a780f108be 0x130414b80cf0405 0x35c172852f03e6)))) (q (q (q (w 0x3e402b80470402 0x130206bc2fd05ba 0x53427940cd819a 0x15c06680c90aa6) (w 0xa4034836d01ae 0xaf42c982b7005e 0x3e402b804700e6 0xbe058804304c6)) (q (w 0x136c261814109e9 0x734267406980ae 0x11c0af80690052 0x98c002800300ae) (w 0x1a61a584668053 0xf9c22783450885 0x682039c069085e 0xae416e80af0386))) (q (q (w 0x98c034843107fa 0x54c23581630a5e 0xbc002811b0052 0x15c07c80470086) (w 0x1cc0c285cc815f 0x11ac057805f004a 0xbc08d802902a6 0x15c0238043000a)) (q (w 0xf5c1a6402981f2 0x11c0d58069085e 0x11c227805701f2 0x11aa017c05701f2) (w 0x3b428f404380ae 0x14840a7804f00a2 0x3dc0b082450526 0x10c017810b0a9e))))) (q (q (q (q (w 0xbe07c8057008e 0x187409d811d07d9 0xbc0cd80bd02c6 0xa607c80290816) (w 0x10ac25a847f089d 0xcd4234838f083e 0x624227402f88d6 0x134a017c02f08d2)) (q (w 0x8cc0174051877a 0x15c02380290402 0x11e02b83bc805f 0x1ce14c83710052) (w 0x2840b540af805e 0x3261c081c88163 0x3361cf82d10b09 0x3fc00e83510a05))) (q (q (w 0xb7c0d6843e81af 0x84420e800881db 0x110c091845e81e3 0xac02c40f7889e) (w 0x16604a808c8057 0x1da001c00300ed 0x140224077800a 0x960128008800b)) (q (w 0x22022c2590011 0x1b40044027804e 0x19e033800880db 0x112004c03d0011) (w 0x6ec2fe403d84ae 0x1b603680ac808b 0xd32056c1110b35 0x169409f40f98c9e)))) (q (q (q (w 0x40e01e836c81ff 0x22088c1a901f5 0x25c03b400985ee 0x25c001411b8c76) (w 0x164413940978236 0x476043817e8237 0x1061b780410089 0x11603d825506d9)) (q (w 0x72091c0710959 0x3f415c82bd047a 0x157c23340fd8246 0x1442c782428247) (w 0xd240ca847a825f 0xd9c274412f825e 0x121a097c349025e 0x90418841338482))) (q (q (w 0x2841b9801d0292 0x121c24283bb037e 0x9ec2dd8144826f 0x121c05884848277) (w 0x45c2d781e88163 0x8e4067808903fe 0x2ac120810700aa 0xeec14c80a106e6)) (q (w 0x12d42438545090a 0x1561a4812f08d2 0x15425a813708d1 0x2ac09840558692) (w 0x4ea00dc01b002e 0xbfc1fa408987fa 0x94423382010246 0x22421240cf88c6)))))) (q (q (q (q (q (w 0x5c416186170a1a 0x56c02680cf0872 0x118c12884670886 0x1482044c0570692) (w 0x33e07481610352 0x15409784b50112 0x5ea02ac12f08be 0x8fc1104089836a)) (q (w 0x76a074c32b065e 0x46407880df092e 0x41e04c800281e3 0xe941d380ed0295) (w 0xaf42b380fc81db 0x3a208bc4890cbe 0xca097c0070612 0x22c0438065043e))) (q (q (w 0x19941cd40658912 0x22c1af80cc8117 0x4c626b85f0819b 0x11a209bc21f0925) (w 0x2e421c84430016 0x1140478119023e 0xe8c16e857b00f6 0x110a005c30104ee)) (q (w 0x46408f8439046e 0x14a022c5a5008a 0xf7c026813509e2 0x4f40d684fd0862) (w 0x11602284630b4a 0x11205cc11f01f5 0x145a005c3010016 0xd241878159017e)))) (q (q (q (w 0x2c22f859503ee 0x124c08583010062 0xc2a005c1190872 0x11ac1a7803183de) (w 0x2e18084930016 0x11a4080848d03f1 0xa3c26785450872 0xd3c274404588b2)) (q (w 0x4cc05840fb8602 0x169c23440b18616 0x40406184588267 0xd8421c810302c6) (w 0x73c0a185ed0016 0x9f41fd840107c6 0x2fc05880570266 0x117c026830b03d6))) (q (q (w 0x13b418680c101f6 0xf72061c34f0602 0x2c2f6844f0262 0x11426781030872) (w 0x13412880c3051e 0x15c099815b08be 0x2fc06080fb0162 0x110c1a78301061a)) (q (w 0x118c1a7830109da 0xd3c058846900ae 0x22401c400b8602 0x45200bc0170032) (w 0x25c14540398226 0x22618080d6808b 0x25e2eb822b025d 0xaf2058c25501f9))))) (q (q (q (q (w 0x4a061c4890cbe 0x39c10b861f00ca 0xdb2032c07102fa 0x2840c1806d016a) (w 0x1c400c8255033e 0x1942c940198926 0x954050809f0c96 0x10e2032c0190926)) (q (w 0x11a41bb844303f2 0x11ac1178033006a 0x6dc04e82c104aa 0x6406c80170322) (w 0x195402b849301ce 0x1c40328507058e 0x18bc07785b4802f 0xc1c2c9819d01b2))) (q (q (w 0x5c12a8677043e 0x125402a401780e6 0x13402940198692 0x78201ac45f0886) (w 0x16d417c40658022 0x1c61b3827080db 0x1ac2d681370161 0x1ae12a82c703f6)) (q (w 0x1ce16e81050af5 0x1ce039858100f5 0xdf40b3810b095d 0x17dc0708018813f) (w 0x161c04f401987c2 0x27e1d1857b05ba 0x27c24480cb039d 0xf7c0d581890032)))) (q (q (q (w 0x17a420f83e5084a 0xd24180830d0b02 0x117c227838b09fe 0x1cc1d1857b0676) (w 0x642a4846a8033 0x3aa00cc46705ba 0x62417f83c30542 0x129c3128443013f)) (q (w 0x113c19d82dd076e 0x6418a805500e6 0x13fa050c05708c6 0x154039844f0676) (w 0x2842358019062a 0x641c580468033 0xa6c17f83928033 0x119c00c805508c6))) (q (q (w 0x109c206810d0bb2 0x10e419b818f0246 0x119c02a846306f6 0x15ec06784430016) (w 0x46428c40478032 0x27c17f844f01d6 0x154231838b066a 0x33c221800b08ce)) (q (w 0x11c0b180190af6 0x940de807680e7 0x1734071817b00fa 0x6c08c81850ade) (w 0x27c17f844f01d6 0x1cc05d80bd066a 0x119c02a84630716 0x15ec06784430016)))))))) (q (q (q (q (q (q (q (w 0x3d200dc0470032 0xe41f88015048e 0x82c22f82e10782 0x107c106829d0412) (w 0xc6420780cf0886 0xa6c2868427081a 0xdec17f80550036 0x2c233833908c6)) (q (w 0x170a00ac0190af6 0x7cc29e85790756 0x6e01f821c8033 0x152017c111005d) (w 0xb8a01cc3490a02 0x2b40d7804b0362 0xff4328404782b2 0xbc0e084430862))) (q (q (w 0x99c03d845f002a 0x15c028805708d6 0x12340ef402f8716 0x14bc0aa80cf02c6) (w 0x12e19d838b00a2 0x5426784f30365 0x93c13382c30096 0x1942025c02f08c6)) (q (w 0x14600a85a7078a 0x110c1c580cf0bfd 0x12c14b850500a2 0xcec133802f0586) (w 0x1441c6843880a3 0xbc161804b0a0a 0xbe19d85a704ce 0x7e00f807900c1)))) (q (q (q (w 0x692025c2070bad 0xe6404840518b32 0x45a035c2c700d6 0x334163806b0926) (w 0x1ce09280b680d7 0x187c04d807f0005 0x36410240038ab2 0x1de066839709f6)) (q (w 0x9d203cc18d0259 0x7d422f409186de 0x185c0b0814f0092 0x118c1338381009e) (w 0x4d422a8055023e 0x62c0d3804908d6 0x31c25c814f051e 0x47c05c804f09e6))) (q (q (w 0x13e0b0807b08c6 0xc1c18f80670301 0xe3c0c784388137 0x1ce1848072813f) (w 0x52027c44d009d 0x107c21583a901e6 0x180405981850722 0x11a41bb82c1033a)) (q (w 0x11ac12a822f00d6 0x3cc05540a180ae 0x8bc035801700ae 0x1704050850704aa) (w 0x69c027803f0396 0x9d2035c01700ae 0x8c4219822b0452 0xefc2e040a1864e))))) (q (q (q (q (w 0xcb430584328157 0x5a42e640ad8462 0x27405080ab015a 0x8bc29380090066) (w 0x2608c841d009e 0x1572019c19908d1 0xe9c21784d70676 0xd2405581bd08d6)) (q (w 0x76c0c2819301e2 0x13c0048367007a 0xec234837b034e 0x7c2004c06b08c6) (w 0xeec066409d852a 0x2b6180862c8143 0xf7c01a40b1807a 0x2d61d480b38862))) (q (q (w 0x11ac234837b002a 0x69c10d84b7009e 0x2c4004806b08c6 0x10bc26b809e816f) (w 0xccc0de846b01da 0xcc419783490156 0x13c234837b016e 0xc1c004806b08c6)) (q (w 0x2de058841d02e6 0x11ac02783810169 0x2dc050857b0142 0x240358463034e) (w 0x10640208272816b 0x2ac19881d503b2 0x5cc05a8295038e 0xf4058841d060e)))) (q (q (q (w 0x142020c009009e 0x1040ed84a90012 0x1cc14c80d08013 0x42423a80c101a6) (w 0x175c0088229044e 0x10406f8009025e 0x2842cc400980d6 0x13c055821d007e)) (q (w 0x41c00780e90132 0x9540ba841d0612 0x1060048177045e 0x104028c3010205) (w 0x1c2004c00902ea 0xda42b182d90532 0x9d2020c0090026 0x18b430481d705b2))) (q (q (w 0x241a1803d0082 0xf414c82708083 0x102035c0090686 0x106004806b0ba6) (w 0x10411a822b0659 0x164408e404180d6 0x2408c849306de 0x940c1406b8082)) (q (w 0x1040358071883a 0x60a020c0090686 0x124a035c41d0cbe 0x10403583690806) (w 0x542020c0090686 0x8f42d880c302f2 0x5c047819d003a 0x14200bc0dd01b2)))))) (q (q (q (q (q (w 0x312028c0090686 0x124c0f6807383ca 0x23e020832100a2 0xc8402880730925) (w 0x36430340738082 0x3c1a340998082 0xf404c827506de 0x464004834301b2)) (q (w 0x124c03981d30082 0xac051400f80a2 0x120417982750106 0x74c007848500ee) (w 0x13c047801d00e6 0xd0c00b80dd007a 0x5b424983690012 0x3e020805102f2))) (q (q (w 0x85400982990831 0xf4007832908ee 0xda4004834301b2 0x3e02080510926) (w 0x11dc10a84190025 0x8d402d40738652 0x1de0f2841880b7 0xa54039805b0026)) (q (w 0x1441b48493001e 0xd0c01e804101b2 0x174c0fe400f8012 0xaac032400d801a) (w 0xa5412981d3050e 0x4c240859d0236 0x149c316817f001a 0xc6c02d831d01ca)))) (q (q (q (w 0x94c14a800f0012 0x122c0ec8044801b 0x5fc1b484930c5e 0xb62020c0d902f6) (w 0x44117816f00d6 0x34020819701b2 0x1160048253052a 0x39c249848b05b1)) (q (w 0x65c06c8011008a 0x94c14a800d0082 0x75431740118012 0x1c4020c3690926) (w 0x364008826f0a9a 0x94c11782950012 0x85431f4011801a 0x96012841d060e))) (q (q (w 0x11620e811906dd 0x94c0088013013a 0x124c191862c80a3 0x274012805100b7) (w 0x3c00480110026 0x360068253045e 0x46129829500ed 0x34008806700b5)) (q (w 0x3c0048253045e 0x3c03b805a801b 0x122a008c2990012 0x440224017802e) (w 0x96004800f00b6 0x4e0f380410025 0x94009829904e5 0x3c02d841d0022))))) (q (q (q (q (w 0x21c1b740118012 0x79c1a3401384ea 0x3bc1e684a90026 0x464008831d02fe) (w 0x3c004805b083a 0x9d403e836e8023 0x107408c801103ca 0xb6429880428027)) (q (w 0x120423482c1002a 0xccc00985d3046a 0x3400783490012 0x4e008841d02f2) (w 0xe0415384050749 0xb64050846b0af6 0x3400783490582 0x46402f809108c6))) (q (q (w 0x854103822f002e 0xc1c009832f03aa 0x5e008841d02f2 0x75400b85d30449) (w 0xc1c0bc8013065e 0x2b40088009083a 0x3c1a783bc8023 0xcc02582a88027)) (q (w 0x17ac21784d707de 0xd2400983b708d6 0x614001824b001e 0xf430f855900be) (w 0x954231837b0012 0x3423480150022 0x81c2cb842e8007 0x167c2eb838101da)))) (q (q (q (w 0xc050848108d6 0x156430f807f00be 0x92c12a8463007a 0x3c1a4800d0022) (w 0x4e2001c04f0012 0x10e408681ad02ae 0xe6c1dd846b0702 0x118c0278443012e)) (q (w 0x99406f83090076 0x26001807b045e 0x22c1dd80ab0035 0x15640ed808100c6) (w 0x37c00484a90902 0x1ec02780070612 0x1404640078006 0x12004c0a5000b))) (q (q (w 0x5d40048005812a 0xfbc21784fc8013 0x10a403a857b0552 0xdb4004817f00be) (w 0xcc410381dd03b2 0x12a401d821d00da 0x13c22183970902 0x118c1dd846b0702)) (q (w 0x162004c00300f6 0x124c316817d004e 0x37400e80630062 0x120425480070012) (w 0xda404d4009872e 0xc4033817c801b 0xeec0278009007e 0x1c2548481001a))))))) (q (q (q (q (q (w 0x2418e812a8013 0x261dd84a9009e 0x74031800502fd 0xe5c254848106a6) (w 0x242498351063a 0x124c01880030076 0x12a4240800d0012 0xd5425b4005800e)) (q (w 0x14016808a8013 0x241db40058006 0xb742bd84870776 0x182004c00300f6) (w 0x41e9801f00f2 0xa8c010809303a2 0x2a41ec83ef054a 0x3242968431085e))) (q (q (w 0x4340ab84fd01b6 0x110c0b284390702 0x1ec03a8463009e 0xb404583bb08d6) (w 0x600480030076 0xe0422180b309f9 0x22c1dd846b08c6 0x13c00480010582)) (q (w 0x601d800300f6 0xdb2004c02d0741 0x128c18382150a6a 0x1c0dd8005015a) (w 0xc00280090002 0xbc00184588003 0xd2000c00108d2 0x14c05f80490982)))) (q (q (q (w 0xe9c21883df01aa 0x15401d8201035a 0x11a402784430002 0xe2358459005e) (w 0x61421c83d108bd 0x41416e802d073e 0xec00181290776 0x110c22c802f08d2)) (q (w 0x162c08003809e 0xa410080b301d9 0xeec235800100aa 0xc0118005009e) (w 0x1e026845e800b 0x57421c83df0bda 0x11a419d809f084a 0x4100804f0886))) (q (q (w 0x7ac003827e8013 0x94420482fd061e 0xff400a810d08be 0x27c00480bf084a) (w 0x410084630676 0x13c221800508d2 0x600080af0872 0xc000801909a9)) (q (w 0x140938002800b 0x600181710002 0x28c15c8085014d 0x7bc06086370912) (w 0xd2401c82dd061a 0x171c1e7853908c6 0x73c01583df0862 0xc040888089038a))))) (q (q (q (w 0x11ac000844f0356 0x7ac01b400388be 0xa3c09a81210092 0xf7c0e7816109e6) (w 0xa403484630862 0x422781ab0006 0x10e2001c45f08d6 0x14e421781310bfe)) (q (w 0x11ac0018469002a 0x1ba001c001089e 0xf7414784d7099e 0xcdc06781cf01ee) (w 0x15c23182510002 0xc005846708be 0x1162002c469002a 0x10e40c384ab0b02))) (q (q (w 0x33c2918443028e 0x113c00180050776 0x146a001c45f0002 0xcec287810f00ba) (w 0xf740b0844302aa 0x58c21c813107d6 0xd12002c001089e 0x10b402380ff053e)) (q (w 0x584221846b0706 0x113c21c81870c9e 0xf541f283db0856 0x14234802301f2) (w 0x60b180010006 0x11a400083a30485 0xc2978003000a 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1801139 : (runProg 5 (evenMask 217) (s1801139,get4 s1801139 0) p1801139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h50 h52 h58 h59 h64 h76 h112 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u12 := (R (R (R Z4024 u48 48) u76 76) u112 112)
  have u56 := (R (R (R Z4143 u48 48) u112 112) u120 120)
  have u51 := (R u56 (R u52 (R u50 Z2648 50) 52) 56)
  have u60 := (R u56 (R u52 (R u50 Z2658 50) 52) 56)
  have u36 := (R u56 (R u52 (R u50 Z2659 50) 52) 56)
  have u20 := (R u56 (R u52 (R u50 Z2660 50) 52) 56)
  have u84 := (R (R (R Z4040 u20 20) u48 48) u112 112)
  have u100 := (R (R (R Z4105 u36 36) u48 48) u112 112)
  have u115 := (R (R (R Z4141 u48 48) u51 51) u112 112)
  have u124 := (R (R (R Z4144 u48 48) u60 60) u112 112)
  have good : Claims4 f s1801139 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R u100 Z1849 100) u116 116),Z3724,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z668 70),Z2201,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u71 Z1153 71),(R u121 (R u115 Z2525 115) 121),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R Z1479 u125 125),(R u57 Z3117 57),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨(R u1 Z379 1),(R Z1900 u69 69),Z3874,(R u1 Z379 1)⟩,⟨(R u71 Z732 71),Z2291,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u121 Z1257 121),Z2736,(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨(R Z1529 u96 96),(R (R Z3209 u122 122) u125 125),(R Z1529 u96 96),(R Z1529 u96 96)⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),(R u71 Z2002 71),Z4068,(R (R Z468 u66 66) u76 76)⟩,⟨(R u115 (R u84 Z928 84) 115),Z2329,(R u115 (R u84 Z928 84) 115),(R u115 (R u84 Z928 84) 115)⟩,⟨(R Z1345 u59 59),(R (R Z2800 u114 114) u120 120),(R Z1345 u59 59),(R Z1345 u59 59)⟩,⟨Z1579,Z3321,Z1579,Z1579⟩⟩,⟨⟨(R Z601 u5 5),(R u121 Z2107 121),Z4131,(R Z601 u5 5)⟩,⟨(R Z1051 u69 69),Z2395,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u124 (R u84 Z1410 84) 124),(R u57 Z2927 57),(R u124 (R u84 Z1410 84) 124),(R u124 (R u84 Z1410 84) 124)⟩,⟨Z1687,Z3578,Z1687,Z1687⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1860,Z3763,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z677 70),(R Z2219 u123 123),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R u121 Z2532 121),(R (R (R Z1213 u72 72) u96 96) u120 120),(R (R (R Z1213 u72 72) u96 96) u120 120)⟩,⟨(R u32 Z1485 32),(R u57 Z3124 57),(R u32 Z1485 32),(R u32 Z1485 32)⟩⟩,⟨⟨(R u65 Z405 65),(R u70 Z1938 70),Z3879,(R u65 Z405 65)⟩,⟨(R u1 Z808 1),Z2302,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1263,(R Z2747 u125 125),Z1263,Z1263⟩,⟨(R u32 Z1535 32),(R (R Z3234 u59 59) u64 64),(R u32 Z1535 32),(R u32 Z1535 32)⟩⟩,⟨⟨Z474,(R (R (R Z2061 u72 72) u112 112) u120 120),Z4079,Z474⟩,⟨(R u115 Z937 115),Z2362,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1353,Z2806,Z1353,Z1353⟩,⟨(R Z1584 u96 96),Z3341,(R Z1584 u96 96),(R Z1584 u96 96)⟩⟩,⟨⟨Z613,(R Z2138 u58 58),(R (R Z4145 u48 48) u112 112),Z613⟩,⟨(R u70 Z1093 70),Z2421,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1456,(R u121 Z2943 121),Z1456,Z1456⟩,⟨(R (R Z1744 u66 66) u114 114),Z3596,(R (R Z1744 u66 66) u114 114),(R (R Z1744 u66 66) u114 114)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1881,Z3830,(R u70 Z279 70)⟩,⟨(R u7 Z695 7),(R u12 Z2227 12),(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u57 Z1229 57),(R (R (R u115 Z2645 115) u116 116) u123 123),(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨Z1512,(R (R Z3181 u58 58) u64 64),Z1512,Z1512⟩⟩,⟨⟨(R u65 Z412 65),(R u70 Z1949 70),Z3883,(R u65 Z412 65)⟩,⟨(R u65 Z832 65),Z2311,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1307,(R Z2752 u125 125),Z1307,Z1307⟩,⟨Z1549,Z3257,Z1549,Z1549⟩⟩,⟨⟨Z493,(R u57 Z2076 57),Z4085,Z493⟩,⟨(R u84 Z991 84),Z2374,(R u84 Z991 84),(R u84 Z991 84)⟩,⟨(R Z1373 u123 123),(R u115 Z2844 115),(R Z1373 u123 123),(R Z1373 u123 123)⟩,⟨(R u1 Z1659 1),Z3390,(R u1 Z1659 1),(R u1 Z1659 1)⟩⟩,⟨⟨Z622,(R Z2166 u122 122),Z4167,Z622⟩,⟨Z1105,Z2427,Z1105,Z1105⟩,⟨Z1462,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z1462,Z1462⟩,⟨(R u115 (R u100 Z1778 100) 115),Z3691,(R u115 (R u100 Z1778 100) 115),(R u115 (R u100 Z1778 100) 115)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1889,Z3841,(R u71 Z312 71)⟩,⟨(R u71 Z726 71),(R u124 (R u100 Z2263 100) 124),(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u121 Z1249 121),Z2722,(R u121 Z1249 121),(R u121 Z1249 121)⟩,⟨Z1517,Z3199,Z1517,Z1517⟩⟩,⟨⟨Z440,(R u71 Z1993 71),(R (R Z4055 u48 48) u112 112),Z440⟩,⟨Z845,(R Z2325 u125 125),Z845,Z845⟩,⟨(R Z1320 u122 122),(R u50 Z2758 50),(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨Z1573,(R (R Z3263 u123 123) u125 125),Z1573,Z1573⟩⟩,⟨⟨(R (R Z524 u67 67) u76 76),(R u121 Z2100 121),(R (R Z4115 u48 48) u112 112),(R (R Z524 u67 67) u76 76)⟩,⟨Z1039,(R Z2379 u112 112),Z1039,Z1039⟩,⟨(R u12 Z1378 12),(R u115 Z2849 115),(R u12 Z1378 12),(R u12 Z1378 12)⟩,⟨(R u65 Z1679 65),Z3566,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨(R u6 Z638 6),(R Z2191 u59 59),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u71 Z1144 71),(R Z2432 u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨Z1471,(R u57 Z3110 57),Z1471,Z1471⟩,⟨(R u115 Z1789 115),Z3716,(R u115 Z1789 115),(R u115 Z1789 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u100 Z1850 100) u116 116),Z3735,(R u65 Z31 65)⟩,⟨(R u70 Z670 70),Z2203,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u71 Z1155 71),(R u121 (R u115 Z2528 115) 121),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R Z1480 u125 125),(R u57 Z3118 57),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1901 u69 69),Z3875,(R u65 Z396 65)⟩,⟨Z735,Z2297,Z735,Z735⟩,⟨(R u121 Z1258 121),Z2739,(R u121 Z1258 121),(R u121 Z1258 121)⟩,⟨(R Z1530 u96 96),Z3211,(R Z1530 u96 96),(R Z1530 u96 96)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),(R u71 Z2003 71),(R (R Z4069 u48 48) u112 112),(R (R Z469 u66 66) u76 76)⟩,⟨(R u84 Z929 84),Z2335,(R u84 Z929 84),(R u84 Z929 84)⟩,⟨(R Z1346 u59 59),(R (R Z2801 u114 114) u120 120),(R Z1346 u59 59),(R Z1346 u59 59)⟩,⟨(R Z1581 u96 96),Z3328,(R Z1581 u96 96),(R Z1581 u96 96)⟩⟩,⟨⟨Z609,(R u121 Z2109 121),(R (R Z4132 u48 48) u112 112),Z609⟩,⟨(R Z1053 u69 69),(R Z2404 u48 48),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u124 (R u84 Z1416 84) 124),(R u57 Z2928 57),(R u124 (R u84 Z1416 84) 124),(R u124 (R u84 Z1416 84) 124)⟩,⟨Z1693,Z3579,Z1693,Z1693⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1866,Z3801,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z679 70),(R Z2220 u123 123),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1216,(R (R (R u115 Z2641 115) u116 116) u123 123),Z1216,Z1216⟩,⟨Z1488,Z3158,Z1488,Z1488⟩⟩,⟨⟨(R u65 Z408 65),(R u70 Z1940 70),Z3880,(R u65 Z408 65)⟩,⟨(R u65 Z821 65),Z2306,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1291 u58 58),(R Z2748 u125 125),(R Z1291 u58 58),(R Z1291 u58 58)⟩,⟨(R u32 Z1538 32),Z3245,(R u32 Z1538 32),(R u32 Z1538 32)⟩⟩,⟨⟨(R u12 Z480 12),Z2064,Z4080,(R u12 Z480 12)⟩,⟨(R u115 Z939 115),Z2363,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨(R Z1370 u123 123),(R u56 Z2808 56),(R Z1370 u123 123),(R Z1370 u123 123)⟩,⟨(R Z1585 u96 96),Z3373,(R Z1585 u96 96),(R Z1585 u96 96)⟩⟩,⟨⟨Z616,(R Z2140 u58 58),(R (R Z4146 u48 48) u112 112),Z616⟩,⟨(R u70 Z1100 70),Z2422,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1457,(R u121 Z2944 121),Z1457,Z1457⟩,⟨Z1746,Z3615,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1883,Z3833,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z697 7),(R u100 Z2251 100),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u57 Z1231 57),(R (R u115 Z2646 115) u123 123),(R u57 Z1231 57),(R u57 Z1231 57)⟩,⟨Z1513,(R Z3183 u58 58),Z1513,Z1513⟩⟩,⟨⟨Z417,(R u70 Z1950 70),Z3885,Z417⟩,⟨(R u65 Z835 65),Z2315,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1317 u122 122),Z2753,(R Z1317 u122 122),(R Z1317 u122 122)⟩,⟨Z1553,(R (R Z3258 u123 123) u125 125),Z1553,Z1553⟩⟩,⟨⟨Z513,(R u121 Z2093 121),Z4089,Z513⟩,⟨(R (R u84 Z1002 84) u116 116),(R Z2376 u112 112),(R (R u84 Z1002 84) u116 116),(R (R u84 Z1002 84) u116 116)⟩,⟨(R Z1374 u123 123),(R u115 Z2845 115),(R Z1374 u123 123),(R Z1374 u123 123)⟩,⟨(R u65 Z1670 65),Z3445,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨Z625,(R Z2167 u122 122),Z625,Z625⟩,⟨(R u7 Z1120 7),(R Z2429 u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1465,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z1465,Z1465⟩,⟨(R u115 (R u100 Z1780 100) 115),Z3707,(R u115 (R u100 Z1780 100) 115),(R u115 (R u100 Z1780 100) 115)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1890,Z3854,(R u71 Z313 71)⟩,⟨(R u71 Z727 71),Z2278,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u121 Z1251 121),Z2727,(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨Z1525,(R (R Z3205 u122 122) u125 125),Z1525,Z1525⟩⟩,⟨⟨Z453,(R u71 Z1997 71),Z4058,Z453⟩,⟨(R u84 Z873 84),(R Z2326 u125 125),(R u84 Z873 84),(R u84 Z873 84)⟩,⟨(R Z1321 u122 122),(R u56 (R u50 Z2764 50) 56),(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨Z1575,(R u124 Z3291 124),Z1575,Z1575⟩⟩,⟨⟨(R (R Z525 u67 67) u76 76),(R u121 Z2102 121),Z4122,(R (R Z525 u67 67) u76 76)⟩,⟨Z1041,(R Z2381 u112 112),Z1041,Z1041⟩,⟨(R u32 (R u12 Z1381 12) 32),(R u115 Z2850 115),(R u32 (R u12 Z1381 12) 32),(R u32 (R u12 Z1381 12) 32)⟩,⟨(R u65 Z1681 65),Z3572,(R u65 Z1681 65),(R u65 Z1681 65)⟩⟩,⟨⟨(R u6 Z648 6),(R Z2193 u59 59),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u71 Z1148 71),(R Z2433 u112 112),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R Z1476 u125 125),(R u57 Z3111 57),(R Z1476 u125 125),(R Z1476 u125 125)⟩,⟨(R u100 Z1834 100),Z3718,(R u100 Z1834 100),(R u100 Z1834 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u100 Z1851 100) u116 116),Z3739,(R u65 Z32 65)⟩,⟨(R u70 Z674 70),Z2214,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u71 Z1156 71),(R u121 (R u115 Z2529 115) 121),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1481,(R u57 Z3122 57),Z1481,Z1481⟩⟩,⟨⟨(R u65 Z399 65),(R u6 Z1925 6),Z3876,(R u65 Z399 65)⟩,⟨(R (R (R (R Z790 u72 72) u76 76) u96 96) u112 112),Z2299,(R (R (R (R Z790 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z790 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R u121 Z1260 121),Z2742,(R u121 Z1260 121),(R u121 Z1260 121)⟩,⟨(R Z1533 u96 96),(R (R Z3232 u59 59) u64 64),(R Z1533 u96 96),(R Z1533 u96 96)⟩⟩,⟨⟨(R (R Z471 u66 66) u76 76),(R u71 Z2004 71),Z4072,(R (R Z471 u66 66) u76 76)⟩,⟨(R u115 (R u84 Z931 84) 115),Z2360,(R u115 (R u84 Z931 84) 115),(R u115 (R u84 Z931 84) 115)⟩,⟨(R Z1347 u59 59),(R (R Z2802 u114 114) u120 120),(R Z1347 u59 59),(R Z1347 u59 59)⟩,⟨(R Z1582 u96 96),Z3331,(R Z1582 u96 96),(R Z1582 u96 96)⟩⟩,⟨⟨Z610,Z2112,Z4135,Z610⟩,⟨(R u6 Z1073 6),Z2419,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1428,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1428,Z1428⟩,⟨(R u100 Z1721 100),Z3589,(R u100 Z1721 100),(R u100 Z1721 100)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1869,Z3806,(R u70 Z277 70)⟩,⟨Z682,(R Z2222 u123 123),Z682,Z682⟩,⟨(R u57 Z1220 57),(R (R (R u115 Z2642 115) u116 116) u123 123),(R u57 Z1220 57),(R u57 Z1220 57)⟩,⟨(R u32 Z1493 32),(R (R Z3179 u58 58) u64 64),(R u32 Z1493 32),(R u32 Z1493 32)⟩⟩,⟨⟨(R u65 Z409 65),(R u70 Z1941 70),Z3881,(R u65 Z409 65)⟩,⟨(R u65 Z824 65),Z2307,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1292 u58 58),(R Z2750 u125 125),(R Z1292 u58 58),(R Z1292 u58 58)⟩,⟨(R u32 Z1541 32),Z3246,(R u32 Z1541 32),(R u32 Z1541 32)⟩⟩,⟨⟨(R u12 Z484 12),(R u57 Z2067 57),Z4081,(R u12 Z484 12)⟩,⟨(R u115 Z942 115),Z2365,(R u115 Z942 115),(R u115 Z942 115)⟩,⟨(R Z1371 u123 123),(R u56 Z2815 56),(R Z1371 u123 123),(R Z1371 u123 123)⟩,⟨(R (R u32 Z1609 32) u64 64),Z3384,(R (R u32 Z1609 32) u64 64),(R (R u32 Z1609 32) u64 64)⟩⟩,⟨⟨Z618,Z2161,Z4160,Z618⟩,⟨(R u70 Z1102 70),Z2424,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1459,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z1459,Z1459⟩,⟨(R u100 Z1773 100),Z3616,(R u100 Z1773 100),(R u100 Z1773 100)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1884,Z3835,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z720 71),(R u124 Z2252 124),(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u57 Z1232 57),Z2700,(R u57 Z1232 57),(R u57 Z1232 57)⟩,⟨Z1514,(R (R Z3184 u58 58) u64 64),Z1514,Z1514⟩⟩,⟨⟨Z421,(R u70 Z1951 70),Z4048,Z421⟩,⟨(R u65 Z837 65),Z2317,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1318 u122 122),(R u56 (R u50 Z2754 50) 56),(R Z1318 u122 122),(R Z1318 u122 122)⟩,⟨Z1571,(R (R Z3259 u123 123) u125 125),Z1571,Z1571⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R u121 Z2096 121),Z4113,(R (R Z521 u67 67) u76 76)⟩,⟨Z1032,(R Z2377 u112 112),Z1032,Z1032⟩,⟨Z1375,Z2846,Z1375,Z1375⟩,⟨(R u65 Z1673 65),Z3563,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩,⟨⟨(R Z627 u69 69),(R Z2168 u122 122),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u7 Z1126 7),(R Z2430 u112 112),(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨Z1466,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z1466,Z1466⟩,⟨(R u115 Z1784 115),Z3708,(R u115 Z1784 115),(R u115 Z1784 115)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1892,Z3861,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z729 71),Z2287,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u121 Z1252 121),Z2730,(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨Z1526,(R (R Z3206 u122 122) u125 125),Z1526,Z1526⟩⟩,⟨⟨Z457,(R u71 Z1999 71),Z4063,Z457⟩,⟨(R u84 Z882 84),(R Z2327 u125 125),(R u84 Z882 84),(R u84 Z882 84)⟩,⟨Z1322,Z2787,Z1322,Z1322⟩,⟨Z1576,(R (R (R Z3314 u96 96) u112 112) u120 120),Z1576,Z1576⟩⟩,⟨⟨(R u12 Z528 12),(R u121 Z2104 121),Z4123,(R u12 Z528 12)⟩,⟨Z1045,Z2382,Z1045,Z1045⟩,⟨(R u32 (R u12 Z1387 12) 32),(R Z2856 u120 120),(R u32 (R u12 Z1387 12) 32),(R u32 (R u12 Z1387 12) 32)⟩,⟨(R u65 Z1684 65),Z3574,(R u65 Z1684 65),(R u65 Z1684 65)⟩⟩,⟨⟨(R u70 Z664 70),(R Z2194 u59 59),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u71 Z1150 71),Z2488,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R Z1477 u125 125),(R u57 Z3112 57),(R Z1477 u125 125),(R Z1477 u125 125)⟩,⟨(R (R u100 Z1846 100) u116 116),Z3719,(R (R u100 Z1846 100) u116 116),(R (R u100 Z1846 100) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1852,Z3757,(R u65 Z33 65)⟩,⟨(R u70 Z676 70),(R Z2217 u123 123),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u56 (R u32 Z1172 32) 56),(R u121 Z2531 121),(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,⟨(R u32 Z1482 32),(R u57 Z3123 57),(R u32 Z1482 32),(R u32 Z1482 32)⟩⟩,⟨⟨(R u65 Z403 65),(R u70 Z1935 70),Z3877,(R u65 Z403 65)⟩,⟨(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112),Z2300,(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R u121 Z1261 121),Z2745,(R u121 Z1261 121),(R u121 Z1261 121)⟩,⟨Z1534,(R (R Z3233 u59 59) u64 64),Z1534,Z1534⟩⟩,⟨⟨(R (R Z473 u66 66) u76 76),(R (R (R Z2033 u8 8) u36 36) u48 48),Z4076,(R (R Z473 u66 66) u76 76)⟩,⟨(R u115 (R u84 Z933 84) 115),Z2361,(R u115 (R u84 Z933 84) 115),(R u115 (R u84 Z933 84) 115)⟩,⟨Z1350,(R (R Z2805 u114 114) u120 120),Z1350,Z1350⟩,⟨(R Z1583 u96 96),Z3333,(R Z1583 u96 96),(R Z1583 u96 96)⟩⟩,⟨⟨Z612,Z2117,(R (R Z4142 u48 48) u112 112),Z612⟩,⟨(R u70 Z1091 70),Z2420,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1451,(R u121 Z2942 121),Z1451,Z1451⟩,⟨Z1724,Z3591,Z1724,Z1724⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1880,Z3829,(R u70 Z278 70)⟩,⟨(R u7 Z694 7),Z2223,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u57 Z1223 57),(R (R (R u115 Z2644 115) u116 116) u123 123),(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨(R u32 Z1494 32),(R (R Z3180 u58 58) u64 64),(R u32 Z1494 32),(R u32 Z1494 32)⟩⟩,⟨⟨(R u65 Z411 65),(R u70 Z1944 70),Z3882,(R u65 Z411 65)⟩,⟨(R u65 Z830 65),Z2309,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1306,(R Z2751 u125 125),Z1306,Z1306⟩,⟨Z1547,Z3247,Z1547,Z1547⟩⟩,⟨⟨Z490,(R u57 Z2070 57),(R (R Z4082 u48 48) u112 112),Z490⟩,⟨(R u84 Z985 84),Z2372,(R u84 Z985 84),(R u84 Z985 84)⟩,⟨(R Z1372 u123 123),(R u115 Z2843 115),(R Z1372 u123 123),(R Z1372 u123 123)⟩,⟨(R (R u32 Z1610 32) u64 64),Z3385,(R (R u32 Z1610 32) u64 64),(R (R u32 Z1610 32) u64 64)⟩⟩,⟨⟨Z619,(R Z2164 u122 122),Z4161,Z619⟩,⟨(R u70 Z1103 70),Z2425,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1460,(R u124 Z3097 124),Z1460,Z1460⟩,⟨(R u115 (R u100 Z1775 100) 115),Z3620,(R u115 (R u100 Z1775 100) 115),(R u115 (R u100 Z1775 100) 115)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1886,Z3837,(R u71 Z311 71)⟩,⟨(R u71 Z723 71),(R u124 (R u100 Z2257 100) 124),(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u121 Z1246 121),Z2721,(R u121 Z1246 121),(R u121 Z1246 121)⟩,⟨Z1516,Z3198,Z1516,Z1516⟩⟩,⟨⟨(R u12 Z437 12),(R u7 Z1978 7),Z4049,(R u12 Z437 12)⟩,⟨Z840,(R Z2323 u125 125),Z840,Z840⟩,⟨(R Z1319 u122 122),(R u56 Z2755 56),(R Z1319 u122 122),(R Z1319 u122 122)⟩,⟨Z1572,(R (R Z3260 u123 123) u125 125),Z1572,Z1572⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),(R u121 Z2098 121),Z4114,(R (R Z522 u67 67) u76 76)⟩,⟨Z1037,(R Z2378 u112 112),Z1037,Z1037⟩,⟨(R u32 Z1376 32),Z2847,(R u32 Z1376 32),(R u32 Z1376 32)⟩,⟨(R u65 Z1676 65),Z3564,(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩,⟨⟨(R Z628 u69 69),Z2170,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u71 Z1139 71),(R Z2431 u112 112),(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1468,(R u57 Z3106 57),Z1468,Z1468⟩,⟨(R u115 Z1786 115),Z3710,(R u115 Z1786 115),(R u115 Z1786 115)⟩⟩⟩,⟨⟨⟨(R u1 Z373 1),Z1895,Z3873,(R u1 Z373 1)⟩,⟨(R u71 Z730 71),Z2289,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u121 Z1255 121),Z2733,(R u121 Z1255 121),(R u121 Z1255 121)⟩,⟨(R Z1528 u96 96),(R (R Z3207 u122 122) u125 125),(R Z1528 u96 96),(R Z1528 u96 96)⟩⟩,⟨⟨Z466,(R u71 Z2000 71),Z4067,Z466⟩,⟨Z898,(R Z2328 u125 125),Z898,Z898⟩,⟨(R Z1344 u59 59),Z2788,(R Z1344 u59 59),(R Z1344 u59 59)⟩,⟨Z1578,Z3320,Z1578,Z1578⟩⟩,⟨⟨Z580,(R u121 Z2106 121),(R (R Z4124 u48 48) u112 112),Z580⟩,⟨Z1048,Z2394,Z1048,Z1048⟩,⟨(R u124 Z1405 124),(R (R u56 Z2883 56) u64 64),(R u124 Z1405 124),(R u124 Z1405 124)⟩,⟨(R u65 Z1685 65),Z3575,(R u65 Z1685 65),(R u65 Z1685 65)⟩⟩,⟨⟨(R u70 Z667 70),(R Z2196 u59 59),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u71 Z1152 71),(R u57 (R u50 Z2493 50) 57),(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R Z1478 u125 125),(R u57 Z3116 57),(R Z1478 u125 125),(R Z1478 u125 125)⟩,⟨(R (R u100 Z1848 100) u116 116),Z3722,(R (R u100 Z1848 100) u116 116),(R (R u100 Z1848 100) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1801139 ok1801139)
