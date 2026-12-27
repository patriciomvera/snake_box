import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 116560447045686) (lf 286739) (lf 286739)) (lf 16040583343) (lf 58829979607107) (lf 139104127639757)) (node (node (lf 100615985504407) (lf 139654889193596) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136281) (lf 696403) (lf 210015244632158)) (node (lf 2214846487) (lf 106115557187757) (lf 999920078253867162) (lf 3506467)) (node (lf 127005875364007) (lf 4765294659) (lf 6913024067) (lf 3359091))) (node (node (node (lf 1679517) (lf 138550948364346) (lf 1679517) (lf 1679517)) (lf 3557187603) (lf 7315497035) (lf 16040911055)) (node (lf 119307280507017) (lf 106115288719513) (lf 51132995624981) (lf 2072801)) (node (lf 1318945) (lf 1564735) (lf 68725718556749) (lf 3375425)) (node (lf 6789194545579406164104) (lf 1459208065542299714) (lf 13208364209366475784230) (lf 3408255))) (node (node (node (lf 10134659219) (lf 136352864600136) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 15906611405) (lf 1941737)) (node (lf 120407060603027) (lf 9150449853405433594008) (lf 188022797254726) (lf 3449251)) (node (lf 3422871587) (lf 140200686117047) (lf 9298167940976408625308) (lf 3178833)) (node (lf 129204361715875) (lf 6912860231) (lf 136904835915945) (lf 136349643374616))) (node (node (node (lf 117110136283283) (lf 1835104) (lf 117110136283283) (lf 117110136283283)) (lf 101717107859607) (lf 16040714443) (lf 8121024568)) (node (lf 4093878293) (lf 104466155389082) (lf 1008925627771322520) (lf 3326223)) (node (lf 94569275629730) (lf 35738356260921) (lf 123710025195679) (lf 3277149)) (node (lf 12685025453) (lf 110514274869385) (lf 131407546245323) (lf 100067638165556)))) (node (node (node (node (lf 1597587) (lf 126456051843126) (lf 1597587) (lf 1597587)) (lf 35737416605737) (lf 129206509478091) (lf 1957999)) (node (lf 100066162573463) (lf 31339638497305) (lf 745555) (lf 17114587327)) (node (lf 4228112407) (lf 139100906021045) (lf 1810525) (lf 3391797)) (node (lf 1384489) (lf 13356277955) (lf 15772475619) (lf 3252619))) (node (node (node (lf 1433759) (lf 119859653066816) (lf 1433759) (lf 1433759)) (lf 3959840803) (lf 6241755205) (lf 140203773485287)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 119311307530389) (lf 16711950529)) (node (lf 10625612834976808796184) (lf 69823350956063) (lf 123709890977949) (lf 3522881)) (node (lf 8560118009301034123400) (lf 117111747289283) (lf 1044962122311188646) (lf 3539327))) (node (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (lf 101167217803412) (lf 5436465223) (lf 1071986469257216176)) (node (lf 120409073901723) (lf 34638576115739) (lf 188022797156374) (lf 3227913)) (node (lf 11476967587) (lf 140200551866551) (lf 53332690034719) (lf 3424597)) (node (lf 1053937981860438178) (lf 127007486189767) (lf 15638012073) (lf 100066832859176))) (node (node (node (lf 117110136348821) (lf 138553498501216) (lf 117110136348821) (lf 117110136348821)) (lf 101167352037526) (lf 8781650092566125297862) (lf 136904835801273)) (node (lf 10537361557) (lf 33539064504349) (lf 51133398278171) (lf 3227925)) (node (lf 30239321546787) (lf 11806208975238779568176) (lf 1008928926708908190) (lf 3440993)) (node (lf 8707709976289488486564) (lf 119311039013061) (lf 1071986469458690250) (lf 116560312827956)))) (node (node (node (node (lf 40134926082057) (lf 105565599039546) (lf 40134926082057) (lf 40134926082057)) (lf 12953460911) (lf 120410416439491) (lf 69826438291535)) (node (lf 31338296188951) (lf 66524816023593) (lf 6107586579) (lf 2089209)) (node (lf 14966595743) (lf 106115557138589) (lf 68725718605909) (lf 3424567)) (node (lf 101716168335525) (lf 14161600707) (lf 15772442787) (lf 3375485))) (node (node (node (lf 1204243) (lf 128655746220096) (lf 1204243) (lf 1204243)) (lf 31339638579221) (lf 13758980293) (lf 140203773485231)) (node (lf 1269787) (lf 101716973658265) (lf 121510330671253) (lf 3187075)) (node (lf 106113677893785) (lf 69823216672799) (lf 139103053766861) (lf 3227973)) (node (lf 10994736874783114616866) (lf 116561924366530) (lf 66527500755017) (lf 102264782405656))) (node (node (node (lf 46732801122323) (lf 136353669906516) (lf 46732801122323) (lf 46732801122323)) (lf 34638441930775) (lf 7449731143) (lf 203416228479026)) (node (lf 981886983818403986) (lf 105016045559979) (lf 136903762026697) (lf 3260685)) (node (lf 15235113123) (lf 140200551833759) (lf 69825498701855) (lf 3424599)) (node (lf 7315267629) (lf 126457663250626) (lf 61030211084363) (lf 116559507521576))) (node (node (node (lf 1237015) (lf 2031736) (lf 1237015) (lf 1237015)) (lf 35737953558581) (lf 1513254010252525640) (lf 208915598770268)) (node (lf 12684894365) (lf 68723839311925) (lf 12765570287405265141786) (lf 3424537)) (node (lf 100616656707747) (lf 12953575613) (lf 1585320401457348688) (lf 3457383)) (node (lf 11879702699) (lf 128106595131529) (lf 1071985919098699946) (lf 126455917625396)))) (node (node (node (node (lf 13423018121) (lf 1523770) (lf 13423018121) (lf 13423018121)) (lf 864788446912544936) (lf 981897982156300482) (lf 17114718443)) (node (lf 88520954929301) (lf 101717107974313) (lf 14698569923) (lf 2089153)) (node (lf 12819095703) (lf 9298023808194401697964) (lf 68725987057749) (lf 3522875)) (node (lf 97318121824393) (lf 8338874188302428700867) (lf 57731273482311) (lf 3506557))) (node (node (node (lf 5570207763) (lf 116561655005256) (lf 5570207763) (lf 5570207763)) (lf 11363464596172608782356) (lf 14832771277) (lf 1958125)) (node (lf 10404368998033204142098) (lf 136902151184553) (lf 972894631594852500) (lf 3260675)) (node (lf 1008911880453062808) (lf 106115691405471) (lf 123709890928797) (lf 3424585)) (node (lf 102815948431523) (lf 5302198343) (lf 16712016103) (lf 119856968712216))) (node (node (node (lf 10182981059645553180693) (lf 1785946) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 11437260579666835849238) (lf 14966989007) (lf 991336)) (node (lf 6241361947) (lf 104466222637226) (lf 123709622395033) (lf 3211535)) (node (lf 1315075283132653602) (lf 9371810785588751483038) (lf 8523604047) (lf 3359067)) (node (lf 11611234469) (lf 57729796874309) (lf 61030076801099) (lf 126455112319016))) (node (node (node (lf 3691241495) (lf 138553901154406) (lf 3691241495) (lf 3691241495)) (lf 35737953558553) (lf 14027432137) (lf 16980484285)) (node (lf 14832607389) (lf 68723570810909) (lf 121510733373595) (lf 3244315)) (node (lf 127005875314855) (lf 12953559225) (lf 15101272225) (lf 3342701)) (node (lf 12819226795) (lf 8560262142083443769480) (lf 1639370194860736556) (lf 139650057355316))))) (node (node (node (node (node (lf 548883) (lf 119858981978166) (lf 548883) (lf 548883)) (lf 8781505959783715651750) (lf 12175256455500821782594) (lf 139104127639725)) (node (lf 100615985488019) (lf 35737953542185) (lf 6107603027) (lf 210015244632126)) (node (lf 4228128799) (lf 106115557187741) (lf 999920078253801626) (lf 3227941)) (node (lf 819750800968704162) (lf 5033730115) (lf 6913024035) (lf 3391859))) (node (node (node (lf 1679533) (lf 139650460008506) (lf 1679533) (lf 1679533)) (lf 3959873587) (lf 5436448837) (lf 16040911023)) (node (lf 88520954912905) (lf 136902151184567) (lf 1531274456545771588) (lf 2072769)) (node (lf 53330676293663) (lf 35738356244535) (lf 105180088500219139439820828) (lf 3408193)) (node (lf 8560118009301034123428) (lf 1459212463857246274) (lf 131407143297191) (lf 3441023))) (node (node (node (lf 10403094675) (lf 138551887888456) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 8707854109071898132676) (lf 1941713)) (node (lf 120409073885339) (lf 9150449853405433495704) (lf 1540282755110715414) (lf 3514795)) (node (lf 6644129827) (lf 140200686117023) (lf 1826911) (lf 3211601)) (node (lf 129205167055019) (lf 12027736546106405347394) (lf 128108608430249) (lf 138548666662936))) (node (node (node (lf 99516339658901) (lf 126458870415456) (lf 99516339658901) (lf 99516339658901)) (lf 105015642742935) (lf 14966972615) (lf 16712016089)) (node (lf 6241361941) (lf 1548349) (lf 1117015867454554264) (lf 3424531)) (node (lf 98967322140834) (lf 35738356260897) (lf 140202699612367) (lf 3318163)) (node (lf 12684992677) (lf 119311039013063) (lf 130307900334251) (lf 102266661453876)))) (node (node (node (node (lf 1597603) (lf 136351656640566) (lf 1597603) (lf 1597603)) (lf 11879702701) (lf 120410282221763) (lf 69826438324327)) (node (lf 100066162565266) (lf 66524279119913) (lf 680003) (lf 140203706269886)) (node (lf 10805829787) (lf 139100906021037) (lf 53332555817045) (lf 3424565)) (node (lf 26940786663461) (lf 13624713411) (lf 15504007363) (lf 3449251))) (node (node (node (lf 1695903) (lf 123158187999296) (lf 1695903) (lf 1695903)) (lf 3959840787) (lf 7315497029) (lf 131407411994831)) (node (lf 7969822186296669536392) (lf 106115288703145) (lf 121510599237829) (lf 1843393)) (node (lf 88521357631641) (lf 69823216705591) (lf 121510733455565) (lf 3547567)) (node (lf 8560118009301034107016) (lf 117111747322053) (lf 1071984270166769830) (lf 92369177608216))) (node (node (node (lf 14161240211) (lf 1736788) (lf 14161240211) (lf 14161240211)) (lf 103366241058964) (lf 6376005711) (lf 811091)) (node (lf 120409073868947) (lf 11584834534455804051498) (lf 1540282755110715414) (lf 3178765)) (node (lf 15235063971) (lf 140200551866543) (lf 8523620447) (lf 3490133)) (node (lf 1053944578930204834) (lf 127007486173379) (lf 136904835670185) (lf 102265856147496))) (node (node (node (lf 810733705035423890) (lf 139653010145376) (lf 810733705035423890) (lf 810733705035423890)) (lf 855785096552431766) (lf 1712209) (lf 136904768684216)) (node (lf 12684861595) (lf 68723570860085) (lf 12765570287955625001034) (lf 3277077)) (node (lf 56628540153895) (lf 11806208975238779568160) (lf 1144037465621479582) (lf 3490145)) (node (lf 1433647) (lf 114912455598217) (lf 1071986469458690218) (lf 119858847760436)))) (node (node (node (node (lf 145138219417609) (lf 109963645616186) (lf 145138219417609) (lf 145138219417609)) (lf 106114751766697) (lf 129206509461699) (lf 69826438291503)) (node (lf 10330428900450345598996) (lf 66524816023577) (lf 14698586323) (lf 17114800353)) (node (lf 10671579287) (lf 139101174472885) (lf 68725718605901) (lf 3506487)) (node (lf 92919941079177) (lf 15235342531) (lf 1053968771877191842) (lf 3391869))) (node (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (lf 33538661834773) (lf 14832738507) (lf 140203773452495)) (node (lf 50029725442067) (lf 136901614280873) (lf 990910679573217476) (lf 3195139)) (node (lf 123708011454617) (lf 96111964126363120197550110) (lf 139103053766813) (lf 3342661)) (node (lf 96218878664867) (lf 116561924391109) (lf 66527500754985) (lf 105563317338136))) (node (node (node (lf 46732801155093) (lf 138552693194836) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579666835947558) (lf 7449862223) (lf 1859795)) (node (lf 2214830107) (lf 105016045559963) (lf 119311307448473) (lf 3293453)) (node (lf 1017906985415508131) (lf 7084410014100092207262) (lf 8523604059) (lf 3473751)) (node (lf 7315234853) (lf 1646665) (lf 61030211084331) (lf 119858042454056))) (node (node (node (lf 2080579607) (lf 2064508) (lf 2080579607) (lf 2080579607)) (lf 31339772813337) (lf 114912858317001) (lf 208915598770236)) (node (lf 14832378013) (lf 68723839311917) (lf 122610379350219) (lf 3522841)) (node (lf 127004935774371) (lf 12953575609) (lf 1585320401457348640) (lf 3391851)) (node (lf 11879702695) (lf 8560262142083443769540) (lf 1941613) (lf 128654940913716)))) (node (node (node (node (lf 13423149193) (lf 126456320278586) (lf 13423149193) (lf 13423149193)) (lf 3691421747) (lf 1053955576194228418) (lf 16040943823)) (node (lf 101715094462613) (lf 101717107974297) (lf 14698569875) (lf 2072825)) (node (lf 14966579351) (lf 9298023808194401697948) (lf 53332555767837) (lf 3277117)) (node (lf 101716168335497) (lf 1613893) (lf 61029942616135) (lf 3539325))) (node (node (node (lf 1812127763) (lf 119860189937736) (lf 1812127763) (lf 1812127763)) (lf 11363446580124630417428) (lf 15906513101) (lf 1958121)) (node (lf 102815008792731) (lf 136902151184537) (lf 990909030104334484) (lf 3293443)) (node (lf 1335331) (lf 140200686117051) (lf 139103053717709) (lf 3162443)) (node (lf 129204227498147) (lf 6912811079) (lf 15638257865) (lf 123155503644696))) (node (node (node (lf 99516071190675) (lf 136354072559706) (lf 99516071190675) (lf 99516071190675)) (lf 11437260579116744491030) (lf 16040730831) (lf 8121024568)) (node (lf 2214830101) (lf 104466222637210) (lf 136904298930329) (lf 3244303)) (node (lf 99517145063587) (lf 9371810785588483047582) (lf 8523603999) (lf 3391835)) (node (lf 12684992683) (lf 12101424440460528091144) (lf 13355938164705535475786) (lf 136350717116456))) (node (node (node (lf 10256632915856673923090) (lf 138554169589866) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 66524816023607) (lf 15101206729) (lf 16980353213)) (node (lf 8117414157133615939732) (lf 95507501207548606221221916) (lf 122610245066955) (lf 3277083)) (node (lf 100617059360931) (lf 12953559201) (lf 8302034753247350751392) (lf 3285391)) (node (lf 16040452267) (lf 8560262142083443753096) (lf 16980484331) (lf 102266795671606))))) (node (node (node (node (node (lf 141841429446674) (lf 123157516910646) (lf 141841429446674) (lf 141841429446674)) (lf 1450033) (lf 12175328513094859710530) (lf 16980484301)) (node (lf 86871620378770) (lf 35737953542169) (lf 5704933443) (lf 210015244501054)) (node (lf 6375612447) (lf 103916399665325) (lf 990912328639266970) (lf 3227943)) (node (lf 1035923583082487970) (lf 6644359235) (lf 7181459523) (lf 3424627))) (node (node (node (lf 13691617436) (lf 109964048269376) (lf 13691617436) (lf 13691617436)) (lf 3691405347) (lf 6241787981) (lf 17114718415)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 1531274456545771540) (lf 2040033)) (node (lf 53330676293661) (lf 69823350956091) (lf 123709890978005) (lf 3440961)) (node (lf 8560081976655523119240) (lf 112713432342723) (lf 1071984270166999238) (lf 3473791))) (node (node (node (lf 14161191059) (lf 139651399532616) (lf 14161191059) (lf 14161191059)) (lf 103366442524836) (lf 1695823) (lf 1941681)) (node (lf 102815008776339) (lf 9150449853405299277976) (lf 188022797254678) (lf 3547567)) (node (lf 87650737709102135901454371) (lf 105015911309487) (lf 6510338139) (lf 3375445)) (node (lf 129205167022243) (lf 113812943986883) (lf 16712016073) (lf 139648178307096))) (node (node (node (lf 117108525703317) (lf 128657893703776) (lf 117108525703317) (lf 117108525703317)) (lf 104465954168998) (lf 16040714439) (lf 16712016057)) (node (lf 6241624093) (lf 35738222026805) (lf 1117015867454455960) (lf 3178773)) (node (lf 98967590576290) (lf 35738356228129) (lf 140202699612319) (lf 3375457)) (node (lf 15906218149) (lf 114912455614601) (lf 131407411962027) (lf 105565196386356)))) (node (node (node (node (lf 13020446866) (lf 138550679928886) (lf 13020446866) (lf 13020446866)) (lf 106114751783081) (lf 129206375243971) (lf 69826438324303)) (node (lf 1253401) (lf 66524279119897) (lf 679955) (lf 17114833145)) (node (lf 10805829783) (lf 139100906021021) (lf 53332555817037) (lf 3359031)) (node (lf 26940786663433) (lf 15235326147) (lf 15504007331) (lf 3187075))) (node (node (node (lf 1695919) (lf 1572928) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 7315628109) (lf 131407411994799)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 121510599237781) (lf 1144052860462039232)) (node (lf 106113677910169) (lf 69823216705583) (lf 139103053766869) (lf 3178821)) (node (lf 58827026554915) (lf 112163609419970) (lf 1071983720075411622) (lf 98966247473176))) (node (node (node (lf 945840594210685075) (lf 126458065109076) (lf 945840594210685075) (lf 945840594210685075)) (lf 846777897163456660) (lf 7449747535) (lf 811059)) (node (lf 837756402579759250) (lf 11584834534455804051482) (lf 136904298930389) (lf 3195149)) (node (lf 11476983971) (lf 140200551866527) (lf 6510338079) (lf 3359063)) (node (lf 1053944579064422562) (lf 113263121064130) (lf 1925227) (lf 105564391079976))) (node (node (node (lf 954848893111279762) (lf 1884262) (lf 954848893111279762) (lf 954848893111279762)) (lf 104465886920854) (lf 53331750412361) (lf 2072701)) (node (lf 14832345243) (lf 68723570860077) (lf 12765570287955625000986) (lf 3277079)) (node (lf 10847144912193109426215) (lf 11806208975238511067168) (lf 1144037465621381278) (lf 3514795)) (node (lf 7449485359) (lf 128107668906181) (lf 1071986469458493610) (lf 123157382692916)))) (node (node (node (node (lf 110512261243017) (lf 116560715481146) (lf 110512261243017) (lf 110512261243017)) (lf 11879686313) (lf 129207314800843) (lf 13503516619794991923246)) (node (lf 10330428896601853558792) (lf 66524279021593) (lf 14295916739) (lf 17114800321)) (node (lf 12819095707) (lf 139100905971885) (lf 68725718605853) (lf 3359035)) (node (lf 128104447402149) (lf 14161633475) (lf 1892455) (lf 3416479))) (node (node (node (lf 1812111379) (lf 138551351017536) (lf 1812111379) (lf 1812111379)) (lf 33538930286629) (lf 15906480331) (lf 140203773452463)) (node (lf 50031738707987) (lf 136901614280857) (lf 8117540287063797563540) (lf 3219847)) (node (lf 1008911880453079196) (lf 106115691405495) (lf 123709890928845) (lf 3162439)) (node (lf 102816082665643) (lf 1630279) (lf 57731273269289) (lf 109961363914776))) (node (node (node (lf 10182836931263069331474) (lf 139652204838996) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11437260579666835947542) (lf 14027448523) (lf 1851602)) (node (lf 1946378261) (lf 103916399583387) (lf 136903762026649) (lf 3326221)) (node (lf 1351717) (lf 9371810785588751548590) (lf 69825364451407) (lf 3490135)) (node (lf 7315365933) (lf 44535120453701) (lf 59930565173323) (lf 123156577386536))) (node (node (node (lf 3691192343) (lf 2080894) (lf 3691192343) (lf 3691192343)) (lf 66524279136309) (lf 14027448525) (lf 208915598639164)) (node (lf 12684861589) (lf 68723839311901) (lf 122610379350171) (lf 3162395)) (node (lf 100617059377319) (lf 12953575601) (lf 1585320401457250336) (lf 3457387)) (node (lf 12819243183) (lf 8560226109437932765320) (lf 68726792478797) (lf 136351522422836)))) (node (node (node (node (lf 147339658756124) (lf 128655343566906) (lf 147339658756124) (lf 147339658756124)) (lf 3959857203) (lf 1679437) (lf 16040943791)) (node (lf 119307280507029) (lf 136901614297269) (lf 981901281160872082) (lf 16980582625)) (node (lf 14966841503) (lf 9298023808194401632412) (lf 68725987057741) (lf 3277119)) (node (lf 128105521160357) (lf 46734143692867) (lf 13208364209916567371846) (lf 3359103))) (node (node (node (lf 3422740499) (lf 123158724870216) (lf 3422740499) (lf 3422740499)) (lf 11363464594523139899412) (lf 14832738501) (lf 1958097)) (node (lf 120407194837147) (lf 136901614182553) (lf 990910679573102740) (lf 3326211)) (node (lf 2885984291) (lf 106115691372719) (lf 139103053717661) (lf 3260747)) (node (lf 129205167038635) (lf 5302181955) (lf 15638257833) (lf 1245208))) (node (node (node (lf 117108257235091) (lf 138553095848026) (lf 117108257235091) (lf 117108257235091)) (lf 105015777091751) (lf 13893198023) (lf 991288)) (node (lf 4093911069) (lf 855787295844155546) (lf 136903761928345) (lf 3260687)) (node (lf 99517413499043) (lf 9371806279240076607646) (lf 123710025195727) (lf 3440987)) (node (lf 15906218155) (lf 114912455614661) (lf 13355938164705535475754) (lf 138549740404776))) (node (node (node (lf 87421443301523) (lf 138555109113976) (lf 87421443301523) (lf 87421443301523)) (lf 31339772715033) (lf 1008921229322191048) (lf 139104060407996)) (node (lf 1302559) (lf 95509714816837451367415836) (lf 122610245001371) (lf 3178785)) (node (lf 127005338427555) (lf 12953460897) (lf 1859683) (lf 3309935)) (node (lf 12819226791) (lf 1663051) (lf 15906726093) (lf 105565330604086))))) (node (node (node (node (node (lf 1335443) (lf 1490998) (lf 1335443) (lf 1335443)) (lf 35737416622121) (lf 120410416455883) (lf 1135037413930401964)) (node (lf 100065759912082) (lf 66524816023605) (lf 5704933395) (lf 1720444884026638398)) (node (lf 4228112411) (lf 103916399665309) (lf 999919527894007962) (lf 3309867)) (node (lf 1035927981531652258) (lf 6644392003) (lf 7181459491) (lf 3506547))) (node (node (node (lf 148439304618014) (lf 116561118134336) (lf 148439304618014) (lf 148439304618014)) (lf 3691405331) (lf 7315529805) (lf 17114718383)) (node (lf 7969714099905612644488) (lf 136901614297257) (lf 1531270608053633044) (lf 2040001)) (node (lf 53330676293657) (lf 69823350956087) (lf 123709890977997) (lf 3506497)) (node (lf 8560118005452542083208) (lf 117111478853827) (lf 1071984270166999206) (lf 3506559))) (node (node (node (lf 10403111059) (lf 119860995244116) (lf 10403111059) (lf 10403111059)) (lf 103366442524820) (lf 5436465227) (lf 1908945)) (node (lf 120407194820755) (lf 1531963) (lf 188021991850006) (lf 3383707)) (node (lf 11208532131) (lf 105015911309471) (lf 69825498701915) (lf 3391829)) (node (lf 837765199746654370) (lf 127007083520195) (lf 16712016041) (lf 98967321215016))) (node (node (node (lf 117110136316053) (lf 136354475212896) (lf 117110136316053) (lf 117110136316053)) (lf 104465954168982) (lf 16040845519) (lf 16711884985)) (node (lf 10805813403) (lf 68723839311931) (lf 1794139) (lf 3195157)) (node (lf 1368103) (lf 35738222010401) (lf 1144037465621479630) (lf 3408225)) (node (lf 15906349229) (lf 119310502125705) (lf 129207851638955) (lf 109963242962996)))) (node (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 11879702697) (lf 129207314784459) (lf 69826438324271)) (node (lf 31337759301653) (lf 35737953443865) (lf 6107586627) (lf 2089213)) (node (lf 12819112095) (lf 106115557138605) (lf 68725987057755) (lf 3408183)) (node (lf 97318121824421) (lf 13624729795) (lf 15772442819) (lf 3219847))) (node (node (node (lf 13825851550) (lf 126456722931776) (lf 13825851550) (lf 13825851550)) (lf 33538930286643) (lf 14027432139) (lf 140203773485263)) (node (lf 7969822190145161560200) (lf 136902151184565) (lf 119311307415701) (lf 3162371)) (node (lf 123705863954585) (lf 69823216705567) (lf 121510733455517) (lf 3195205)) (node (lf 58827831861283) (lf 116561655931074) (lf 1908841) (lf 100065759117336))) (node (node (node (lf 1220629) (lf 128657088397396) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 7449731147) (lf 679987)) (node (lf 981871590655615122) (lf 11584825526706189451290) (lf 123709622493337) (lf 3244301)) (node (lf 15235080355) (lf 140200551833775) (lf 69825498701903) (lf 3408215)) (node (lf 7315234859) (lf 126457260597442) (lf 61030211084387) (lf 109962437656616))) (node (node (node (lf 954862087519248530) (lf 1917034) (lf 954862087519248530) (lf 954862087519248530)) (lf 1515577) (lf 53331750395977) (lf 68726792364093)) (node (lf 10805813397) (lf 68723570860061) (lf 12765561280206010400794) (lf 3375385)) (node (lf 96218610196643) (lf 11806208974138999439392) (lf 1843297) (lf 3424615)) (node (lf 7449600047) (lf 119310502109321) (lf 1062978719843958954) (lf 1474612)))) (node (node (node (node (lf 11275534473) (lf 123157785346106) (lf 11275534473) (lf 11275534473)) (lf 12953460905) (lf 129207314768067) (lf 16040943847)) (node (lf 10330428900450345598984) (lf 106115288719541) (lf 14295916691) (lf 2089185)) (node (lf 14966579355) (lf 139100905971869) (lf 53332555767885) (lf 3391803)) (node (lf 101716705222823) (lf 15235375299) (lf 61029942616163) (lf 3441021))) (node (node (node (lf 3422724115) (lf 139650862661696) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608782372) (lf 14027432133) (lf 9372022478413690945710)) (node (lf 10404224882845128286226) (lf 106115288604825) (lf 990910679573217428) (lf 3227907)) (node (lf 1008911880453079192) (lf 106115691405487) (lf 139103322218709) (lf 3342663)) (node (lf 129204361732267) (lf 4899528771) (lf 66527500509225) (lf 116558433779736))) (node (node (node (lf 10182981046451145187346) (lf 123159932829786) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11437233557518980268054) (lf 14027448519) (lf 2039929)) (node (lf 4093878299) (lf 105015911211163) (lf 136904298930377) (lf 3162383)) (node (lf 29139809902627) (lf 9371810785588751548574) (lf 69825364451359) (lf 3539287)) (node (lf 11879686315) (lf 57729796874311) (lf 59930565173291) (lf 1376296))) (node (node (node (lf 3691175955) (lf 136354877866086) (lf 3691175955) (lf 3691175955)) (lf 35737953558569) (lf 14027448521) (lf 16980484317)) (node (lf 14832345237) (lf 68723570810925) (lf 121510733439179) (lf 3195163)) (node (lf 127005338443943) (lf 12953575585) (lf 15101321433) (lf 3309933)) (node (lf 11745452199) (lf 8560262138234951729288) (lf 68726792478765) (lf 138550545711156)))) (node (node (node (node (lf 1417373) (lf 136351925076026) (lf 1417373) (lf 1417373)) (lf 3557187619) (lf 5436448843) (lf 17114718439)) (node (lf 119307817394327) (lf 106115288719529) (lf 1744981) (lf 16980582593)) (node (lf 8191210140627843104918) (lf 9298023808193998979228) (lf 68725987057693) (lf 3350935)) (node (lf 128104447385737) (lf 46734412161093) (lf 13208364209916567371814) (lf 3383707))) (node (node (node (lf 82814444134824463330082835) (lf 1638472) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464596172608667668) (lf 15906480325) (lf 1958065)) (node (lf 102814874558611) (lf 9150449853405433594024) (lf 5570617367) (lf 3350935)) (node (lf 6644080675) (lf 106115691372703) (lf 9298167940976811278492) (lf 3342667)) (node (lf 102816082649251) (lf 6912794691) (lf 136904835915977) (lf 126454038577176))) (node (node (node (lf 117108525670547) (lf 139652607492186) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091735) (lf 14966972619) (lf 8121024568)) (node (lf 6241394717) (lf 103366643761306) (lf 1117015867454554312) (lf 3293455)) (node (lf 99517413531813) (lf 1581121) (lf 140202833862875) (lf 3490139)) (node (lf 11879686309) (lf 128106595147973) (lf 13355938164155175485482) (lf 139649252048936))) (node (node (node (lf 100615582834835) (lf 139654620758136) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136297) (lf 1728595) (lf 2089087)) (node (lf 2214846491) (lf 106115557187765) (lf 999920078253867210) (lf 3277089)) (node (lf 127005875298467) (lf 7121298999747529801888) (lf 7181492323) (lf 3482023)) (node (lf 16040452263) (lf 58829979639883) (lf 15906726061) (lf 109963377180726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x220e13a827b0fc9 0x220c3fe82870fc1 0x1ff414887c8910b 0x222614387fc910f) (w 0x922445c0670971 0x223e006888d82b6 0x17a2448c2a50159 0x1e5a449c38d0716)) (q (w 0x1b6401346c18d82 0x1acc3c786d8912b 0xe6244bc005004e 0xbc433948998822) (w 0x227619586829137 0x13fa44fc2ff05b5 0x92450c4150ac6 0x1d02300c6030c02))) (q (q (w 0x1c32451c73b0f1a 0x1e3436548a58f3e 0x229e002801d0d5e 0x1b32357c6af0009) (w 0x1b6435ac01d0d6a 0x18c4317802e9153 0x22b620780249157 0x17c40f384350049)) (q (w 0xc2c01248af8bd6 0xc3430048b1861a 0x22ce2988024861b 0x22d624d84990019) (w 0x1b1c3a248b78a0a 0x22ee2c486549173 0x22f62b28563005d 0x95245fc8b90e99)))) (q (q (q (w 0x32c28048c180ea 0xb6c08e85009187 0x231e07c82da918b 0x1292464c139023d) (w 0x1dfc3b848cb809e 0xd341a5802e8ee3 0x233e064802e919b 0x17c2468c201005d)) (q (w 0x188401748d38c2e 0x5cc2e085a891ab 0x23660e285f091af 0x92468c46511a1) (w 0xbac11b430f861e 0xa7413448db843a 0x237e3c587a291bb 0x1b1c38a48e18ea2))) (q (q (w 0x1c163c487048e2b 0x1e72471c50f0ce9 0xacc33548e58f3e 0x23a63ca874691cf) (w 0x1402475c6c30e95 0x99a476c4930a4a 0x151c34248ef852e 0x1e4e3ca879291e3)) (q (w 0x19d2479c3a90965 0xa7413348f585ce 0x1b1c3ce868491ef 0x1bde3c786f691f3) (w 0x114e34284530d05 0x1bd247dc5cb11cd 0x1e7c39046f58f1a 0x182c2d048fd8e1a))))) (q (q (q (q (w 0x237e46f868291ff 0x1a02384c7950e11 0x1c24391444d889a 0x1e7645c879c9203) (w 0x1d2c33a86c30f31 0x1d2e0fe802e8d87 0x1a1245cc8e50ec9 0xd2416d49038a96)) (q (w 0x241e0bc85a6920b 0x1d22484c33504cd 0x1b04385490b8d82 0x1a02486c6750d83) (w 0x32c17046118c22 0x244614e866a921f 0x1d1e3a387950ecd 0x1b82489c2eb0599))) (q (q (w 0xdfa35fc0270d7e 0x912370c2ab042e 0x112c226491585fe 0x184065804c8897) (w 0x245e1dd859c889b 0xccc36e877b0e39 0x1e7c3a64333804e 0x22fe45f84c08e3b)) (q (w 0x13023a8c78b0ea1 0x152c481891991c2 0xc9c342491b8776 0x1e4248fc54b123b) (w 0x248e338892191ca 0x240a492c16704d1 0x9ec32e49278656 0x24ae143865c9253)))) (q (q (q (w 0x2352496c5bb0b4d 0xf242d248d58c46 0x24c61898246925f 0x4ce15b81330159) (w 0xec2459c5331165 0x188c0c14933887a 0x99249ac5a50b52 0x5f42d34937853e)) (q (w 0x5e40d449398c46 0x140249ec29f1277 0x984124493f8926 0x7c18c4941828e) (w 0x10c41d843198636 0x1e3439d431b8716 0x1b7c3b1877c8e77 0x8e230ac0270c2a))) (q (q (w 0xbc433a46df80a6 0x250e1dd84c08efb 0x1292357c6b10d5d 0xa3432e46b180a6) (w 0x1b2e365801c928b 0x177c2ee84210805 0x177645480268807 0x1c422efc78f0d65)) (q (w 0xc9c359c25311be 0x1c343cf86ee9153 0x1d419182548e1b 0x251e24586ae91bf) (w 0x1a022cfc60b0b3d 0x182c2ce49498a96 0x1b1636287288b3b 0x141a394c5930ca9)))))) (q (q (q (q (q (w 0x5fc2d4494b8836 0x253e0bf85ac929b 0x128a4a8c4810949 0x182432449538902) (w 0x255e03a84c492ab 0x15ca32fc5b70cbd 0x1d942b94959824e 0x1314363c74d0d8e)) (q (w 0x25423a6c075024e 0xb8c33a48bf917e 0x2576149865c92b7 0x257e3a787950f05) (w 0x258600380090b25 0x1c4e3aa876d0e25 0x128a4b1c5890bd1 0x1dba475c7a711d6))) (q (q (w 0x25963d1876f8f16 0x1e8c388c78b0e21 0x25a62f282e092cf 0x92a4b5c9610ca9) (w 0x1e4c3b3496d80c2 0x25c62b9867512df 0x25ce33889210d01 0x19d24bac9210ce9)) (q (w 0x32c4a5497785d6 0x1db43b549798012 0x25ee45c85728ed7 0x9a4bec3d70ae1) (w 0x2c24e46db8db6 0xc94341449d800e 0x260615b837e92ff 0x252a4c1c5e705c1)))) (q (q (q (w 0x9524a5c009008e 0x1ce24c2c7970e22 0x9c44c247398f16 0x141a4c2c21b0efa) (w 0x1e2c37849878bce 0x1db43d386808de3 0x1e2c3a449898eaa 0x2bc020808a8e93)) (q (w 0x87411b498b815a 0x1b743bd86ec931b 0x130203dc02700f6 0x20ea36ec65112be) (w 0x106a376c85b09a2 0x1e3436b483b8716 0x140c1ca841a8daf 0x86c3fd43958a02))) (q (q (w 0xd3c017495f843a 0x26463a585aa931f 0x19424c9c3d50ae1 0xc8c12947838f06) (w 0x99a4cac2770446 0x1b24cbc33f0102 0x2666124824501ea 0x9924cdc11d06b1)) (q (w 0x924cec37906e2 0x192229ec53d0a76 0x267e1e6845708ca 0x49c3ea80111079) (w 0x25324d0c0950126 0x156c342494d8b1a 0x3742b949a38662 0x1e5c3b4851f0cea))))) (q (q (q (q (w 0x269e2d88658934b 0xd561ab802906a9 0x1ff21abc17f04d9 0x227434189a9864a) (w 0x26b60bc82649357 0x25aa39ac78d0e69 0x3ac457478d8096 0x211a4b5c2e105b2)) (q (w 0x46c01749af8912 0x26ce37780969363 0xb624dac14702c9 0x182c34049b7838a) (w 0x26ee03a87b69373 0x19c24dec5090ae5 0x53416c49bf8a1e 0x270e00a80a49383))) (q (q (w 0x1cba4e2c14902c9 0x255a397c7430f1e 0x1e2439849c78c9e 0x177e2ef80048e63) (w 0x1d3a4e4c17302c9 0x273633a89cb8f26 0x324e7c50f108d 0x1d8c36940c5818a)) (q (w 0x31416d46d3803a 0x274e1c783cc93a3 0x1a124eac0e30471 0x275e19885518aa2) (w 0xbe417b851d0039 0x19d24ecc6730ce2 0x9a4edc51f05f2 0x6f416c46d78dae)))) (q (q (q (w 0x17f42ff802493bb 0x187430d802e93bf 0x278e08b82da93c3 0x27642fb85f50039) (w 0x9c36c878f0d9a 0x1dca013c9db0c1a 0x1e2c38546cd8f2a 0x1c2e00a80ae8db3)) (q (w 0x23023b9c77f0ee9 0x1054234477584e6 0x276600a83f88eff 0x61a4f2c4150bd1) (w 0x5405649e7828e 0x27ae011831e93d3 0xdaa4f6c0f90a82 0x20ea4f7c127050a))) (q (q (w 0xabc48a483b8862 0x27160ec89c4922b 0x234a46bc58d11ad 0x163449c48d38b12) (w 0x265e15089969273 0x25e247fc57f11fd 0x126c4a549798936 0x23662c888d89297)) (q (w 0x1235bc6b70009 0x1aec00246b98d72 0x1635e80048d77 0x7235ec6d10039) (w 0x1b5400e46cf8d9e 0xfe371803e803b 0x19420a2c7010289 0x1e1432846d18f02))))))) (q (q (q (q (q (q (w 0x19463c386508dab 0x1d7a371c76d0ea9 0x1cac37947018eda 0x1c6639587188de7) (w 0x1b42395c79f0eb1 0x1e5438b46d18f3e 0x1d563ca875a8e2f 0xfa3acc7950f05)) (q (w 0x1e2c36a403f8f16 0x1b9e3c786e68dab 0x1ba2364c7890d91 0x1e2438146e98f12) (w 0x1ade3c486b68e07 0x1ae239ec77b0e79 0x1dec35e46b98ef6 0x1aee3b186ba8d7b))) (q (q (w 0x72002c71f0009 0xa3c1b7401d8e3e 0x7742f8436f824e 0x105c1cc471f8bd2) (w 0x1d7e2df866a8eb7 0x78c0b0476389a2 0x1dee12482470edb 0x1c7c012478180c2)) (q (w 0x1ef23c1c4f30a5e 0x95a3c2c8070552 0x8406644bf897e 0x1e0600387808f0f) (w 0x1e0a3c4c0670151 0x125c32a47838a56 0x12e407b84b28f17 0x1e3c29f84b28f1f)))) (q (q (q (w 0x1ee403a88028f2b 0x218428788588f3f 0xa3c13b87ae93e3 0x1f2413c87aa93e7) (w 0x162c2d249f393e6 0x27de08d808a93eb 0x19524fcc11b0109 0x27f624a89fb8b1e)) (q (w 0x18ee31d86410bd1 0x159e2b5802b0acd 0x15b22b5c5910ca9 0xcac34249ff8052) (w 0x204448e87fa9403 0x16342c5800c9407 0x281e08b80cc940b 0x26a63428a011351))) (q (q (w 0x2826192832b0ff9 0x167a501c9a91405 0x118c1e8459f8afe 0x283608d80889417) (w 0x71a507c5bb0b49 0xb422f85f10e3e 0x7144ef85ea9423 0x28560be85ac9427)) (q (w 0x285e435850f10bd 0x2866140827f0f55 0x28643e482950f5d 0x286603a84c88f93) (w 0x286e0348311048d 0xfa61f483ed0c91 0xfe24b5c1c512d5 0x216a50ec45908c6))))) (q (q (q (q (w 0x17b250fc8670a1e 0x151442f4a21836e 0x154c42b4a2390d6 0x20b2511ca230a96) (w 0xa2c3f24a25864a 0xa1c3e34a278f9a 0x13123e3ca270522 0xa2c3f74a278912)) (q (w 0x1bf40944a298fae 0x21642a288609457 0x28be2a287ea945b 0x28c609486bd0dfd) (w 0xf0a519c7590f41 0x1cb439a86af0b06 0x1441ea84230742 0xe1422484a50946))) (q (q (w 0xe840028732870b 0x13041c28570800b 0x1c413343858ed6 0x1126145865c87ab) (w 0x1cb6197832d0bb9 0x95239ac4650799 0x1ba437c4a358656 0xd407f80b900ae)) (q (w 0xb344f7836b01a6 0x1b143d440ff8472 0x28de3b585708df3 0x1d243a883850da9) (w 0xe1624087a30f4e 0x15c22cfc16b0b3d 0x1436286846f88de 0x1aba248c4910d6d)))) (q (q (q (w 0x101251cc485090e 0x185c2d24a3b888e 0x28fe22f883a947b 0x87419282e501fd) (w 0x1e8438b87a30db2 0x21c207fc7a90d8a 0x1c0c0ac4a418cba 0x291603a87aa9487)) (q (w 0x1312523c12306d5 0x6ec2f54a498902 0x240411c4a4b8b22 0x15ca480c05313de) (w 0x112c2b84a4d9462 0x20dc191880e8897 0x24061728900949f 0x71a528c33d005d))) (q (q (w 0x121c2ef4a53829a 0x152c5244485890a 0x112e2a7844a94ab 0x14624380510949) (w 0x8f425281570909 0x1e444728902890b 0x2966081857294af 0xee246803b0989)) (q (w 0x296e36987770bf1 0x15d20d8c5d70361 0x14742374a5d88da 0x1e643b5857288df) (w 0x290e52186ce94bf 0x298629186bd0ec1 0x1bf609486d70df9 0x25dc531c9210d09)))))) (q (q (q (q (q (w 0x2ba532c50f0a8e 0x36c5154a6781e6 0x28ae22585730dae 0x4a24e7c519139d) (w 0xdaa534c6ff0202 0x11f2535c2e7024e 0x16cc32d4a6d885e 0xbb421385dc94df)) (q (w 0x19d433885710896 0x29c6342832d065e 0x3ea539c0c70019 0xc945354a7580be) (w 0x28d61118a3494ef 0x29e6197832d1129 0xbb433981cf0595 0x240610e890085db))) (q (q (w 0x275253dc42d0d69 0x19f2174c21d05d2 0x1c5c39149d58c02 0x3a4021806a94fb) (w 0x2a060bd826494ff 0x2a0e2b9844b0df9 0x1412542c4930ca9 0x45c0264a87822e)) (q (w 0x2a2e3aa84f09513 0x32546c3a70019 0x15ac0064a8f82fe 0x2a4e19588c09523) (w 0x1f5a07fc28301fd 0xb944f744498892 0x21c254bc325152b 0x126c32a44498892)))) (q (q (q (w 0x2a6e14587d69533 0x106a543ca8709fd 0x3fc4164a9d88ba 0x2a7e24b800c81ff) (w 0x1d92550c3250d09 0x13743af4aa38e56 0x2a9624084c08ebf 0x1124553c69b10e5)) (q (w 0x240614289009553 0x25da555c6a70891 0x122c2604aad8a1e 0x299407f86848917) (w 0x288a07fc49f144a 0x152c07f4a658926 0x212a07fcaa91556 0x8e2555c9770a32))) (q (q (w 0xa2436f4aaf8d82 0x12142a58a2a8513 0x1dac144844b14f2 0x1e643a486d911ca) (w 0x14644bb87970f22 0xcb419286a7104e 0xa26175821d065e 0x2aaa242c6c112ed)) (q (w 0x152c34287a10f26 0x2aa422480ff0512 0x1e4c38740ff8fae 0x112607f88608513) (w 0x6c236fc6d90471 0x112443a41438286 0x28ae1db848a8363 0xeb20d8c1b10fdd))))) (q (q (q (q (w 0x2aae1c58aa98862 0x1b3a528c33f14a1 0x19d21d1c3a30e62 0x29da177c51f05de) (w 0x16e43354731851e 0xe3c22e83cc94ef 0x124c29284b69563 0x1c6638c879a9567)) (q (w 0x25c379c6f30ead 0x56609f81588eaf 0x216255ac48309d9 0x1aac0d84ab78aa6) (w 0x169a55cc325105a 0x15543084abb8c2e 0x184600a83f68aab 0x69a55eca1b061d))) (q (q (w 0x99255fc179054e 0x162451e4ac1853a 0x2b0e3268236947b 0x2b1616d81db05c1) (w 0xf42563c0750f89 0x11ec1fc4ac98712 0x2b3606185049597 0x2b3e241850b0d61)) (q (w 0xc5618a83170049 0x2b461c8845707a1 0x2b4e010801f0c0d 0xad456ac067048d) (w 0x2b66088813495af 0x117c2824adb814a 0x2b7e090857295bb 0x19aa570c6d10f21)))) (q (q (q (w 0x1d1c2b94ae38b96 0x2ac08681348e8f 0x85c0d54ae5815e 0x47408b82dc95cf) (w 0x2bae193825295d3 0x9aa576c1c30bd5 0x80a577c175067a 0x2542578c177041a)) (q (w 0x254a579c0e501c2 0x1542212c423084a 0x1c6c17d4551865e 0x1e426242fb8d7a) (w 0x29662a68a5895eb 0xb6a38dc6bd0e35 0x1a1427683210162 0x124c25d4af78a8e))) (q (q (w 0x2bee30686d695f3 0x1df257ecaaf0ce5 0x146411c86d90f2e 0x19aa57fc2f100a6) (w 0x4340454b018b82 0x15641dc84c0821b 0x15660e482de8773 0x62c581c2f106d1)) (q (w 0x1b1411b82530317 0x1e8c3d486d90e22 0xbc4193821b04e2 0x70c1a582e0960b) (w 0x2c26100835a960f 0xb82585c1f70bd5 0x14442524b0d8386 0x144433a4b0f8906)))))))) (q (q (q (q (q (q (q (w 0x89c24387589623 0x1c8e3c98722890f 0x1a12589c1fd0309 0x1a2a082c103020a) (w 0x17a258ac62f0ac6 0x2afa58bc4ff08ce 0x14644a94abf8b82 0x12242a284c49633)) (q (w 0x2c762a986849637 0x146457f864f0d61 0x2c7e2a984c495ff 0x1a0a492c0711249) (w 0x122458f4b218c16 0x6140ff8b0a963f 0x12242a284c09617 0x241a592c3bb1647))) (q (q (w 0x44c0424b278b7a 0x16243168aec9653 0x121624288da95db 0x15c246dc0750125) (w 0x16242d64b2b8a96 0x92c15981608b5b 0x7640e34b2d848e 0x2cc607580cc965f)) (q (w 0x29a599c4310831 0x134c0354b3589a6 0x2ce62a98680966f 0xb7259dc43f0759) (w 0x122a59ec0f901da 0x1144cc43818702 0x1d43df448b8492 0x2cfe129825502d6)))) (q (q (q (w 0x2b461fd8ad107ed 0x99413481190109 0x49428d85729683 0x86c1388252824b) (w 0x101439e86fa8a37 0x124c56e893e8e7b 0x121c11286b695bb 0x16941e38a8e890f)) (q (w 0x7b444a4a8f8b4e 0x7b63418453020a 0x15cc23680dd0bb9 0x169a229c46f0ae2) (w 0x2d0e2de846d82ee 0x92247c48f0921 0x1e9a248c44101f2 0x170447347018e02))) (q (q (w 0xc141838024968b 0x17ba5a4c245168f 0x2c4c1334b4b838a 0x224c5544b1384d2) (w 0x12fe32784be9553 0x2b261fc8ac907f5 0x60a5a6c067096d 0x28cc58e4b4f9382)) (q (w 0x1c3c4604a338912 0xe3459d4b518eb2 0x2d561c683ac96a7 0xec25abc0cb0a09) (w 0x1e944a44b59871a 0x32c16f4b5b8ee2 0x2d7e1c983d096bb 0x23025b0c41709fd))))) (q (q (q (q (w 0xbcc1b448c1864e 0x2d96173867296c7 0x26b2461c49b1185 0x156c2624b67853e) (w 0x126432a4b6980e6 0xff42f985e896d7 0x2dbe582891c96db 0xe7e290839f0945)) (q (w 0x42634281090989 0x14863a887a3123d 0x6a25b8c5471239 0x29224dac1ab136a) (w 0x5825b9c7a30ea2 0xa1457f4b75828e 0x153e2a78a5c95ff 0x1a0a52ec4d514ed))) (q (q (w 0x86c3ba4b7792ea 0x24b630f892c8eeb 0x1c2a5bcc21b04ad 0x2dee15884d300ce) (w 0x17aa5bec17104c9 0x134c25b4b7f838a 0xbf638d82fc9703 0x255a184c3090cf9)) (q (w 0xbac33944bf897e 0x19c15882488e37 0x2e161758afc9707 0x240a5c3c0090199) (w 0x9925c4c4c911c2 0x143c2b84b8b8692 0x13c1234b8d8a8e 0xc844774b8f85c6)))) (q (q (q (w 0x29544404b918d0a 0x1740264b9390a6 0x2ca60238b28972b 0xfea497c92f005d) (w 0x2cba5cbc3f708ae 0x7dc5294b2f8292 0x50e0e7814294a7 0x16b2577c29f15dd)) (q (w 0x16445a545ad8c52 0x28562c68a149697 0x16725a1c6231685 0x119c508459d8afe) (w 0x2ae60c48ab89423 0x2302243c64d090d 0x8b455c464d84f2 0x2ae60ff802e9183))) (q (q (w 0x6aa5ccc0150351 0xd444c74b9b802a 0x2e7608c88d0931f 0xfdc1fc84370761) (w 0xc7a5d0c3d1173f 0x5d41324ba381ea 0x49c3a386b0974b 0x3b421e8540974f)) (q (w 0x2ea618d850709fe 0x215a5d5c4390a81 0x273e4e788490a22 0x2eb613c832314d5) (w 0x15025d7c0470199 0x3b40664bb1803e 0xd4a5d9c50709fe 0x2b843384bb58232)))))) (q (q (q (q (q (w 0x2ee6219841a976f 0x2eee3f182230fc1 0x13ac0f7844f0c29 0x239439586850d02) (w 0x2efe4908aa0977b 0x5cc0d34b6596ca 0x24de0ba89369783 0x96a5e1c07d0019)) (q (w 0x29b25e2c32b0446 0x4640264a6d88aa 0x2e662e48b98978f 0xba3f9c60b0fe5) (w 0x19225e4c201023a 0x30c16f4bcb83ea 0x2f3e2888670979b 0x1a2a5d7c113175d))) (q (q (w 0x240424bd18c6a 0x17042d34bd3879a 0x2c20981c897ab 0x11741c784188827) (w 0x194c08d8a8897af 0x16440fc81c69513 0x71a5ecc5e90bda 0x2f6e2f785e903f6)) (q (w 0x1a1a5eec95d0f79 0x14e40124687864e 0x8c0b245358a6a 0x14e600480070762) (w 0xcac41a89151041 0x4744f14915864e 0x2f7e0768bae93c7 0x9a42d48b9d0b4d)))) (q (q (q (w 0x79c0f2824c973b 0x78c07c831c97c3 0x2b541248abd17c7 0x10fc22084ba957b) (w 0x7941254be58ca6 0x2af60338abc97cf 0x3c456a4be98536 0x125424b888e97d7)) (q (w 0x14bc2958024911f 0x217458e888097db 0x2fc61e485aa97df 0x925f9c5bb0c42) (w 0xb6c0de8bf58186 0x75417d4bf785b2 0x219c285885a97f3 0x1f5c2d9886c97f7))) (q (q (w 0x2ffe02e8b8097fb 0x9dc112816915d5 0x9b415289f882d3 0x30061a48b8b0d16) (w 0xc0618183010049 0x16a20e0c1c1005d 0x912181c5a70e6a 0xa043fe473582b6)) (q (w 0x9ec3d74c038526 0x19aa601cc030f66 0x30162e584d1054e 0x5a4eec30b13b9) (w 0x32603c2a9054e 0x1c7c5294c098936 0x29ea605c6530be2 0x1df40e881ed01be))))) (q (q (q (q (w 0x1e8c581836b1136 0x37e17887250f2e 0x74627f80c31159 0x14020f6c493127e) (w 0xc4418741d183a2 0x13be28884ee861f 0x197448183650ae5 0x1e443cc88e50ed6)) (q (w 0x240a456c5190a96 0x152c1b0836712f6 0x146445686750cba 0x25ee0bc8268915b) (w 0x71a53dc60f15f5 0x2bee2f685e902a2 0x1a2a581c4810db9 0x15e409a4c0d8692))) (q (q (w 0x15e605580a501ce 0x303e00d84df0155 0x30460c0834f04c9 0x24ba22bc4570799) (w 0x26fa609c5a70302 0x7c0b04c158f26 0x2e9260bc99900da 0xa644bd4c198532)) (q (w 0x307617182469837 0x2f6a60fc2991359 0x1c0c3674c21882e 0x2f262338bc88e07) (w 0xb6a5b3cb9d16cd 0xd1c0174335866a 0xdaa612c3451847 0x105c2f4436b85e2)))) (q (q (q (w 0x9ae040826a984f 0x6825f8c63317e1 0x170c5f84c29841a 0x12e43c7806a9857) (w 0x1e3e1a8802e80d7 0x1982616c17504d9 0x1c641664c2f97fa 0x72238cc2eb0e36)) (q (w 0x45c17089e303b6 0x30ce0af824c9863 0x2f0261ac6290d15 0x10bc1cc4bc182b6) (w 0x141261bc3a507ea 0x124c56e8c399076 0x1d3c38784be9877 0x85c2de81a8897f))) (q (q (w 0x2d8624c8b60987b 0x30fe08980470115 0xb82620c1fd06b5 0x2f32621c1190226) (w 0x17f44ef8bcd968e 0x109c5fc4c458bd6 0x10dc1ef8468988f 0x13fc24983b1075e)) (q (w 0x31262c68a8487bf 0x1b2625c51910c1 0x3136122824b0562 0x21d4627c54b10c1) (w 0x314e2c6865498a3 0x16bc62ac65910e1 0x31662a5886698af 0x316e437857f10d9))))))) (q (q (q (q (q (q (w 0x3176440854b10d1 0x1cd262fc2b30489 0x18941ef4c618566 0x1f1c33043df8ac6) (w 0x318e2e283ae8cc3 0x319e0058c6598ae 0x31a6437860b10d9 0x1672156c2ad15a9)) (q (w 0x21bc436883f0776 0x1e8c635c76f0b3b 0xc842d788750d0a 0x150c5a585b90b8a) (w 0x10c41ef849309fe 0x2c62b85c5075a 0x158c28143df98ce 0x312e625884a98db))) (q (q (w 0x2132637c5c518ad 0x244a638c84f0afe 0xfb425b4913843a 0x840668adc98e7) (w 0x319c0058007075a 0x33263ac02b07be 0x6c440c4c7781d2 0x31ee224881898f3)) (q (w 0x1c56e8c77096d 0x31d41f6802b0926 0x140a1efc3df18ce 0x17aa63ac11d022a) (w 0x167a63ec20103f2 0x21bc4038b2112ca 0x167e43a87d710da 0xeb24b2cc030cb5)))) (q (q (q (w 0x31dc0108c7f98e6 0x2c0038c3b019a 0x32060148c670926 0x3204641c59118f9) (w 0x321637c87309903 0x321e08e8115127d 0x319c6438c81005d 0xbc43f74c8187be)) (q (w 0x1e4c3398c89905a 0x167a645c6850f42 0x315c62985af0b8e 0xd2c24983450642) (w 0xf7c6338c87005e 0x321c0178c831902 0xc721efc3df18ce 0x1e1a2cfc0210046))) (q (q (w 0xebe1d783b30012 0x19523c3c02918de 0x32060068c67871a 0x141263bc04318ed) (w 0xc6c1ef88b50f0e 0x158c45a84fe8f0f 0x323618d802f1907 0x31e2647c31b116d)) (q (w 0x315415185cb0ef6 0xbc45a84ff0aba 0xd6464783af18ee 0x31d42d78c8d06ba) (w 0xebe1ef87870636 0x20ca2aec8831111 0x15762ae880b04e2 0x22d428280cb1901))))) (q (q (q (q (w 0xebe1d7831b07be 0x14143c3c0cb0019 0xe2c63f4883916a 0x31dc24984ff0862) (w 0x22261d78c3b022a 0x222263fc2b1048d 0x182c43c48898d12 0x167443a487b90f6)) (q (w 0x32361c483cc8b3b 0x124c016883b09fd 0x32145504c8f875e 0x1f5c43087bd190b) (w 0x324640c882d10ea 0x15dc61d8c771565 0xd64647802d0ada 0x15de1d78c871112))) (q (q (w 0x12dc444c0610019 0x324e3538c56991f 0x9d440345778aee 0x1040064c958fde) (w 0x1fce3f987f0992f 0x320264cc38b0019 0xf7c61d80cb0926 0xd4a2bbc3af0aee)) (q (w 0x97c0574c81805a 0xb9416640a7814e 0x7a40124c9b843a 0x3276030805f0632) (w 0x207c3fa821d0599 0x3286187824a993f 0x2d5a38cc21d0e31 0xbc22f8b578936)))) (q (q (q (w 0x8045108bd89947 0x329e0118bd8994b 0x13fc508846716b2 0x31d4652802f116a) (w 0x6741624a118636 0x7f419e8269193a 0x10403081f503f2 0x201c14087bc833b)) (q (w 0x674438865b18eb 0x124c25b86a10b5e 0x1aa434e8c9c833b 0x15b40ce85cb02c6) (w 0x31dc030893f0d12 0x341f68bff096e 0x32944498aa9081e 0xb410081f903ea))) (q (q (w 0x15dc5088c870926 0x31dc639419d87be 0x124c27f85011556 0x2aa465383ac8cb7) (w 0x7c5aa8bda9553 0x2aac28280cd0042 0x28446438493151a 0x2aa264ec3df0aee)) (q (w 0x2b742338c7718e6 0x196c64e8009005e 0x15dc5088c870926 0xba0cec19d07be) (w 0x126c280465b882a 0x32508c115001a 0x1412449c2011126 0x17a42f6865305ae)))))) (q (q (q (q (q (w 0x32639cbc91553 0x32965b08c9d9186 0x329e0ce857707be 0x1f6c4198b6f1015) (w 0x21cc4b2887f0fea 0x1f5a4b2c5af0b92 0x201c41687ef160a 0x172c43988750d0a)) (q (w 0x17c012830b12ca 0xfb45ff8b47096e 0x32c2078aab05be 0x7e41a288931552) (w 0xc8410083370696 0x124c0ce857707be 0x8066538543075e 0xf7c5468aab18e5))) (q (q (w 0x329c1008ca30aee 0x6761d78c87033a 0x332100cb470495 0xebe28380ed022a) (w 0xac08a883b0a0d 0x10f463783ac87bf 0xb41ae419d833a 0x15de14b824687db)) (q (w 0x91a449c04d0019 0x2d5432a4965861e 0x206447a882c951b 0x21f453787dc9553) (w 0x1e5c5544a6f90f2 0xbac17387e496df 0x1e2e3c5800c98df 0x32639c29b0491)))) (q (q (q (w 0xa64124415382a6 0xfb601583ec990f 0x329e07b80f90495 0x92654c48110a5) (w 0x6c441145298a52 0x2420b83ae9957 0x25dc3fa43af8932 0x1d44c24cad903e)) (q (w 0x32c63c382de995f 0x1dfe2b1862f0efd 0x8040ec815d1961 0x10542f64201968e) (w 0xf7a658c02f13c2 0x11a401743df823a 0x32d60de85ee9967 0x32de416877d0fdd))) (q (q (w 0x1562633c49918cd 0x17141d64559868a 0x676633819c9973 0x20b2157c2af048d) (w 0x9fc5374cbb8646 0x29be43e87dd101a 0x20c2499c5251265 0x13fa65ec81d064a)) (q (w 0x32fe55583ad087a 0x2aa512ca251031 0x4360578781021a 0x1a12660cc690d01) (w 0x6041364cc3944a 0x331e08b8c76998b 0x240a664c32b1001 0x2eea432c865197a))))) (q (q (q (q (w 0x17c006495f92be 0x332e63b824a9777 0x1412666ca4b0019 0x92667c4ff198e) (w 0x2eec0124ccd999a 0x20dc4a4882a99a3 0x2f40638ccc99a7 0x16440e085ea999b)) (q (w 0x335e17582ce99ab 0x336640883270ff5 0x21ca66dc4611075 0x31bc40c4cdd9896) (w 0x33862ae87ee99bf 0x13fa671c15f0489 0x4d2672c68b19b6 0x339e59a80ab056e))) (q (q (w 0x33a62f481fb0bdd 0x209a675c51910c5 0x20e2676c8010646 0x1eea677c84d1286) (w 0x5ec1364cf180ea 0x1ffc4a1880899e7 0x33de178881099eb 0x54a67cc9570f7d)) (q (w 0x54e0e085eb1572 0x205a0e0c415162d 0x2c5e669897f1292 0x21fa669c48110a9) (w 0xc94417487f98b2 0x146440a4c599036 0x208a67dc821102e 0x11c0064a4f949e)))) (q (q (q (w 0x32f43058c5899fb 0x133c5a64cbd8d0a 0x99404d826c99ff 0x3406040802e8137) (w 0x31bc3f1877d1021 0x5ac4ca4d038cea 0x2efe5df88f4932b 0x92c12282b500d9)) (q (w 0x33ae675887880db 0x14644394d05909a 0x34262b588889a0f 0x92432a814b0ef5) (w 0xa2447a4d0b853a 0x34363488c568513 0x30ec41d802b18ed 0x333a687c493199e))) (q (q (w 0x24cc24985c51556 0x315c63284cd1566 0x34460c082649267 0x344e2498ccf096d) (w 0x27fa0e3c1c70bd9 0x186c0e349ff805a 0x15b4003878d005a 0x13fc2828a87140e)) (q (w 0x2aac0108023087a 0x124c68685c51972 0x71e4998c5718ca 0x12bc3348c530ef5) (w 0x10f42e084931a26 0x31e42df8aab075a 0x319449981c70b82 0xba0e3cd0d18ae))))))))) (q (q (q (q (q (q (q (q (w 0xc9c41644af99d2 0x19a6629800c8b7f 0x201a499ca050ca9 0xbfc1564a078b7e) (w 0x33a60e282e098cb 0x318a68ac21b100d 0x24ca631cc570926 0x3241704d178196)) (q (w 0x10c45fa4d19805e 0x1a2a5fac4ff0a02 0x2c1c6514d1b8c32 0xb6a68ec5650196) (w 0x13f44c14d1f89fa 0x2d2c27e8ce89307 0x26dc68f888289fb 0x26dc64e819d038e))) (q (q (w 0x195264ec1c7033a 0x6740e38c631306 0x6740e384fd1106 0x342c88152833b) (w 0x74406481e3082a 0x67446184ff0a02 0x54e63181c7193a 0x21d463587a31981)) (q (w 0x150c2d785c50b72 0x315c348815318ae 0x13fc2188cb882a7 0x54e62b8c6302a6) (w 0x126454381c1095d 0x7066258674833b 0x221c13d827f0f99 0x12be2408942838f)))) (q (q (q (w 0x201a27ec1750405 0x2394443c82d123a 0x54e633815298c7 0x1a02185c30b0cf9) (w 0x32ec40c4c67997a 0x3276162826698d7 0x332a323c6470af5 0xa7c1bf4cbb9662)) (q (w 0x14644004cbd842e 0x13343234cc1900a 0x6e60dc82e08c8f 0x332e27a8ac517d9) (w 0x2aa20edc1db0bdd 0x2d545424d1f8f26 0x315c0a9843d0b8a 0x28265048a4e9a43))) (q (q (w 0x348e41982f10fe9 0xec424c8b590ca9 0x54e6908153087a 0x141a1d8cb05123d) (w 0x1264582c02f0192 0xb7c0fc81c89a43 0x8c5d84d2585b6 0x349e208802e9763)) (q (w 0x1392694c4110019 0x34ae25984bb00ce 0x17a217bc2f70ce9 0x14a2696c4150c36) (w 0x10cc2a045278a4e 0x141c5f6852701f2 0x32c4618ac505b6 0x30c20580248a4f))))) (q (q (q (q (w 0x14a624c850109fe 0x233a491c9230d05 0x320a697c2e10406 0x328c4614d299a52) (w 0x20e428c883c9947 0x272e4e5877c9073 0x2d5a698c0c3063d 0x20e44214d338836)) (q (w 0x34d65f6893e9073 0xb2a69bcbed15b9 0x195269cc2eb043a 0x3b42834d3b916a) (w 0x222e249888a9a7b 0x222a69fc07f0019 0x1dcc3d24d4189a6 0x1e960308af88ee7))) (q (q (w 0x350e40d860b1039 0x351614882930f55 0x19626a3ca5104cd 0x291c44a4d498b5e) (w 0x2d8a17ec6b505fa 0x103c2214a478412 0x352e3508c4e96c7 0x19f23adc58f0eb5)) (q (w 0x1740064d4d862a 0xeac29584429a9f 0x110e2fe840f08f2 0x7b25fbcb4717ed) (w 0xce401741ed97da 0x16444b54d51866e 0x342c78c2692d7 0x2b1469a4c2792d6)))) (q (q (q (w 0x7a26a9c02f0192 0x8540de8d5582be 0x2f340124d57860a 0x149c5e3802e979b) (w 0x356607b8024978f 0x20926adc40f1695 0x20ba409c81311ea 0x1c7a6aec81b11ea)) (q (w 0x1fb26afc58f082e 0x335240bc81712ee 0x30824bbc02f0c3a 0x25da610c00b0b1e) (w 0x338a4bbc5911a5a 0x17fc6ab4cd5860a 0x358615887c09aaf 0x1f8e3f18aa10fc9))) (q (q (w 0x358e41f89a710d9 0x277c20b8bed1599 0x124c613800d0bfe 0x6f416f4acd92d6) (w 0x277c30e8a20984f 0x359624088009443 0xb6a6b3cc3b15f1 0x277c4bb41f983f2)) (q (w 0x356e2fe8d5a9ad3 0x91a6b5c4d31699 0x30a2077c0ef01e2 0x2f845f64c2982de) (w 0x35be38f81ec9adb 0x1a1a6b8c40f1161 0x124c5c04d738a96 0x35d626984b29703)))))) (q (q (q (q (q (w 0x326bbc0651701 0x312c5544d7980b6 0x1d6e24c875a9af7 0x204e42188391025) (w 0x2d7240bc571102d 0x20e632980cb130e 0x6762c784170339 0x2be24c3cd1f10e5)) (q (w 0x31bc3394d1f98ee 0xd2c4b5800c98df 0x1e4c6bd88729afb 0x21b4257884a9aff) (w 0x9240ae8bec9b03 0x20fa6c1caf90ef6 0x139425c4d859b02 0x36264ca880a9b0f))) (q (q (w 0x35ba696c9df1a59 0x34f44504d6f882a 0x347269ec4151a5a 0x189c1a58acd1996) (w 0x347c49f4acd917a 0x2be408a8c769a3b 0x10cc2834d1f927e 0x36360858c769b17)) (q (w 0x35726c7c10b005d 0x149a675c84d19d6 0xd3400685278936 0x36266c488769abb) (w 0x25926c8c21306fd 0x46405649658556 0x105438f40ad821e 0x141c21985008e3f)))) (q (q (q (w 0x27924a5c0471296 0xa1c41649e58c5e 0xa1c3f74d938fde 0x104406685069b2b) (w 0x1a2a208c02b0012 0xac6404d97869e 0x3666230841a9903 0x2f7e27f8bdf0a0d)) (q (w 0x366e427860b10a9 0x1fe26cecc6910e9 0x332440a47f38fe6 0x191c6c684b69993) (w 0x124c29288ed099a 0x21bc5128b208c8f 0x21d46bd879111ca 0x182c58b4d8d9a1a))) (q (q (w 0x2aa43c888e510ca 0x124c259850910ea 0x1a9c3318d0d1b1a 0x19040a98c570d4a) (w 0x1e8c3b7891690cb 0x210c43d883512fe 0x16bc43288211102 0x1a9c6868c5b0b8a)) (q (w 0x325a432c86d18ae 0x342c32a8b130b1e 0x2694538487b8ad6 0x1d443c987690f46) (w 0x312c6278d810e9e 0x171441f881910c2 0xa7443d497f98ae 0x20b46278bbe90f7))))) (q (q (q (q (w 0x36060a3800c9a17 0x25fa6c6c6e30ca1 0x4324bfcc570d4a 0x43603382b509aa) (w 0x313c0d88c9110f6 0x124c3238c931032 0x17142e3801b12fe 0x21cc4328c570d22)) (q (w 0x191e62b869110ea 0x92a432cc7d06b1 0x1dea4bfc1df03c2 0x13342594c7d992e) (w 0x2b02648c4930a4a 0x1a6c62b4c93830a 0x1be454b46478c8e 0x1ef419289008df3))) (q (q (w 0x1fbc43a884b10c2 0x141a480c82d1032 0x2a5e004849b1b32 0x21d22dac5b50fad) (w 0x342e40c88731a16 0x91a57fc90b15fd 0x366632788cb9196 0x342a6cfc2bd0cd5)) (q (w 0x342e4398c4b0d4e 0x19aa36fc6df01bd 0x1a446854da189ba 0x9c413987b29a17) (w 0x342e3528d0a9b47 0x36961da846b07e5 0x237e111827911bd 0x29ae5358da791fa)))) (q (q (q (w 0x212441388010f6e 0x200441387b704f2 0x32043454ced99da 0x368c13c87ac9b53) (w 0x251e24689469b57 0x342a6d6c6f50171 0x33e44044d0b8d36 0x189c3128d0099f3)) (q (w 0x140a6d7c68b04ce 0x2942bc813501e6 0xed422e84c700e2 0x2b8468140f387ea) (w 0x48e0918572898f 0xadc5cd45798a9a 0x12460f3849095c3 0x104a599c38b1665))) (q (q (w 0x118c1e64413805a 0x1576116855c9737 0x28226d5c35f1b55 0x16445094a09858e) (w 0x2e5624b8b949427 0x2ffa4a7c58d129d 0xebc5b04bff892e 0x335e10e8cd6875f)) (q (w 0x28826bec6311af9 0x14bc6bb4a21803e 0x2e1610e8b849aef 0x343a508c11d1421) (w 0x158c69e4d0f8962 0x30c60148c309a7b 0x2c5a460c67f1181 0x134c6734b178cfe))))))) (q (q (q (q (q (q (w 0x2f1e0658bc699cf 0x30c2277c48309dd 0x546734c31823a 0x9e307802699cf) (w 0x183e26c847b13b1 0x26f24eccd0b10e1 0x1a3443949bd8ed6 0x36c63a78a489a17)) (q (w 0x36ce3e28957101d 0x21ea6dac7a11541 0x49c52f4db79832 0xba6dcc8f514bf) (w 0x1526ddc689174a 0x1abc0938dbd8dca 0x8ac11481250ae6 0x1dac58c89510702))) (q (q (w 0x1e643a487510daa 0x146424088f50f2e 0x1d644ad8d988457 0x237a1c0c8e90f26) (w 0x29524adc9570e26 0x10940024d998ea2 0x12bc52485710066 0x1d443b58b1912a2)) (q (w 0x19d43cb87990e92 0x160c2c082e70a32 0x31f445a89fa8067 0x109660c82671502) (w 0x9e446f870d11b5 0x7cc0c3470d824e 0x36824fdc1ab034e 0x163c5b54a818b8a)))) (q (q (q (w 0xc84304896a9b43 0x36926dfc6850d02 0x15c41cd85c509ba 0x1dac58c8d850982) (w 0x1e5c3cc87490ea2 0x312c5d3877d0f7a 0x12044168861189e 0x21cc425869110ea)) (q (w 0xa9c0c24ba78fde 0x320c2c26704da 0x105430d8da111b2 0x2e9e34d8ba69b83) (w 0x17c26e1c2d70bd9 0x70c6be858f082e 0x105c6904d7d8c62 0x13742e58d9e9b8b))) (q (q (w 0x15946e28d5c9b3f 0x371e0648ce90052 0x2c1e6be80cb160d 0x35f6017834d1b8d) (w 0x1a1a4b0c9611531 0x722343c88118ba 0x371c0174dc9958a 0xb726e3cb07162a)) (q (w 0xe043d04dcb89f2 0x940618d249b9b 0x14643a64d25968e 0x36840064dcf8902) (w 0x19546d08c089ba3 0x16c050804c9813 0x103c6ac82468143 0x744293850705a2))))) (q (q (q (q (w 0x2d1a0e8c0cb0936 0x1a1c4064d59881e 0x70c6224687906a 0x1f4026461d8c3a) (w 0x28345e34dd380b6 0x2f1e065849b009a 0x90c5ae89e303a1 0x126c0158dd3178e)) (q (w 0x19d434341d18196 0x1d143a488e50f2e 0x25d448f468792a2 0x209c42a880110a6) (w 0x120445f4dd59092 0xd1c04188f6917f 0xb440c78ac09baf 0x171c2488cb10c92))) (q (q (w 0x141c22c8ca313c2 0x375c01780cb082a 0x19240c788dc9963 0x2d7412385e3192e) (w 0x171c159858f1962 0x1054283845913c2 0x375c01780cb0ca6 0x17b416888f691bb)) (q (w 0x317c1248491192e 0xbc651841511ba 0x375c4f082b30b1e 0x23741a28db691bb) (w 0x194c32b89d9001a 0x2cac43048dd8b1e 0x184c36b874108e2 0x1c743b38db319f2)))) (q (q (q (w 0x2544228874511d2 0x11462408687117e 0x9e447c86ef0129 0x20044dd87b7064e) (w 0x150c228882710aa 0x103c5b185070a12 0xb8c007841d0bfa 0x13c1e9847907de)) (q (w 0x138462f89fb1692 0x3f46e981d1178e 0x19ac6ab86530056 0x374406582b30b8e) (w 0x2e9c34d8c0911ba 0x21ca007c65713b2 0x1204524874f0702 0x15f4121804d00e2))) (q (q (w 0x1e43d740958ca6 0x1c746d98a4916d2 0xf4c4a884510e8a 0x9240508019009e) (w 0x3754240809513f6 0x142420e854305c6 0x328c5fb852705b6 0x19ac329800f06b6)) (q (w 0x374406582b30b8e 0x2e9c34d8c0911ba 0x2f32007c65713b2 0x27fc0e18507081e) (w 0x355c6e880cb001e 0x194c5d3865713b2 0x3564283400f9812 0x1e606586531072)))))) (q (q (q (q (q (w 0xeec3a2871d19f1 0x114424088bf12a2 0x10745ab85091baa 0xb8c5a38983009e) (w 0x374c4f1811d1512 0x150c065865301fa 0x1b0c4a8409580f2 0x1994439877b009e)) (q (w 0x86417186491baa 0xb6c22c85090922 0xd6c0178ca3158a 0x2544f080790196) (w 0x194c007887b1ba2 0x27645d3869b1812 0x374403c89ff0cae 0x2e9c32b89d91812))) (q (q (w 0xb7c6ad8b46801f 0x311430d802f0192 0x1e62c881c50c3a 0x2e9c03c8691001d) (w 0x1ada007c65713b2 0x14a40064095844e 0x25220e8c8c30143 0x21cc6ce85191b9a)) (q (w 0x120462d886110ea 0x1a6c007829d07df 0x373c3de4451974e 0x21d44038873189e) (w 0xfbc15a8529905a 0x1a6c007845110c2 0x3e4258691174e 0x22da1f7cb731371)))) (q (q (q (w 0x1e744a84451882a 0x184e28c854b0d0a 0x19d2007c6a7001d 0x372c65a461d955e) (w 0x22c42078b568ccb 0x10fc1d946878cf6 0x1b5e0f3831e8767 0x1d062ba88b91371)) (q (w 0x2e7a3cec3451749 0x9b245bc3f7071a 0x2ee428048b9829e 0xa9c57148dd8a0e) (w 0x2abe31f81a89377 0x2b8e28c8aff0ef9 0x32da0fcc1f905bd 0x35fc3d04aff8a32))) (q (q (w 0x21e25b4ca0316c7 0x259c5014b7399d6 0x2e960ba81a8973f 0x61c0d44ba7841e) (w 0x2f1e6cd884c9773 0x2f36014802b1b89 0x2fde10d82710c39 0x1402604c92310e9)) (q (w 0x6d40504c459652 0xb7a050c8c3037e 0x1eca62fc1dd0dae 0x95e575825700ea) (w 0xb62658c1e502c9 0x33ae10c81d703c2 0x1a146abc9210ce5 0x16d62da886c9ab3))))) (q (q (q (q (w 0xb4c24884350a05 0x16d441f4d5b968e 0x35fe0ee8b5c8b6b 0x34c26cdc6a5001d) (w 0x34bc16c82e103c2 0x34c622e83f29a5f 0xbc3cec2a70f39 0x169c23285a89b67)) (q (w 0x118422e85a49b6f 0x16a455c85a49b8b 0x21d46278aa49b97 0x24646b94dcd9096) (w 0x373e15389ac9ae7 0x2154400854b1ae5 0x6f43324d739092 0x22c445985330c02))) (q (q (w 0x53468c46658a62 0x1fba459c5a702fa 0x14a44304d159a2a 0x36ac45445299096) (w 0x22661e588989153 0x1a6c2938b6b0019 0x2666540899896d7 0xad4043c0871191)) (q (w 0x232618f8ac11332 0x232401080f90729 0x5240a685a9079a 0x32456282db05c2) (w 0x24e4459802f0c2e 0x366c2dc8b6b0016 0x2326353869b0a4e 0x20d440685210981)))) (q (q (q (w 0x20025b5cc5d10d2 0x34664248827123e 0x37463cb87511b99 0x11fc43a8b6b0382) (w 0x1a9c17183b50caa 0xf2c006817f1382 0x23243108db70b4a 0x149c6cd85b9140a)) (q (w 0x1dcc34148c98d36 0x23442d345db8bb6 0x6923b9cdcb0e96 0x362c4bc43e787ce) (w 0x118422e894e91a3 0x105431588d892f3 0x72407c8b5c8c57 0x1c4c28d4d8b8a82))) (q (q (w 0x20343fb88350982 0x313c6ac471398ba 0xb8c23f88750e26 0x17cc16f83390caa) (w 0x30c3b98c2502ce 0x18ac2d383b50bd6 0x185c51e81c51426 0x16e4464832100f2)) (q (w 0x1e669d869b1b36 0xe54315c02113d5 0x35cc413471393da 0x1e4c43a8b6b15fe) (w 0x21d443086830f42 0x16a42d383b50c12 0xc8438982df029a 0x195423f80c900f2)))))))) (q (q (q (q (q (q (q (w 0x366c2dc87730672 0x34ec4648c250d36 0x1b2c1de86ae8e27 0x1dc103820905fa) (w 0x494260827706d2 0x20343ee88351726 0x70462e886910a6 0x1d443c9876b0d8a)) (q (w 0x1e8c3d087a70f52 0x1074103c8750d06 0x53416f82e3168e 0x169446b85a90c12) (w 0x8b409d85b9058e 0xacc0ad89988413 0x329c1ca4277800e 0xb7c0a4806d0042))) (q (q (w 0x1824103406d800e 0xb8c116813b0b4e 0x4ec2d186488277 0x356c20e84790432) (w 0x9dc0368b47060a 0x11fc3898209079a 0x309419c80c90caa 0x232419082c70ee6)) (q (w 0x34ec49c800b0d36 0x1b603c8d9b0b72 0x36dc0bf86a706b5 0x34ec49c806d0056) (w 0x1b66cd85b91192 0x1e606588d11185 0x2ec401684071b15 0x32c46180790a0e)))) (q (q (q (w 0x194c2c68589140a 0x1b66cd869b00da 0x1fe440787750f89 0x201c3ba87bc8277) (w 0x1b6352806c8293 0x474103cdc905c1 0x118c23385a48413 0x1e4c0e08b6a84ef)) (q (w 0x11fc43a86810f42 0x18242d483b50caa 0x22cc1ab82e3029a 0x47408d89e305c2) (w 0x24e401785610192 0x16e434d82771a76 0xbf603685431b36 0xba1b4c9750d01))) (q (q (w 0xa410343959272 0xbf635382fc877b 0x81a389c90f0019 0x27b469948c986b6) (w 0x27fc46448d18c56 0x16340368a050196 0x1a946cd82fd0b12 0x6042d548d78d4e)) (q (w 0x2666248864892eb 0x2ec40bc82190ab2 0x32c65185ab040e 0x34231845908ce) (w 0x162c036856d13fe 0x16e417e85890b1a 0x1a9446b869b1b36 0x4741de44598d4e))))) (q (q (q (q (w 0x16342c484590192 0x1b66cd806d05fa 0xbf631983cb0b49 0x4d222cc34b17a1) (w 0xf1c4fa40ef81de 0x19522acc635001a 0x22ca46bc00d0b16 0x163401788cd0c6a)) (q (w 0x278e15a875e9167 0xbc1e686351429 0x1a4403649eb8016 0x3241a683bc93db) (w 0x2dae60b877a942b 0x2f466e2838f1b95 0x5e41538b9d1359 0x34ce1e68dca982f))) (q (q (w 0x141a236c62d08d9 0x54a316c2771b8a 0x1c3440c4d5b96a6 0x1c3643087bd100e) (w 0x95612a88fd06d5 0x17c21b5c2b319a9 0x3247ecaab16a6 0x17b23adc75b0f4a)) (q (w 0x2eb247ecaab11fa 0x134447d4b539b4e 0x95603a825491f7 0x1e4c3a884bf1431) (w 0x54c33544bf8f2e 0x35b426a82b51116 0x124c5a68067056a 0x17425c488b89aa)))) (q (q (q (w 0x1e1a66ac00d175b 0x10546b785070b1e 0x35b624985630c5e 0x36ea5fbc2f117ed) (w 0x326b7c5630aca 0xbc693cd2712f2 0x349c5d94d739766 0x33161a78cc49a4f)) (q (w 0x362e5aa852b1105 0x369e32a87811409 0x21e1a680c9010d 0x22446184ad0099) (w 0x124c00480cb1aba 0x31bc13984be9abb 0x20d43fe87b30fca 0x162c1e64c6f9022))) (q (q (w 0x37263198da89b77 0x13c386c70d1059 0x141c1c789f49ba7 0x3756345811511ba) (w 0x28126ebc1270f79 0x16aa6ecc65500c2 0x124c6ec4ddb82ee 0x162c17e8d209bb3)) (q (w 0x158c2b28d329a43 0x23740108bae9a67 0x235a5d7cbdf0836 0x2be425984e500ba) (w 0x266416e48d78926 0x13d40da820b08fa 0x1a2446b8bed0a56 0x157c459861f005e)))))) (q (q (q (q (q (w 0xb7634885630aca 0x34a2459c12d1301 0x354a4c0cdc50b1a 0x116460683490c66) (w 0xbf62c582fc8c67 0x85432481e71afd 0x115422e85ab0306 0x314c00680cb0a0e)) (q (w 0x2666017849317da 0x266427f88c31301 0x1a2c1a6802f05fa 0xb7422c86330c3e) (w 0x2aac69042dd8926 0x362a17ec459197e 0x323430f8dcb13ea 0xbf42b18565072a))) (q (q (w 0xb7624982dd1556 0xbf624988c31265 0xba22cc34b1995 0xb72319c58b1132) (w 0x20d216ec69118ae 0x16aa410c8211936 0x5dc2d388999b76 0x39c05249998c6a)) (q (w 0x30fc69582bf09ca 0xe240c084b5019a 0x27d42d38ccf0a0a 0x124c004858b17a2) (w 0x10dc3244bd18036 0x7cc46b83ad1676 0xb745e883cd0b56 0x1a442af899913d6)))) (q (q (q (w 0x187c686802f0d32 0x201a0f9c5650ac6 0x19743eb88d784fe 0x774101818110e2) (w 0x82c23e86490d12 0x26640f98bed0a56 0x15942b18d0d005e 0x7ce30f86910abe)) (q (w 0x361a4f5cd1f0d15 0x7a25f4cbe900c2 0x646109837f0322 0x1a2a64dca051509) (w 0x13fc5558d1f0c3e 0x32fe0f982dd0926 0x2662690cc950cb9 0x361a694c3531b92))) (q (q (w 0x31dc694897b054a 0x124c5ef8507022a 0x1a2c68682dd0d22 0x11742d54d5383e6) (w 0x34a41a78179005e 0xac6ea4d298d16 0xb746948d529aff 0x124c0f98d0d1afe)) (q (w 0x7f41e685aa9aa7 0x361e34583531b92 0x21c46c5c7c70cb9 0x245f48d869b77) (w 0x361c2c5877297d3 0x35ca6c3c68b1b92 0x36ec5f48d87069e 0x1a2c34c8d7f1aa6))))) (q (q (q (q (w 0x34340f982dd0926 0x32fc296852b0d22 0x32fc2958a8d0c3e 0x300c32e41f38926) (w 0x7ce34b81f2951b 0x17aa5f4c5890c75 0xf342d681f70c82 0x18a42c48be9082e)) (q (w 0x2fa45e88d3297d3 0x22f43c186991686 0xb7434885630aca 0x1e0e0f986290b12) (w 0x17ac69a81bb0305 0x16f4320811506a2 0x16b42d2874b03fa 0x30d41d78d3d079a))) (q (q (w 0x162416e84930f06 0x16b20ddc1f30c52 0x30d408a83cd0e96 0x157c47688a116c2) (w 0x124c0f981bb0a4a 0x7ce06388dc8377 0xbc0df88cd05b1 0xb76442865c83fb)) (q (w 0x8540d581e50c91 0x1e0e4d3883e8abf 0x1a4443881bb1ac5 0x189c1a5868a8377) (w 0x269e2d8883e91db 0x2d0e41a892b0fed 0x233a3fbc8210fed 0x303456286270c4a)))) (q (q (q (w 0x75c0f08b5c9043 0x2a5c28384550c92 0x25520f0c0cb00f2 0x1424554495588d6) (w 0x2d764948808952f 0x2f4610a815f0355 0x21c2410c3491041 0x35843ed4be98d22)) (q (w 0x1f6e4058d8911be 0x1fd464f8a7d13dd 0x300e14d826694fb 0x192264fc59f0759) (w 0xc2a0ebc5ed03ae 0x2be2185c52d0c06 0x180e249850114fe 0x18bc20a88d91ad9))) (q (q (w 0x32fc1858d7c997f 0x21ca185c1ed160e 0x277c6664cbf8d1e 0x13fc280840f017a) (w 0x170c0d14d0d96c2 0x12cc59b8af89a67 0xdec4c54b378926 0x134c25a437986f2)) (q (w 0xeac59b44b580ba 0x31ac0a44d538042 0xf1c1cc4149900e 0x10a4211857098d7) (w 0x282e1c78a0a8853 0x19526b0c3970019 0x54432a4d6d872e 0x35ce5a381fc82a3))))))) (q (q (q (q (q (q (w 0x236e093827911b5 0x6ec26980071ab9 0x124c6ba86029abb 0x27a615b89e89afb) (w 0x361e22e838f11b9 0xd4c1878373048d 0x30b21b9cce507be 0x35f40dd4c2d869e)) (q (w 0xac20a8bb29afb 0x2eb62698bac9b13 0x1fba5f3c49117cd 0x5456441498292) (w 0x79c0f2896c9b93 0x13f610784fc9bab 0x3a42828d6d0835 0x124c59b8d5315f2))) (q (q (w 0x32074c5630376 0x2cde635892d02fa 0x3272330cbfd0cc1 0x237c3e04c9d985a) (w 0x1fbc30e88729aa7 0x377e22c80e89bbb 0x377259bca05166d 0x12e402788731912)) (q (w 0x3776442895f09a6 0x339e67382bf0151 0x2e9a6eec5091bb9 0x2a326f0c2a5002a) (w 0x27e46164ddd9bba 0x2cdc3308ddd1bc2 0x315c3478ddf10e2 0x6ec07484f30d22)))) (q (q (q (w 0x3a645e86990926 0x192415f83eb1315 0x54c105817b02de 0x1b5c18f8ad91a5e) (w 0xd2c0fe80c3037e 0x15942b1868f0d22 0x6fe0dd84d30c4e 0x2a459a8015057d)) (q (w 0xafe26989f703fb 0x28fc26981bf1a25 0x30ec0dd83a7001a 0x2a3443841bf81d2) (w 0x33ce1a78cf29317 0x1a440df89f91316 0x3a40dd83a7001a 0x5ec10141bf8d32))) (q (q (w 0xd2c0dc417b869e 0x20cc6a9880a8373 0x261c3878a8d103e 0x1a6456c82bf0e1f) (w 0x82c0d9817b0372 0x14bc5f684f50962 0x189c00681bf0a12 0x3a41d386910d1e)) (q (w 0xb62074c8bd0376 0x99c136824103ee 0x35820dcc34b1316 0x333c386865519e6) (w 0x27e434884930372 0x2be402781bb1a82 0x2aa20dcc69901d2 0x219c43e857112de))))) (q (q (q (q (w 0xfd40dfc46b0cba 0x30b45af826f002e 0x1c3c32a834f04ce 0x2cdc62b84590d32) (w 0x124c0dc850909e6 0x1a442b185430d1e 0x3a40dd8d4113f2 0x187c2dd85aa8373)) (q (w 0x158c0dc802e8483 0x1a6416141b98aca 0x2cc465d824702b6 0x30ec6b589f919e6) (w 0x35cc68786910926 0x6ec1d583a7001a 0x1c3a15fc5630aca 0x2b644fb83eb166a))) (q (q (w 0x32840bd81530c92 0x82c0ae81b317ce 0xafc284852f17da 0x189c0068d731a1e) (w 0x15942b1868f0d22 0x6e41d583a701d2 0x18aa074c8bd0376 0xd2c16d841b0d32)) (q (w 0x2434780cb16ae 0x1c34662896082f7 0xbc57c804f0082 0x3a425a85630aca) (w 0x19220d9c4930376 0xd3c64e41b987c6 0xbc0bd81b2857f 0x1a642b180e90aca)))) (q (q (q (w 0x12e44e283e68367 0x90464b82c50406 0xafc2dd8c110302 0x2eb43878961069e) (w 0x1a3c0dd86910926 0x2422c85090c4e 0x6cc5f6820b000e 0x158c2b280e9005e)) (q (w 0x6e412041b38d32 0x28344b085bb0302 0x12e40268be70416 0x1846a08bed09ea) (w 0x6ec24981b30f4a 0x1594074802f0c4e 0xc8c38c41b38ac6 0x1fd440f887d1016))) (q (q (w 0xafc0b38c6f151a 0x17cc0ee86890406 0x150c5ff8d1307d2 0x1a443478a3f0c4e) (w 0x82c02380b102f6 0xeac61d80c1004a 0x3a401781bb0366 0x5ee34c85630aca)) (q (w 0x6e60bb80150349 0x16ac0f283dd0c91 0x36ec10581770372 0x1a4462b84930e52) (w 0x2fb40d981bb0c4e 0x158c2b2802f0012 0x9060bd80e9000e 0x80c1ee81dd0c91)))))) (q (q (q (q (q (w 0xd3c4b081810b56 0x2fb410581bb0c4e 0x1a3c120870e8587 0x5ec16184590a12) (w 0x158c2b2802f0366 0x1a643488c5701d2 0x192413781be82f7 0x11641058be7157a)) (q (w 0x124c6b5850917da 0xbc313854318ae 0x6cc1d585630aca 0x184348868f0376) (w 0xfa20dfc0e902f6 0x304012820b1baa 0xeac61d8b571a26 0x1a3c0df870e8483))) (q (q (w 0x90416184590a12 0x6cc3138a3f02f6 0x3a42b18565005e 0x1a6434881bb18ae) (w 0x23b20bdcd7d01d3 0x198443841b381d2 0x9062698610837f 0x1a6434781bf0e1e)) (q (w 0x361c4fa8d970a12 0x2ecc20d852f019a 0xa407484930366 0x189c016817b0a56) (w 0xb0e34881bb18ae 0xb1609a84d319cd 0x252c46e8c770e1e 0x6cc6cb82c30012)))) (q (q (q (w 0x1a640bd85090a5e 0x124c01680290c4e 0x1a4434780e90376 0x6ce23b8d3082f7) (w 0x13fc28080c9005e 0xb7443842c38926 0xc8e1a6868a85bb 0xb0c5f6882105b9)) (q (w 0x1a4462b817b09a6 0x141a161c0e90376 0xb7603c80cb0366 0x20cc3e08caf1015) (w 0x86c12a43dd90fa 0x20cc3e0880b024e 0x1574546886710fa 0x1a2c12ac3210fde))) (q (q (w 0x3a4161868f181a 0x118401743e78d22 0x13fc28080c907ce 0x106e0bd80e90926) (w 0x6ec2498d5d05b9 0x21c01742dd8d1e 0x208416e83e70c4a 0xb0c20d852f17da)) (q (w 0x5ec074869118ae 0x25143de40878d32 0x348c53e87c08587 0xd4c34542dd9066) (w 0xf9e074868a86a7 0x45420dcd870a0d 0x35fc0df824107ce 0x1a4462b849306a6))))) (q (q (q (q (w 0x6ec043817b01d2 0x5431e83fa810f 0x315c043861f037e 0x21e0dd84d30d22) (w 0xfcc00a83c9037d 0x6fa120c47707f6 0x1a2c30f863d1b92 0x21c120802f06a2)) (q (w 0x5ec074869118ae 0x1c3a043c1bb09a6 0x2fc20bdc68f0d22 0x1c8c54a424182f2) (w 0x21f441987c1195a 0xd4e43387f5103e 0xd4c161c2c30fdd 0xb0c43843e78642))) (q (q (w 0xba043c0870d22 0x11dc324445983e6 0x21e34c8086896b 0x134c1fc8015037d) (w 0x9542498ce489eb 0x11744c0847709ea 0x124c27f88c31076 0x21c348868f18ae)) (q (w 0x9560748c0d0376 0x30fc0458c5f03c1 0x786606868f0926 0xc8454683dd0fe9) (w 0xc8c0f082c50d16 0x14242978bed0962 0x3a462b8c0d04aa 0x21c1d586910d1e)))) (q (q (q (w 0x189458241e18376 0x124c0f08cdb0c4e 0x2e020f0c08701d2 0x6ec04381e11a1e) (w 0xf76348898a84ab 0x219a27acb4310f9 0xc8427a82c305ba 0x1404058825519ca)) (q (w 0x1a3c34880e90926 0xb1212ac08703c2 0xb162498c81175e 0x2fc469382631729) (w 0x5423481bf09f2 0x29c01783e107d6 0xf7c09a82c5069e 0x1a4462b84930d16))) (q (q (w 0x343c0dd83a701d2 0x954255852f03c2 0xf9c34540a7810e 0x3a412a8509014e) (w 0x29e0f086910d1e 0x9b212ac0151669 0x3412a817b02e2 0xbc0df845907be)) (q (w 0x141c5ef8d8f0a12 0x336c313862509fe 0x78468780a70c3e 0xe9c07486910926) (w 0x21e34c81bb010e 0x124c0dd8d6b07b9 0x27ac0748c0d010e 0x53c2c940a781d2)))))))))) (q (q (q (q (q (w 0x1c3432a826d072e 0x189c31288cf1a3e 0x13c59480a70c3e 0x3a428084ff15f2) (w 0x124c04381bb1ad6 0x336c606898a814f 0x35ac07484ff014e 0x1a4424980870376)) (q (w 0x339412e877a82f7 0xdcc4a78c1b17e2 0x11740168cdb0756 0x35ac27f883b1652) (w 0x343c24985010376 0x19540a5824a837f 0x6fc3c68c991662 0x20ec015817b1a1e))) (q (q (w 0x124c27f8501014e 0x21c074869118ae 0x1a44410898a814f 0x35040538bed01d2) (w 0x1c3a0a5c1bb010e 0x21c6a080a70a12 0x1a44347814b0376 0x12b4643801682f7)) (q (w 0x361c0d9815d07ea 0x2fb45d980cd001a 0x124c20884771a82 0x9746c140cd8a5e) (w 0x25840308bf10482 0x1a2c1a8802f019a 0x321a066c1bb1b2e 0xfd4256801702be)))) (q (q (q (w 0x189431e8b5f07e6 0x5ec32a80cd0c3e 0x3a43488c570926 0x21c6a080a717da) (w 0x1922066c14b0376 0x2cd45f3820b07d6 0x2fb42978135005e 0x124c1d38baf0962)) (q (w 0x52c1ef868a8297 0x8043488c570926 0x6ec06683a70962 0x21c0538bed0a56) (w 0x12c41008da901d2 0x14ac0dd80cd074e 0x3a404380a717da 0x207c3ed88328297))) (q (q (w 0x2a5c3cb8711185e 0x1e245bd826f14de 0x18942838bdf1b1e 0x52c30f8cdb0c4e) (w 0x1a4434784ab0926 0x3341d384b10402 0x29c5f6852b0376 0x142438780e9010e)) (q (w 0x12c410086910d1e 0x14ac0dd80cd074e 0x52e04380a717da 0x19241ef8477005d) (w 0x6ec2498d970d16 0x2f7c4c788b882bb 0x187c66d86250b26 0x19545f3897f02ba))))) (q (q (q (q (w 0xe9c25882010296 0x29c5f6852b019a 0x1a440dd8c570926 0x21e34c808701d2) (w 0x17c25d40a7959a 0x25dc0ce8025001a 0x33624986450416 0x3a60dd84931ae9)) (q (w 0x333c02f84171521 0x21c05384930976 0x52e0608a7480bf 0x58c25d84fd1ba5) (w 0x944bb81b703d2 0x334074805f13be 0x21c22186190926 0x29c18c85650376))) (q (q (w 0x17e45e86890d1e 0x2fb42798a211179 0x52a02fc08700be 0x940068d77026e) (w 0x110c322820b12ee 0x35dc6b4800c819b 0xafc38640e997fe 0x3425b804f0082)) (q (w 0x124c4ef897707d2 0xe9c07480a70c32 0x6ec043856500be 0x52c548415d8d22) (w 0xc64066849302ba 0x3a409b868f014e 0x6ec043805f074e 0x13cc510405f8aca)))) (q (q (w 0x22f402f80a797da 0x1564505405f810e 0x12ec3d2875b199e 0x124c2b58b070376) (w 0x9410583e8819b 0x9bc52040e993be 0x1345068425026f 0x18425b80e90182)) (q (w 0x15ac06683a7001a 0x315c22186190d12 0x6ec6b58691010e 0x21c053849300be) (w 0x1dca02fc699117a 0xa40168c350b12 0x14f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2804229396314603143186),(7,1121522766086627540),(14,224855228514332),(19,940872817863847750216039440414),(25,309516143314092372867127189563),(29,188022796804115),(31,127242468005662085500534803),(40,1531274456545533971),(47,1148541065248858325),(53,65289853518029061671288978),(54,1144051209248342203),(60,70730351788228314702241939),(61,23576045938027306682605586),(67,1148546562874106069),(74,1787965339641208866),(77,855784545655660693),(80,8191345281054136459435),(83,9408897951063156179119),(86,7969853728537095381128),(98,873801142920011931),(111,126941897095516477280682037),(116,589330491098549143144066572444),(119,8265006137317552038046),(121,17175572671516862674354585135104748418322952064798150337036370),(127,756674562896650293),(130,210015244001311),(132,14094852773211955413023),(134,75263491403740715653734536),(145,12986944728738600329247),(146,12986944728738130567197),(153,68010047216050380687458440),(155,2031801),(157,93701122785877303921459262),(161,1342132618984276011),(162,129358678485806842428817443),(164,11437846119095173808280),(168,14094262435),(169,129758010237125),(172,1315105519970877477),(180,11437553318590417281059),(194,75264118629069118711808150),(197,6490680577825688097965428208623653),(200,4787126568747871563520468321624224),(206,1062978719441445059),(216,1144037462735388731),(220,574474001110883039772300050585),(221,140202431127752),(224,1711491017931202620),(227,864791195288543289),(232,8191345281054136434850),(235,71939794188746696544567469),(237,8707921672961711906989),(246,8670969634171584471212),(249,579423041849166354041235824787),(252,103366643802266),(254,337596001462108103992989303615150395408532),(259,8633932013241286017178),(260,70730388537581479883169946),(277,309514632083017362537793937460),(299,767580858404659458988239634470),(309,7010591510957521100953),(315,1044962122311393487),(324,1400688209763508283),(342,959372836119945369),(343,1121502422705283220),(353,12080840825),(372,11363613216609780801565),(374,114859537981652103437107245),(375,1711436584387567645),(379,1711436584051974189),(381,22971952030670855738851356),(382,8523395682132066738363),(384,112163139592379),(385,8560329705973391835302),(388,1139540462862295221),(389,9408897945564792660155),(390,1139541013624758459),(391,112163139592373),(394,139101912670389),(396,1135012671898730676),(397,14228742341),(401,1148548761762881695),(409,23576414949485369715179550),(410,869298094726373530),(425,41875712459461728512926453596160753726),(426,1144019871287689398),(427,1040435979809480854),(436,4686036005155095937084),(437,1121499123700572329),(439,96717644530287597978984473),(444,65289115553682823056662664),(448,1032497610029993780726429556818),(450,115758226319839991343521842),(458,1044962120968724638),(463,12544348966810664149065),(465,3099395315892465532956),(471,8670969634170376544442),(472,38388006895667805359087657),(473,130306356609221),(476,1540300897052647497),(478,8633932013240480686234),(490,104465954168855),(502,1144028117624897718),(503,4685954936513512513558),(513,7343049350197241128486661276581930),(521,932356736383549611),(525,8634076146023964139674),(532,1585320401457225797),(545,1058466323251175625),(548,1008898684031033397),(549,14094897809208430526543),(550,66196547882735085817086099),(552,8670960626971926872218),(553,58488567355925535639224927048329166878),(555,114912388505794),(556,579423041849166354041235947667),(566,8671014676765800259753),(567,12987070831177568460873),(578,4612100382032457539620),(579,15386372533259505950771),(581,7822369847941442863256),(583,218259165700130),(584,15906611389),(590,119860996235427),(599,1540287703718469705),(602,8781713156155048009904),(607,14056842353321668034585),(611,475425196777588976188991881266),(631,12765709898993914953754),(638,8781505963632006348969),(646,12986944728738533318729),(653,11437274093764252966950),(656,1544804497686536247),(659,9298158932676165722259),(660,76776087713464979857784984),(666,123709890928812),(668,954871434978828435),(670,139103053717676),(679,12987079838375816536096),(680,1720444883153936415),(682,1720444883556851791),(684,77077581330124837706023058),(687,71939646493170526301003912),(691,139653010940122),(693,15772303523),(699,869298094457921684),(700,1585320401322909727),(718,13209012799739688190056),(719,1135019818925662394),(726,1148547113099509926),(730,126457260343401),(735,105561639608375),(749,38387453542908282603651134),(750,2878034374362090684444),(751,216058464321554),(768,139104127639708),(769,67103500542409780936212632),(775,8560302670631597842585),(777,4686035998007666130964),(778,4095654622004349616158),(782,37782326334113491792052244),(789,1135019818925662388),(790,70126220951344472349335706),(793,69823546702512806597869726),(797,129208254480586),(803,1049465171914481850),(806,11437553318590417354777),(808,235302065684530),(813,1058466322579832990),(815,66525352886313),(818,76473229078274965308424379),(820,127007687458962),(835,9335110967618673533075),(855,213859441066002),(856,12544200348022960726041),(857,38387453335714659312222246),(858,216059135492124),(859,218257487577106),(860,220456510832658),(861,222655534088210),(862,220457182003228),(863,224855362748446),(864,3121461),(865,187475121897532),(866,3547457),(867,1544788004811014176),(868,3252489),(869,213310356422684),(870,3416427),(871,217708402933788),(872,227055728476210),(873,222656205258780),(874,231453774987314),(875,9298226471827102138524),(876,3449141),(877,217708537167902),(878,441404446032314418),(879,2576175524320915724159657292742676),(880,7121298999747328417952),(881,3514711),(883,3219733),(884,3252501),(886,8043757814362546061384),(888,3449113),(889,2810137),(890,3186971),(891,3219739),(892,115759333137980367646924825),(894,23576414872910430543773720),(896,3137883),(897,161083554103324),(898,3252519),(900,3416373),(901,65289410679062857581273236),(904,3449143),(905,8080547707078648873122),(906,3383611),(907,3416379),(909,1711436585125765173),(910,3383639),(911,8781708649257691111597),(916,1053968770736341154),(917,3383643),(918,38386272807148185243189276),(919,2761029),(920,792320013149539043741066928153),(922,846777897163497635),(924,3449161),(925,3187019),(926,10441334570166161858626),(928,38387342839920344382963744),(931,1535780805556273184),(932,3449173),(933,113262516822174),(934,29319919527916864939679769),(936,3449175),(938,3416411),(939,12654718653737749102600),(940,229254751731762),(943,1121523314298650777),(945,1121523315104096440),(949,3514721),(950,103915124465826),(951,3449191),(952,3481959),(954,1396149973036736537),(957,828761848514101396),(958,1711436584052072501),(959,9408897943914786971846),(960,959367887847751827),(961,13422764135),(962,136901613240344),(963,986394983572717723),(965,124259109716130),(967,1148531167496429742),(969,3416445),(970,623989487689483388551901577412),(974,1121499123834806441),(975,981884784526180375),(978,8117553797861740028051),(995,864790095776915513),(996,819747501359702073),(1005,6288161064911564122943093981323323),(1009,115459500160689885913268276),(1017,9371999958213174616116),(1019,777502514082242027074183741466),(1033,940910600448620948668271771720),(1035,7708187226882000566744796921299024),(1052,71032767724088454567911571),(1074,628944875251318076495273345182),(1085,75264303276668684913254568),(1087,1144050659827318879),(1089,8117553791814291906722),(1090,864791196093849657),(1091,1720480622986649694),(1092,959373385405841557),(1093,1121516718034165913),(1094,828761848581218452),(1095,7859263336088862007444),(1096,65288746528717261354745992),(1097,7748506298356499398804),(1098,215509513912350),(1099,2877989338365145890834),(1100,71939646596776959445368998),(1101,1711436585125814325),(1102,1720444884026351671),(1103,869299194237984922),(1104,9408897944465281007823),(1105,2761035),(1106,3383607),(1107,2804202360970796040210),(1108,445704358009850681291379720230),(1109,140203773485214),(1110,4686036011202611159105),(1111,8781708649255677542556),(1112,139101912670395),(1113,58337681405927365620785305),(1114,14698569890),(1115,70126073332352037504467080),(1117,15772475602),(1118,140202699612334),(1119,423388948212531220),(1120,571991791252185129),(1121,999920078253678739),(1122,66499000698568177783922842),(1123,995399983804162202),(1124,5152311453301249089187822940962970),(1125,102765631471777038054629458),(1126,140201558532283),(1128,2810212436533122768864989873028577424567599251),(1129,129208120066218),(1130,16040911006),(1131,100063678767145),(1132,1071985917487964323),(1133,10330613566179022938132),(1134,70730351788228314702299290),(1135,1396151622572630041),(1136,3137879),(1137,1711436584387829820),(1138,3383679),(1139,1121523865061073065),(1140,3416405),(1141,1724929240522702916),(1143,869299193969549462),(1144,1720444883154198590),(1145,8117540287063797637315),(1146,1711436584052072507),(1147,1121500773102297238),(1148,227057674731582),(1149,1121513418693976233),(1150,1071985917353828522),(1151,13208440772759499882534),(1152,76775054641742661075501208),(1153,210015244525630),(1154,1148521271623344282),(1155,8781695141208057634985),(1156,869297544769233046),(1157,3121493),(1158,169882935853116),(1159,986392784549527699),(1160,1121523865061089461),(1161,11585118262331840045082),(1162,623997042110562684064340893751),(1163,13208364209916567371849),(1164,210562785624134),(1165,4685936918815662743614),(1166,1720444882952658999),(1167,1720444883153985591),(1168,3137917),(1169,4686036005156035461182),(1170,101167350997015),(1171,1720444883153936439),(1172,8120705079),(1173,8120705077),(1174,1148544913740734630),(1175,71939646596776409353797790),(1176,1139516820946329748),(1177,15503868050),(1178,70126220951332925597876386),(1179,869299193969500329),(1180,127558852403363),(1181,70126220762173494508462216),(1182,70126220802705891154796680),(1183,999920078253891738),(1184,6752323574330410852500),(1185,1540287703718445129),(1186,8120606745),(1187,26106028066),(1188,210015244632161),(1190,1044962120432017571),(1191,1071983718196240547),(1192,186923151433748),(1193,186923151433796),(1194,1062977067220328529),(1195,1540282755110592537),(1196,12986944728738600329241),(1197,3468357216764927860761),(1198,8120705049),(1199,102266796671027),(1201,1071986469458731210),(1202,918840439003750548),(1203,3137847),(1204,8818602137952919707802),(1205,1071985916682657955),(1206,959370086870974611),(1208,4612122919274463854624),(1209,4686036005156035477596),(1210,8781695141206178586799),(1211,1062978719373877406),(1212,1040445327000658083),(1213,1040432681274646678),(1214,106389346379243693456040007),(1217,71032767728592055201939643),(1218,37782326356634788598030358),(1220,188574767890526),(1222,11363464597822077575204),(1224,71939646596765414036332702),(1225,106389051217826614434390085),(1226,11437445232199628939305),(1227,106115154305177),(1228,77077581330127588162920617),(1229,9371950397727291424942),(1230,106115557154982),(1231,8707908147868977348784),(1232,5679629346612556948573374094950420),(1233,210015244181535),(1234,1891580569482674205),(1235,109959283810407),(1236,14094177263506634293307),(1237,14094177263506634424379),(1238,1040435979876753577),(1239,119860995194963),(1240,122609372348567),(1241,15200369335909667225608),(1242,70124486750212318741995656),(1243,1058450378654703779),(1244,1720444883825385566),(1245,1121515067961434281),(1246,1932165742687141920),(1247,1711436585126076507),(1248,855787295844130979),(1249,60755311598650549368701076),(1250,12080996517),(1251,1540282753298620441),(1252,8523206504556082290853),(1253,1544803397839364149),(1254,188574633525308),(1255,1008926177526521949),(1256,7158192487895150117023),(1257,113263322398919),(1258,1139539913106489500),(1259,1720444883153903647),(1260,14228603000),(1261,1711436584387518493),(1262,1139539911093215405),(1263,15906726044),(1264,16040943774),(1265,1121523314298626201),(1266,9408902456311715422415),(1267,1035927981531652261),(1268,65289410719595254227607702),(1270,136903896236219),(1271,96717644530288698296016921),(1272,123159933067357),(1273,819747501359243321),(1274,1071984270166769859),(1277,574473698252265855907775398024),(1278,15772328131),(1279,139653010940079),(1280,1720444882952609847),(1281,14094177265709348806750),(1282,15504007314),(1283,105565331120191),(1284,1144019870682701883),(1286,122607761555607),(1287,1071983720075436230),(1288,8117553787416043864223),(1289,1071985916481134748),(1290,9408893440313749946527),(1291,9371954915616207380573),(1292,1540282754305286169),(1293,959372835851509917),(1294,8560293671679284551816),(1295,9150593986731625611357),(1296,129206173687981),(1297,139653010899039),(1298,105565599555647),(1299,188022797328406),(1300,98967321780281),(1301,188022797180995),(1302,15034171487),(1303,981883681323606068),(1304,22971951954095916701679640),(1305,572011034853228594),(1306,11437553315291949621270),(1307,1932097572764876880),(1308,213860716535842),(1309,12175328514744127152194),(1310,129208187412678),(1311,128657827389637),(1312,2031672),(1313,2804103279580172009500),(1314,756688303973269527),(1315,96718677547956825762406441),(1316,188022797279254),(1317,1071986469458256035),(1318,58487999441028388103494615459036364824),(1319,9371810782839703584831),(1320,113262651236535),(1321,102266125508775),(1322,1540300898059329558),(1323,209465488711742),(1324,1585320401322893343),(1325,490950638600290332),(1326,1121523315103957145),(1327,14056855885013754322969),(1328,29017651170518961221894172),(1329,209465488687166),(1330,1144037464950333535),(1331,66801121355896757796634760),(1332,14757683507487614107671),(1333,309514328670826708680757927961),(1334,123159329726664),(1335,9298276032313254281340),(1336,63478344985927296229721284363619360796),(1337,986394981894971547),(1339,136904701575352),(1340,1765480878152605755),(1341,1751970081485447198),(1343,98966449619093),(1344,136902688047257),(1345,520009945263114716914978925390040601427992),(1346,15168397525),(1347,990912328639266975),(1348,1022439721631121555),(1349,15385007945872021471258),(1350,105565331325049),(1351,71939646596776409353871506),(1352,129206710714514),(1353,93696436758871651297673241),(1356,15168397459),(1357,92367097372725),(1358,1053954476615459010),(1359,117112149917858),(1360,1720444882952659003),(1361,2892123),(1362,188022797279302),(1363,2039932),(1364,1711473424000327772),(1365,13624737989),(1366,14020088499305101877301),(1367,8818588603513128140936),(1368,13624737991),(1369,1013430327178862740),(1370,12765570287955625025562),(1371,14630772831),(1372,131405465313438),(1373,1058473471284887718),(1374,623988580810597178802244591769),(1375,9187518980837935972488),(1376,1121500773102297254),(1377,11363640238757300838436),(1378,104466155413658),(1379,1143997876691984407),(1380,70126184012814281074090120),(1381,8560302678878136615048),(1383,12544222869319833788441),(1384,70126184012815930005946504),(1385,138554371817629),(1386,959370087072440473),(1387,1121513417821560985),(1389,4543811930510723900533779375227016),(1390,990912328840634522),(1391,1585355586030780508),(1392,70125113998057619821199513),(1393,4612122914324849532953),(1394,554662426678488025538321612936),(1395,8560158546095726952584),(1396,1004406083547381919),(1397,93696436785893249061896230),(1398,1062978720179380399),(1399,869295345141883030),(1400,71939609532131683140452521),(1401,186922681475101),(1402,1540282755110592543),(1403,7748737179928536761279703933476946),(1404,990912328840544404),(1405,71939794188730202393526444),(1406,37782916629923850497703956),(1407,14020390286112150265941),(1408,1121523315305283753),(1409,441404446233641010),(1411,1148547112294113455),(1412,9372022455321329320094),(1413,71335294362929935181734050),(1414,1058450378587496602),(1415,1531292598890307604),(1416,1711436583985127484),(1417,8486331036854419472534),(1418,1148547112294277310),(1419,14094321384196227981422),(1420,1531292599292960836),(1421,188022998654998),(1422,210015244476478),(1423,188025011920918),(1424,1720444883825385534),(1425,188022998655046),(1426,1540287703919845449),(1427,1071983720075288745),(1428,10403119255),(1429,1585336894333091920),(1430,9187325324954648723604),(1431,102266259726501),(1433,119860593516741),(1436,210015244632155),(1437,130305551278274),(1438,995399983804268701),(1439,767592343199653063989620260905),(1440,828762947891429522),(1442,1121523315305259177),(1443,112162871140533),(1444,918837140670292132),(1445,1062978718233223331),(1446,8117540287063797440665),(1447,57430913249739798144680103),(1448,29621708125840470060711961),(1449,4612122903329330618393),(1450,124808261599429),(1451,990912328102273171),(1452,124808798503109),(1453,197370860912737),(1454,1035927977974349889),(1456,1058467972988494019),(1457,14131340990727144865978),(1458,4686036004055584088123),(1459,574474002033296809600184819878),(1460,623989487468014358431043412062),(1461,64079857656638373778096274),(1462,1071985919097937995),(1463,1891617409095147612),(1464,14093884482799194873911),(1465,940910600670035927345384603750),(1466,94569275646117),(1467,4686036005154961473596),(1468,11437233557519181594646),(1469,7859218298442515480729),(1470,855785096552456355),(1471,8781713157805590405283),(1473,959366237774971033),(1474,4612172439626495467540),(1475,878304192523108507),(1476,4685909895567825682454),(1477,1148520721666203814),(1478,12987079853770187432016),(1479,101167216959509),(1480,115459537040667785749848158),(1481,103372529658063901541802006),(1483,8560262141533687939208),(1484,7416419876731041923225),(1485,122608969900226),(1486,70126220951329077441519782),(1487,11474739607242592477278),(1488,574473699432992604957456220296),(1489,9298023808193998979221),(1490,70124486763723117825433736),(1491,8560118013149727498376),(1492,76170591776986187913904325),(1493,9298167940976408666268),(1496,1135030266232471725),(1498,7084410014100092207255),(1499,4612172461069388365874),(1500,4706088536082561923127191480320136),(1501,959373384130732181),(1502,8376949635118416150647697652203550),(1503,4686035996358868475963),(1504,70126220762172394527023240),(1505,873787398823288983),(1506,11437553315291882373142),(1507,9371999958215322099796),(1508,16040845503),(1509,8781713156155115036847),(1510,8670969634170376511647),(1511,1711436585126027349),(1512,8560118012050081652872),(1513,7600959387705820774551),(1514,9187550532427431878822),(1515,119860459299015),(1516,71939794188730202729169068),(1517,71335294344902343740719266),(1518,10201538625),(1519,8191340772507713486999),(1520,1067454278904684692),(1521,9298154414233064259749),(1522,1067477920552427668),(1524,2089080),(1525,7859141737248313286809),(1526,121510733455532),(1527,14094456525172545388606),(1529,127007486189734),(1530,67103500542408131735937196),(1531,4612100385330925314068),(1532,32946032777861764011687964),(1533,9150593986731289845845),(1534,126455112474729),(1536,77077802492885442609070226),(1537,855784546662293654),(1538,1121513418693992617),(1539,136901614297225),(1540,9371508999878261571646),(1541,8781708641010212880551),(1542,1148548761762881719),(1543,5030592242923662081461603888447636),(1545,71939646596776409353871518),(1546,1878069771338784859),(1547,9187523510829667770537),(1548,855784546662473897),(1549,1040432131384615062),(1550,101167217672253),(1551,1040435979809628329),(1552,8707921669112951423148),(1553,927846539149631662),(1554,113262516986039),(1555,1058449279075852442),(1556,58337459986447837324140680),(1557,9408879922918737649830),(1559,126455112474680),(1560,1053964920901877919),(1561,6936804533563641110676),(1563,574472490285780533497394913416),(1564,70730278001252019864117402),(1566,8523265057948307865736),(1567,12215083159),(1568,9371810785588482990238),(1569,102815747006615),(1570,8191345281055679774871),(1571,32946217245302501107204124),(1572,127008291594403),(1573,123159530414173),(1574,64080005230591513344573586),(1575,15033426015),(1576,17047486559),(1577,15503868067),(1578,2031720),(1579,2031849),(1580,8486367067297953923135),(1581,15705358435),(1582,1144052858850607199),(1584,1121499673456353443),(1585,1860092211435135070),(1586,959372836052836505),(1587,115461049885357062149365854),(1588,128658296529007),(1589,69823804956933137469309123),(1590,9408830389920309264538),(1592,1053968770869780564),(1593,824258248618221716),(1594,100065759666233),(1595,102265185853589),(1596,1144037463138140328),(1597,1008908582387703861),(1598,7158165462447820128407),(1599,846776247090618516),(1600,932350688801276086),(1601,9408830389920309264546),(1602,314474552489441271388800622617),(1604,105565196886077),(1605,58035080741394615225794622),(1606,113263121064133),(1607,66498890031626629506572450),(1608,1121520016971964612),(1609,616563659809334224336228516002),(1610,100067638714425),(1611,106663500767381),(1613,127008291594386),(1615,76169706220666913933467834),(1617,8117553783566612283539),(1618,8670969634721742938274),(1619,121508182917277),(1620,138552693194835),(1621,9371954898027645567102),(1624,130304208838818),(1625,71939277558298949392384158),(1626,8707921672961711890605),(1627,1711473423597674588),(1628,1121524414011711682),(1629,6863004037123065208978),(1630,7121298999747462635680),(1631,2089084),(1632,8265096208206829166646),(1633,1720480623255085150),(1635,122608030015637),(1636,7822257256847622438975),(1637,8228243272802927886523),(1638,589330793994154389098380648603),(1640,7859231816388424515733),(1641,139652204838995),(1642,65289853518029062610895001),(1643,11585118260682169860122),(1644,7084387493899240202298),(1646,138553499222109),(1647,864793395117137981),(1648,1116998272919437369),(1649,846777897163530409),(1652,1058450378587398298),(1653,7084405511049885106344),(1654,554661217752659401508989337659),(1655,103371644034197779305365586),(1656,1008889885857603607),(1657,1148518522038804630),(1658,103371643980144688172253238),(1659,7084387462558729584693),(1660,103371643899063402742136914),(1661,9298167936026860560442),(1662,106663500800151),(1663,8302025742199402438809),(1664,927842140230459543),(1665,14020390289414376366172),(1666,9298194964223439454301),(1667,138544975421525),(1668,8670929096825860694165),(1669,17114800252),(1670,71939757236705157638144159),(1671,8634062631925674623125),(1672,1040435979876753583),(1673,8117553799512148492474),(1674,12215287859),(1675,1040451924540219547),(1676,115460680869410794397229140),(1677,140203504943294),(1678,67103500542409780936261790),(1680,12215287929),(1682,70730241040197231972810914),(1684,347127563498322857428071639414548957831326),(1685,614085967448973810198726082741),(1686,1058470171944542364),(1689,69822882502621565881204900),(1690,999919528095088794),(1691,986405430275440794),(1692,11585118262331840045098),(1693,15168397474),(1694,9408897947763815891151),(1695,873798943896707223),(1697,8634112156673470488634),(1698,756688308402659385),(1699,927847638459932822),(1700,1908857),(1701,16979583071),(1702,1139540462862434485),(1703,959373384130699413),(1704,113262651236539),(1706,71333560148283137287602345),(1707,210564866211900),(1708,4686036004055584063548),(1709,1049463522445557957),(1711,1071985918628880557),(1713,15436677241),(1714,116560447037494),(1715,8634067138824910356628),(1717,8117526774615043907737),(1718,14094524611),(1719,9408843900717647716521),(1720,9335110967619613073595),(1724,873797844385079445),(1725,14020534418896909189245),(1728,106663836426386),(1730,1540357530626621534),(1732,71032583243131972063019154),(1733,105565197238393),(1734,188572821504050),(1736,58337681405931763935813792),(1737,105565196853305),(1738,98964167204921),(1739,1148548761762848943),(1740,1896085268621598742),(1741,136904634491092),(1742,139653682085999),(1743,136902687924377),(1744,15772377283),(1745,864774695164502069),(1746,8560262138234816569415),(1747,8523355144235513192616),(1749,810731500172943415),(1750,14351972229807048187922),(1751,9408839381175101743257),(1752,228704727506966),(1753,9187406393047214530718),(1754,1873567270283255867),(1755,1044962122311262374),(1756,37782510954696408232845337),(1757,136352328220840),(1758,14314907603774008893458),(1759,14094370921041806483550),(1760,1058466322848374930),(1761,71939794188730202729177243),(1762,1044962122311262411),(1763,9408974513905283350715),(1765,8560329705973794521246),(1766,1540370725571559494),(1767,1121523313560445097),(1768,1716011111039008838),(1771,83569393803297),(1772,1040451924741496981),(1773,8781695141206178521257),(1776,8560194574343392796825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc07480c11521 0x2d842808c771a3a 0xa40dd84430926 0x17c0438619160e) (w 0x3a65468352819b 0x1fd440f848510f9 0x174385826f0cba 0x5540b180e909a6)) (q (w 0x1f6a074c31903d2 0x197440f88330512 0x2dec55e8a6f04de 0x3a4030804d0112) (w 0x13e4006868b0642 0x28840db820b12ee 0x2fb44ef81351abe 0x29c06685090a5e))) (q (q (w 0xa458386991b2e 0x110c30c868f0926 0x1a440dd8c57010e 0x343401740a780be) (w 0x2284053805f0c32 0x24ba066c493010e 0x10540eb40e98b12 0x14bc4ef802f08ee)) (q (w 0x29c066861917da 0x21c34881bb18ae 0x134c02e81fc8297 0xd445da8a8d00bb) (w 0xd4a0aac68b021e 0x43c1a88bb500ba 0x340aa868b0642 0x6ec347830b0296)))) (q (q (q (w 0x1424053805f0d22 0x14bc4ef8a4b1abe 0x3345f680870c32 0x13408c868a80bb) (w 0x52c0068ccd00c2 0x6ec221849300ba 0x277c5258d5f00be 0x2fb404386190a5e)) (q (w 0x17634b8699019a 0x376a02fc1dd0395 0x17442540878b86 0x201c1a78c1e814f) (w 0xed42be86dd0446 0x20640bb80870b4e 0x33631a883f0fae 0x36ec0a5c5bd1331))) (q (q (w 0x23440fc41558ac6 0x2402e80cb0d1e 0x2714344820282bb 0x17c32441638c4e) (w 0xb041f2834f09fa 0x58c0dc81a51a66 0x189c1078177010e 0x15640ae8dbb1272)) (q (w 0x158c0aa8c571272 0x5565ee882c80bf 0x1f5c41f85b70cb1 0x158c0a5887102bb) (w 0x124421a8b568297 0x7c45a384790c92 0xd2c065890f05b6 0xa4432e41638c4e))))) (q (q (q (q (w 0x21c44168481019a 0x24e42ac81631096 0x17c0a583d318ae 0x214a02fc05d0a86) (w 0x3002066c81519da 0x269c436414b82ea 0x6ce02f8d6282f7 0x19d42bc82f308a5)) (q (w 0x1d3c3a887930ed2 0x210443e8519095e 0x6cc433883310ee 0x17c0f58543014e) (w 0x35bc44241b38d1e 0x6de6c5865d04de 0xb64010824315b5 0x6ac0fb816f1a4a))) (q (q (w 0x22c00a8b9917a2 0x2ff4107814b151a 0x58c32e865904de 0x315c3138565036e) (w 0x21c41a581b300be 0x52c0db89d88297 0x37843db416380ba 0xa4414988010fa2)) (q (w 0x5be413865d1252 0x1efc4048de10fb1 0x20bc4ae827b0522 0x1eec6f08804836f) (w 0x378440641b98faa 0x35ea0ddc7dd0f86 0x37843fd41bf8f26 0x6ec11587cb0f62)))) (q (q (q (w 0x19744ae827b0372 0x15fc019881c83af 0x9ec0eb81b90376 0x6dc2d9882d12ba) (w 0x8b40b7865d0cb2 0x315c2a1868f02c6 0x1740a589d90366 0x17e34c869100be)) (q (w 0x16bc2d3817d1a75 0x17c2c486310cb2 0x330447a414b90e2 0x209c494880082c7) (w 0x5f649487fa82df 0x1e4c40981630375 0x1d3c2d885b304f6 0x2a9432c865d12ba))) (q (q (w 0xa1c0eb89a682c7 0x196432e85b30b32 0x20b40be8b5d02c6 0x1c4607416382de) (w 0x6dc14d8c19009e 0x1fc44a88a490cba 0x24ac3a487510f7e 0x2dcc682879712ba)) (q (w 0x6ec01981d682df 0xa1c4d3895d0372 0x206432c865d0b66 0x58c1a7824f02de) (w 0x2c1c4ec8c57014e 0x52c347854300be 0x1a4434c882d00ba 0x24ac115405f917a)))))) (q (q (q (q (q (w 0x153457a40338066 0x58e49488068297 0x5f634c816f905a 0x6ce02f86271b2e) (w 0x201c0dbc27b1059 0x1a440d988708373 0x16340b98db68367 0x75e0bc8c2a8377)) (q (w 0x121a0eec0811805 0x7862d08253077e 0x7a65c5826f0cb9 0x285406482e1029a) (w 0x30341a48625005e 0x7ae0b781b300be 0x25ec3298d2917bd 0x1a2c1a8890703ae))) (q (q (w 0x7c62c6877a83af 0x7f641682910fad 0xbc32e826f03ae 0x187c02f868b06a2) (w 0x7ac0b78d490366 0x1ef41a881dc83af 0x806416895d005e 0xbc16183511b5d)) (q (w 0x80632e826f0402 0x254c027839b01e5 0x543a7874912a2 0x1ef40df879708ee) (w 0x35ec5fe89a71896 0x120402f864700ba 0x257441640f38056 0x80443680f3037f)))) (q (q (q (w 0x6cc32e865904de 0x17c0eb80a702de 0x29e4388cbf03d6 0x1972079c0b9059d) (w 0x1a6405341d784ea 0x7ae4f38ae0814f 0x320c28386771b85 0xbc20a88d9116a)) (q (w 0x17c0d983230d16 0x1a1c41c86648403 0x324674800d1186 0x18bc466802f179a) (w 0x8060d9805f0402 0x29a105c1bd0bd9 0x371c05342018402 0x3702100c8cd0402))) (q (q (w 0x236445a85070196 0x17c100862f082a 0x32ec63640cb814e 0x9066bc89c28403) (w 0x29c0be878f1a35 0x2c520bec05f0366 0x32c0be86991902 0x294c2d34253814e)) (q (w 0x1624469871f0c76 0x329c1004255882a 0x34f46968b2f0936 0x1054317802b0be2) (w 0x3044ef8bd88403 0x362445085071762 0x17620a862f00ba 0x9bc3e38b991681))))) (q (q (q (q (w 0x190c3bf83cf0cba 0x302c4f282010c8a 0x95402e86530936 0x2c541d782530682) (w 0x1a3c0be862f082a 0x32c05381b300be 0x35ec3fb405d90e2 0x237202fc7930e2e)) (q (w 0x9cc30e40a78192 0x32e2e08c168183 0xb2a02ec69100b9 0x1a5c02e417d835e) (w 0x1f3414a87b280bb 0x17d42fb86ce835f 0x80602e88748367 0x37a129c4290745))) (q (q (w 0x62c57542558e22 0x1b6438886c5046e 0xc9c3be80df0f36 0x248468140df85e2) (w 0x1c944f7418b9406 0x1fe409d87c50e22 0x217c6ec806c8513 0x24c3798b1a857f)) (q (w 0x1d32049c04f057e 0x217c51182c18a1e 0x79401242c38ade 0xb161238b4900d2) (w 0xad426a8beb015d 0x125454f42dd80d2 0xc6608c835c8617 0x22a191c9cf10e5)))) (q (q (q (w 0xd4e1e8834b8012 0xdce0ad8171034d 0xe8e00683978116 0x61c016802906a5) (w 0xbc1e283a286a7 0xd4c4cb807f02ea 0x85c0d48ae1028e 0x921d7c2b7002a)) (q (w 0x10dc1e8c30f1866 0x1c2c1fc83f70262 0xdfa1eec2b7002a 0xa410681a90e96) (w 0x98c0c343df805a 0xf9e1ef81a906fe 0xfa64e7850b10b9 0x19240d481ff030d))) (q (q (w 0x56c1fa843f042e 0x1fc2e48479075e 0xfd20ffc2b7002a 0x542e48479075e) (w 0x56c0ff800d074a 0x2b840a383e7061e 0x5410b85c91732 0x19d20ffc09f056e)) (q (w 0x2c6c43043af939e 0x1e5c1f5c75110b2 0x14141d7c873075e 0x91c18d82e300e2) (w 0x3402480471262 0x134c26c83a5087a 0x170c15b80151782 0xfd2023c09d03fe))))))) (q (q (q (q (q (q (w 0x10961e4841188e6 0xdfc1e3818f0b51 0x1f408c800d140a 0x27c12683df005e) (w 0x170c15b80151782 0xeba04fc09d03fe 0x28141e38c370932 0x63e038807d001a)) (q (w 0xebe0bb820d0351 0x170c00a80470849 0x274017896503fe 0xadc0ff85c3075e) (w 0x63c1874047802a 0xac04f82e30626 0x7fc2e18bc1008e 0xadc00a84d909a6))) (q (q (w 0xc3c6c88024808f 0x18c1fc83f7086e 0x4b4006870b078e 0x2f04023807d0232) (w 0x1f62e182b7002a 0x116c45b89070115 0xf741fc806700b6 0xebc03e802f0792)) (q (w 0x11c15b80150b86 0x9410983e680fb 0x27e64b83a5061e 0xbc045820d1749) (w 0x325c04f83f7078a 0x16c0318099072e 0x1f402382b7002a 0x56c0ba83528117)))) (q (q (q (w 0x541068ae10352 0x11c1ee807d056e 0x61c1be81a88133 0xf141d1800700fe) (w 0x1c2c1ee8099005e 0x11c15b80150116 0x90c370408b80fa 0x20400a811913f6)) (q (w 0x22c096870b00fa 0x2e8204cc047056e 0x4b45bd80990016 0x11c00a808b0056) (w 0xc4c626404780fa 0xfa4252407d82b6 0x1724023408b8902 0x266098870a808f))) (q (q (w 0xfda04fc2b700c6 0x2b820c3c3a50b92 0x63e0af82130b92 0x1f40068187004a) (w 0x2ac02d8067013e 0x61e00a82b7008e 0xe4c0ffc3910ca9 0x19c04f807d001a)) (q (w 0x5415b80ab00b6 0x15b203ec187008e 0xba0c3c56900ba 0x61a189c15b1852) (w 0x27a409680150266 0x172c62a4353808e 0x541a98a1d0b5e 0x22c2a2874686a7))))) (q (q (q (q (w 0x1964428885b17f6 0x32045c5af10c2 0x2b841fc8147078a 0x5410b84770352) (w 0x4cc0458397856e 0x2ac02d8067009e 0x27a40908015056e 0x2ee21d1c07d008e)) (q (w 0x26ec1bc837d18c2 0xadc00a83a30b96 0xb402389e9025a 0x57c1098ae086f3) (w 0xf241fc8473004a 0x84e04f80150b86 0xde40078c57072d 0x2ac02d80670266))) (q (q (w 0x84c00a82b7008e 0x13fc5d58ac88427 0x92007c00f18ae 0x2b244fd815f08f2) (w 0x341e3802f15de 0x27c109812d0626 0x5415b80ab00b6 0x22a1bcc04713d2)) (q (w 0xe3c00783790b96 0x4cc00683c70722 0x484033804f013e 0x4b4109831300fa) (w 0x2ac02d835313d2 0x3e0238015056e 0xfdc21b8bd10049 0xba03ec5c91592)))) (q (q (q (w 0x5415b85c3075e 0x84c02389e9025a 0x27c109800f00fa 0x32007c2b7002a) (w 0x5423c83f5074a 0xadc00a8bd1004a 0x5415b831300fb 0x10fc1fa408b8b92)) (q (w 0x6a455c84790c92 0xbc1e8820d0b92 0xadc00a808b00b6 0x540f581a88117) (w 0xcfc459409f856e 0x85c570809f0486 0x4b405280290b92 0x4ce0238015056e))) (q (q (w 0xadc03181311385 0xddc47741eb808e 0x270c2e48217013e 0x22c0168047056e) (w 0x1f2045c1eb0266 0x85c0d48ae1028e 0x7ac15b80150b92 0x1292045c08b00b6)) (q (w 0x37343a788e91a0e 0x1a6442588610902 0x134c26c808b076a 0xdec4e1400f801e) (w 0x3c0278047056e 0xbc1e284108117 0x22c123409f874a 0x3e15b800f009e)))))) (q (q (q (q (q (w 0x10fc324408b8d46 0x4ce23c84250c42 0x16c03e83c71b01 0x4cc017812d014a) (w 0x9410b8c3d15c2 0x170c1d78bc1031e 0x5402381eb0116 0x27245704047856e)) (q (w 0x11c10b82b7187a 0x273c40b407d802a 0x1e4c3b5848110a6 0x1e8c3d087a70daa) (w 0x21d422c8a230d0a 0x18f45078a3d0afa 0x47419083f508d6 0x157a045c00912be))) (q (q (w 0x14e404585a307c6 0x134c052806f008a 0xce41a186a30d56 0x78c0c880ad0232) (w 0x1f400f81e503b2 0x24f4570802f025a 0xebc0238217187a 0x3732037c015056e)) (q (w 0xc1e1407d8e9e 0x120452484c100f6 0x61a03dc6bf0e6e 0x2b4077408b8236) (w 0x2b044a0877a815b 0x1624065409d813a 0xc541d584bc81df 0x4ce56b80670cf6)))) (q (q (q (w 0x9944ce80ad015d 0x2e0c3358195033e 0xaa456b806709aa 0x63e17886de815b) (w 0x87c2fc85870eb1 0x6562c285f88323 0x2b420ecc4d5158d 0x194c24b863d151e)) (q (w 0x2c6a0f5c4b907f6 0x338c012421380ea 0x26ac66c86828627 0xd4e0fc835a8687) (w 0x10841bcc0d717f1 0x13b427586710cea 0x1d74500850f0912 0x42c09a437d8f2e))) (q (q (w 0x2e8c16d439181e2 0x33dc57e4397958a 0x171c47343a3970a 0x4ac03180a4874b) (w 0x12044d7412b8102 0x200c1938828875f 0x1a0c34085530787 0xf7e587887287bb)) (q (w 0xf8e5278a0919b1 0xeba1f3c5f30ce5 0x2a921f4ccd300ba 0x238455243f78aa6) (w 0x240a208c54b1206 0x21d443083e316c6 0x109635286a70d36 0x14a2221c6a510c1))))) (q (q (q (q (w 0x1e8c1be4459811a 0x1a9c22c437d8ea2 0x212a22dc69b0d4a 0x294027885907be) (w 0x13142b980710242 0xebc15a89e30036 0x1d443a486a50646 0x1ef43d3876b0f46)) (q (w 0x20b443a8807123e 0x1a94511869b08b6 0x2184353842513da 0x318c3b243df8d4a) (w 0x116e34883de884b 0x4447c81271365 0x1ee441487d30f3e 0x24d2243c6ed10be))) (q (q (w 0x9e424344ab8712 0x200c3dc88290786 0x12a432a448790be 0x281422d86670492) (w 0x12be22d86670f02 0x7c45ba800b0605 0x12bc12181e30ef6 0x116c26885b90cce)) (q (w 0x7944cf8934895f 0xc0c5ba814703be 0xeb444484ba8963 0x194c2c681610046) (w 0x19520b0c5090962 0x13ce2c584b1892a 0x116c26885b902c2 0x1d447c89b282c3)))) (q (q (q (w 0x245409382790022 0x20344408c5d1086 0x1f0c3ee8869106a 0x13e64e3864c89eb) (w 0x89c03b803b007d 0x1ba435b894700b2 0x291c51586cf0d96 0x13e43d587b502d2)) (q (w 0x1ea438887510d8a 0xc9c48f854b0f46 0x135424f822d0077 0xfe28e851f09a2) (w 0x27cc01f8c9b1005 0xfe287896d09aa 0x25b401f8c9b1051 0x24c125403f8a1e))) (q (q (w 0x1bbc45288df1046 0x27cc0938011012e 0x1f7c3e2884503b2 0x135401f8837101e) (w 0x58427a886109a2 0x1a6c26a84d1095e 0xfe35386a508b6 0x217c401803b1051)) (q (w 0x24e2c584aa80b3 0x12cc6248061001a 0x8b402c8493096e 0x9bc2dc86a7093e) (w 0x1662218a77056a 0x12cc03083a70cd1 0x143c02c8493096e 0xfc221851f0a3a)))))))) (q (q (q (q (q (q (q (w 0x13e202cc50908b6 0x5863d187110ea2 0x1ee441483c30d0a 0x164511885f1006) (w 0xad435386a50a1e 0x16601f844314ee 0x25c388818d04b1 0x1c8437787a306da)) (q (w 0x317447c80751206 0x25e4408127064e 0x20320b4c8e516e1 0x1f0c3ee8835012e) (w 0x9bc15a844300b2 0x1a94353803f14ee 0x1d43ab403f8d36 0x210c09382130022))) (q (q (w 0x21a441a880d10ba 0xfa008c7c30fba 0x150c27c403f8d22 0x1663d187510e22) (w 0x19542c5844d0019 0x1ef204bc5670926 0x1662a1891d00b2 0x25c1f18a6b1045)) (q (w 0x215447d80191782 0x22043e2851904f2 0xacc34d886100b2 0x1a9c352803f0d22) (w 0x16aa02cca0d0b72 0x28640b383b5155e 0x1c443a8825b031b 0x280c40887a30446)))) (q (q (q (w 0x645e0809707c6 0x146403a882711f6 0x16441a87b3106e 0x1a6c4308543141a) (w 0x1a9401f86910566 0x2f1202cc5b90d4e 0x1e8c3888751031a 0x20442a58075124e)) (q (w 0x247a04bc7b3106e 0x89e2a5818d82c2 0x2d4c41142598f7a 0x96444087c504f3) (w 0x1a9c47d8019012e 0x16e4159869b0d22 0x20d462e895a86db 0x33ec28c84810f86))) (q (q (w 0x1a6c430836d019a 0x1a9c352803f0d22 0x31740b0891c819b 0x2fd457c41619102) (w 0xafe18582bf10be 0x14240b0850f044e 0x143c0e887b886db 0x20a20e8c5090f86)) (q (w 0xdb441a850f05fa 0xdac00c8bc103a2 0x746159850911f6 0x3340e889ed0645) (w 0x1a4434d886100b2 0x16e435386a5007e 0x1e945558b5680b3 0x3362498655140a))))) (q (q (q (q (w 0x312a02cc059100d 0x239c02c84d50d4a 0xc0a01fc5b9007e 0x126424d800d02e6) (w 0xfc43940598ca6 0x1045b5403f8d36 0x5fc18140418ef6 0x7463298499116a)) (q (w 0xbf634d86a519b9 0xdae5f788e10991 0x285a1b6c3eb0f45 0xed41b5836d0d0a) (w 0x235465185ab1446 0x464502807106b2 0x5e44bd8ba70642 0x1a943538c1f182e))) (q (q (w 0x16e434d86910a12 0xbf452e87630032 0x22021b5c03f053a 0xa3c4d043eb942e) (w 0x1ee441487d3089b 0x1f5422687ba88b7 0x113441a44999056 0x126428787c30fba)) (q (w 0xed44fa444d88b6 0x1c7434084c90c12 0x13c22686ef11ca 0x5fc00680710ef6) (w 0x113614e8ac111ee 0x2e740bf84b10019 0x1a9c51183eb089a 0x297434d86910d4a)))) (q (q (q (w 0x1e0450285b90ec6 0xfc14e82fd06d6 0xdac3c08a05150a 0xfe01f829d05fa) (w 0x203217ec4931b4d 0x255a0b0c83502c2 0x20d43d987fd06fa 0x49c3d7436b8912)) (q (w 0x1e8c2b9891f06fb 0x28142d243eb8ed2 0x1eba226c6810c12 0x107c06981270076) (w 0x13ac27685730ae2 0x1e843d387550ed6 0x1d4426083b5089a 0xdac4f9801107d6))) (q (q (w 0x127c2438a230912 0xb0a008c8611446 0x22043e2885f0912 0x444358837101e) (w 0x2c7c027845a8023 0x23dc0bf80710ef6 0x239434283211582 0x1da43b286f10ea2)) (q (w 0xec6eb85728077 0xbf40088a2310ea 0x1a6c52e87630f02 0x1a9401f8a770d22) (w 0x195c2dc822d0d4e 0x1a9443086a7105a 0x215c1b68b1c8023 0x2e2443a403b90d6)))))) (q (q (q (q (q (w 0x2e6c20d8a230076 0x2ca431f85ab076a 0x16242c581a900e2 0x5e44bd83210ca6) (w 0x1a443528c1f182e 0x29743b180190b72 0x1a9c212403b8022 0xdac5b8837c81a7)) (q (w 0xf0c5f680cc8587 0x8b450189030586 0x25c1638bf8819b 0x3742138dd70ffa) (w 0x1e843c986750ce2 0x34c2b98571019a 0x640088bd1045a 0x1a6c52e803b0ec6))) (q (q (w 0x16e4353803f0d22 0x3360b087c2812f 0x1e4c46d8b8f0ce9 0x15cc3b487670de2) (w 0x20dc40787c5024e 0x1a9435380cd012e 0x297434d8691007e 0xafc13c40978076)) (q (w 0x152c41b880f0f8a 0x31742738bed0a86 0x1a9435380971446 0x2f045e8869b0d22) (w 0x1d8c00c85b90022 0x1a94430803b14ba 0xee12785288023 0x91c60d894d0ed9)))) (q (q (q (w 0x13c03883b50492 0x1d444a88b93154a 0x49c2b987690e92 0x21a441a880d10a6) (w 0x51c02040978f86 0x9144d68ac111ee 0x19d448182e30642 0x1d9447287670f26)) (q (w 0x44348803f10ea 0x13c190861281a7 0x106020877b11ee 0x16340bf8b9d04c9) (w 0xd1c5f9802e82c3 0x10460f81790f3a 0x1edc5df87b102c2 0x34c2b981270f8a))) (q (q (w 0x4401d809709c2 0xfc348869b14ee 0x1062dc86a70d4a 0xec02084590f5d) (w 0x1a94348869b0022 0x110c353882d0d4e 0xed4472844c8077 0x212c4a888bf0e8a)) (q (w 0xec123804f00b6 0xfc008867505c6 0xc9c37e40418b72 0x25444c980db00f6) (w 0x29642b98aa51632 0x23dc4d6809c80b7 0x7bc190805b1a32 0x1dac22589491206))))) (q (q (q (q (w 0x1e643a4875111ca 0x165402087970f22 0x4401d8861011a 0x1a9c352803f14ee) (w 0x1a6c439869110ea 0x1ef452f8aa88023 0x3144008403b905a 0x1ef2008c6910d4a)) (q (w 0x27f43c5403f8426 0x16e00f853e8083 0x20b43de818d100d 0x1a9c03dc4430a96) (w 0x25e00882b5053a 0x21d404ec05d10b1 0x1a4404b887481a7 0x36e2668ab2812f))) (q (q (w 0x1e9a0c6cb5b122d 0x1744014279946e 0xafe2a58545101e 0x10ac02881910d5d) (w 0x13ba028c8e90946 0xdc01a87590baa 0xe742fc805100aa 0x120c251842b0eaa)) (q (w 0xc1d0419191d2 0x1440ca87588007 0x64400180550466 0x7437587330ef2) (w 0x38421586cb0d7a 0x2c4433884a303aa 0xe3c988e90906 0x10f41c581db0049)))) (q (q (q (w 0x14624880f90b1e 0x386008829d07bd 0x420c8c5c70cd5 0x76e1ef81958566) (w 0x2b2a119c537096d 0x86c0c742c38b8a 0xb0a0c7c32704e2 0x86c6c642c389ae)) (q (w 0x1d42908a5485fb 0xdb62a2874c86d7 0xdf658f85531311 0x2a821c5c4290945) (w 0x1cac57b439d8a8e 0xa7412343c391ca 0xfae016835a87bf 0x7be34081ef0d09))) (q (q (w 0x2c7220fc72b0f21 0x2c7a212c5531232 0x8ca213cb1d11c2 0x1aa119c067099e) (w 0x7bc229406b8012 0xea215c54713ae 0xee4308873145a 0x20bc40488df0f7d)) (q (w 0x162455d444d9036 0x116663d8caa88a7 0x114a22dc3c9141d 0x692243c1790b7a) (w 0x2f42824499938a 0x192421785e8817b 0x12ae30b85890bfa 0x12ea257c15b0615))))))) (q (q (q (q (q (q (w 0x91c4b28491087e 0x17842d244b18556 0x286c1878312899f 0x13cc00644d78556) (w 0x91c122806102b6 0x16f457344e18556 0x12c403382430032 0x342c5849518d6)) (q (w 0x135c21f84350556 0x125c25d44b189c2 0x85c0d1406180c2 0x5cc0ad84978b7a) (w 0x18415584b109c3 0x18626b843f0882 0x1972212c4890849 0x2f5c267443f98ea))) (q (q (w 0xfca258c589086a 0xb7a267c3c7074e 0x46464944ef838a 0x13ce14e8b130052) (w 0x2f3c27ac90b161d 0x13f62978d9a89f3 0x1cf228ec54712e5 0xde42764521888e)) (q (w 0x21cc1cf86711622 0x1d9c3a487930eaa 0xd621bcc4830ed2 0x2c32294c02b005a) (w 0x10f425c452f868a 0x17c421a84188a6f 0x11842f745398bd6 0xfaa2a6c6530bd6)))) (q (q (q (w 0x171433543eb8056 0x2c2c683028ab3 0x9ae152826a8607 0x34cc1f28cb10c91) (w 0x2fcc017820f174e 0x15760bc85bd0b56 0x642af8165034d 0x16ac03f855d08ae)) (q (w 0x2e7446a8a050b1a 0x16f44d6897b0232 0x118c4d8407f82f2 0x21ac14488368abb) (w 0x158e15e8a5c8abf 0x1fe435282e50abe 0x1a9c41b8a09032a 0x119c0c342e587d2))) (q (q (w 0x157e618818688cf 0x1596031829b048d 0x1fe22b4c06314cd 0x15b6517854b00ba) (w 0x91a13cc2791541 0x20c00645798566 0x15fe5448a048107 0x18da2c2c90310c1)) (q (w 0x1f622c3c02b0052 0x21522c9c7cf1286 0x368c3f245999992 0x1ac43d945a39b56) (w 0x194c06545b1904e 0x16ce6ce86808197 0x13d64e784f50ef9 0x223206fc28301bd))))) (q (q (q (q (w 0x6546cd45cb8566 0x2401581f28bab 0x1a9448041f38936 0x126e2ea805d00da) (w 0x2afc49d81df02c9 0x126e353849a8bab 0x178615e808112f5 0x178443a8b630685)) (q (w 0x1a6c30486a511aa 0x126c6cd805d00da 0x7cc49943438d4e 0x17c03e461180b2) (w 0xf8c2c2407d87c6 0x150c5b4462590ea 0x1b434d88750c22 0x1746cd86a70b82))) (q (q (w 0x189e26d8b008c23 0x126c15e8d9b0c22 0x189e15e86268c23 0x18b41da80b100f9) (w 0x161203ec05d0b4a 0x21d41f1805f0f42 0x1b5412d8d6480bf 0x1343d180710e22)) (q (w 0x15040b380f70c4a 0x140420d84070b56 0x15f402f80b10a0e 0x2ea4319800d00fa) (w 0x22d41f183430d36 0x189c0ca895f0376 0x126c3538611005e 0x1740368d9b0b82)))) (q (q (q (w 0x1e4c6bd8ca8809b 0x280c3d187a10daa 0x150c13b857d10ea 0x189c0ca895f009a) (w 0x174036869b005e 0x1a9c24d8d9b0b82 0x22645ea404d8c22 0x170402fc02d02ee)) (q (w 0x17841ac89ac80fb 0x1b41a1807d009a 0x126c15e8d9b00ba 0x126c15e875f0d4e) (w 0xe8c3f7404d9b36 0x2cec4af84b9009e 0x344cf85270be6 0xbc62082770796))) (q (q (w 0x1aa036c05d0926 0x1b401583cd191a 0x169c2d28173032e 0x208a035c26f0926) (w 0x14240c584c705ca 0x81c4af8d0f0966 0x7cc2a1811d0afe 0x21cc5a28493018e)) (q (w 0x17458082b9054e 0x28142c6857d0d36 0x1e5c388814880db 0x142453f83971a06) (w 0x344a03ec4b30972 0x2aac1d6852b16ae 0x2814036835b00fa 0x174439806b0b16)))))) (q (q (q (q (q (w 0x1a6c5a285630926 0x170458082a70572 0x17e2e0805f009a 0x32442928a7f1871) (w 0x1262035c49301b6 0xd5403e820307c2 0x21cc4ff820f00f2 0x21c5ea8a0500d6)) (q (w 0x1a6c02e802d02ee 0xae45a285630926 0x1342e08b01054e 0x1b4017406b80be) (w 0x66c23b83f880db 0x2a1203cc3c90b56 0x17c035807900da 0x17e0268b010b82))) (q (q (w 0x1b2035ca850099 0x17c03586230c42 0xafc402405f809a 0x21ac178828880d7) (w 0x1b641b87f91102 0x1e63d682270fd9 0x1b4359821b0fca 0x1f9419387f880db)) (q (w 0x25244b38b7880fb 0x22a43d9882b00ea 0x1b403e88750436 0x201c02e869b099a) (w 0xc0c10a816480db 0x1ff2063c1a9034e 0x168c3d787e1050a 0x2de457581d88293)))) (q (q (q (w 0x313c48e41658436 0x59438887a310ea 0x268a0b2c4cd00ba 0x2de401387110f46) (w 0x20ac2a58075097e 0x59441b88310f66 0x3340a4806d100e 0x9e02e869b099a)) (q (w 0x9c3f280790ff1 0x5e4266805d100e 0x17c026856302ce 0x170415385d4804f) (w 0x1e62e080c680db 0x2e6c063c8d50b55 0x3362c584ff150e 0x64013866700f1))) (q (q (w 0x1342b1805f09a2 0x322a013c1950d4e 0x13442ac405f8b7e 0x5960338ae480f3) (w 0x8da0b9c31106fd 0xc5c123418b921a 0x3541c188a68337 0x146a0ecc4ed09d6)) (q (w 0x143c28e41f384aa 0x83e0338c728407 0x15ca086c01b0219 0x129206ec0dd01ca) (w 0x146435842378c9e 0x9de54c8a9084ab 0x1ecc3e6827d0ff9 0x1d43da427d93e6))))) (q (q (q (q (w 0x33e467a84c51286 0x1f603e87e0850b 0x39e07880e709dd 0x2242078c48906d9) (w 0xaac0b94289802a 0x48e285812282e7 0x33a042c0070109 0x240674007800e)) (q (w 0x2600480d0819f 0x32018c0310019 0x10c00640498092 0x116022800c8087) (w 0x32025c04b0019 0x18a44b1400d817e 0x3460ca80e0817f 0x3a2070c0c50779))) (q (q (w 0x88c54940e98c52 0x24e00580928573 0x7ca15fc54b1711 0xc2c32a41f384e2) (w 0x325a172c17f04e3 0x2c3a181c58b0b1a 0x11c2001c8e90006 0x366a188c3a10e5e)) (q (w 0x135433543439116 0x15143638b2486ab 0x249447f43598a1e 0x1e8c3a8876f0992) (w 0x464042436d9372 0xe864f1810c810b 0x13d213bc58904ed 0xaa43af405380a6)))) (q (q (q (w 0x155c19486848747 0x19243558a6c877b 0x33a1f0c5bd042e 0x1a203ccfd0226) (w 0x21c2089c4070226 0x1ef414a84078d4e 0x1ef4147882d0fae 0x1a94572428f8fae)) (q (w 0x106e03384d505ba 0x21d46ce818d10c1 0x316c34886a50933 0x16d441f886d0937) (w 0x1fbc00884bf9502 0x20b4148828310e2 0x131e147826f0fae 0x101a28dca2d1b09))) (q (q (w 0x1f5c26387ef0516 0x1944371851a8a3b 0x1a9c2634527875e 0x4262ad81088aaf) (w 0x21c42accbfd0cb1 0x21822bfc5570ab7 0x137c057804f0c26 0x12d22d1c84b0036)) (q (w 0xdd456a85a30b76 0x17cc355837106ee 0xa3c4cb88d504de 0x14742bf8a510642) (w 0x9fc403834110ea 0x21cc3eb855710e2 0x35244fa4377898e 0xbc0bf8d3f0796))))))))) (q (q (q (q (q (q (q (q (w 0xddc4778d1104ca 0x201c2bf899711aa 0x14742ab887104fe 0x9bc14784c70fae) (w 0x21bc2fb85dc84ff 0xdde306886e851f 0x8d4117816d0289 0xcc40848705128e)) (q (w 0x6cc365872d05f6 0x19b413f8189051e 0x5162fa836103aa 0x212c4d68c65087d) (w 0x276c57988190fde 0x173c416814505de 0x21bc43683610ba6 0x1e4c32c8675134e))) (q (q (w 0x1d9c3b587490ea2 0x9fc13783d30ed2 0xc840f7866d0cba 0x313c34083770d0a) (w 0x85c324414590c2 0x19642d7882d02db 0x15c42b9846b06ca 0x1a143408609028a)) (q (w 0x9fc62788610be6 0x29a20a2c66d0cba 0x37426486bd0122 0x15cc1eb81d506ce) (w 0x196433a846f0ae2 0x1e9c3a887930ed6 0x21840a287a30f42 0x10fa048c65d189e)))) (q (q (q (w 0x100a0a2c0191276 0x13043258947035a 0x15d42a783d7051e 0x1b2c5158a7b0252) (w 0x1af437f801d0e7e 0x96c403401d8bee 0x16ac327816702f2 0x40c08083b5098a)) (q (w 0x1924235857507b6 0x4c00e80fd11aa 0x20b410b8145011a 0x9fc0c4826f0be6) (w 0x1c44287842d0cba 0x16bc3d086cd0e72 0x19b432c89a710da 0x28ac28c825307a6))) (q (q (w 0x6cc36485f70ea2 0x313c3d3876b10de 0x21843d180910a3e 0x195455580cc8027) (w 0x1fbc4038d2b02f2 0x21b4009828704f6 0xf4c32c85af134e 0x142432e827f0cae)) (q (w 0x19b428788590926 0x218404885191096 0x268c4d688068027 0x1a04365832114f6) (w 0x244009851f0d0a 0x17d42fb8861189e 0x21b42db87d710de 0x28b200ec3d3134e))))) (q (q (q (q (w 0x21d2066c54b0402 0x1e1433540fd8d32 0x1fbc353882d031e 0x12dc5a68153009e) (w 0x312c24984d50966 0x21d43de85f30a12 0x13463c410180ba 0x1746cd80d113da)) (q (w 0x4a624c883e8207 0x2a0434886a50b5e 0x29744368c5b06aa 0x1dbc0f081b2828b) (w 0x1e8c3d082f50e22 0x20b45038b2116ee 0x144462d827f10de 0x5144258d9b10b2))) (q (q (w 0x19b4403816b10e2 0x1a9c634886d0fae 0x1a4443a415390e2 0x54e4388153031f) (w 0x7642e881410b41 0x1d543b88b1909d6 0x1d3c3a9803711d2 0x216428d8527117e)) (q (w 0x20fc06684810776 0x2184625884b1b36 0x17dc26d84d509ba 0x21b462d886f0bea) (w 0x5062888002806f 0x20b44038a0703e5 0xaec15a87ef031e 0x21b4403815302d6)))) (q (q (q (w 0xda20a9c7d710e2 0x5ae43a8d9d156e 0x5ac64483a5097d 0x216428886910d4e) (w 0xaa40a2884b1b36 0xc3d04037806e 0x312c43a885916e2 0x514348884b1b36)) (q (w 0x1a9415e882d10c2 0xdc40381530d4e 0x20b201bc657011a 0x259c49341458d4e) (w 0x1a9443a88610572 0x1a6c403827f0d22 0x6c41d081da82a7 0x93c0a987bd0d22))) (q (q (w 0x4614e801082a7 0x201c00886910361 0x5120a9c6a502a6 0x1be4633416b977e) (w 0xd5435387bd105a 0x9c2e382c7054e 0x1464425850f10b2 0x1dd408041ad82d6)) (q (w 0xcac50087a30e22 0x143c42c81ad100e 0x21d42b78c4f02d6 0x15bc0d841018d22) (w 0x4063488101045a 0x25220b5c0370f79 0x218443a801318d2 0x20fc23b8d46835b)))))) (q (q (q (q (q (w 0x1924355829f035a 0x17cc353887118ae 0x15020d6c21700ba 0x3de26b896501ee) (w 0x85c2f98d490c91 0x20b4355801c8367 0x201c32e892904de 0xa4c61e882c803b)) (q (w 0x9fc13787bd0032 0xcfc6c941d98cda 0x764040826b1836 0xf4c32e827f02f2) (w 0xf9432441d98cda 0x23540fa8ba7010e 0x26b44bd8119005e 0x21e0bc8bf30b76))) (q (q (w 0x17cc04382a7026d 0x76e1ba8648826f 0x786355869908b1 0x2d643b1892b10e1) (w 0x78441682190046 0x1fbc23b83f50c92 0x7c40178017040e 0x9841318d3f19fa)) (q (w 0x16ac4fa83030302 0x4dc2f988d5141e 0x40a0f0c5bb129a 0x197442c887100f2) (w 0x29020f9c87506fa 0x98403881f30586 0x27d42d486090c3e 0x20404180170b16)))) (q (q (q (w 0x9fc2dd894d03c2 0x29020f0c66d026e 0x19b409b827f0d4e 0x2041ca8d3e83e7) (w 0x27b424988dc846b 0x143c4e584c284a7 0x94c42c85450912 0x218404581011032)) (q (w 0x443f786a500e2 0x8d4594865d10e2 0xf241e381f3105a 0x9fc2dd81e1076a) (w 0x19720f0c66d026e 0x8d609b81f384fe 0x19b413f86a51481 0x1a64416425b826e))) (q (q (w 0xfdc3be887504c3 0x1d143a4871d0f2e 0x120428c825510b2 0x40440c884b13da) (w 0x143c4e584c084ab 0x157c46e427b8912 0x21642498c530f0e 0x20b443a8c4f04f6)) (q (w 0x206412a86a70d22 0x218400887ef0202 0x9fc3de825b1482 0xed441f866d026e) (w 0x9fc1d18a4084ab 0x34e212dc66d026e 0x1c5443788190ba6 0x14246818b770f22))))) (q (q (q (q (w 0x4741a8857b10ea 0x20b43f782f1025e 0x2f2c01742b98642 0xd1c15c42f591aa) (w 0x11ec2dd85f305ea 0x96c12a42b989b2 0xd1c0634255907e 0x384017425b84ba)) (q (w 0x253412d826d0302 0x3094133425b8b76 0x23544c8425b84b6 0x9741a88c7884bb) (w 0x4dc2dd8a510572 0x21c4495882c8573 0xae413382a10552 0x96e0f0825b0fde))) (q (q (w 0x96c6bc829b0ef5 0x96e2dd894d026e 0x4411ac23510e1 0xd1c07042a18cda) (w 0xbd62dd894d0573 0xb0c40c810110c1 0xb0c4a288708587 0x1ef415087ef05ea)) (q (w 0x96e09b825b002e 0x96c46a8975005d 0x95641f85bb04aa 0x133a11ac66d0469) (w 0x212c2ba84d108d6 0x1ef44168aff024e 0x1dac13382a90546 0x1e843d383470f26)))) (q (q (q (w 0x313c0d889491032 0x8d400886a510c2 0x372c304861f10ea 0x9542c583c713ea) (w 0x20fc0f081370b76 0xfe4268884a83c3 0x20b43de801715c6 0x1a9c1d187ef10c2)) (q (w 0x4dc2dd80110d4a 0x78441f84770792 0x19b40f9887083c3 0x4de41f813703c2) (w 0x1fbc2c58d3f1835 0xa1c0dd8b270f7a 0x1884336827f0526 0x20b443881bb8cba))) (q (q (w 0x4dc0ec887083c3 0x8d635281d991aa 0x7440648c53040d 0x1a9c65b850f10b2) (w 0x20643d083470f26 0xf4c43081011292 0x188c46a8609026e 0x1fbc2dc861f10ea)) (q (w 0x40611a81d90022 0x16aa0ecc1ef051d 0x197a11ac5bd02f2 0x307c12ac7d704fe) (w 0x1a64416892b0fde 0x1a44336813710e2 0x956336825484b7 0x21c412a85bd0375))))))) (q (q (q (q (q (q (w 0xd3c416802f0d22 0x4dc12d834106a2 0x44153807e8377 0x8d42c583cd03c2) (w 0x4dc1e985bd164e 0x345c28341e18202 0x9ec40c885903a2 0x1a944308c4f0362)) (q (w 0xf4c1da846308ba 0x20b40dd8875026e 0x443f785b903c2 0xc8452b877c83a3) (w 0x2b7410388610a12 0x21d44f687870d4a 0xb400887ef0376 0x87c0f7889684ab))) (q (q (w 0x1d4436a88e50212 0x1df41db87970f22 0x154c244850f04f6 0x206412a88590886) (w 0x27d4018857d02a6 0x11140e8894f0b4a 0x6ec43a8101026e 0x1fbc2dc81e1105a)) (q (w 0xae401740318022 0x16ac0a981811032 0x4262dc83cd129e 0x4242c581ff13e9) (w 0x40409b83d303c2 0x13fa018c0310b72 0x21ba084c46308ba 0x197c43841538bea)))) (q (q (q (w 0x7843eb827f0062 0x267a018c66d026e 0x2c9c10b82350b16 0x1a9c01841bb8b7a) (w 0xc40dd827f1482 0x17cc09b83d30202 0x16f40f940318cda 0x275c0ec41018cda)) (q (w 0x1aac430413782a6 0x192421c80248377 0x61c10881b50142 0x147c09b40a1805e) (w 0x313c43080910026 0x5b45a7413790ea 0x4dc41f8bf308ee 0x30c050802d088a))) (q (q (w 0x201c17f889f05b2 0x40435588d50062 0x201a050c05d0be6 0x284690416d83ae) (w 0x11dc0ed40a18062 0xbc2228137107e 0xc440380a1066e 0x17cc08086ab11aa)) (q (w 0x11c3de40a180ba 0x1fbc41f827f0502 0x249c0b680130cba 0x19b443a8861100e) (w 0x17405088190027 0x4a050c6ab0062 0x4e01886ab0cfe 0x319441f83791095))))) (q (q (q (q (w 0x5dc3de87ef1732 0x9bc13f828104ea 0x19242358b8d0cba 0xd7c01888070422) (w 0x28442c85470a1e 0x1a6443a80131032 0x40435588610cda 0x2d3a09bc8d50be6)) (q (w 0x2fcc32481b306ea 0x1fbc41f82ff08ee 0x4dc017816d0122 0x1a6443a80131032) (w 0x218405088590a1e 0xc42f988d50d56 0x24441f40138202 0x9fc14087bd00de))) (q (q (w 0xc4403850f0cba 0x4c01581010cda 0x16454340918ade 0x1bc536847d0872) (w 0xa0410b87bd0c92 0xc440385f304fe 0x4c01581010cda 0x24442c856f0cba)) (q (w 0x196202cc1bb01fa 0x187c43a8031003a 0x1bc3de401d80b2 0x7413f8281107e) (w 0x40401888070cba 0x4e33680130056 0x4c416803102c5 0x1e4200ecbe90027)))) (q (q (q (w 0x40c57f885902d2 0x7443a884b01a2 0x1a9c4168031100e 0x4c43886a510c2) (w 0xad41d887ee80b3 0x16e42b183550fae 0xc4353882d100e 0x1a94430801d10ea)) (q (w 0x964009887100b2 0x7443a8031100e 0x1a9443086a7105a 0x21b4009c01310e2) (w 0x10fc0078c94803b 0xf0453c817c801f 0x132440c864f128e 0x32f40388301098a))) (q (q (w 0x48431e81ad14a2 0x11ac23b84790aea 0x1e9c3b587170ea2 0x2ff432e87a3001e) (w 0x1b2c28788590026 0x1e4c33a851f0d6a 0x21d462789b90f42 0x1aac43086990cda)) (q (w 0x7443785f702a6 0x37846228aee8063 0x18dc23084fe80b3 0x19242c3846700b2) (w 0x143c42c84930062 0x17cc33a81c10a12 0x1e843c982170b5e 0x313c43789b9001e)))))) (q (q (q (q (q (w 0x1a6443a88610cba 0x4c3558bfd003a 0x111452840318cda 0x4843a1837f08e2) (w 0x37459585730d6a 0x3c01882e30cde 0x19743d3826f0ed6 0x85c43785f71372)) (q (w 0x74009815317fa 0x21d4627886107a6 0x1964355866d0d32 0xc66a780aa801f) (w 0x3e00e800f0f05 0x101a01bc013006d 0x1a94628400f801e 0x4c24d40598d22))) (q (q (w 0xf4c00985b5003a 0x3341b6887480df 0xa9c1dd856f0d22 0x110c00e886f00de) (w 0x152c2a280d280df 0x1e8c48e818e8123 0x20b40488b230ea2 0x201c00e83bb001e)) (q (w 0x5aa050c44300de 0x21d43528861044e 0x201c050885900ba 0x3c416801300de) (w 0x28614d8ad480df 0x4c0378d6310e1 0x223c67f406f87a6 0x2fac5e88ae50a6a)))) (q (q (q (w 0x134c5bd801500ce 0xa4c14387bd0fde 0x16bc5fe865d04de 0x1bc41f80130cb2) (w 0x2aa066c00f105a 0xfec1c48d791a7e 0xdcc23d84d90c1e 0x22b443040d3802a)) (q (w 0xa1c40387ef01a6 0x24a42d78bfd04de 0x20fc00986590cba 0x212c4ae87bd00de) (w 0x336007882d019a 0x59206ec27f185d 0x1a5c43a41018562 0x3c0df4103819a))) (q (q (w 0x20641a48dae826f 0x244494822b100e 0x316c15884d31096 0x1fbc037883f0026) (w 0x21d408188611256 0x246007882d019a 0x99c00180711b61 0x150c4948689100e)) (q (w 0x20fc26980911096 0x4dc3de82b100de 0x2184287892b0fde 0x21d402e88590206) (w 0x246007882d019a 0x11dc69f83c507f1 0xdcc0ee802f04ce 0xac400a85c91bc2))))) (q (q (q (q (w 0x1ef4037883f02c6 0x20b449587ef026e 0x5ba0a9c091001e 0xed45914169801e) (w 0x1e5c1fc875102d7 0xd243c78aa908ee 0x542e481691bc2 0x4dc3de806f107e)) (q (w 0x216408188610a1e 0x3c066887500ba 0x4c06e81530122 0x3365f480918cda) (w 0x201c3b3829d0701 0x49c1b587ef0ae6 0x154c352886100a6 0x2164241851118b6))) (q (q (w 0x21c4009849f1b36 0x20b406688750122 0x26f43934053801e 0x814249836f0212) (w 0x119413d864910b2 0x17cc1fc8ac9076a 0x1f5c02c81270026 0x1fbc178808d002e)) (q (w 0x30142e284d11222 0x20b443a8227100e 0x1a443528861001e 0x1bc41f80531096) (w 0x21ba009c09110e2 0x164009846b0e82 0x49c3488875003a 0x24443886a510c2)))) (q (q (q (w 0x1ef2007c00f105a 0x244438800f006e 0x1e5c3b7859c801f 0x19ac2d7800f1136) (w 0x1fe2009c4d50552 0x1fcc3f687f1031a 0x1354154866b0b5e 0x20dc305818c802f)) (q (w 0x4c41788311056 0x6c20d883f002e 0x1a9462d85af0b8e 0x29743358a810d22) (w 0x201c26a82a90d4e 0x316c094886c8027 0xbc6218356802f 0x2d2c0e28979184a))) (q (q (w 0x162432a8aed0616 0xde0258728803b 0xbda025c5150d9d 0xeec50c40538a1e) (w 0x23653f839680df 0xba048c0c91189 0x7e4280850508be 0x28444c140918122)) (q (w 0x14bc2828add005e 0x19542b58ca50f0e 0x592066cda10926 0x37615a84d505ba) (w 0x1224139821b16a1 0x242459483348207 0x4a615d83548213 0x1eea09bc2a906a9)))))))) (q (q (q (q (q (w 0x201442b87ed0206 0x59661282d882a7 0x118420c41698c56 0x13ba0b6c5eb0bde) (w 0x5f602081c5115e 0x5a20c6c115000d 0xc2c0e2816d0a9a 0x12da0b4c65513fa)) (q (w 0x14bc61141ad9a9e 0xfec53f8477072e 0x369455241b383d6 0x6d64a9839b0ae2) (w 0x1e1c2828d710121 0x3d401241bf916a 0x16440b641d183c6 0x158449f41d78016))) (q (q (w 0x99a0ecc5250192 0x224a0edcd111a02 0x3e407a80bd082e 0x1441d640bd916a) (w 0x48a028c4b70972 0x13a429140f58a92 0x87422487590ade 0x244c06c889b085a)) (q (w 0x1e4c3be8717064a 0x17e42e6800e8247 0x87417686d30eee 0x244c06c889b085a) (w 0x1e4c3be8717064a 0xeec1b64145828a 0x78e0a2887483c3 0x5620a2c1450401)))) (q (q (q (w 0x21620acc1d30e06 0x1a4c0f5c861155a 0x5160f18793028a 0x13a4247813d19ad) (w 0x1743c981ea83c7 0x5643ac41eb8d2e 0x10b438b821d03c6 0xbac33a85150e36)) (q (w 0x50c07941e38f26 0x21c2079c32d065e 0x2c4402b4143851a 0x1bec375870701e6) (w 0x160c2c086b90d76 0x121c167886d006a 0x32540e782ed0fae 0x21c443a8a5b0516))) (q (q (w 0x7ac0a28717045a 0x19d4071842d131a 0x173438482eb047a 0x1d643c9871b001e) (w 0x26340a28143043a 0x2e2079c70905d6 0x21d4167832f09d2 0x1bd435e81cf05da)) (q (w 0x1c5c10e86e50dd6 0x19d438d842d03d6 0x15a0e7c79305d6 0x128401c81cf0286) (w 0x38c4c6814501e6 0xbac11e87930cea 0xba01cc709043a 0x175c69c40e38106))))) (q (q (q (q (w 0x1c5c10e87591182 0x2982079c7930e36 0x78c025414389d2 0x74c1758675085a) (w 0x12e01c87930e36 0x296c07984a10285 0xa2c489823905d2 0x1c5c384821d1182)) (q (w 0x74c1758675085a 0x3ce01c87930e36 0x8e4250804b14c1 0x1d640e9856f0e12) (w 0x19d438d842d02b2 0x87401c879305d6 0x10b4521414385d2 0x1c6c0e982eb0cea))) (q (q (w 0x2e20acc0390f26 0x4f416582cf065e 0x12e02581590002 0x1bec35584490312) (w 0x74c38b821d0d7a 0xbac33a842d0072 0x6ea05cc7930e36 0xbac33a80b90a3e)) (q (w 0x175c2fc40b98f26 0x62409141bb83a6 0x6ec3ac8a3902b2 0x1af436587770ec2) (w 0x244c09e80d90da6 0x87441983251a72 0x10b401c81d30e2e 0x2e438d82eb0cea)))) (q (q (q (w 0x12a091c793028a 0x1c5c10e86bd0df6 0x19d4216803903a6 0xe63c9871b05d6) (w 0xe406c8a250599 0x1c5c10e82c70312 0x1e4c17580b90cea 0x112407981428073)) (q (w 0x1c2411680ff0f8e 0x1e4c17580b90cea 0x7ac43a80390246 0x12e1d384b28073) (w 0x2e600d869f01b9 0x9206cc4af1705 0x1ac34040f3801a 0x1034012406b913a))) (q (q (w 0x7140de80c50176 0x3fe2b687ec8177 0x306c5ce8303048d 0x48e0bc8c1f0532) (w 0x296a04ac2250129 0x304a06bc42101ae 0x50e4cb813d91aa 0x197446b80470fad)) (q (w 0x7bc4d28a82828b 0x17c422f853882b3 0x6ee2e483f28313 0x216134808504c9) (w 0x73e5a5843303ad 0x20b43eb80df10e5 0x37e3f788071a2a 0x1d38a12))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15385147558010829840408),(2,2804229396314603143186),(3,981874339568910491),(4,981891933634003099),(6,873801142919995547),(7,15704498285),(8,136904701305013),(9,9187532508128418439222),(11,9371999958216128135272),(14,8707921675711229157559),(19,1121524965579645097),(24,534854479429344209761427701896),(25,309521583627854591288089780283),(27,1053968769662337179),(28,229256563482677),(29,76170591758956944252141660),(31,1540314641954725943),(32,129207784612002),(33,106663500800149),(34,116011497177237),(35,905329640121639065),(36,116011497177239),(37,8117540287063797604547),(38,1121524964774281385),(40,581897108317646762663648665748),(41,14020088499305101828141),(44,2039903),(45,9298167940976811278509),(46,2089179),(47,58035080741394615225794615),(48,8744797139563191902377),(53,14094321378694710280251),(54,75264155491030419136331912),(55,12618036868860898369561),(60,136903493492920),(61,1121501872546578559),(62,9371810780640545595444),(63,8523269561548874875049),(65,873798943896756375),(66,828762947891519640),(67,8707903644818099069097),(69,123160269275287),(70,76169411041232688092741781),(72,8117553796211935764634),(73,8560329690030137589928),(74,218257487749171),(75,16711999669),(76,534850852614991881575043637396),(77,855784545655660693),(78,2089050),(79,70125261608049452212535432),(80,959370087005331609),(83,579423041849166354041236054175),(86,75263897371723026096529561),(92,626472923775774151470902214809),(93,8670884048183659585691),(94,581898014126351560573459841174),(95,1148547663124029642),(96,309512817329053221160864653332),(98,873801142920011931),(99,1044962120431878302),(101,1121523314969731241),(102,8670960626972329730231),(103,981891931754954907),(104,1144051210053648565),(105,574472187722189651024408813721),(107,4021867630864963567643),(108,959382731254735001),(109,1121520016971964564),(110,75263897371727973898723464),(111,76169411005200041977569372),(112,8633950029289935356063),(113,7600932357313037353111),(115,1058448727709327517),(116,77077692015109374010048670),(119,1121525515335164073),(120,3579082731497512689689),(121,7527145383217088184475),(122,12986944727088863125535),(123,76170591772474340674019497),(126,1581182),(127,123157382684724),(128,4543794605697329718690700487499912),(129,3615971700101714714649),(130,210015244001311),(132,7121289991998519304344),(134,75263491484806059574755481),(137,119857237680279),(145,8560329685081529950377),(146,12986944728738130567197),(148,1121523864859844761),(149,55617340025842873998188680),(153,76473745542068633647620249),(155,1121523864859762841),(157,93701122785877303921459262),(158,8560329705973458854046),(160,1878069770197835800),(161,70126220951334575603638425),(162,7416460412427028340857),(164,864791196094103609),(165,1540284404378034207),(168,14094262435),(169,554663030772444934777493782590),(170,12886147193),(172,571737854203698003389277927788163977429016),(174,13423149177),(176,1044962119492493475),(177,12214804545),(178,927844889882189994),(180,41875469097791442607366718124755181748),(181,188029843808347),(182,71335294344911141041881258),(183,12886392953),(185,58337681374402168229200029),(189,126457259958377),(190,71939757254715705709002906),(194,75264118629069118711808150),(195,123160269275294),(196,71939757254721205347827882),(197,37782326334113491792052260),(198,981889733067243675),(199,2039934),(200,136903694680233),(202,136904701288617),(205,1139511872942481556),(206,1062978719441445059),(214,66498890031626629506416793),(215,7084306412612870471737),(216,1144037462735388731),(217,23021271441340478289095210102806608515522073133192),(218,58492969240490099660547452736063111253),(219,105561236906039),(220,105565331071033),(221,7969930299079227113641),(223,76473229051252266354827426),(224,1711491017931202620),(227,864791195288543289),(231,71335294322393141763981475),(232,112162870960277),(233,76170480961393413722538111),(235,8707921668563799457955),(236,1013430326977323167),(237,8523323608043005337753),(238,855784546662342809),(240,55617339782619903193497673),(244,1148520721598955641),(246,8670969634171584471212),(247,210015244501039),(248,8523418180336443785364),(252,103366643802266),(254,105564391546937),(257,4686036005156035502171),(259,8633932013241286017178),(260,70730388537581479883169946),(261,8781713157803979792557),(263,959367338091905177),(265,1540284404982013977),(275,572010483352526873),(281,9335065928325274181785),(282,1071983718196240553),(283,1531274456545517588),(288,4077244706686494667585091468992662),(297,616564869915907603014637543578),(299,767580858404659458988239634470),(300,684616968858771511),(302,8560329694978141315230),(304,2089024),(309,7010586999661312336025),(312,15168348322),(315,1058472920723636418),(316,38386973864503723826880571),(318,864791195288797241),(319,1135035760232996921),(322,103371643980144692064665682),(324,65289410674559257953902742),(342,959372836119945369),(343,1121502422705283220),(351,572010483688128534),(352,309514329740868481990093365273),(354,71636714043979869497786549),(370,1040455773032210599),(374,114859537981652103437107245),(375,1711436584387567645),(382,1544788553761218613),(384,112163139592379),(385,127008827957397),(388,1139540462862295221),(389,14295916706),(390,1139541013624758459),(391,112163139592373),(392,2988723862498156519490),(393,7527118359970660556956),(394,139101912670389),(396,9371806279240076607639),(397,14228742341),(401,1135030266031145053),(409,23576414949485369715179550),(417,1121522765750771865),(421,107214598815895),(425,628931575443817697552687677594),(426,1121523864859771033),(428,4612149942521428516896),(436,4686036005155095937084),(441,70124486763725866201800840),(448,1032497610029993780726429556818),(450,115758226319839991343521842),(453,871612549930666696256699121741),(456,1008911882332151963),(459,76169411041232688092758165),(462,14093884482799194873915),(463,12544348966810664149065),(471,14631469139),(473,130306356609221),(476,1540300897052647497),(478,1720444882751332383),(481,1022595298862900288690424864850),(488,61662338072320388378099860),(490,104465954168855),(494,14094294362598195322990),(495,1121499673590669460),(496,71939794170716354579538089),(497,1144019870952112191),(499,208923115102268),(500,14228111443),(501,1144028117692047542),(502,1144028117624897718),(503,4685954936513512513558),(520,572010484694827070),(521,932356736383549611),(527,3121499),(530,69825095843902),(531,69825095778326),(532,1585320401457225797),(533,520009945263184042463873393008442259988524),(543,12215058553),(545,2039904),(549,14094897809208430526543),(550,93700237387201062685048934),(552,8670960626971926872218),(553,129208187412646),(555,114912388505794),(557,1071983720075485385),(566,8671014676765800259753),(567,12987070831177568460873),(578,4612100382032457539620),(579,129208119910569),(581,7822369847941442863256),(583,218259165700130),(584,15906611389),(587,8523265057948307865764),(590,119860996235427),(597,1058473471284715696),(600,8744815164409612288203),(619,959378883769442473),(624,8523265057949113196707),(631,1058449279075770522),(633,75264118597542821405933727),(634,4543799557152783136232113650966548),(636,563009333156814868),(638,1121522765885300893),(646,12986944728738533318729),(656,10441334571815429300290),(660,1144028117692047546),(663,1058448729051619482),(666,123709890928812),(667,8154433775211216740500),(668,71939757254718455763452074),(670,139103053717676),(678,1062978718837366954),(680,1720444883153936415),(682,1720444883556851791),(684,15436415097),(685,16644882600),(686,122608902586519),(689,1121523315103834265),(690,846777347407585433),(691,139653010940122),(692,66801121355909952204644488),(693,15772303523),(699,869298094457921684),(700,1121499673456353428),(706,210021754331198),(713,103371643980136991590858792),(716,9371900854832250650687),(719,1135019818925662394),(726,1148547113099509926),(728,841863306866732484308530364469),(729,14094456515277746069598),(730,126457260343401),(735,105561639608375),(741,1121495824360300692),(749,38387453542908282603651134),(751,216058464321554),(768,139104127639708),(769,67103500542409780936212632),(778,4095654622004349616158),(782,37782326334113491792052244),(789,1135019818925662388),(813,1058466322579832990),(855,213859441066002),(859,218257487577106),(864,3121461),(865,187475121897532),(866,3547457),(869,213310356422684),(871,217708402933788),(872,227055728476210),(874,231453774987314),(875,9298226471827102138524),(876,3449141),(877,217708537167902),(880,7121298999747328417952),(883,3219733),(884,3252501),(891,3219739),(896,3137883),(904,3449143),(905,8080547707078648873122),(907,3416379),(917,3383643),(920,792320013149539043741066928153),(922,846777897163497635),(925,3187019),(932,3449173),(934,29319919527916864939679769),(936,3449175),(938,3416411),(940,229254751731762),(949,3514721),(957,828761848514101396),(958,1711436584052072501),(961,13422764135),(963,986394983572717723),(969,3416445),(970,623989487689483388551901577412),(974,1121499123834806441),(996,819747501359702073),(1009,115459500160689885913268276),(1074,628944875251318076495273345182),(1085,75264303276668684913254568),(1087,1144050659827318879),(1089,8117553791814291906722),(1091,1720480622986649694),(1092,959373385405841557),(1095,7859263336088862007444),(1097,7748506298356499398804),(1098,215509513912350),(1101,1711436585125814325),(1103,869299194237984922),(1105,2761035),(1109,140203773485214),(1110,4686036011202611159105),(1112,139101912670395),(1113,58337681405927365620785305),(1114,14698569890),(1117,15772475602),(1123,995399983804162202),(1124,5152311453301249089187822940962970),(1125,102765631471777038054629458),(1126,140201558532283),(1129,129208120066218),(1130,16040911006),(1132,1071985917487964323),(1137,1711436584387829820),(1138,3383679),(1140,3416405),(1141,1724929240522702916),(1144,1720444883154198590),(1145,8117540287063797637315),(1146,1711436584052072507),(1147,1121500773102297238),(1148,227057674731582),(1149,1121513418693976233),(1150,1071985917353828522),(1153,210015244525630),(1154,1148521271623344282),(1155,8781695141208057634985),(1160,1121523865061089461),(1165,4685936918815662743614),(1168,3137917),(1169,4686036005156035461182),(1173,8120705077),(1174,1148544913740734630),(1179,869299193969500329),(1182,70126220802705891154796680),(1183,999920078253891738),(1188,210015244632161),(1193,186923151433796),(1194,1062977067220328529),(1196,12986944728738600329241),(1198,8120705049),(1201,1071986469458731210),(1204,8818602137952919707802),(1205,1071985916682657955),(1208,4612122919274463854624),(1213,1040432681274646678),(1214,106389346379243693456040007),(1218,37782326356634788598030358),(1226,11437445232199628939305),(1229,9371950397727291424942),(1230,106115557154982),(1234,1891580569482674205),(1235,109959283810407),(1236,14094177263506634293307),(1238,1040435979876753577),(1242,70124486750212318741995656),(1243,1058450378654703779),(1244,1720444883825385566),(1247,1711436585126076507),(1248,855787295844130979),(1249,60755311598650549368701076),(1254,188574633525308),(1256,7158192487895150117023),(1257,113263322398919),(1258,1139539913106489500),(1261,1711436584387518493),(1262,1139539911093215405),(1263,15906726044),(1264,16040943774),(1270,136903896236219),(1272,123159933067357),(1274,1071984270166769859),(1278,15772328131),(1279,139653010940079),(1281,14094177265709348806750),(1287,1071983720075436230),(1289,1071985916481134748),(1293,959372835851509917),(1295,9150593986731625611357),(1297,139653010899039),(1298,105565599555647),(1299,188022797328406),(1300,98967321780281),(1301,188022797180995),(1302,15034171487),(1304,22971951954095916701679640),(1305,572011034853228594),(1306,11437553315291949621270),(1307,1932097572764876880),(1309,12175328514744127152194),(1310,129208187412678),(1311,128657827389637),(1314,756688303973269527),(1318,58487999441028388103494615459036364824),(1320,113262651236535),(1321,102266125508775),(1322,1540300898059329558),(1329,209465488687166),(1330,1144037464950333535),(1336,63478344985927296229721284363619360796),(1337,986394981894971547),(1343,98966449619093),(1344,136902688047257),(1347,990912328639266975),(1349,15385007945872021471258),(1357,92367097372725),(1358,1053954476615459010),(1360,1720444882952659003),(1361,2892123),(1362,188022797279302),(1363,2039932),(1364,1711473424000327772),(1365,13624737989),(1368,13624737991),(1370,12765570287955625025562),(1376,1121500773102297254),(1377,11363640238757300838436),(1378,104466155413658),(1383,12544222869319833788441),(1385,138554371817629),(1386,959370087072440473),(1387,1121513417821560985),(1390,990912328840634522),(1391,1585355586030780508),(1394,554662426678488025538321612936),(1396,1004406083547381919),(1398,1062978720179380399),(1400,71939609532131683140452521),(1404,990912328840544404),(1405,71939794188730202393526444),(1409,441404446233641010),(1412,9372022455321329320094),(1413,71335294362929935181734050),(1415,1531292598890307604),(1416,1711436583985127484),(1417,8486331036854419472534),(1419,14094321384196227981422),(1421,188022998654998),(1422,210015244476478),(1423,188025011920918),(1426,1540287703919845449),(1427,1071983720075288745),(1428,10403119255),(1430,9187325324954648723604),(1433,119860593516741),(1436,210015244632155),(1438,995399983804268701),(1439,767592343199653063989620260905),(1443,112162871140533),(1445,1062978718233223331),(1449,4612122903329330618393),(1450,124808261599429),(1458,4686036004055584088123),(1459,574474002033296809600184819878),(1462,1071985919097937995),(1463,1891617409095147612),(1466,94569275646117),(1468,11437233557519181594646),(1470,855785096552456355),(1471,8781713157805590405283),(1475,878304192523108507),(1480,115459537040667785749848158),(1483,8560262141533687939208),(1486,70126220951329077441519782),(1487,11474739607242592477278),(1496,1135030266232471725),(1499,4612172461069388365874),(1501,959373384130732181),(1502,8376949635118416150647697652203550),(1503,4686035996358868475963),(1505,873787398823288983),(1507,9371999958215322099796),(1508,16040845503),(1510,8670969634170376511647),(1511,1711436585126027349),(1512,8560118012050081652872),(1513,7600959387705820774551),(1515,119860459299015),(1517,71335294344902343740719266),(1518,10201538625),(1520,1067454278904684692),(1521,9298154414233064259749),(1522,1067477920552427668),(1526,121510733455532),(1529,127007486189734),(1531,4612100385330925314068),(1534,126455112474729),(1538,1121513418693992617),(1539,136901614297225),(1540,9371508999878261571646),(1542,1148548761762881719),(1546,1878069771338784859),(1549,1040432131384615062),(1550,101167217672253),(1551,1040435979809628329),(1552,8707921669112951423148),(1554,113262516986039),(1555,1058449279075852442),(1567,12215083159),(1571,32946217245302501107204124),(1573,123159530414173),(1575,15033426015),(1576,17047486559),(1577,15503868067),(1580,8486367067297953923135),(1581,15705358435),(1586,959372836052836505),(1587,115461049885357062149365854),(1592,1053968770869780564),(1594,100065759666233),(1596,1144037463138140328),(1598,7158165462447820128407),(1599,846776247090618516),(1602,314474552489441271388800622617),(1607,66498890031626629506572450),(1608,1121520016971964612),(1610,100067638714425),(1611,106663500767381),(1615,76169706220666913933467834),(1625,71939277558298949392384158),(1626,8707921672961711890605),(1628,1121524414011711682),(1631,2089084),(1633,1720480623255085150),(1635,122608030015637),(1637,8228243272802927886523),(1640,7859231816388424515733),(1642,65289853518029062610895001),(1647,864793395117137981),(1648,1116998272919437369),(1652,1058450378587398298),(1653,7084405511049885106344),(1655,103371644034197779305365586),(1656,1008889885857603607),(1657,1148518522038804630),(1662,106663500800151),(1665,14020390289414376366172),(1668,8670929096825860694165),(1669,17114800252),(1672,1040435979876753583),(1685,614085967448973810198726082741),(1690,999919528095088794),(1691,986405430275440794),(1695,873798943896707223),(1697,8634112156673470488634),(1698,756688308402659385),(1699,927847638459932822),(1700,1908857),(1701,16979583071),(1702,1139540462862434485),(1703,959373384130699413),(1704,113262651236539),(1706,71333560148283137287602345),(1707,210564866211900),(1708,4686036004055584063548),(1709,1049463522445557957),(1713,15436677241),(1715,8634067138824910356628),(1717,8117526774615043907737),(1718,14094524611),(1724,873797844385079445),(1725,14020534418896909189245),(1734,188572821504050),(1737,105565196853305),(1738,98964167204921),(1740,1896085268621598742),(1741,136904634491092),(1742,139653682085999),(1743,136902687924377),(1744,15772377283),(1750,14351972229807048187922),(1753,9187406393047214530718),(1754,1873567270283255867),(1756,37782510954696408232845337),(1758,14314907603774008893458),(1759,14094370921041806483550),(1762,1044962122311262411),(1766,1540370725571559494),(1767,1121523313560445097),(1768,1716011111039008838),(1776,8560194574343392796825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be3a8806f0f79 0x20b20f1c2270f59 0x1faa0f5c86104b2 0x84c0ac41f38912) (w 0xcc43a787670f42 0x122451987590daa 0x5663b4815883ff 0x2b0c11d82f900ad)) (q (w 0x1b6437486b7027e 0x7bc0ac82510db6 0x1de03b821b1206 0x276c029850d1499) (w 0x1e843d387930ed6 0xee458d814b00ee 0x143c0ff84891456 0x14c21540778436))) (q (q (w 0x1e4c3b487a30cea 0x143c03b874f0ea2 0x134426a87b50f76 0x36b43654053893e) (w 0x246249809080ef 0x21fc2a2805d10b5 0x2f4012413f90ce 0xb6c562840f19d2)) (q (w 0x54407040bd8192 0x29c08e80c905c2 0x2a1a053c4930056 0x47408d8ccb017a) (w 0x201a05ec0a70926 0x224c6a7887503d6 0xd1c08c84930ad6 0x2b1419c805d014e)))) (q (q (q (w 0x32405e81d91a6a 0x2f60078670814f 0x6f465a81e715d1 0x105c2c78a8717da) (w 0x3860538493179a 0x29c2498d6d0a0d 0x32401482090192 0x29e07080a70016)) (q (w 0xa443de80d90fad 0x134c25e40e18526 0x5463f187f88297 0x1fe4287805d0fd5) (w 0x35aa0acc2270e9a 0x76603382b1111e 0x1f820f3c05d1459 0x201a0f1c7e503c6))) (q (q (w 0x6201fc859007e 0x16a036c06d180a 0x1344099405b8046 0x7ae0e282708267) (w 0x8062a185031445 0x1efc3ec8c85105d 0x2092102c87910c6 0x1ffc3da883d16a6)) (q (w 0x84624e856a8413 0x8760168029030d 0x1b2112c2bd06a9 0x34a036c0cb18a6) (w 0x11cc1fd40cb8b92 0x77c0d440d38756 0x34fc01841a7834e 0x2e5c1d381a702e2))))) (q (q (q (q (w 0x5415280d3004a 0x34e04082888063 0x8340fa809b15c9 0xc401781750352) (w 0x402018c015054a 0x26e00a82b10ad2 0x4061528d3f04d1 0xfea04cc2b70131)) (q (w 0x12da0bac5c908f2 0x5e45b341a98ca6 0x19404c41df853e 0x2754061809080cb) (w 0x79c62840918a5a 0x366c249887a8133 0x7d6075811283cf 0x25aa106c3f10979))) (q (q (w 0x10642f642278692 0x17b4297865a8457 0x8ee4ef81bd0f0e 0x1366cd80ef0099) (w 0x3be1de81ef1129 0x8f62b981270281 0x151c27580d709d9 0x19c40ea87550906)) (q (w 0x1e4c05e85cd0cea 0x35e28c88750f42 0x94624f89ed1551 0x1e4c12880d710b1) (w 0x221a06bc5190f42 0x94606b88750a8e 0x21644f683e31205 0x21d424f80d704a2)))) (q (q (q (w 0x2da06bc6a710c2 0xcca128c03501aa 0x13ac2768107089e 0x94427a410783de) (w 0x13b422788950dee 0x1cac0f783bd09d6 0xbc43c8836911ca 0x120c28c849f0efa)) (q (w 0x41c34042558a8e 0x41e472872b0d0a 0x15cc3d081051461 0x2a04412839f0006) (w 0x2b3c2d889db0552 0x1d142a3848301ae 0x127c33a81d50eca 0x146443a87910ce2))) (q (q (w 0xa74465400390c2 0xb8c00187e5020b 0x41c3a287910cea 0x120c06b824f0a32) (w 0xe43088750a8e 0x19d468182e30209 0x218428c87450f22 0x160c2ef410581ae)) (q (w 0x1b442ec8387177a 0x113c05a82c9112a 0x7bc2a884eb09da 0x239439586850d02) (w 0x151c00182c7020a 0x218443a85190906 0x206402681b08007 0x1366cd89ed01a2)))))) (q (q (q (q (q (w 0x35c24f800310b2 0x35c24f804c8007 0x2efc12a87ee809b 0xc02688590a8e) (w 0x2d6430851910ea 0x2564092803500a9 0x1cac3b584a509da 0x1e5c3c887990e92)) (q (w 0x1dac11e40358906 0x15628c87a10f4e 0x2f4275857d16d9 0x1e4c3aa83810ce2) (w 0x3462a384830a32 0x1b6c58886e90069 0x1d9c2b9844b06c6 0x7bc1de860901a2))) (q (q (w 0x146402a86850d02 0x2d414e822d0a8e 0x2184001804d10b2 0xe35380d710ea) (w 0xa026c77d1059 0x1d4458d40038d22 0x2d63a8803e80ab 0x2ce2001c6a50005)) (q (w 0x2f4068c79111ca 0x162c6bc81f081af 0x37144e941058b1a 0x7c6001884a83ab) (w 0x7144db862b03ad 0x13f411d8bec847b 0x15ac4f080cd13fa 0x231a066c0a70926)))) (q (q (q (w 0x8ee21e853f01da 0x2de30e8221016d 0x23425b823b0971 0x13b412880b68443) (w 0x3bc36d86f7091e 0x1a1419481ef05e2 0x2de3be87910e56 0x87c11c895900ad)) (q (w 0x1b6417880b70002 0x1df43cc876b0f2e 0x366a000c0ef0dce 0x19141bf40138026) (w 0x6be6a281ae80af 0x19c433a8a71188d 0x1e5c3d189a50ae2 0x171c11242398ed2))) (q (q (w 0x35422780b6844b 0x87c27684eb06d2 0x62c242823f0c9e 0x2de3be86c105e2) (w 0x14b404886790339 0x323a048c52d037e 0xeac66840d58616 0x62e18584b3096e)) (q (w 0xb7a0cec2631739 0x4ea0dfca7f03a2 0x1e4438888e50d0a 0x7d416c413b8f2e) (w 0xc409680d283a3 0x762018c4d300ca 0x19602384d30136 0x26e18588f301a9))))) (q (q (q (q (w 0x92404d81470109 0x102420980f28137 0x70c0de80bb005e 0x34e0fa82e08177) (w 0x12c0c540f382ca 0x3ac003404b8616 0x51e4db8ce9022e 0xc4a0b2c06718fd)) (q (w 0x2dfa0c5c3150aca 0x86c51941d98b22 0x21ca0fac8750fde 0x155407741f183e2) (w 0x8ee1d78cee843f 0xc84038842710e9 0x178c00682de847f 0x295442642558b1e))) (q (q (w 0xc84213425990c6 0x55c2ef425b80e2 0x2dc07780b30802 0x183400084ed09d6) (w 0x1e441b488e50e56 0x63be82f10506 0x3a059c69b03e1 0x7605985f3003a)) (q (w 0x19cc3f682f11055 0x122400040b7937e 0x628787d710de 0x143c00089590f59) (w 0x424481068003 0xb1c04c88610a1e 0x4dc036849f049e 0x1dac3c880b30b72)))) (q (q (q (w 0x7400880b70f32 0x642c88750d4a 0x4229858905c9 0x635380b30b72) (w 0x463cb8751163d 0x153461280f311ed 0x76059865503d6 0x41e47b82d31125)) (q (w 0x10240abc47508d1 0x41c0418db313c2 0x15e42b383cf168e 0x194c2c88d0910f6) (w 0x2cc4fe80010d4a 0x17f45a382c4820f 0xa7403c8107003a 0x178c170401d8166))) (q (q (w 0x1a14138800d0642 0x27f443a80991b7e 0x2dc3c888e50166 0x1a9442c85f313be) (w 0x82c10c4107803a 0x11dc1fc864917ae 0xd1c1a289e1005e 0x134409b8c070442)) (q (w 0xeb465c8079180a 0x5a432989fd0d4a 0x2cc00e866d020e 0xaa460381b28417) (w 0x2cc03c84d10b8a 0x2cc33387948367 0x171c0df81aa8433 0x9458981bd042a))))))) (q (q (q (q (q (q (w 0x2cc4fe8bbb192e 0x224c12d82da8357 0x12ec29f80ed01f2 0x86426a80190356) (w 0x216410581b30f2a 0x27f435288750002 0x41c0b485910ca6 0x6ae059801d0cda)) (q (w 0x14bc0dfc9e11965 0x17b2041cb290106 0x171c4da82d70c7e 0x224c3338b1304ce) (w 0x10e421984ad0106 0x2cc26a802313fa 0x179c2f281568107 0x14bc16f8347005e))) (q (q (w 0x20c25d8a7f011a 0x13542b383cf0032 0x164432989fd0002 0x18ac059810702d2) (w 0x1a9400e81b30356 0xf3c0df40838cda 0x10cc1a383450ace 0x335425982210872)) (q (w 0x435281b30106 0x5a42c8865313fa 0x2cc00e866d020e 0xd140df40838356) (w 0x33f40c24157868e 0x55c16c82db0386 0x2aac21b8567079e 0x6ac31580830756)))) (q (q (q (w 0x7408381690b22 0x1a9433680b313fa 0x1e842d9401d8002 0x216443a800f182a) (w 0x216400e88610a8e 0x1a9c35288750002 0x762b1806c8003 0x1b618584d50359)) (q (w 0x2702000c001154d 0x2041c14d01a6 0x1b5c11e40018d22 0x41e07c831e81a7) (w 0x99c10380131651 0x21cc1278dcf16fa 0x1e7415380010d36 0x2ca40d38d368027))) (q (q (w 0x784437414d84c6 0x25ec04c883f10da 0x36cc09b8019029a 0x133402e8875014e) (w 0xa9c00085c70cd6 0x4e00980b3180a 0x17400985b5002d 0x344410340138002)) (q (w 0x53653180bc802f 0xbc56e81578a12 0x1e1c00b8321068a 0x29c009858d0b16) (w 0x124c32a805d10ea 0x1a6c43980990166 0x356c33540138002 0x195400984cd1922))))) (q (q (q (q (w 0x1e405980010926 0x2640a640138166 0x21d456e85090a4a 0x5e34d887300ba) (w 0x2640ab8667096d 0xbc00b8a7f01b6 0x21d40538321068a 0xaa4059849300ba)) (q (w 0xa74000869b10e6 0x199c25c40178026 0x9b40a78787071a 0xa7400b808d1652) (w 0x195400982a30552 0x434d80b30926 0x2b145f68d6680f3 0xaa400b808d00f2))) (q (q (w 0x1a6c009829d0546 0x332009c0010166 0x124c00989fd04ee 0x1612000c0b30002) (w 0xb8c33a879111ca 0x21cc284852503f2 0x21d4249856b0122 0x29c0c3401380ba)) (q (w 0xd6c009893f0d4a 0x174190800107d6 0xc046134013814e 0x3544228852b17da) (w 0x4e249856b0026 0x2d1c21984310975 0x2c2200bc5e705be 0x2f945a340799156)))) (q (q (q (w 0x2cb2046c2df0bda 0x1e404681bd05a2 0x34244498119002e 0x27f4000856b0caa) (w 0x2361f38872802f 0x13aa048c4cd0af5 0x10bc048809913e2 0x2340e78b4b07fa)) (q (w 0x1a0c3d087930eaa 0x1e4087834d10ea 0xc1c0be86091792 0x7ac27782e3168e) (w 0x5c329847f0616 0x1a6c43983210002 0x342200bc01310b2 0xbfc15784ef008a))) (q (q (w 0x1ef200bc9fd002e 0xc846a787ef0206 0x14dc036404590b2 0x236185808909aa) (w 0x1e5405783f10759 0x135435483550262 0x23401280890576 0x15f40de80451126)) (q (w 0xc2c00b865505be 0x201c009869f0672 0x1164fe83710002 0x16c08c810706a5) (w 0x46a7806d1126 0x1340f1405b8616 0x2640a9813b0a1e 0x1a9402d885910ea)))))) (q (q (q (q (q (w 0x5c009832110e6 0x418586550afa 0x2fdc416404d808a 0x20b44c287ee80b7) (w 0xc2c403889300e2 0x5643d640af90e6 0x54c3f280ff03e6 0x2bc0278d4f00b6)) (q (w 0x21cc349857d100e 0x143c036815280b7 0x134349805b0a12 0x19542be869b10e6) (w 0x4c42c83210002 0x27f4022830b002e 0x71424881ce808b 0xfac31c8538809b))) (q (q (w 0x164400580010d26 0x16e0228013038a 0x21cc04c8d5910e9 0xb8c190805b0d22) (w 0x114277830d0be6 0x16e02284ef06e2 0x15346a8869b0c55 0x714277805b03ae)) (q (w 0x4c00b80450ad6 0x14e434883ea8027 0x164408a800100f2 0xb5c2b5849313fa) (w 0x1e846df40178026 0x24451184f10eaa 0x23640c483fd08aa 0x16444fe82d70162)))) (q (q (q (w 0x3b4073885908fe 0x21d4009818d1aa2 0x15ac00b833b0926 0x634010816d0c72) (w 0xb5c2b585910926 0x7d200bc01313fa 0x4403833b055e 0x216402182d30642)) (q (w 0x9c42be89fd0f0e 0x12ea022c013002e 0x16e20c8b330866 0x92c3528a2300bd) (w 0x17cc5f2802503ca 0x233443a805b0bda 0x21cc13882d3100e 0x10c006811500f2))) (q (q (w 0x27f400b830b0f0e 0x114000801305ae 0x12ec26888fc80b7 0x17b2048c1a900bf) (w 0x1a4c29f840917ca 0x343c3805b07d6 0x45402280790122 0x27f402182710002)) (q (w 0x4c16b80170616 0x14ec1f5822a80b7 0x24402d868d0c02 0x9c4006804500f2) (w 0x5c18587870086 0x4c16b811513fa 0x1a9429f40138002 0x25ac18589dd0122))))) (q (q (q (q (w 0xc2c32a8013004a 0x12da00bc01312d6 0x4c4b5830b00be 0x11459e8016808b) (w 0x10cc2f640178026 0x5e02280170882 0x5c4fe804305c1 0x1c4a00bc01312d6)) (q (w 0x4c4b5801713fa 0x117c6d08882802f 0x29c0f68bed005e 0xa12022c1c3037a) (w 0x16e3f7848905fa 0x6a426684d10132 0x11442c880700da 0x6f416a8b2d0afa))) (q (q (w 0x44fe8043002e 0x4c4b582710b12 0x134426a805a80bf 0x14d421e80990972) (w 0xb540128b2d00be 0x6f4403800d0086 0xc2c4fe804510b2 0x25ac13885890afa)) (q (w 0x10e00b80010026 0x16e185808d1125 0x1fbc3de821b0181 0x17e0278d091a9e) (w 0x4403802b00b6 0x1424171830b13fa 0x10c16d80f9004a 0x5c0de853d10e6)))) (q (q (q (w 0x201a02dc01312d6 0xc2c4fe800100be 0x10c16d850905c6 0x25ac0de853d10e6) (w 0x7fa02fc0170026 0x1e643087ef0436 0x2362448d8d0989 0x201c1af889f00f1)) (q (w 0x26400088590026 0x19d203cc87510e6 0x22c34588750022 0x16c02f889300e2) (w 0x142429e853510e6 0x5c0228859037a 0xb8c4b5830b13fa 0x46009804305b6))) (q (q (w 0x440385bf084d 0x86c046405b90ea 0x17e03c850f0fda 0x46c345805b113e) (w 0x15f440380710112 0x27f4008806d0086 0x11442c82710002 0x264009896b002e)) (q (w 0x201a02dc4cd10e6 0x26442c800100be 0x1eb202fc4cd10e6 0x17c266807500a6) (w 0xe5c1af869510ea 0x201c02d88931a12 0x1b4021857d0616 0x9c400089fd0022)))))))) (q (q (q (q (q (q (q (w 0x25ac00b804510b2 0x133443980990026 0x47c01740538d36 0x159c09c805b88d2) (w 0x70c34e868d0d3e 0x10dc02185e7008a 0x325c5dd84b316aa 0x12c1e7830b096e)) (q (w 0x1b400b81bd00a6 0x9c42c4801113fa 0x159a02fc01312d6 0x1a541bd805b0d52) (w 0x325c1e7805f0c56 0x12dc0258b55086e 0x4402980d50966 0x16242f3804305b6))) (q (q (w 0x6f418589fd04e2 0x25ac00b80450386 0x25a432a40118026 0x1a0200bc0110026) (w 0x3144f040438e02 0x15ac4fe80170022 0x26dc07580d2802f 0x10bc5a5404599d2)) (q (w 0x1aa40228b470876 0x51c266869d0af6 0x3ac003810b009a 0xc2c6748493136e) (w 0x2182025c013002e 0x425e8067007e 0x1c0158b33009a 0x1d743a889b701d6)))) (q (q (q (w 0x2645a583fd09e2 0x124c42c847f0096 0x5c1858ce90162 0x16a4142404d8026) (w 0xf342e5824916ea 0x135425486670cc6 0x1d743a8804d09a2 0x45a583fd09e2)) (q (w 0x2c424a847f0ca6 0x33a407580070056 0x12c04c849310b2 0x5c18589b7060a) (w 0x33a407589df0026 0x4c00b830b136e 0xff402184f0800f 0xae43a80990c12))) (q (q (w 0x10e2f98d571b7d 0x21d4021802b1695 0x26400380450d2a 0x216423f801110e6) (w 0x124c4db80b105c6 0x4c00b830b19d2 0x2a2c3d040078096 0x29945a583dd07fa)) (q (w 0x1a7c346860110ea 0x3ac058804b000e 0x216418589b719d2 0x182400b847f0926) (w 0x7c400080130022 0x86c03e40078d36 0x201c43a813b04ae 0x1e5c38880010292))))) (q (q (q (q (w 0x4e05a8cf08023 0x1eb200bc71116f2 0x1f940f987ed0582 0x2640a4801710b2) (w 0x216400780b70f2e 0x1c000880710e6 0xed400984ca802f 0x122436a857d0b52)) (q (w 0x1d4404c85c10436 0x2dc00b81670f2e 0x21cc0038859001e 0x201c05985630d36) (w 0x84c3d640138002 0x1e5c3a880130fda 0x1c42c800f016e 0x4403869b10e6))) (q (q (w 0x1c01380b30ac6 0x4e0ca86a70d4a 0x27c200bc2130f55 0x139c34d88730d4a) (w 0x1a4406f8874804f 0x4c05980010252 0x25c34d80270b72 0x139c000803e8057)) (q (w 0x9c33887970ea2 0x2184015869b10e6 0x1e1c46440278d4a 0xae01686550b16) (w 0xbc3c389ff04a5 0x1a442498c530056 0x1a9c05980a7000e 0x74c259403f8002)))) (q (q (q (w 0x16e4333803f0126 0x124c34888750d36 0x4c04b86a50d4e 0x19c201fc0010166) (w 0x180c0b385090022 0x25c2c580930b4e 0x21cc04c835511aa 0xac01f81870d36)) (q (w 0x16e42498c530d4e 0x29c35280070026 0x4348802710b2 0x1e1c12940118166) (w 0x1a9c01581870022 0x216424980a718a6 0x1a940598007004e 0x2a9a008c0010d22))) (q (q (w 0x460038011001e 0x1fbc56b800100f5 0x19cc171889b06be 0x1b3a009c7a10f26) (w 0x144c2008a33012a 0x211c4278c710bb6 0xbcc00989ed178e 0x1c338867301ca)) (q (w 0x201c193867f0022 0x1e843c980030002 0x1c6ce86828027 0xc9c009867f0022) (w 0x3a000c001100e 0x65538001000e 0x1e42580031a15 0x1a9c4168001031d)))))) (q (q (q (q (q (w 0x462c78bda8003 0x88c59f8a451469 0x4e0008819100e 0x6c1ef8be30419) (w 0x406e8067041e 0x9e09b84d50d4a 0x31e2015c1330171 0xe43d0403f8002)) (q (w 0x116031819a8087 0x366c413832311e9 0x1e843c98a81021a 0x21cc00180991406) (w 0x1a9415a80970d36 0x12e000881910ea 0xc8c0018bbf104d 0x20644398027009b))) (q (q (w 0x2b02013c6a50002 0x194c58584f310ca 0x11443d82110c02 0x79c51180270056) (w 0x25c35280010096 0x21ca013c875056a 0x2064056869b009a 0x21642a386a50002)) (q (w 0x110c43a80970686 0xc26a823a8057 0x367c15a88730322 0x25c1a188590a8e) (w 0x1d4434d844310ea 0x151c0158a030f46 0x110c013834310b2 0x9e0008875012e)))) (q (q (q (w 0x2f8c25e4007800e 0x41f88ad50492 0xad41aa86a501ba 0x142015c06709aa) (w 0x172c126830b0b3e 0x1a34015801b033e 0x3741aa84d500ce 0x415a8027000e)) (q (w 0x2e7c00940078d4a 0xa741f180990027 0x25c352826f0566 0x4a00dc8750002) (w 0x21d400083e304fa 0x1ed439888248027 0x1d442448b250b26 0x8143d486c50f46))) (q (q (w 0x440c86a50132 0x110c42c809710ea 0x1d4411c402790e6 0x9c1ce8825164a) (w 0x4c0f388590a1e 0x1c1168443040a 0x25c43a80011032 0x9e43986a50132)) (q (w 0xf7a015c0011985 0x30844448af9193e 0x238c28485f310b2 0x110c1b988f516ca) (w 0x1e843c985c717a2 0x64013801b0056 0x21d43528099000e 0x206443982e70d22))))) (q (q (q (q (w 0x1bc226401b8002 0x20b400d88070412 0x1c01587a30e22 0x21d404b86a50132) (w 0x440c88730d22 0x264009401b8d36 0x26543d940138d4a 0x1d4422680170426)) (q (w 0x110c00088190e22 0x21642878b6f100e 0x4439801300ba 0x1c47d869b0886) (w 0x2442009c0970036 0x6c26880130b8a 0x49c04c85728027 0x1e643b584430f6e))) (q (q (w 0x440c882711ea 0x21cc19186a50006 0x366c003869b0d4a 0x20b2003c0970026) (w 0x1a6c439800f16ca 0x2064348887500b2 0xfc003c0070002 0x36d2009c6a50d22)) (q (w 0x440c882d0072 0xb342378076802f 0x1dac03982ef05da 0x123415f87930e2e) (w 0x1e843d383590c9e 0xc94093891b0776 0x1fc43d687e702a2 0x301404c80170fca)))) (q (q (q (w 0x21cc66f88190886 0x1a9443a80070002 0x78c02189a8802f 0x1a9400088190132) (w 0x89400b80070886 0x2cc34888750026 0x21d2009c69b10e6 0x74009856300f6)) (q (w 0x240a009c013000e 0x209c01c83250f42 0x1c22180130fd2 0x21cc00180011032) (w 0x1a940d888750d36 0x1a440008819000e 0x2ec2f440018d4e 0x7c08940038bd6))) (q (q (w 0x21c2003c2070392 0x33ac32440138002 0x197400940178d32 0xd24133826f0037) (w 0x81c00381d0803b 0x1c04181e8800f 0x21c402e8349003a 0x1a5c10e40078002)) (q (w 0xd2407981fb181a 0x76003805d005a 0xb8401b80eb019d 0x33cc0fb818105b2) (w 0x1c014801d04da 0x13aa003c34900ba 0x122409f887d143e 0x76000805d10b2))))))) (q (q (q (q (q (q (w 0x7e40381b70025 0x9e33880410645 0x9bc1338071144d 0x9c3cb87510cba) (w 0xd241138543197e 0x186402e8859181a 0x4c34b85f30d1e 0x9e009826102c6)) (q (w 0x2d1c1a48ce10cb9 0x178c12a800d05c2 0xd7c01385910b1e 0x4c2fe89df04c2) (w 0x194425400d8002 0x28b443087ef0066 0x2ff44368819134e 0x21cc32c865d050e))) (q (q (w 0x1a3c130800d10e2 0x9e000805d0d2e 0x287c3e0813f1b71 0xa6000887d103e) (w 0x21841af850f0075 0x17442c802710e6 0x34347869704c2 0x114c52988d2804f)) (q (w 0x3401386410962 0x16b2006c05d0bfe 0x2fc2c4892d1562 0x107c47a4027801a) (w 0x21f440f8a1f003a 0x16bc32c800100ba 0x294c0118bd7147a 0x1a5c130805d004e)))) (q (q (q (w 0x18642c485eb0d1e 0x9e00680bf07fa 0x3524015c1d50b49 0x3430c8589017e) (w 0x5d412084e28067 0x4440cc81970082 0x18ac21780170aba 0x2f5c4e8868b0956)) (q (w 0x3a41e388cd1666 0x116c49685bb141e 0xd7c347869700ba 0x76405f858904c2) (w 0x340138aed0c32 0xce01980178002 0x287c00e841f0ce9 0x2414171803310fa))) (q (q (w 0x2ac42de85ad0306 0x1a5c02e80170056 0x2bb405f83fd0d1e 0x9c0ec85890006) (w 0xe000800d0c32 0x2c9200bc0010ab5 0x59442082e3139a 0x76000886700ca)) (q (w 0x25c444482991839 0x3c409381d91016 0x287c00e87c10052 0x4433887d027e) (w 0x21b400b8bdd003b 0x1a3c130800d0006 0x17442c86190d2e 0x9c0328782804f))))) (q (q (q (q (w 0x3430c8017003a 0x1a3c130800310da 0xe02e88590d2e 0x21c4006cd950cb9) (w 0x27f400082610006 0x10a41c18a3a8007 0x1b944a984eb0e76 0x1e4401a87490e56)) (q (w 0x19741b386750f2e 0x5043b385730ae2 0x2184516892b12ba 0xc8c42c88731096) (w 0x21c433f83e900ba 0x1a5c34782610006 0x62001c0010b9a 0x139200bc1a5056e))) (q (q (w 0x4356401d8002 0xa600084e2804f 0x34aa019c00109bd 0xe4c03f40018002) (w 0xd62de8235120e 0x216201bc50710b1 0x235401a40398a06 0xee64a8012806b)) (q (w 0x5ea01fc00310e9 0x1624236404187a6 0x1162e48de08087 0x116a025c2ab07a1) (w 0xa641b9404d8c42 0x14e14b8d4680a3 0x62a02cc5c303bd 0xcf449b405b8536)))) (q (q (q (w 0x17e14d80ca80bb 0x50a036c4230621 0x124c42c406f8b76 0x1d645a885880e7) (w 0x216203bc40f10b1 0x105442c4079882e 0x1f6298885880f7 0x2162041c40b10b1)) (q (w 0x13ec42c408989ee 0x2460648858811b 0x2162049c0c310b1 0x14ac42c40958a66) (w 0x2663c38858812f 0x2162053ca7310b1 0x13fc42c40ad8a02 0x2c62828858815f))) (q (q (w 0x4aa004c4e70011 0x97c0ce40b38536 0x181c18b8122816b 0x121c0438be1004a) (w 0x18142cf40b78532 0x91c1a28087016e 0x162c181802f18fa 0x9945f980b50232)) (q (w 0x21e2dd816104d2 0xa6c69f897b0209 0x2c205ac58d0b16 0x125a05bc0af198e) (w 0x15ca00bc217002e 0x2a7205cc4eb1546 0x24c05840bb871e 0x30603b80ae817f)))))) (q (q (q (q (q (w 0x30e34089550ae1 0x3162f480770049 0x3544017830113a1 0x17a403d807900ee) (w 0x326576858903b2 0x32e03c858f0bd1 0x258a066c3e10bd1 0x284c04c40cf87c2)) (q (w 0x2222049c0930196 0x172400c40998e6a 0x13b2065c1a10346 0x212069c64f0592) (w 0xc2c06c808582e2 0x940af81ae81ab 0x284123824500d2 0x4c00f826f062a))) (q (q (w 0x20b414987bc80d3 0x20b206ec01301b7 0x4c06e823301c2 0x37e1d5814a81bb) (w 0x1cc134823f04c9 0x20dc14887de80e7 0x37c0ae801281c3 0x37e034853b00ce)) (q (w 0xe4405281930201 0x12ec1d48d3f1126 0x28406f80d502b6 0x7c137820f00ce) (w 0x36c034853b01ba 0x7e009865d0026 0x1a60588a3f0159 0x2dd409a81930149)))) (q (q (q (w 0x296133826906a2 0x7c056cd930cb9 0x2444f0401f8026 0x1dc05880918126) (w 0x37605680128127 0x31206fcaab016d 0x8c6a640c58c02 0x2182062c601018a)) (q (w 0x1f406040e58d42 0x39e05a8b268183 0x2d432a816100e9 0x1ef41378d930b5e) (w 0x58c4ae865d0cb2 0xe444e140e9905a 0xc6c0348071016e 0xed43a883f504b2))) (q (q (w 0x316463384110f46 0x144184867d00ea 0x54302807d08f2 0x1a8400f87bf00b6) (w 0x1abc6de84a680d3 0x20641df8229000a 0xc24552803d024a 0x1d243a886d50ed6)) (q (w 0xfbc20e860500fa 0x16c3d187a70902 0x1a443787bd1372 0x16bc5fe804102f6) (w 0x1964006826f050e 0x58c4ae88610cba 0x352c350801f1096 0x1641680e918b6))))) (q (q (q (q (w 0x1d5425282511569 0x1da43b38749007b 0xd9407785730dee 0x1a141de8aa10c1a) (w 0x10628584830d02 0xe0c1ff83d900d9 0x1dac25184eb0ae2 0x1e843d387490eaa)) (q (w 0x196424180410f46 0x212c437850b0cba 0x352c350801f10c2 0x4c43a882d000a) (w 0x23c428588ea800b 0x23a401e40418906 0xd9432e403d8906 0x1bdc01e87670ae6))) (q (q (w 0x151c478821f077a 0x145c1c5403d8a16 0x1ec04a80be80d3 0xd1c0de802f004a) (w 0x13bc16d82df00ea 0x1d2036c52f1162 0x1f403b80931696 0x1b62fd809100da)) (q (w 0x8406086530189 0x23404480919a9a 0x185c2c488bb0bd2 0x4540ee40898bf6) (w 0x17ec048803913c2 0xf52046c07700fa 0x1143a882591336 0x1964342817b0f46)))) (q (q (q (w 0x1efc02d808d0a86 0x9bc14882930fb2 0x1a8400f80890cba 0x2b4002816f00da) (w 0x1d408b80b08113 0x5457d805113c2 0x19642d7817b008a 0x8c03e8077011a)) (q (w 0xa4c3eb87bd00b6 0x1b42fd865d0522 0x2242ca800502de 0x5bc0368a25001a) (w 0x4c4168875000a 0x185422780b8801b 0x7bc340803d06ca 0x151c24183bd11e2))) (q (q (w 0x1484128403d8a16 0x2ad407a85710706 0x1a425284a309d6 0x1e9c3a487550ed6) (w 0x120c01e87a30f42 0x11c201ec50b0a8e 0xe0c22384051146 0x108c1ec875509d6)) (q (w 0x9e432c80410f42 0x142c01e8325073a 0x212c07284830a8e 0x3400285cd003e) (w 0x4c43a882d0cba 0x24f2002c6a30d1e 0x21ca006c2170b7a 0x1aac06e401f800a))))))))) (q (q (q (q (q (q (q (w 0x19743558d92807b 0x16e30b80c88083 0x16602c858b00fd 0x8c411786c3046d) (w 0x165c58140698a32 0x19641c286810b36 0x21b407e8861189e 0x1fbc0348a9b00b2)) (q (w 0x9bc4398c4b10c2 0x197401d803d1b26 0x9aa01ec84b000a 0x640bc8035067e) (w 0x2a6c6b1800d801a 0x9bc6c9803b0fde 0x16200cc03d0cba 0xa7c0064035853e))) (q (q (w 0x6600c8012801b 0x3a006c0350019 0x1f7201ac5f300b6 0x14303403d800a) (w 0x16e002831c80b3 0x20d2034c0050a81 0x14013406d800a 0x1f60028ad2804f)) (q (w 0x2ec203fc0050b3d 0x145f14089800a 0x246002827e811b 0x2122002c00501ed) (w 0x172401840938a1e 0xec00c8d630f7a 0x6c54d828d1b26 0x4c02080130fde)))) (q (q (q (w 0xc66c980128033 0x6401d800d1451 0x6c01880130036 0x19c42888848801b) (w 0x8b40064019937e 0x3405a806e8037 0xee091800c8063 0x340bc8299010d)) (q (w 0x1be2848c088083 0x3403a815b0915 0x2b662580bc812b 0x185c2c480610199) (w 0x185c06740b9801a 0x24e2888092817f 0x30623b861b0c91 0x31600680471ac5))) (q (q (w 0x264041c083016d 0x135c04b83ab0976 0x222204cc00d01aa 0x90c06581710106) (w 0x85c1d584bb0132 0x3426b809701aa 0x406f809a8107 0x135c04b8083003a)) (q (w 0x15d200ec00d01aa 0x32041c1210a96 0x2dc2bb4005800a 0x341878095000a) (w 0x2140718052800b 0x1ec029c00d00ba 0x1600e800500f2 0x2bc59485431721))))) (q (q (q (q (w 0x17604a800d0162 0x16401b85430185 0x1424044806901da 0x7404a821700ba) (w 0x2944041837e806f 0xc6c0dd846b08ee 0x23943b580370176 0x1405687910f32)) (q (w 0x740148217061e 0x1724062865d04de 0x440294005801a 0x85c2fe80c1010a) (w 0x6d2008c0230b92 0x1dac4a48bc70a32 0x1e643a4875111ca 0x152c05687970f22))) (q (q (w 0xdc03b8010806f 0x7401485c9000a 0x358c062865d04de 0x162ac886110ea) (w 0x463de82950fad 0xb8c3b58adf0dc1 0x182459c83690f4e 0x277c0608a510c92)) (q (w 0x76006850f042e 0x1e8439580d31639 0x80c60a87911a86 0x316c00780bd176e) (w 0x5ec2448479003a 0x151428786590b5e 0x19741378a1b000a 0x212a00ec00d09ae)))) (q (q (q (w 0x1d4458f808f161e 0x7411c87bd0e92 0x197443085450a1e 0x6c00280c506be) (w 0x358a002c55910ea 0x1421f800d028a 0x3732002c01f0d56 0x22b4417401b8b36)) (q (w 0x2c5c00d8863109a 0x1e443a888e510ea 0x6e32c8d7b0f2e 0x19640bd806501b5) (w 0x6c00680050cba 0x1f4200dc01f000a 0x763e687d5115a 0xf200dc01b0ab1))) (q (q (w 0x358a014c06d0522 0x554006801b00be 0x7f432e401b800a 0x140b780050036) (w 0x6e018815c800b 0x16f40bc899d0075 0x44002801b006f 0x4600280370cba)) (q (w 0x46412e80b517a5 0x307c60d8529173a 0x342de804102f2 0x74148882c8037) (w 0x1cc1d68000803b 0x234005817f010e 0x284107877b00fe 0x3840d7801d00ce)))))) (q (q (q (q (q (w 0x9bc002801b0052 0x2e006865d0022 0x28f430480911245 0x35e428483c70b4a) (w 0x47419080a90af6 0x5840ed812f0102 0x11ec26c804d027a 0x3405a826f0b76)) (q (w 0x6bc01480e102ba 0x9bc002801b0016 0x32005c65d0022 0x11d4324401189c2) (w 0x2c63a401b8c42 0x3400581450cba 0x10e421b8000803b 0xfb40b94029801a))) (q (q (w 0xa4025847d0262 0xa600680d900ce 0xc8408a806f01f5 0x19c187804b1166) (w 0xde006800f025a 0xb8c05380d10ce5 0x19c5e182ad1126 0x35c04b403b801a)) (q (w 0xec1d480010a12 0xdc43a800d001e 0x182446a800d01b2 0x18405c80290c92) (w 0x9bc00882170b7a 0x1400e801f0cba 0xc62000c00d0016 0x4c40b980a90086)))) (q (q (q (w 0x16f405f89df00c6 0x92014c00d042e 0x73437081311aaa 0x192423e802d07da) (w 0xb6006830f042e 0x45401c842510e9 0xac1da8321023a 0x5dc4fa805706ba)) (q (w 0x35e400b80a30b16 0x12c034815f17a2 0xc3c016807d00b2 0xcc01480110b7a) (w 0x7432e826f0002 0x5e00680050016 0xe434289210031 0xc8422b8b870402))) (q (q (w 0x61c0bb8af1018e 0x2a2015c5bd005e 0xb60068d791786 0xe641da8dd10159) (w 0x23e201bc01f00ea 0x13e43c882010b32 0x13c01b80190012 0x2182004c01f001e)) (q (w 0x24c00c8799146e 0x30fc04582010072 0xb42c580090152 0x7c007802b025a) (w 0xa401181cb0042 0x4400580010066 0x741f0865d04de 0x10dc21c846b0036))))) (q (q (q (q (w 0x85c00285bd0c92 0x64c2d3401b802e 0x2a41bd8c7e8047 0x154430402b801a) (w 0x12405880190f2e 0x35e40158071187e 0x6c22084350022 0xa400f800f10ea)) (q (w 0x1974137800b0066 0x5c002801d0002 0x8c126402b801a 0x2405480ab06f6) (w 0x44015858b0696 0x10d41d985bd0042 0xa443a801b0882 0x1974137800b0066))) (q (q (w 0x5c002801d0002 0x36642cc4023801a 0x646ac879710c2 0x804459803905c6) (w 0x1c461f81190236 0xb42c580090152 0x10d42208023025a 0x5c010801b0766)) (q (w 0x3c43a8011042e 0x2c0198029003e 0x74000865d04de 0x312c4914009800a) (w 0x239403588188023 0x22cc17181c10f22 0x182446a80110642 0xa400788750012)))) (q (q (q (w 0x197413780010066 0x1400e801f042e 0x19740058c750016 0x5140ae40018d56) (w 0x4005865d0f92 0x197400581b9001a 0xfd2002c6990003 0x2cc017847702d6)) (q (w 0x1d4400a85c9008a 0x1d2442584a30736 0x24c0028d7b0f2e 0x404e80650912) (w 0x27c69f4009801a 0x9412680a50102 0x2182005c00d00b6 0x2c3c027800b0012))) (q (q (w 0x35ec3cb87491096 0x1140328005013a 0x17245e880510002 0x3400a865d04de) (w 0x187c0734009803e 0x240008d63001a 0x140dc80010d2e 0xd440ed40098cba)) (q (w 0x2ff4082813d009a 0x71c13786590b5e 0x197400280090002 0x36c004815d001a) (w 0x3732000c65d000a 0x21d4627883f12fa 0x1e5c3cc87510ed6 0x218462580350ce2))))))) (q (q (q (w 0x1aac34c865902f6 0x34000804718ca 0x17cc3c88bce800b 0xbfc01f80bf0786) (w 0x2600684830002 0x2f443a83c30f21 0x5ec00284830012 0x212c32c8c4b10c2)) (q (w 0x1aac34c8c65008e 0x7c006800105fe 0x5140188558800b 0x140ae800d000a) (w 0x2e72004c027000b 0x5ec4d68179016a 0x196400682b10b5e 0x26006800900be))) (q (q (w 0x24005c00502dd 0x4f41a381dc8013 0x460e3865c801f 0x342dd80b5001d) (w 0x3e00080090ab2 0x2400780050021 0x2a002c00902ba 0x140018001000e)) (q (w 0x1617f800c8007 0xc08482970019 0x36a000c001000a 0x10fa002c65d0006) (w 0x4c00280030002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h58 h59 h61 h64 h89 h107 h114 h120 h122 h123 h125 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4066,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1156 71),Z1869,Z2787⟩,⟨⟨Z506,Z4167,Z506,Z506⟩,Z1385,(R u57 (R u43 Z2067 43) 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z691 7),Z1509,(R Z2325 u125 125),Z3485⟩,⟨Z942,(R u1 Z1644 1),(R u57 Z2502 57),Z3833⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4088,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1226 57),(R u6 Z1915 6),(R u120 Z2838 120)⟩,⟨Z562,Z1407,Z2124,(R u128 (R u120 Z3304 120) 128)⟩,⟨Z739,Z1534,Z2346,Z3614⟩,⟨Z998,(R (R Z1716 u2 2) u50 50),(R Z2620 u59 59),Z3882⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4110,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1307,(R u70 Z1951 70),(R u128 (R u120 Z2896 120) 128)⟩,⟨Z613,Z1424,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3333⟩,⟨(R u1 Z806 1),Z1567,Z2381,Z3689⟩,⟨Z1043,(R u43 Z1763 43),Z2682,Z4029⟩⟩,⟨⟨⟨Z457,(R (R Z4140 u50 50) u114 114),Z457,Z457⟩,Z1356,(R u71 Z2000 71),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨(R u6 Z650 6),(R (R Z1480 u89 89) u125 125),(R Z2271 u107 107),Z3390⟩,⟨(R (R Z894 u66 66) u114 114),Z1588,Z2412,Z3746⟩,⟨(R u70 Z1097 70),Z1829,Z2729,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1174,Z1881,Z2806⟩,⟨(R (R Z525 u67 67) u107 107),Z1389,(R u57 (R u43 Z2076 43) 57),(R u128 Z3247 128)⟩,⟨(R u7 Z703 7),Z1514,Z2329,Z3564⟩,⟨Z951,(R u65 Z1670 65),(R u121 Z2525 121),Z3854⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4093,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1234 57),(R u6 Z1923 6),Z2843⟩,⟨Z576,Z1411,Z2147,(R u128 Z3309 128)⟩,⟨(R Z760 u8 8),Z1544,Z2359,Z3619⟩,⟨Z1002,Z1724,(R Z2644 u123 123),Z3886⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4115,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1965 7),(R u120 Z2908 120)⟩,⟨Z622,Z1440,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3353⟩,⟨(R u65 Z824 65),Z1573,Z2386,Z3710⟩,⟨(R Z1053 u69 69),Z1778,(R u120 Z2692 120),Z4033⟩⟩,⟨⟨⟨Z466,Z4145,Z466,Z466⟩,(R (R Z1372 u89 89) u123 123),Z2005,Z3098⟩,⟨(R u70 Z664 70),Z1487,Z2283,Z3415⟩,⟨Z900,(R Z1609 u64 64),(R Z2430 u107 107),Z3760⟩,⟨Z1105,Z1836,(R Z2747 u125 125),Z4052⟩⟩⟩,⟨⟨⟨⟨Z161,Z4077,Z161,Z161⟩,(R u120 Z1198 120),Z1889,Z2823⟩,⟨Z533,Z1393,(R u57 Z2083 57),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u71 Z721 71),Z1519,Z2335,Z3575⟩,⟨Z979,(R u65 Z1681 65),(R u121 Z2532 121),Z3873⟩⟩,⟨⟨⟨Z368,Z4097,Z368,Z368⟩,Z1272,(R u70 Z1938 70),Z2847⟩,⟨Z580,Z1415,Z2161,Z3318⟩,⟨Z777,Z1553,Z2363,Z3635⟩,⟨(R Z1027 u5 5),(R (R Z1744 u66 66) u114 114),Z2655,Z4018⟩⟩,⟨⟨⟨Z431,Z4120,Z431,Z431⟩,Z1328,(R u7 Z1977 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z631 u69 69),Z1456,Z2263,Z3376⟩,⟨(R u65 Z837 65),Z1579,Z2392,Z3719⟩,⟨(R u6 Z1073 6),(R (R Z1798 u67 67) u107 107),Z2703,Z4037⟩⟩,⟨⟨⟨Z474,(R (R Z4150 u50 50) u114 114),Z474,Z474⟩,Z1376,(R (R Z2034 u8 8) u56 56),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z673 70),Z1494,(R Z2302 u61 61),Z3434⟩,⟨Z926,(R u128 Z1617 128),(R (R Z2456 u44 44) u64 64),Z3789⟩,⟨(R u71 Z1139 71),Z1841,(R Z2752 u125 125),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4083 u50 50) u114 114),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1210 u72 72),(R Z1900 u69 69),(R u120 Z2834 120)⟩,⟨Z554,Z1403,(R u121 Z2107 121),(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u71 Z729 71),Z1529,Z2341,Z3596⟩,⟨Z983,Z1687,Z2597,Z3878⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4102,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1292 u58 58),(R u70 Z1946 70),(R u128 (R u120 Z2887 120) 128)⟩,⟨(R Z602 u5 5),Z1419,(R Z2167 u122 122),Z3323⟩,⟨(R Z791 u72 72),Z1563,Z2368,Z3654⟩,⟨Z1035,(R u43 Z1751 43),(R u120 Z2678 120),Z4023⟩⟩,⟨⟨⟨(R Z447 u2 2),(R (R Z4133 u50 50) u114 114),(R Z447 u2 2),(R Z447 u2 2)⟩,(R Z1347 u59 59),(R u71 Z1993 71),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨(R u6 Z642 6),(R (R Z1476 u89 89) u125 125),Z2267,Z3384⟩,⟨(R (R Z868 u2 2) u50 50),Z1584,(R u43 Z2399 43),Z3733⟩,⟨(R u70 Z1089 70),Z1811,Z2712,Z4042⟩⟩,⟨⟨⟨(R u43 Z493 43),Z4156,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1381,(R u120 Z2049 120),(R u128 Z3199 128)⟩,⟨(R u70 Z679 70),Z1500,Z2311,Z3445⟩,⟨Z933,(R u128 Z1626 128),(R u128 Z2480 128),Z3817⟩,⟨(R u71 Z1150 71),Z1850,(R (R Z2776 u50 50) u56 56),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4068,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1158,(R Z1874 u5 5),Z2788⟩,⟨Z512,Z1386,(R u57 Z2070 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z694 7),Z1510,(R Z2326 u125 125),Z3491⟩,⟨(R Z945 u67 67),(R u1 Z1647 1),(R u57 Z2503 57),Z3835⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4089,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1229 57),(R u6 Z1918 6),(R u120 Z2839 120)⟩,⟨Z564,Z1408,(R (R Z2138 u44 44) u58 58),(R u128 (R u120 Z3305 120) 128)⟩,⟨Z749,Z1535,Z2351,Z3615⟩,⟨Z999,(R (R Z1718 u2 2) u50 50),Z2639,Z3883⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4111,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,Z1952,(R u128 (R u120 Z2899 120) 128)⟩,⟨Z616,Z1426,(R (R u43 Z2192 43) u44 44),Z3337⟩,⟨(R u1 Z811 1),Z1570,Z2382,Z3690⟩,⟨Z1045,(R Z1769 u3 3),Z2683,Z4030⟩⟩,⟨⟨⟨Z459,Z4141,Z459,Z459⟩,Z1365,(R u71 Z2002 71),(R u128 Z3095 128)⟩,⟨(R u6 Z651 6),Z1481,(R Z2272 u107 107),Z3405⟩,⟨(R (R Z895 u66 66) u114 114),Z1590,Z2422,Z3756⟩,⟨(R u70 Z1100 70),Z1830,Z2733,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4074,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u120 Z1193 120),Z1883,Z2817⟩,⟨(R (R Z526 u67 67) u107 107),Z1390,(R u57 (R u43 Z2078 43) 57),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z714 71),Z1516,Z2330,Z3566⟩,⟨Z952,(R u65 Z1673 65),(R u121 Z2528 121),Z3861⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4094,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1235 57),(R u6 Z1924 6),Z2844⟩,⟨Z577,Z1412,Z2154,(R u128 (R u120 Z3310 120) 128)⟩,⟨Z766,Z1547,Z2360,Z3620⟩,⟨Z1003,Z1730,(R Z2645 u123 123),Z4015⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z4116 u50 50) u114 114),(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1967 7),(R u57 Z2926 57)⟩,⟨Z625,(R Z1450 u61 61),(R (R u43 Z2196 43) u59 59),Z3372⟩,⟨(R u65 Z828 65),Z1575,(R u43 Z2388 43),Z3713⟩,⟨(R Z1055 u69 69),Z1784,Z2693,Z4034⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4146,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1373 u123 123),Z2011,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u70 Z667 70),Z1488,(R Z2297 u61 61),Z3417⟩,⟨Z907,(R Z1610 u64 64),(R Z2431 u107 107),Z3762⟩,⟨Z1110,Z1838,(R Z2748 u125 125),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4078,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1200,Z1890,Z2824⟩,⟨(R Z550 u44 44),Z1394,(R u121 Z2096 121),(R u128 Z3296 128)⟩,⟨(R u71 Z723 71),Z1520,Z2337,Z3578⟩,⟨Z980,(R u65 Z1682 65),(R Z2537 u114 114),Z3874⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4099,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1275,(R u70 Z1940 70),Z2849⟩,⟨Z587,Z1416,(R Z2164 u122 122),Z3319⟩,⟨Z784,Z1555,Z2365,Z3641⟩,⟨Z1031,(R (R Z1745 u66 66) u114 114),Z2656,Z4019⟩⟩,⟨⟨⟨Z437,Z4121,Z437,Z437⟩,(R Z1344 u59 59),(R u7 Z1978 7),(R u121 Z2942 121)⟩,⟨(R u6 Z635 6),Z1457,Z2264,Z3378⟩,⟨(R Z840 u89 89),Z1581,(R u43 Z2394 43),Z3721⟩,⟨(R u6 Z1076 6),Z1799,Z2704,Z4039⟩⟩,⟨⟨⟨(R u43 Z481 43),(R (R Z4151 u50 50) u114 114),(R u43 Z481 43),(R u43 Z481 43)⟩,Z1378,Z2038,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z674 70),Z1496,Z2304,Z3439⟩,⟨Z928,(R u128 Z1620 128),(R (R Z2458 u44 44) u64 64),Z3803⟩,⟨(R u71 Z1142 71),Z1846,Z2753,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4084,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u57 Z1220 57),(R Z1901 u69 69),(R u120 Z2835 120)⟩,⟨Z556,Z1404,(R u121 Z2109 121),(R u128 (R u120 Z3301 120) 128)⟩,⟨(R u71 Z730 71),Z1530,Z2342,Z3602⟩,⟨Z985,Z1693,Z2600,Z3879⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4104,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1293 u58 58),(R u70 Z1947 70),(R u128 (R u120 Z2890 120) 128)⟩,⟨Z609,Z1420,(R Z2168 u122 122),Z3325⟩,⟨Z792,Z1564,Z2372,Z3661⟩,⟨Z1037,(R u43 Z1754 43),(R u120 Z2679 120),Z4024⟩⟩,⟨⟨⟨Z450,Z4137,Z450,Z450⟩,(R Z1348 u59 59),(R u71 Z1994 71),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨(R u6 Z644 6),(R (R Z1477 u89 89) u125 125),Z2268,Z3385⟩,⟨Z873,Z1585,(R u43 Z2401 43),Z3735⟩,⟨(R u70 Z1091 70),(R Z1821 u44 44),(R Z2721 u61 61),Z4045⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4160,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1382,(R u120 Z2054 120),(R u128 Z3200 128)⟩,⟨Z682,Z1502,Z2313,Z3446⟩,⟨Z935,(R u128 Z1629 128),Z2483,Z3823⟩,⟨(R u71 Z1152 71),Z1851,(R u120 Z2781 120),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4069,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1163,(R Z1875 u5 5),(R u120 Z2793 120)⟩,⟨(R (R Z522 u67 67) u107 107),Z1387,(R u57 Z2072 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z695 7),Z1512,(R Z2327 u125 125),Z3501⟩,⟨(R Z947 u67 67),(R u1 Z1656 1),(R u57 Z2505 57),Z3837⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4090,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1231 57),(R u6 Z1920 6),(R u120 Z2840 120)⟩,⟨Z574,Z1409,(R (R Z2140 u44 44) u58 58),(R u128 (R u120 Z3307 120) 128)⟩,⟨Z755,Z1538,Z2356,Z3616⟩,⟨Z1000,Z1720,(R Z2641 u123 123),Z3884⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4112,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1317 u89 89) u122 122),Z1958,(R u128 (R u120 Z2900 120) 128)⟩,⟨Z618,Z1427,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3339⟩,⟨Z814,Z1571,(R u43 Z2383 43),Z3707⟩,⟨Z1048,Z1773,(R u120 Z2690 120),Z4031⟩⟩,⟨⟨⟨Z460,Z4142,Z460,Z460⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2003 71),(R u128 Z3096 128)⟩,⟨(R u6 Z653 6),Z1482,(R Z2274 u107 107),Z3412⟩,⟨(R (R Z896 u66 66) u114 114),Z1593,Z2424,Z3758⟩,⟨(R u70 Z1102 70),Z1832,Z2739,Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4075,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1194,Z1884,Z2820⟩,⟨Z527,Z1391,(R u57 (R u43 Z2080 43) 57),(R u128 Z3291 128)⟩,⟨(R u71 Z717 71),Z1517,Z2331,Z3572⟩,⟨Z957,(R u65 Z1676 65),(R u121 Z2529 121),Z3866⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4095 u50 50) u114 114),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1269,(R u6 Z1925 6),Z2845⟩,⟨Z578,Z1413,Z2156,(R u128 Z3313 128)⟩,⟨Z771,Z1549,Z2361,Z3632⟩,⟨Z1017,(R (R Z1742 u66 66) u114 114),(R Z2646 u123 123),Z4016⟩⟩,⟨⟨⟨(R Z417 u89 89),Z4117,(R Z417 u89 89),(R Z417 u89 89)⟩,(R Z1321 u122 122),(R u7 Z1968 7),(R u57 Z2927 57)⟩,⟨(R Z627 u69 69),(R Z1451 u61 61),Z2261,Z3373⟩,⟨(R u65 Z830 65),Z1576,(R u43 Z2389 43),Z3716⟩,⟨(R Z1056 u69 69),(R (R Z1794 u67 67) u107 107),Z2700,Z4035⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4147 u50 50) u114 114),(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1374 u89 89) u123 123),Z2016,Z3158⟩,⟨(R u70 Z668 70),Z1490,(R Z2299 u61 61),Z3427⟩,⟨(R Z923 u3 3),(R Z1612 u64 64),(R Z2433 u107 107),Z3763⟩,⟨(R u7 Z1120 7),Z1839,(R Z2750 u125 125),Z4055⟩⟩⟩,⟨⟨⟨⟨Z187,Z4079,Z187,Z187⟩,(R u120 Z1202 120),Z1892,(R Z2829 u56 56)⟩,⟨(R Z551 u44 44),Z1395,(R u121 Z2098 121),(R u128 Z3297 128)⟩,⟨(R u71 Z726 71),Z1525,Z2339,Z3589⟩,⟨Z981,(R u65 Z1684 65),Z2594,Z3875⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4100,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1280,(R u70 Z1941 70),Z2850⟩,⟨Z599,Z1417,Z2165,Z3320⟩,⟨(R Z789 u72 72),Z1561,Z2366,Z3642⟩,⟨Z1032,Z1746,Z2657,Z4020⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4122,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1345 u59 59),(R u71 Z1988 71),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨(R u6 Z638 6),Z1462,Z2265,Z3380⟩,⟨Z845,Z1582,Z2396,Z3722⟩,⟨(R u6 Z1077 6),Z1800,Z2706,Z4040⟩⟩,⟨⟨⟨(R u43 Z484 43),(R (R Z4152 u50 50) u114 114),(R u43 Z484 43),(R u43 Z484 43)⟩,Z1379,(R u120 Z2040 120),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z676 70),Z1497,Z2306,Z3441⟩,⟨Z929,(R u128 Z1622 128),(R (R Z2460 u44 44) u64 64),Z3806⟩,⟨(R u71 Z1144 71),Z1848,Z2761,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4085,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1223 57),Z1905,(R u120 Z2836 120)⟩,⟨Z557,Z1405,(R Z2112 u107 107),(R u128 Z3302 128)⟩,⟨(R u71 Z732 71),Z1531,Z2343,Z3610⟩,⟨Z992,Z1695,(R Z2615 u59 59),Z3880⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4105,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1294 u58 58),(R u70 Z1949 70),(R u128 (R u120 Z2893 120) 128)⟩,⟨Z610,Z1421,(R Z2169 u122 122),Z3327⟩,⟨(R u1 Z798 1),Z1565,Z2374,Z3666⟩,⟨Z1039,(R u43 Z1757 43),(R u120 Z2680 120),(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨Z451,Z4138,Z451,Z451⟩,Z1353,(R u71 Z1997 71),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨(R u6 Z647 6),(R Z1478 u125 125),Z2269,Z3386⟩,⟨Z876,Z1586,Z2410,Z3737⟩,⟨(R u70 Z1093 70),Z1826,(R Z2722 u61 61),Z4046⟩⟩,⟨⟨⟨Z501,Z4165,Z501,Z501⟩,Z1383,(R Z2059 u72 72),(R (R Z3209 u122 122) u125 125)⟩,⟨Z686,Z1506,Z2317,Z3469⟩,⟨Z937,(R u128 Z1633 128),Z2488,Z3824⟩,⟨(R u71 Z1153 71),Z1852,(R u120 Z2782 120),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4070 u50 50) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1168,Z1880,(R Z2804 u114 114)⟩,⟨(R (R Z524 u67 67) u107 107),Z1388,(R u57 Z2074 57),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u7 Z700 7),Z1513,(R Z2328 u125 125),Z3524⟩,⟨(R Z950 u67 67),(R u1 Z1659 1),(R u57 Z2506 57),Z3840⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4091,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1232 57),(R u6 Z1921 6),(R u120 Z2841 120)⟩,⟨Z575,Z1410,(R (R Z2141 u44 44) u58 58),(R u128 (R u120 Z3308 120) 128)⟩,⟨Z758,Z1541,Z2357,Z3618⟩,⟨Z1001,Z1721,(R Z2642 u123 123),Z3885⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4114,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1962 7),(R u128 (R u120 Z2902 120) 128)⟩,⟨Z619,Z1428,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3341⟩,⟨(R u65 Z821 65),Z1572,Z2385,Z3708⟩,⟨(R Z1051 u69 69),Z1775,(R u120 Z2691 120),Z4032⟩⟩,⟨⟨⟨Z463,Z4144,Z463,Z463⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2004 71),(R u128 Z3097 128)⟩,⟨(R u70 Z661 70),Z1485,Z2276,Z3413⟩,⟨Z898,Z1599,(R Z2429 u107 107),Z3759⟩,⟨(R u70 Z1103 70),Z1834,Z2745,Z4051⟩⟩⟩,⟨⟨⟨⟨Z141,Z4076,Z141,Z141⟩,(R u120 Z1196 120),Z1886,Z2821⟩,⟨Z530,Z1392,(R u57 Z2081 57),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u71 Z720 71),Z1518,Z2332,Z3574⟩,⟨Z978,(R u65 Z1679 65),(R u121 Z2531 121),Z3868⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4096,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1270,(R u70 Z1935 70),Z2846⟩,⟨Z579,Z1414,Z2158,Z3317⟩,⟨Z772,Z1550,Z2362,Z3633⟩,⟨Z1022,(R (R Z1743 u66 66) u114 114),Z2647,Z4017⟩⟩,⟨⟨⟨Z421,Z4118,Z421,Z421⟩,Z1322,(R u7 Z1974 7),(R u57 Z2928 57)⟩,⟨(R Z628 u69 69),(R Z1453 u61 61),Z2262,Z3375⟩,⟨(R u65 Z834 65),Z1578,Z2390,Z3718⟩,⟨(R u6 Z1067 6),(R (R Z1796 u67 67) u107 107),Z2701,Z4036⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4148 u50 50) u114 114),(R Z472 u66 66),(R Z472 u66 66)⟩,Z1375,Z2022,Z3178⟩,⟨(R u70 Z670 70),Z1491,(R Z2301 u61 61),Z3432⟩,⟨Z925,(R Z1613 u64 64),Z2435,Z3787⟩,⟨(R u7 Z1130 7),Z1840,(R Z2751 u125 125),(R (R Z4056 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4082,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u120 Z1207 120),Z1895,(R u120 Z2833 120)⟩,⟨(R Z552 u44 44),Z1402,(R u121 Z2100 121),(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u71 Z727 71),Z1526,Z2340,Z3591⟩,⟨Z982,(R u65 Z1685 65),Z2595,Z3876⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4101,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1291 u58 58),(R u70 Z1944 70),Z2858⟩,⟨(R Z601 u5 5),Z1418,(R Z2166 u122 122),Z3321⟩,⟨(R Z790 u72 72),Z1562,Z2367,Z3651⟩,⟨Z1034,(R u43 Z1748 43),Z2667,Z4021⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4132,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1346 u59 59),(R u71 Z1991 71),Z3052⟩,⟨(R u6 Z641 6),Z1468,Z2266,Z3382⟩,⟨Z847,Z1583,Z2398,Z3724⟩,⟨(R u70 Z1086 70),Z1805,Z2707,(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u43 Z490 43),Z4155,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1380,(R u120 Z2043 120),(R u128 Z3198 128)⟩,⟨(R u70 Z677 70),Z1499,Z2307,Z3443⟩,⟨Z931,(R u128 Z1623 128),(R u128 Z2467 128),Z3816⟩,⟨(R u71 Z1148 71),Z1849,Z2762,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4087,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1225 57),(R u6 Z1909 6),(R u120 Z2837 120)⟩,⟨Z560,Z1406,Z2117,(R u128 Z3303 128)⟩,⟨Z735,Z1533,Z2345,Z3613⟩,⟨Z993,Z1704,(R Z2616 u59 59),Z3881⟩⟩,⟨⟨⟨Z391,(R (R Z4106 u50 50) u114 114),Z391,Z391⟩,(R Z1295 u58 58),(R u70 Z1950 70),(R u128 (R u120 Z2894 120) 128)⟩,⟨Z612,Z1423,(R u43 Z2185 43),Z3328⟩,⟨(R u1 Z802 1),Z1566,Z2379,Z3670⟩,⟨Z1041,(R u43 Z1760 43),Z2681,Z4026⟩⟩,⟨⟨⟨Z454,Z4139,Z454,Z454⟩,Z1354,(R u71 Z1999 71),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨(R u6 Z648 6),(R (R Z1479 u89 89) u125 125),(R Z2270 u107 107),Z3388⟩,⟨Z882,Z1587,Z2411,Z3739⟩,⟨(R u70 Z1095 70),Z1828,(R Z2726 u61 61),Z4047⟩⟩,⟨⟨⟨Z503,Z4166,Z503,Z503⟩,Z1384,Z2064,Z3211⟩,⟨(R u7 Z688 7),Z1508,(R Z2323 u125 125),Z3472⟩,⟨Z939,Z1634,(R u57 Z2499 57),Z3830⟩,⟨(R u71 Z1155 71),Z1866,(R u120 Z2783 120),Z4065⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
