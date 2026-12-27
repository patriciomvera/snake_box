import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2613086 : Store4 := (node (node (node (node (node (lf 57349) (lf 103915996881045) (lf 12839492374438441861196) (lf 3227941)) (node (lf 46730922074131) (lf 11732696719620923932718) (lf 495453140528414790) (lf 3309933)) (node (lf 29140078370853) (lf 14564335815) (lf 1007715) (lf 1925283)) (node (lf 15906250925) (lf 14027448465) (lf 68727664902236) (lf 15772319828))) (node (node (lf 11074084997) (lf 12953526441) (lf 1826911) (lf 3277107)) (node (lf 17593863929864) (lf 17114325167) (lf 909419) (lf 105562780467216)) (node (lf 56627600613383) (lf 1695949) (lf 2056419) (lf 15771959336)) (node (lf 16040452263) (lf 5704933395) (lf 69827176415294) (lf 139653010145376))) (node (node (lf 22541666230281) (lf 1548349) (lf 17114587343) (lf 3260741)) (node (lf 14966595739) (lf 9445602264933595545760) (lf 16980484269) (lf 548888)) (node (lf 101716168335525) (lf 14832771277) (lf 16443416757) (lf 13087801408)) (node (lf 106114751783057) (lf 9003002018649834406036) (lf 141304358772929) (lf 106114751783057))) (node (node (lf 11745239183) (lf 106115557138605) (lf 1859683) (lf 3293521)) (node (lf 12953329809) (lf 1679557) (lf 140203773255855) (lf 12886237248)) (node (lf 876603) (lf 4058707078566841466894) (lf 8523849851) (lf 15435874371)) (node (lf 11289668610479358230546) (lf 6376087635) (lf 3260675) (lf 11289668610479358230546)))) (node (node (node (lf 9518817198302440767492) (lf 9002839869819446395028) (lf 14832853205) (lf 3211559)) (node (lf 46732801155093) (lf 12953575611) (lf 131407143526599) (lf 3285391)) (node (lf 99517413531813) (lf 14564335753) (lf 811059) (lf 16912769148)) (node (lf 15906349229) (lf 15101206733) (lf 68726725247036) (lf 15033172054))) (node (node (lf 13221601413) (lf 136902151184565) (lf 69825498701911) (lf 3244349)) (node (lf 14698373275) (lf 35738356260897) (lf 1958123) (lf 123154966773776)) (node (lf 127005338443943) (lf 1794255) (lf 1859763) (lf 105565196386356)) (node (lf 1450033) (lf 119860996235458) (lf 9445881521099733975230) (lf 139653412798566))) (node (node (lf 9731907717) (lf 35738221977645) (lf 53332622934096) (lf 3227975)) (node (lf 12819062927) (lf 1597507) (lf 69826438291535) (lf 15033171992)) (node (lf 828759099802173604) (lf 14832738445) (lf 17114783975) (lf 126456722931776)) (node (lf 11879686313) (lf 52232641470535) (lf 17249050849) (lf 11879686313))) (node (node (lf 1187857) (lf 139101174472877) (lf 15906414757) (lf 3342685)) (node (lf 15100813457) (lf 1613957) (lf 17248936145) (lf 1597603)) (node (lf 1532079) (lf 14966972615) (lf 8523833403) (lf 1597547)) (node (lf 1482805) (lf 14967070875) (lf 3178761) (lf 1482805)))) (node (node (node (lf 1089541) (lf 12819308711) (lf 15101305045) (lf 3195179)) (node (lf 12147925125) (lf 17114341567) (lf 1108016365720846502) (lf 3187075)) (node (lf 11342749829) (lf 118761216065672) (lf 2056437) (lf 105564391079976)) (node (lf 4228259887) (lf 14027432081) (lf 9445872513900345000124) (lf 16643981398))) (node (node (lf 7231862348606289805445) (lf 4228358203) (lf 12913288357932669026382) (lf 3244351)) (node (lf 14832377997) (lf 35738289143840) (lf 1639370194860736556) (lf 136349106503696)) (node (lf 1384489) (lf 1053962173398220994) (lf 2040053) (lf 12080300084)) (node (lf 26941055115281) (lf 50583239802900) (lf 17249067261) (lf 16913358972))) (node (node (lf 9731940485) (lf 11658630518499585720364) (lf 123710025212121) (lf 3162443)) (node (lf 53328528744465) (lf 811075) (lf 16040911055) (lf 16643981336)) (node (lf 828759099802157192) (lf 5436465223) (lf 141303956283577) (lf 138551351017536)) (node (lf 106114751733905) (lf 6308945990) (lf 17249018049) (lf 106114751733905))) (node (node (lf 7674566190327676371080) (lf 16980091061) (lf 134155586797732) (lf 3318163)) (node (lf 319523) (lf 1630279) (lf 17248919729) (lf 1335382)) (node (lf 3288703013) (lf 16040714383) (lf 16980598971) (lf 16912449603)) (node (lf 33538661720085) (lf 53332555817045) (lf 3211535) (lf 33538661720085)))) (node (node (node (lf 2483200005) (lf 1107989974287270054) (lf 139103053717709) (lf 3326251)) (node (lf 18143619751945) (lf 1564859) (lf 66527500754985) (lf 9663963152)) (node (lf 12148056197) (lf 876621) (lf 2056439) (lf 11274993704)) (node (lf 11879702695) (lf 15101206673) (lf 2089087) (lf 15033262176))) (node (node (lf 1122313) (lf 12685107355) (lf 140202833862863) (lf 3350935)) (node (lf 990895282853200020) (lf 141300197728433) (lf 16980484301) (lf 1335320)) (node (lf 468396903785332744) (lf 7315529805) (lf 16980549845) (lf 15772057652)) (node (lf 11215908654132681342992) (lf 121510599237829) (lf 141304358969569) (lf 139654620758136))) (node (node (lf 13758505101) (lf 139101174472891) (lf 9445746397716005191840) (lf 3293515)) (node (lf 1297089471455625232) (lf 1859779) (lf 16040714415) (lf 11275624488)) (node (lf 385059) (lf 7449731143) (lf 1121531563521802424) (lf 704579)) (node (lf 7084346957107568115856) (lf 136354476007636) (lf 3162371) (lf 7084346957107568115856))) (node (node (lf 7674638256168252833928) (lf 69823350956091) (lf 61029942616135) (lf 3178857)) (node (lf 1368227) (lf 15503843527) (lf 130857723101360) (lf 15436374118)) (node (lf 7315234853) (lf 53331750395921) (lf 9372081034554964132026) (lf 14227783764)) (node (lf 32988905898004) (lf 68725987057749) (lf 3293473) (lf 32988905898004))))) (node (node (node (node (lf 155653) (lf 6936804533563976614036) (lf 12839492372788973043788) (lf 3260709)) (node (lf 46732801122323) (lf 1432213955031851054) (lf 495453140528414758) (lf 3342701)) (node (lf 29139809902597) (lf 14564253833) (lf 1007699) (lf 16643981347)) (node (lf 12684992677) (lf 15101206735) (lf 68727664902204) (lf 136353669906516))) (node (node (lf 13221568645) (lf 16711688377) (lf 53332690034775) (lf 3309875)) (node (lf 1532059) (lf 2089151) (lf 876643) (lf 13087408144)) (node (lf 10846892702916925472774) (lf 1679555) (lf 2056403) (lf 136350717116456)) (node (lf 16040583343) (lf 6107619411) (lf 141304358985919) (lf 15435915366))) (node (node (lf 9739988966106397196292) (lf 35738222026805) (lf 1843297) (lf 3293509)) (node (lf 1319055) (lf 9445602264933595480224) (lf 15906480301) (lf 1597464)) (node (lf 101716705222821) (lf 15906513101) (lf 17114800375) (lf 116561118134336)) (node (lf 12953460911) (lf 9002984002601856041108) (lf 17249050873) (lf 12953460911))) (node (node (lf 13892722831) (lf 12953559221) (lf 13060772241828601151522) (lf 3178845)) (node (lf 15100813457) (lf 13758931077) (lf 9372022478413690945710) (lf 548899)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 8389615707) (lf 15436636262)) (node (lf 1482931) (lf 8255168603) (lf 3293443) (lf 1482931)))) (node (node (node (lf 1335429) (lf 9002857884217955877012) (lf 16980353243) (lf 3227943)) (node (lf 46732801122309) (lf 140200686117051) (lf 127008828350631) (lf 3309935)) (node (lf 11611218085) (lf 118761216065732) (lf 679987) (lf 17046683683)) (node (lf 15906218125) (lf 1712333) (lf 141304224653533) (lf 15435874390))) (node (node (lf 11074183301) (lf 136901614280873) (lf 69825498701903) (lf 3277117)) (node (lf 12684845197) (lf 35738356162593) (lf 1925347) (lf 126453501706256)) (node (lf 15503532199) (lf 1925327) (lf 1728691) (lf 12080144436)) (node (lf 35737416622121) (lf 1744981) (lf 9445881521099197104318) (lf 16643981419))) (node (node (lf 11342520453) (lf 68723839311925) (lf 53332622934048) (lf 3260743)) (node (lf 999903581619568782) (lf 565315) (lf 69826438291503) (lf 15435874328)) (node (lf 792726454291169416) (lf 15906480269) (lf 2089207) (lf 12885778496)) (node (lf 106114751766673) (lf 51682885648454) (lf 17249050817) (lf 106114751766673))) (node (node (lf 2951623176328392572936) (lf 16980123837) (lf 134156258132164) (lf 3211615)) (node (lf 15101075617) (lf 14295867589) (lf 17248936113) (lf 14227767331)) (node (lf 1925295) (lf 16040714439) (lf 114248139091603012690067514) (lf 1925315)) (node (lf 33538661834789) (lf 14698569883) (lf 3211529) (lf 33538661834789)))) (node (node (node (lf 1409359877) (lf 1564857) (lf 139103322218701) (lf 3244331)) (node (lf 14295408773) (lf 12953575599) (lf 1108012517094375590) (lf 3219847)) (node (lf 99517413499013) (lf 118761216049288) (lf 2007267) (lf 11274838056)) (node (lf 7449485359) (lf 1843409) (lf 9445872513899808129212) (lf 16912449622))) (node (node (lf 2617319431) (lf 4094124083) (lf 12913288357382577635406) (lf 3277119)) (node (lf 14832607393) (lf 35738289045536) (lf 2072813) (lf 138548129792016)) (node (lf 57727649128485) (lf 1679437) (lf 16712114389) (lf 123157382692916)) (node (lf 35737416605713) (lf 46734747664404) (lf 141304359002337) (lf 17046683755))) (node (node (lf 95117487743109) (lf 11658900736126696767532) (lf 123709890961569) (lf 3195211)) (node (lf 53330676293657) (lf 1614019) (lf 16040911023) (lf 16912449560)) (node (lf 368675) (lf 6376005711) (lf 1153058410315284696) (lf 139650862661696)) (node (lf 12953460905) (lf 15101272277) (lf 141303956119745) (lf 12953460905))) (node (node (lf 7674638247921714299016) (lf 16980091053) (lf 1099008066618687652) (lf 3342687)) (node (lf 417827) (lf 56630687948871) (lf 15906513073) (lf 15033172003)) (node (lf 4094042157) (lf 8781650092566125265038) (lf 17114816731) (lf 16913031292)) (node (lf 32988906012708) (lf 68725987057755) (lf 3178773) (lf 32988906012708)))) (node (node (node (lf 4630683653) (lf 12953526453) (lf 14832804045) (lf 3211569)) (node (lf 2147688468) (lf 17114325179) (lf 197919140266024) (lf 10939924496)) (node (lf 6641602578041397330052) (lf 745551) (lf 2023651) (lf 123156577386536)) (node (lf 12819243183) (lf 1728595) (lf 69827243532351) (lf 15772418144))) (node (node (lf 22541129293831) (lf 16845873339) (lf 15101321423) (lf 3178821)) (node (lf 990895282853200012) (lf 141300197695665) (lf 16980484269) (lf 11274616856)) (node (lf 468400752277372936) (lf 6241755205) (lf 16980549813) (lf 136351522422836)) (node (lf 106114751783081) (lf 121510599237781) (lf 141304358969537) (lf 139654889193596))) (node (node (lf 13758472325) (lf 12685107381) (lf 9445746397716005126304) (lf 3342667)) (node (lf 1319057) (lf 1613893) (lf 140203773452495) (lf 12080021539)) (node (lf 483375) (lf 5302181903) (lf 1153058410315055288) (lf 1597526)) (node (lf 1466419) (lf 1794139) (lf 3187075) (lf 1466419))) (node (node (lf 3422724115) (lf 69823350956079) (lf 61029808365639) (lf 3178861)) (node (lf 1466531) (lf 126457663250626) (lf 1153052362329948336) (lf 876579)) (node (lf 7315365933) (lf 1513254010252525584) (lf 2072701) (lf 123159530176596)) (node (lf 103916265447589) (lf 68725987057741) (lf 3326241) (lf 103916265447589))))) (node (node (node (node (lf 548869) (lf 9002857885867424759972) (lf 123709890978005) (lf 3309861)) (node (lf 29138736029701) (lf 1432213954964701230) (lf 468430992672604198) (lf 3211631)) (node (lf 10773096719422698307588) (lf 14564335813) (lf 1007667) (lf 16644333688)) (node (lf 11611185293) (lf 123709085573265) (lf 68727664771132) (lf 138552693194836))) (node (node (lf 10000375941) (lf 16711622825) (lf 69825498701915) (lf 3326259)) (node (lf 1794203) (lf 17114325167) (lf 1007723) (lf 116557896908816)) (node (lf 10847144907794593103878) (lf 1925325) (lf 2056371) (lf 138549740404776)) (node (lf 16040452239) (lf 5839151123) (lf 9445881521099734106334) (lf 15772467302))) (node (node (lf 9740061023700435124228) (lf 68723839311931) (lf 53332690051153) (lf 3342661)) (node (lf 1826977) (lf 9445602264933327044768) (lf 139104127393965) (lf 14227767320)) (node (lf 97318121808009) (lf 14832738501) (lf 16712130791) (lf 12885606464)) (node (lf 11879702673) (lf 9003002017000365523092) (lf 141304224751841) (lf 11879702673))) (node (node (lf 13892968591) (lf 139101174472885) (lf 1892579) (lf 3277149)) (node (lf 15101075617) (lf 1745093) (lf 17248936173) (lf 1597475)) (node (lf 1433773) (lf 14966989007) (lf 8389615675) (lf 876611)) (node (lf 12550840499) (lf 14967087323) (lf 3326211) (lf 12550840499)))) (node (node (node (lf 1597573) (lf 9002857885867424645268) (lf 123709890928845) (lf 3309863)) (node (lf 10182836929063844724740) (lf 12953575599) (lf 131407143297191) (lf 3342703)) (node (lf 99517145063557) (lf 114362498449544) (lf 67076786634802) (lf 17046986878)) (node (lf 1433647) (lf 15101206733) (lf 9445872513900345131228) (lf 876630))) (node (node (lf 13221666949) (lf 1116998273120764072) (lf 69825364451415) (lf 3162431)) (node (lf 14832328845) (lf 35738221944865) (lf 2056427) (lf 9664552976)) (node (lf 15503581351) (lf 1794243) (lf 9224480056518695862450) (lf 13087703092)) (node (lf 26941189333009) (lf 51132995510293) (lf 9445881518900173848766) (lf 16644923512))) (node (node (lf 11342585993) (lf 68723839311917) (lf 53332622835744) (lf 3293511)) (node (lf 1318945) (lf 581699) (lf 13503516619794991923246) (lf 876568)) (node (lf 828755251310133384) (lf 8707854109071898083468) (lf 2023655) (lf 15772155968)) (node (lf 12953460909) (lf 6308946002) (lf 141304224555201) (lf 12953460909))) (node (node (lf 97317584773257) (lf 12685058221) (lf 134156258132132) (lf 3277151)) (node (lf 1335331) (lf 117111747289221) (lf 16040730801) (lf 14228414548)) (node (lf 1053944579064430754) (lf 13893165199) (lf 17114833147) (lf 16643981379)) (node (lf 33538661834773) (lf 9224371956933029675162) (lf 3293449) (lf 33538661834773)))) (node (node (node (lf 4630585349) (lf 1515687) (lf 15101305037) (lf 3260715)) (node (lf 14295670933) (lf 140200686117039) (lf 1108016365720617126) (lf 3342715)) (node (lf 12148121765) (lf 647245) (lf 2007251) (lf 13087604776)) (node (lf 4228243495) (lf 15101206673) (lf 9335178535360133824700) (lf 17046683734))) (node (node (lf 4764803079) (lf 4228341811) (lf 140202833862875) (lf 3309887)) (node (lf 846764701211852940) (lf 35738154827808) (lf 1941709) (lf 139647641436176)) (node (lf 216195324652584968) (lf 5436448837) (lf 16712114357) (lf 126455917625396)) (node (lf 35737416572945) (lf 50583239688212) (lf 141304359002305) (lf 17047576702))) (node (node (lf 112709673787525) (lf 106115557187765) (lf 9445746397716005191888) (lf 3244363)) (node (lf 53330676293649) (lf 1630403) (lf 17114718415) (lf 17046683672)) (node (lf 483373) (lf 7449747535) (lf 1153058410315284664) (lf 14227767363)) (node (lf 11879653521) (lf 16711885013) (lf 17248821441) (lf 11879653521))) (node (node (lf 7674638256168252850316) (lf 9298023808194401697964) (lf 134156257886372) (lf 3162467)) (node (lf 811043) (lf 56630687883271) (lf 140753462198480) (lf 15033720928)) (node (lf 7315267629) (lf 1712209) (lf 17114816699) (lf 17046683715)) (node (lf 32988906012692) (lf 68725718605909) (lf 3277077) (lf 32988906012692)))) (node (node (node (lf 4630814725) (lf 12416622761) (lf 16980353237) (lf 3309873)) (node (lf 1677885448) (lf 17114325179) (lf 1925227) (lf 92368640737296)) (node (lf 1368103) (lf 876635) (lf 2023635) (lf 126455112319016)) (node (lf 16040468655) (lf 5839167571) (lf 69827176546398) (lf 136354475212896))) (node (node (lf 22541666164743) (lf 16845889723) (lf 17114603743) (lf 3195205)) (node (lf 990895282450497676) (lf 7121298999747529801888) (lf 15906480301) (lf 12080021528)) (node (lf 468400752277356552) (lf 7315497029) (lf 2007253) (lf 138550545711156)) (node (lf 97318524493969) (lf 9003002018649834406084) (lf 17249067233) (lf 97318524493969))) (node (node (lf 918828891648401540) (lf 139100906021045) (lf 9445746397715736690848) (lf 3178833)) (node (lf 1581217) (lf 1459208065340948484) (lf 140203773452463) (lf 12080930868)) (node (lf 876591) (lf 7449862223) (lf 1153058410180837560) (lf 15033172035)) (node (lf 3959857203) (lf 6376104027) (lf 3227907) (lf 3959857203))) (node (node (lf 1220629) (lf 1432179870104240174) (lf 56631493189671) (lf 3195245)) (node (lf 1859747) (lf 14027382981) (lf 140753461969072) (lf 1925155)) (node (lf 11879686309) (lf 15101206735) (lf 68727731888189) (lf 126458065109076)) (node (lf 103916265447573) (lf 68725718556749) (lf 3178789) (lf 103916265447573))))) (node (node (node (node (lf 155655) (lf 9002857885867424759956) (lf 15101305051) (lf 3326245)) (node (lf 46730922074117) (lf 12953575611) (lf 495453140528185382) (lf 3244399)) (node (lf 10773132750418740527108) (lf 14027366537) (lf 811091) (lf 16912449571)) (node (lf 15906218149) (lf 14027448465) (lf 563017030879117372) (lf 139652204838996))) (node (node (lf 11074117765) (lf 106115288703145) (lf 53332690001999) (lf 3178813)) (node (lf 14698373275) (lf 1581121) (lf 1941739) (lf 9664380944)) (node (lf 11745435815) (lf 1695939) (lf 1859795) (lf 139649252048936)) (node (lf 8781505959783715618958) (lf 14698586323) (lf 9445881521099734106302) (lf 138553901154406))) (node (node (lf 92918464454789) (lf 68723570860085) (lf 53332690051105) (lf 3162439)) (node (lf 1269903) (lf 9445602263833815416992) (lf 1957999) (lf 704536)) (node (lf 6789194545579406164104) (lf 13758931085) (lf 2040055) (lf 123158187999296)) (node (lf 106114751766697) (lf 9003002018649834291348) (lf 141304224751809) (lf 106114751766697))) (node (node (lf 113261375783055) (lf 12953559213) (lf 15906660517) (lf 3293533)) (node (lf 12953329809) (lf 14295801989) (lf 16040960209) (lf 1335363)) (node (lf 1925293) (lf 16040730831) (lf 8523833435) (lf 1925187)) (node (lf 1532083) (lf 16846135515) (lf 3350935) (lf 1532083)))) (node (node (node (lf 13020446852) (lf 12416606375) (lf 139103322218709) (lf 3162411)) (node (lf 10182981059645083369476) (lf 1581247) (lf 1108016365720846534) (lf 3252619)) (node (lf 12148088997) (lf 118760544960648) (lf 2023669) (lf 98967321215016)) (node (lf 3288719399) (lf 123709085556881) (lf 9445872513900345131196) (lf 1925206))) (node (node (lf 13221798021) (lf 1531963) (lf 69825364418639) (lf 3211583)) (node (lf 14832607387) (lf 35738289143856) (lf 1941613) (lf 15771762704)) (node (lf 1035923583082487970) (lf 1925339) (lf 16980582645) (lf 116560312827956)) (node (lf 35737416605737) (lf 50583239802948) (lf 9408965512754617893054) (lf 16912449643))) (node (node (lf 92368641532036) (lf 68723570810925) (lf 53332488618016) (lf 3342663)) (node (lf 35736342700049) (lf 680003) (lf 17114718439) (lf 1925144)) (node (lf 828759099802173576) (lf 1695823) (lf 2039929) (lf 136352327729216)) (node (lf 11879686289) (lf 5839142982) (lf 17249018081) (lf 11879686289))) (node (node (lf 6493974569610265067656) (lf 139100905971885) (lf 129757540286628) (lf 3293535)) (node (lf 303139) (lf 14295801989) (lf 17248919761) (lf 704547)) (node (lf 1417261) (lf 16040845519) (lf 16980599003) (lf 16644595832)) (node (lf 29140480991253) (lf 1810525) (lf 3326217) (lf 29140480991253)))) (node (node (node (lf 4630618117) (lf 2023609) (lf 16980386013) (lf 3309867)) (node (lf 117110136283269) (lf 17114341567) (lf 9076870067985174806694) (lf 9663873040)) (node (lf 11611185285) (lf 745549) (lf 2007219) (lf 116559507521576)) (node (lf 7449600047) (lf 1712273) (lf 9445872510601273245884) (lf 126458870415456))) (node (node (lf 4765048839) (lf 12819341499) (lf 15101321435) (lf 3326271)) (node (lf 990879889287708812) (lf 106115557171377) (lf 1941677) (lf 286744)) (node (lf 468400752277372964) (lf 6241787981) (lf 2072821) (lf 12080472116)) (node (lf 11215841098488869093392) (lf 121510599237843) (lf 17249067257) (lf 138555109113976))) (node (node (lf 11611021453) (lf 12953559227) (lf 8302034753247350751392) (lf 3260747)) (node (lf 1297071879269580816) (lf 1728707) (lf 17114718383) (lf 11274616867)) (node (lf 876589) (lf 6375989319) (lf 9445854497302812229816) (lf 14228676692)) (node (lf 12953460881) (lf 16711950553) (lf 9482770506747171569856) (lf 12953460881))) (node (node (lf 7674638256168252850312) (lf 1564735) (lf 1892455) (lf 3228003)) (node (lf 1351843) (lf 12027736546106338197510) (lf 140753462198448) (lf 15435874339)) (node (lf 4094009381) (lf 53331750412305) (lf 16846119099) (lf 17047249022)) (node (lf 29140413874196) (lf 53332555767885) (lf 3293461) (lf 29140413874196)))) (node (node (node (lf 10000343173) (lf 16711622837) (lf 16980353229) (lf 3227955)) (node (lf 2147688456) (lf 1564847) (lf 893035) (lf 98965710602256)) (node (lf 56628003282983) (lf 12175328519692063703106) (lf 2023603) (lf 11275165736)) (node (lf 12819226791) (lf 6107603027) (lf 69827176546366) (lf 138553498501216))) (node (node (lf 22541666164741) (lf 9224227824150620029082) (lf 17114587355) (lf 3227973)) (node (lf 990895282853150860) (lf 9445602264933595545776) (lf 16980484301) (lf 12885426200)) (node (lf 97318121824421) (lf 7315628109) (lf 2007221) (lf 139650057355316)) (node (lf 11879702697) (lf 8117540287063797563540) (lf 17249067201) (lf 11879702697))) (node (node (lf 1216014783430647814) (lf 16980091067) (lf 9445746396616225063072) (lf 3211601)) (node (lf 1843361) (lf 14295867589) (lf 131407143362735) (lf 12885426211)) (node (lf 483363) (lf 7449731087) (lf 2056315) (lf 15033983072)) (node (lf 3557187603) (lf 6241869907) (lf 3252619) (lf 3557187603))) (node (node (lf 29138736029715) (lf 1432213955031851066) (lf 61029808136231) (lf 3244397)) (node (lf 1351717) (lf 14564253893) (lf 140753327751344) (lf 1335403)) (node (lf 12685025453) (lf 1712335) (lf 68726792364093) (lf 14227955796)) (node (lf 134702859493557) (lf 12839366271999406669900) (lf 3195173) (lf 134702859493557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16522b5c4a50ad5 0x22404d47bd883a 0x80c28b820c8f7f 0x244089826d0407) (w 0x24408682028f83 0x1f162b085a08f87 0xeba3e3c39d0799 0x5b23e4c5810a06)) (q (w 0x1682145c28b052a 0xd1c02e47cb8a06 0x165c2888592868f 0x165e04481f48b27) (w 0x11be237851308e9 0xcc2033c1a500cd 0xf320d2c43b086e 0xb400744758a16))) (q (q (w 0xefa016c3bd0782 0x16321dfc3c70a2a 0xec21e3c5390ada 0x12cc39e47cd873a) (w 0x1f4625987848f9f 0x1d423e9c5190b19 0x5b23eac79f01ca 0x1cba144c2890526)) (q (w 0x1d0a149c73b07aa 0x1f663a787d787aa 0x1f6e36883d50d89 0x1f7636883d70d91) (w 0x1f7e2b685b50b21 0x1f863ce80e50e9d 0x156e2ae850f0ab5 0x17c42aec6930ca5)))) (q (q (q (w 0x14000805f063e 0x17e1ce83ca800b 0x1afa2f8c4b308d5 0x16723f1c6bb0442) (w 0x1f9e1e587e58a06 0x81a3f4c56d0b1d 0x71c0b647eb8a3e 0x1fbe16f83be8fdb)) (q (w 0x1fc629a852f0e79 0x1fce3f885470ab1 0x5b23fac4b30b25 0x14e43c147f7830e) (w 0x14e439747f98a5e 0x19c432c47fb8a76 0x1ff60b1831f0c2e 0x1f9a3ffc4d702d9))) (q (q (w 0xafa1adc35b06be 0x424101435f83a6 0x58c2f386188fcf 0x9c429d85908c33) (w 0x107429c83c09003 0x102420d83309007 0x201e0be816c900b 0x1dbe382876f001d)) (q (w 0x107c404c4b90b25 0x20361ce83b29017 0x1252407c4290899 0x9c410348118a9a) (w 0x205614d816c9027 0xcc240bc5670b41 0x142c1d948198816 0x185e30b81629037))))) (q (q (q (q (w 0x163240ec36b09c5 0x74c162481f8a2e 0x12ec0e484fe9043 0x78c29d88129047) (w 0xb6402802c9027 0x106c16f8093077d 0xb41d38331001e 0x1fbe20d87ee805b)) (q (w 0x11b2402c2e50785 0xe41894825895e 0x15842c2482786ea 0x20ae10f86bc9053) (w 0x11c2416c5310ab1 0x142c0fa482f85ca 0xbe41ea802c9063 0x1b3c016c0f905aa))) (q (q (w 0x157434248338a66 0x9ec41ac4cd063e 0x20e62b685a4906f 0x24309868f0bb9) (w 0x20f616d846a9077 0x9bc0b6483f895e 0x12bc2c1484184ba 0x211612085829087)) (q (w 0xf2a423c1e30411 0x12bc23548498852 0xebc41f85809097 0xfb605283ec907f) (w 0x5b2426c4bf08d5 0x2062427c25f04e6 0x43c2364819883e 0x17962f385e490a3)))) (q (q (q (w 0x14b22f3c8250b01 0x20f41d7482583ce 0x214e42486d4907b 0x21562ed863b05b9) (w 0x204a42bc31f0ca2 0x16dc42948598122 0x1b1417886c7073a 0x15842c048539066)) (q (w 0x217621083ca90b7 0x15c419884c502d9 0x213c2c985910ade 0x37416144c59032) (w 0x217e42585809033 0x1b141ce82f11091 0x218636a86c71066 0x1612431c2870581))) (q (q (w 0x92c10885a70abe 0xfe4111882b0d7e 0x123441986c510c2 0x14c442985450aaa) (w 0x108402f86c690cb 0x17e178856d0b4a 0x218402f88650da5 0x151441986c510a6)) (q (w 0x34c225405f891a 0x214e29885529067 0x2186044850b03ed 0x13dc1b184bd0661) (w 0x217a1b1c2d509fa 0x157c2a982ff07f2 0x217e10885a70a22 0x219627e818109e9)))))) (q (q (q (q (q (w 0x217c433c5310aa9 0x217e245848d0a8a 0x21a612580d30561 0x14cc435c3d50aa5) (w 0x212e425858290db 0x13f2437c24b0569 0xd8c0b648718602 0x21c42a985330f02)) (q (w 0x60418084f490e7 0x15d40b6855310e6 0x169c21f84ad0a22 0xc0443241818b5a) (w 0x156c299878102da 0x604108829b0aaa 0x123407c8545025a 0x15d40b6418190be))) (q (q (w 0x1f5e3eb85528537 0x92c43881a90569 0x34c246854f0526 0x154c111821f0fae) (w 0x1f5e02f85310a8a 0xb1c16282670511 0x219a438c0dd10bf 0x16023ebc7d70a8a)) (q (w 0x17740044873895e 0x14c42f345dd8bbe 0x7e428285df81fe 0x179e1fc824b03ea) (w 0x11aa43ac22310cd 0x177c0fb48778a62 0x1d4c2a2887490f3 0x2240c0848b0bce)))) (q (q (q (w 0xec22f3c7d700be 0x21e41fc88758a16 0x179c1fc85610916 0x179e3eb805f0112) (w 0x7da43cc0e70585 0x9042c2487590ea 0x21f61ce884890f7 0x27a43fc2f10e62)) (q (w 0x87c39f48818082 0x22162a285551107 0x1554442821f10fd 0x6043eb85e70a62) (w 0x92c2c241818a8a 0x1f5e30c868c8bcf 0x11ba43fc33d0b01 0x19ec2584885827e))) (q (q (w 0x221e18f86510bb6 0xed2444c02b001d 0x78c102488b80fa 0x20ee41d8162911b) (w 0x21d2423c21f108d 0x14140fa488f8112 0x179c12580891123 0x2256388870f1127)) (q (w 0x1602309c61302c5 0xc7a44bc3b10a06 0x9540b646558caa 0x9b412d816c9133) (w 0x227628185849137 0x170c3dd489f875e 0x149410548a18b6e 0x10fc1f648a39002))))) (q (q (q (q (w 0x60c10348a58ae6 0x22a604481f6914f 0x11b2455c21f1119 0x176400448ad8982) (w 0xa3c15e45db8bb6 0x22ac4448206915f 0x22260f1821f1136 0x1762458c2f1079d)) (q (w 0x22c22ecc00910aa 0x22ce3c98855873a 0x22d61fc80890f99 0xa6a45bc2db075d) (w 0xfe4225429b895a 0x16bc2af883e9173 0x151415188b90842 0xe74298848b091a))) (q (q (w 0x222241fc0d307f2 0x1ed439f88bb825a 0x14c407c82d5107e 0x1ed4444873e907f) (w 0x1d344448728917b 0x3e409688bd0b76 0x212429882d5107e 0x22a241fc39d05e2)) (q (w 0x16ba444c0ef01e6 0x20fa454c573087e 0x177c447483f916a 0x1d142dd87950ac2) (w 0x20fc1fc848b1126 0x22ea2ddc05f0302 0x177e29880f905aa 0x20fc2dd87310f1e)))) (q (q (q (w 0x16ee02f88b30302 0x8fa41fc62f04f9 0x170c2dd48b383ce 0x22f61ce83ce9177) (w 0x131245fc56d0b4d 0x1ed426248c18f1e 0xbc416a88c110fa 0x4b410888bf01f2)) (q (w 0x22ec17c8555091a 0x16ee2a285bb0a5e 0x155245dc2230e89 0x9e43eb48c18446) (w 0x16742d08197099a 0xf543c084c48faf 0x3e42a982d505f2 0x4b42dd852f0a8a))) (q (q (w 0xf542ac44c58b86 0x11c2462c21f1187 0x151446248c785de 0x1e042ef48c58a6a) (w 0x81a2efc5bb118a 0xa8c2d748c584c6 0x282465c4211193 0xd5422648cd810a)) (q (w 0x167443781af0fae 0x34c3bf86eb08ee 0x1e1c2b085d10e86 0x16dc3c384290b6e) (w 0x1cbc02f812b0e2e 0x16ec3c281810bbe 0x17e2dd8779098a 0xb602f85330059))))))) (q (q (q (q (q (q (w 0x6060fa85050b09 0x1d2262c13f08d9 0xbbc1df45bb839e 0x233e17283128bbf) (w 0x1c9a468c2e50779 0x16ba469c7190852 0x4ac38848d5853a 0x21242db87b491af)) (q (w 0x12b43c7852d0736 0x21b424582f1005a 0x15141ea8559041e 0x2e2016c05f0a66) (w 0x1574335405f814a 0x9d2107c433063e 0x15d446a42758472 0x15760da82b48867))) (q (q (w 0x2262436c3f9089d 0x464104426184c2 0x214e1eb88529133 0xcc417f84c310ed) (w 0x15cc14d83690aa6 0x169c2d684ad0a22 0x151407c812d0422 0x219c246848b05aa)) (q (w 0x87c2aa42118a8a 0xf5c2a9448b8a6a 0x84442987a0891b 0x2032108c02d0a8a) (w 0x173c3d044c38112 0x8442db8211005a 0x230e29988c28423 0xd0e27e834309ed)))) (q (q (q (w 0x14c42a383d70ab1 0x1dac1d4852c91ab 0x2366256832f0956 0x98246dc06100ed) (w 0x5b246ec2650f62 0x16a212bc25704ce 0x1a4c31e48df887a 0x132426587fc8c7b)) (q (w 0x238e232849091c3 0x218a416c5471059 0x7340e1816d04ae 0xe2422f486390be) (w 0x239e2b0859c91cb 0x69639687390349 0xb0416381cd0511 0x131c178849691d3))) (q (q (w 0x23b603081a691d7 0x1642477c12d0431 0x28c11f48f1882e 0x152c148821891e7) (w 0x7c010820291eb 0x23e6263848e91ef 0x201a47dc4b30b1d 0x81c10681e50336)) (q (w 0x14a4104420d858e 0x179400448078a26 0x23f62a484908bcb 0x98247fc1c304c1) (w 0x240616382c5051a 0x205244cc53f1131 0x68410c42a18542 0x229e4538208902b))))) (q (q (q (q (w 0x2fa481c39900f1 0xa6c2d34905804e 0x39414482c4920f 0x242e20783c09213) (w 0x243625a82e108d5 0x243e134825902d9 0x169a488c2f111f1 0x119424749138a4a)) (q (w 0x245e2b0859e922b 0x16b42d484d70535 0x240447f88e89233 0x1634290847291ff) (w 0x5b414e85a888e7 0x129c2c749018536 0xb04103820d0a4a 0x14642d6420d84ca))) (q (q (w 0xdc403345ab8b56 0xd1e014834680cf 0x138a2bcc4ad0af1 0xb5417d44e38952) (w 0xea616b83a885f7 0x46a097c0f9025d 0x12a440e411b81ee 0x207629a88aa8b5b)) (q (w 0x122a423c535108d 0x127c258448b8a8e 0x48e07881228963 0x782092c0f10249) (w 0xb2c16e41e181e6 0xbde16682f685bb 0x118a266c4a10999 0x3bc08244638946)))) (q (q (q (w 0x41e0778106820b 0x22b2417c53d105d 0x14f446348ab8a6e 0x1fce11287f2915b) (w 0xd8a239c53708e5 0x10bc1ad436382ce 0x231e25088e086b7 0x222f1c5e30011)) (q (w 0x183c0b140098bc2 0x183e30881628bc3 0x7820b1c61502c5 0x18840f046118c3e) (w 0x187e31181e08c2b 0xc7a0f0c62503c1 0x194c18f46218ca2 0x189632b831e8c47))) (q (q (w 0xc7a328c659063d 0x19dc231431f8cb6 0x118e33a84628ca7 0x18b22b5c6950ad5) (w 0x1a44323462d8d22 0x178634885e08c8f 0x118a310c6910c41 0x1a4c2ff44638d22)) (q (w 0x195e349867c8bff 0x188a307c6930c1d 0x1a3c30046238d26 0x182e347860a8c03) (w 0x192231fc68f0c7d 0x1a3c30846498d1e 0x194e34786528c23 0x1902301c6890c05)))))) (q (q (q (q (q (w 0x1a2432546418d12 0x2634480088c97 0x18920b1c68902c5 0x19c42f646258d12) (w 0x17de33885f68bdb 0x190a2fcc6710bf1 0x19c432646438ce2 0x196633886608c9b)) (q (w 0x19ba32dc6710ccd 0x19c42f146618ce2 0x194633886508bc7 0x181a31bc6390c6d) (w 0x18e42f746078c72 0x17ee31c85fa8bdf 0x3a0f0c63903c1 0xc9c00746398ed6))) (q (q (w 0xb5e16b800e864f 0x3a169c2d3001d 0x1da400746678dca 0xb26164800e8cdf) (w 0x3a16ac2d5001d 0xc8c00742d985b2 0xcb6196800e8647 0x3a338c715001d)) (q (w 0x1d0400746758eae 0x19f63b9800e8cef 0x3a344c777001d 0x1d8c007468f8eb6) (w 0x1a4e361800e8d23 0x3a34ac75f001d 0x1a8c00746c38e5a 0x1a8e3748330801f)))) (q (q (q (w 0x1a8a006c00d0661 0x1c0431c43318e02 0x199e07686668c73 0xb22337c6ff0cdd) (w 0x3f416c42c98dce 0x118e07a846285b3 0x19c2329c0f50ca5 0x1bb433a46718db2)) (q (w 0x19de37086768ceb 0x1a2233ec7090cf9 0x1bc434746898e1a 0x1a4637c86908d1f) (w 0x1a52349c6b90d25 0x1b7436146958dea 0x3e34d800e8d47 0x40c0ef81dd1075))) (q (q (w 0x233a34dc1f903ea 0x343b746c38726 0x153424946e58f5a 0x13d2374c12b0dcf) (w 0x1642380c4b5071a 0x133c27b47158312 0x1d0608682088e5b 0x133c3abc12b0921)) (q (w 0x1d7e14682c48eb7 0x7d23b1c02b0409 0x48441d47699036 0x15b42d4476b823e) (w 0x72c0e0816c8ee7 0x72e21288168383 0x4da3bbc1e511e5 0xeca40bc0f101de))))) (q (q (q (q (w 0xfc41d7483b80fa 0x9fc0ad828291c3 0xa0e00485f484ff 0x19da2fac0db0d41) (w 0x34344491b801a 0x12403c491d8f6a 0x16d43b9491f80a2 0x248e1f783b09243)) (q (w 0xaf2492c2970585 0xe0403c49278436 0xe060288049001a 0x1eba493c28f124d) (w 0x24a624f84a50b06 0x18ca495c62704a1 0xa06118828102c6 0x1612496c4a50b01))) (q (q (w 0x247c3b7492f8aca 0x6440c9859e9263 0xb3c16583ae9267 0x24de0f1820a926b) (w 0x249249cc0dd1249 0x188432e49258b7e 0x86c103465d86f6 0xa7c476493b83c6)) (q (w 0x24f6151877291db 0x3e425481a11081 0x24b624f892c927f 0x24ba4a0c1730b11) (w 0x3844924943848a 0xa0e141808e928b 0x2824a3c0dd1249 0x24ea4a4c03f010e)))) (q (q (q (w 0x13f24a5c53b04ca 0x994446494d899e 0xdea4a7c21b0a76 0xafa4a8c31b062e) (w 0x15c0b649538522 0x1294250859c92ab 0x9e42b485a092af 0x16c42e5875292b3)) (q (w 0x1d442df87ba92b7 0x14ec451495b92b6 0x25761cb84f89147 0x10ac22683550b39) (w 0x258613c82b092bf 0x25024b1c02f05a5 0x133c2d7494182ea 0x99438488dc92cb))) (q (q (w 0xa34143895491bb 0xf124aac2bd00f2 0x3dc4b14967812a 0x246e3a6891a92c7) (w 0x167a4b4c1d70d69 0x135441c496b8ad2 0x9bc25d87e892db 0xe1c03a426f8a76)) (q (w 0xce43e4496f80c6 0x73416147c9866a 0x16fc14b80dd1232 0x25ce34684cc92e3) (w 0x25824bac4cf0921 0x6bc30b4961848a 0x9c449b49778356 0x25ee13d82b292f3)))))))) (q (q (q (q (q (q (q (w 0x25f6269812d0921 0x25fe3c7800d0d1d 0xa12498c0db1261 0x14842d746338c66) (w 0x9bc15085a89303 0xeba137c56d0b62 0x15c42ca4983873e 0x16fc1458918930b)) (q (w 0x70c1458906930f 0x24ea483c5bf039a 0x26262a08263012a 0xd0a43cc1d710f1) (w 0x16fc2678907099e 0x2636263859c9317 0x1ce03c80c300e5 0x124c24781a102d9))) (q (q (w 0x164425d85210ae2 0xe2c37240c38b26 0x14403a498f86fe 0xe1c06d80709323) (w 0x15c42c7499380c6 0x265e2698494932b 0x12524ccc2a51231 0x238224ac4d105f2)) (q (w 0xfbc22548e1873e 0xde61bc844e9337 0x26760e681c302d9 0x98c07d80f70409) (w 0x26860e28074933f 0xc2a4d1c24d0569 0x1622011c3110046 0x1d8c10349a58482)))) (q (q (q (w 0x71403080748ec7 0x135c15285a6934f 0x23be14f88ee9353 0x26ae04a889b040d) (w 0x12c416e86430d01 0xec40bd801b135b 0x26c601c814a935f 0x26ce1aa83510901)) (q (w 0xad2023c0470ced 0x49c10c41b38366 0x26de2578588936b 0x166424782110921) (w 0x92c2c142118a86 0x8f611e85789373 0x19ec25845a38b46 0x12cc2ca49bb8bc2))) (q (q (w 0x10ec1be845c937b 0x27061b482fa937f 0x8362e6853b0419 0xefa4e1c54b117d) (w 0x133c48349c5881e 0x12bc23749c78a92 0x272e25a84fe9393 0x22fa4e6c00d0ce1)) (q (w 0x14dc2ac49cf8b6a 0x26de12089b693a3 0x11c2403c80708e1 0xf124e9c50f0a36) (w 0x152c49049d5874e 0x12dc08a846c9243 0x276623483c493af 0xb6247802d0921))))) (q (q (q (q (w 0x15524edc46508d9 0x119443b49dd8b6e 0x1840cc806e93bf 0x68e0d1881493c3) (w 0xf5440ac2e5077d 0x27962e1855493c7 0x279e135841d0fbd 0xd824f4c0890761)) (q (w 0x1f4c4f2435b86b6 0x27921b0c5310966 0x24444c47d38a5e 0x27ae1e988d093cb) (w 0x4ba40ac3d31029 0xe4c27f49ed8332 0xfcc211844a93df 0x9344a082b493e3))) (q (q (w 0x27ce1c9845c9283 0xf861ee83e10761 0xb2c16780890765 0x27de232852c93eb) (w 0x24d24fcc5610a19 0x34c04d49fb87f2 0x27fe26b85aa93fb 0x116a2efc0930bbd)) (q (w 0x280e2e48a018732 0x136c502c2f9091d 0x43c10144db8a92 0x152426785a4940f) (w 0xb3c16688489413 0xb3c16683ce9417 0x283629b858c859f 0x10e42d54a0f8966)))) (q (q (q (w 0x14f44024a1189aa 0x284e0c3811a900b 0x80a50ac26b0b25 0x16aa50bc10f044e) (w 0x11042d54a19887a 0x14e43de4a1b89aa 0x15b4134858e8f7b 0x412134c4c10a6e)) (q (w 0xb942374a1d8c02 0x28860e082c2943f 0x2772511c1b50565 0x131c2404a258a62) (w 0x28a62a28552944f 0xefa515c0eb08b5 0x38c22e4a2d881a 0x28c6259846c945f))) (q (q (w 0x11b2519c0df08b1 0xb942354a3583f6 0x28e60ea84fc946f 0x205251dc4d50b55) (w 0x98c50b4a3d8822 0xe4c22d4a1780fa 0x12cc1f78a0c947f 0x29060e984fe941b)) (q (w 0x2652521c19d09e9 0x66c27d49958966 0x291e2328470948b 0x23ea524c43b08ad) (w 0x14e44f348fb8a6e 0xd941b385aa93cf 0x2936172830a9497 0x28ba527c0df08ad)))))) (q (q (q (q (q (w 0x282c3ae4a2f887a 0x294e12581f294a3 0x29561c8805900f1 0x23ea52bc2710fe9) (w 0x13f252cc56d04e2 0xd9c27b4a5b86fe 0x11942354a5d89fe 0x113a530c2e514bf)) (q (w 0x1132413c0a1104e 0x136427b4a638842 0x299e1fc83ae94cb 0x11aa534c38b0625) (w 0x145429384711426 0x29b61c9831294d7 0x1fd20a6c12b0299 0x16c42c64a6f8b92))) (q (q (w 0x29c629b856d0966 0x1652539c54b1191 0x14fc1044a7587de 0x10e44b64a7783c6) (w 0x29e60c2811a92db 0x81a53dc2cf0eb1 0x43c53b4a7d843a 0xa3c4904a77843a)) (q (w 0x1e0400686749243 0xa7614e877694ff 0x7140b6829b1136 0x7941024777839e) (w 0xbcc43e4205821e 0x1fb60dd87ec9503 0xbea541c54d0431 0x123a542c30b06d6)))) (q (q (q (w 0xf7418f4a878a92 0x15344124a89867e 0x2a2e017811a904b 0x148423688770306) (w 0x170c25987f50b1a 0x2a3e23286e8951b 0x164a548c0950411 0x2612549c26b0b96)) (q (w 0x17924c2c16d109e 0x227a54ac0830116 0x343494a9787f2 0xa844e14a998d9e) (w 0x62411b816c9387 0x51a0c4c5910b1a 0x26ea0a3c02b003e 0x16142c1833f02f2))) (q (q (w 0x7cc0bc85889377 0xd4417b4a9b849e 0x3bc0798a52953b 0x2a8621487c6953f) (w 0x1b5a54fca9f0db5 0x230a551c49914ee 0x2a9e10f8aa58a8e 0x2a9e5538aa10dd5)) (q (w 0x2352554c0910ccd 0x16dc3854aab843e 0x1bcc24586ef154e 0x98c36f4aa79556) (w 0x2ab614689b49557 0x199a557c2db08dd 0x43c4a74ab18ec6 0x2ad6068844c9567))))) (q (q (q (q (w 0x1bac383839d13f1 0x3d407985410a76 0x2ade5548a7693f3 0x23160f1850f1189) (w 0x6d426388ed0d31 0x1b7c40b84830352 0x1b5c07a80f1118a 0x153437b8aa3156e)) (q (w 0xc32462caa70e06 0x1a641cb84f908d2 0x12140da803905e2 0x3bc07888170272) (w 0x2aac234c6d701ea 0x2a9c3818aa3156e 0x82410381a10332 0x153437b81e30a1e))) (q (q (w 0x10841e648c5918a 0x238a55cc5af1557 0x11a436f48e3825a 0x231440b81a90346) (w 0x78c1048ab70dae 0x11a60f1820704c6 0x1bac385839d1571 0x11a4288854113f2)) (q (w 0x23140f181a3033e 0x68c476419f8dde 0x4b40cf86f688d3 0x6a4020869908d2) (w 0x3bc07888170272 0x1adc55b86d703c6 0x238c37b419f918a 0x23140d1819f0932)))) (q (q (q (w 0x1b5c553870303c6 0x1534477419f956e 0x67e554819e88d3 0xbc434c83970619) (w 0x12140da803905b6 0xe7440b81390766 0x3c424c80950dd6 0x2adc36b80f501de)) (q (w 0x67c03e821b0dbe 0x238a462caa70e06 0x23be37b854d09a6 0x1c2a462c6ef118a) (w 0xe742de850d0ac2 0xb9438386eb07b2 0x13e418683110966 0x131c34c839709fa))) (q (q (w 0x6a40da803905e2 0x205c09c84850906 0x3d407780f301e2 0x2adc36b8aa31553) (w 0x86c36f86ef118a 0x23bc5538703033e 0x11ac1f78872833f 0x1bcc17289eb118b)) (q (w 0xe6c1ce84290dd6 0x1c2c2b0850d0b3a 0x3d407984c7099e 0x46433348ef88ca) (w 0x14341ce86eb105e 0x119407a80f30abe 0x2a9c38184990dee 0x1c2a551cab70dae))))))) (q (q (q (q (q (q (w 0xf2c2b084211192 0x2a8c296839b0a1a 0x3cc477848f05e2 0x1bdc232854d01ea) (w 0x1b5c29f86ef0932 0x78c5538703156e 0xe7453a83ae9193 0xb940b686eb0ae2)) (q (w 0x11b4235811505b6 0x232438388410966 0x67c37e80ed0dde 0x126437b84650a7e) (w 0x2a9c3818ab70dae 0x120c263895c9193 0x2ac24aec0f501e2 0x98410d81e30a7e))) (q (q (w 0x986076819f0dfa 0x20923f2c7e50799 0x143424485770736 0xc34006816d13f2) (w 0xa402a80530ac2 0x38c2e480790e0e 0x199c3f284290de6 0x131c26784d10e16)) (q (w 0x1bdc1cb84f909fe 0x3cc13086df1552 0x67c07a86fd01da 0x1a6401c88170352) (w 0x3c409c86b70082 0x2adc36b88c901de 0xf4c4674029954e 0x1a2a029c39d0dd6)))) (q (q (q (w 0x257c266837b0cb2 0x113422583370b3a 0x175a02ac42901a6 0xe6c029852d0536) (w 0x10cc385405381da 0x14341e585610842 0x13f424782f100a6 0x11940b6870711de)) (q (w 0x153429f84b70966 0x1b7c55486f7072e 0x3b4079802904c2 0x67c0f180f50dfa) (w 0x1a6401c88170352 0x2a9c09c86b70082 0x1b5c46480ef01e2 0x282014c6ef156e))) (q (q (w 0x3433340538082 0x67e08a88aa80f3 0x22fa130c527105d 0x1672244c4cf0a92) (w 0x1f32333c5610852 0x12c42c1468b87f2 0x23262a485a89157 0x812094c129132d)) (q (w 0x816113853f04aa 0x2a7a410c2911041 0xe5c4aa48cf8052 0xe4020869901ce) (w 0x3c440b81390352 0x23be07786fd01da 0xf2434c80d10895 0x119437b848512ba))))) (q (q (q (q (w 0x1bcc2c084af08d6 0x20141e283d307de 0x3d4078853d05ca 0x102403c40f18736) (w 0x3c203cc6fd0836 0x143447786d703a6 0x1f446786df01ea 0x3cc0fb81f30482)) (q (w 0x1bac01486db01de 0x14f41e243c98d6e 0x199c385469985ca 0x13fc27c85bf098e) (w 0x1bdc24c86d703a6 0x14f4172846b08ca 0x1bcc1bf8581095e 0x1a641f7841100f2))) (q (q (w 0x3d4286839b0792 0x7dc03e88cf0dbe 0xa436d80ef01e6 0x1e63758aa50e06) (w 0xb9434c84651189 0xf2624c86f70a7a 0xf2440b81a901e1 0x88c38181f700fa)) (q (w 0xa436d850d0736 0x3bc37580f301ea 0x1b7c03c82210dae 0x296a03cc6b7119e) (w 0x16fc2d440f189aa 0xa442a583cd0842 0x158438585030abe 0x1e603c88cf0dbe)))) (q (q (q (w 0x8421e4c11102a1 0x79c10c4211899e 0x151c11285588daf 0xa444486da8def) (w 0x1e603c87038d6e 0x26f240bc3ef116d 0x22261d783ef0a6e 0x16c447d48b785b6)) (q (w 0x3bc07981f6919f 0x1552477c0290db6 0x7e24aac547044a 0x16424aec24100fa) (w 0x265e29c8241083a 0x143246dc1bd11b5 0x3d407983a30ace 0x27e619b8402937b))) (q (q (w 0x242a52dc4291065 0x1bac29c839b07a6 0x242e03c87070e06 0x14342af85c9132d) (w 0x1c0c37580f51216 0x7cc03e80790e0e 0x1b6c47780f301de 0x296c07ac6f30052)) (q (w 0x28841a3490b8d6e 0x148c0c5828f078a 0x2e42c885930146 0x23bc03e826b017e) (w 0x173429c86fd01da 0x1c1c38186eb081e 0x117a076c0e500f2 0x1f2a1a3c39307a6)))))) (q (q (q (q (q (w 0x189c1e6862d04fa 0x10a40f9862d84a6 0x242c36f80ed0de6 0x5640a980ef01e6) (w 0xa436d807902be 0x5640a9862c81db 0x54e214807902be 0x257c1a885031091)) (q (w 0xcdc331862102b3 0x54c069844d13f2 0x3cc21489bd03e6 0x1e437d86e301de) (w 0x1adc01486db0e06 0x153447140ed81da 0x3b607680f482a7 0x164207ac1e711e5))) (q (q (w 0x7cc120841d0b62 0x3cc076870b0ada 0x1c0c375853901de 0xa436d80790e0e) (w 0xf4447587e48053 0x10a42a682190a52 0x3b606982b480f3 0x13dc27f836709c5)) (q (w 0x3ce20f858c81df 0x194a014c0290ddd 0xb44231415f85a2 0xd9e4fa86c085a3) (w 0x1222134c5b504d1 0xf4c36144638b62 0x16360eb89448913 0x1d6a016c5450059)))) (q (q (q (w 0x14f44f5462d8a92 0x1ade29b89948ca7 0x29621b0c5c306c1 0x127c54446c38b62) (w 0x1b7e10d88fe8db7 0x262a137c54b04dd 0x15044d546e38a92 0x1bbe2988a8c8dd7)) (q (w 0x2892379c54912c9 0xc9437146fb8a86 0x1bf61fe87c88dc7 0xfc61f883f7063d) (w 0x2762381c41714ad 0x16442c988a30a46 0x1c1e04a8271083a 0x486090803d0271))) (q (q (w 0x28022ecc0290bb1 0x102c400470b8b7a 0x170c245475b8ade 0x238e1d283ce8f93) (w 0x2322475c54b1279 0x14b2464c56d0b6a 0xf4c22a48ef8a96 0xcc09144558726)) (q (w 0x1044075845e8067 0x48e2ea839307a6 0x23fe311866b0861 0xb52485c7750f66) (w 0xbfc1e0493d812e 0x24f649e83c5128b 0x259618f83f5075d 0x262e01485e50bb2))))) (q (q (q (q (w 0x26561fe887f075d 0xa42ed85f30119 0x26ae0b88106932f 0x26f6357800d001d) (w 0x116a4ecc4170b29 0x29f21c6c38d082a 0x9342c249eb83c6 0x6ce06781b293eb)) (q (w 0x27e62b3842d0b39 0x1ff2510c64f05ed 0x2896014842d085e 0x322cbc1dd0b2d) (w 0x23aa52bc38f070a 0x149c1e24a598b66 0xcdc2254a7d8a26 0xa43eb4337889a))) (q (q (w 0x231e01488c68faf 0x1daa34dc0290d35 0xa42ed476b8052 0x2601480088bb7) (w 0x17722f2c0290bc9 0xa42f145dd8052 0x185e01486168bc7 0x184a30cc0290c31)) (q (w 0xa42f046138052 0x183e014860e8bc3 0x1ff20b1c02902c5 0xa44bb47fd8052) (w 0xa0e014828292ef 0x26ea140c0290501 0xa454a49bb8052 0x6a41ba84fe8053)))) (q (q (q (w 0x2a362e189549513 0x1d5a54ac6250cc9 0x138c27c4a9f88ca 0x61c0be84f89547) (w 0x2aa62ed85e8954f 0x112a546c52f1519 0x3434a4ab18852 0xe2c27a4ab78f36)) (q (w 0x179418f4ab98972 0x107c2058a989577 0x2afe25984fe957b 0x2f605e80c1017d) (w 0xffa060c525103d 0x11ba292c6210cc6 0x58c319481f822e 0x18ce10e888c82c7))) (q (q (w 0x16ba446c1930999 0x151c4e84ac18542 0x2b0e0e9872093a3 0x129c254839309e9) (w 0x2a7e2a68a9e958b 0x1ec2563c3f90761 0x129c1f783f90b26 0x129c29e8a369593)) (q (w 0x2b2e3c08a378956 0x192632a864905ed 0x156a561c4991585 0x13d45458229060a) (w 0x1744298887708da 0x12ac25384a902ce 0x2b24068844e8453 0x2adc3c082631532))))))))) (q (q (q (q (q (q (q (q (w 0x2a2c1ba8ac5146e 0x59c235846d09ea 0x26f425584a70952 0xc94197832b03ae) (w 0xed403e893a9593 0x2a2c172878107f2 0x1ec4235846d05b6 0x17542e582b9156e)) (q (w 0x12ac25381671592 0xae6192832f0656 0xfe4224842912fd 0x13d45628375156e) (w 0xcbc19583250952 0x47410c4ac5894e 0x169c56287b49593 0xed2562c4a9095a))) (q (q (w 0x3fc0f8846f05b6 0xfe44148ac9026e 0x16fc15d8ab70f6a 0x1e043d88ac50baa) (w 0x14fc29e85370e72 0x2b0c15c850f0a2e 0xc940d482290f5a 0xa3c253832f0656)) (q (w 0x6c42b42298e42 0xc961e9845c8573 0x78c197c12f0431 0x8a60e982288e43) (w 0x2b2a3d6c5490b4d 0x2aba561c3cb073a 0x15342474aaf81fe 0x28862f28a20958b)))) (q (q (q (w 0x125c564c2f107a1 0x1ef43d84acd8a9a 0x8a42a687a4959f 0x2b4e45e878095a3) (w 0x123c178878f146e 0x1e9456884ab0952 0x12ac3ab42298452 0x11aa3abc54d0952)) (q (w 0x59c568c46d1516 0x273a56ac4ab094e 0xe6427a49cf8a92 0x1e0256bc79b0b9e) (w 0xe6c1ce852d0a82 0x78c1e784ab095a 0x10841e84ad985e2 0x92c2c283ef08ae))) (q (q (w 0x1e3c0718ad90e72 0x1d342e487b10ac2 0xe6427a85bd0f6a 0x8a40ec84a9094e) (w 0x1534178816b02ce 0x12a42558ac495b3 0xbc41e98ad295b7 0x2b4e56d8ad90f1e)) (q (w 0x1f2c13d80550d9d 0x1e3c21488490a06 0x11dc02ac7b505e2 0x764569879b00d2) (w 0x5ac114874d02ce 0x12a425688ca95b3 0x232c561878e9197 0x152465c2f115b2))))) (q (q (q (q (w 0x1a423b88cb0a92 0x1d340b5816703b2 0x2b6c569879b0452 0x12ac253885080ab) (w 0x1563ab805480d3 0x1aba3abc0690e71 0x1d3436780cf03aa 0x1d340d482b50452)) (q (w 0xfbc52d48518452 0x1ec44ec85950f36 0x90425384ad0496 0x1e3c36788510eae) (w 0x1d5e28782290e9a 0x12b4120824b159d 0xfbc1d74851894e 0x1d5c2a587b49197))) (q (q (w 0x11ac40b85948eaf 0x1ec43c08537073a 0x12b4120824b10a2 0x862428c4ab094e) (w 0x3fc0a181f303b6 0x2b0e04486ce93b3 0x14f416d8781101a 0x9dc4ec846d08de)) (q (w 0x12ac2538851055e 0x8a43a687570352 0x14fc03447578f1e 0x1d5e3ab873900d3) (w 0x1ff2428c0d30f7d 0x78c46c49d9832e 0x2b5246cc5470a6a 0xfe444945518aa2)))) (q (q (q (w 0x1ec43c0879b159f 0x13d429785330732 0x1b3c39c85510aa6 0x1d3425384a9043e) (w 0x5ac114816703b2 0x224c36745518a8e 0x1e6c39c878107f2 0x173c29a85330f62)) (q (w 0x15442ad855913a2 0x1d5c2a382290e9a 0xfe444987388aa3 0x13d42e187b111b2) (w 0x1b3c1ea83970f02 0x7643a684a70952 0x15440b5822902ce 0x129c2548ad70eae))) (q (q (w 0x8a40b3875703b2 0xba4186455182d6 0xcac02482fb0ab7 0x1e6c1cc863900aa) (w 0x1d5c0b5816703b2 0x9c439c48d98452 0xbd41f88029116e 0x21f4540880d075e)) (q (w 0xb6c51b8781073a 0x175c3b3849d095a 0x59c0ec839709ea 0x110c25484a702d6) (w 0x1d5c02a87a50b32 0x127611488d90aa2 0xe5c18680490c71 0x1d5c0b5816703b2)))))) (q (q (q (q (q (w 0xbec3c7849d0452 0x13d2195c0550656 0x129c25483990b7a 0x15465548042893b) (w 0x2b2a31cc1770569 0x8a43a680d31172 0xa8c2d784210d9e 0x16c43d884ad0a96)) (q (w 0x12a4253839709ea 0xcac3da849d0f36 0x5ac0b3875703b2 0x34c15941678452) (w 0x158c1fa85808657 0x1d5e0288070893b 0x59c25584a70989 0x59a262c53d0957))) (q (q (w 0x13140b58055025e 0x92c5618768898b 0x1ce429b82db0f62 0x129c03484ab110a) (w 0x8a43a684c50f02 0x3fc0f9406982ce 0x5ac034812e8453 0x160a02ac05502ce)) (q (w 0x15427b40698ac2 0xeba0b3c4a70952 0x178c306416b873a 0x13161f988c68957) (w 0x112239cc0ff03f1 0xfe456547678852 0x1abc0688781889e 0x15427c8375072e)))) (q (q (q (w 0x1c823d2c4a70952 0x1e943cd47218436 0x1d342e587b10baa 0x1e960ee81f28e9b) (w 0x10ac45bc4c90b39 0x1b3c3a6816691b3 0x1d362f0867a82cf 0xe4c3cd80d30f01)) (q (w 0x129c25484f906ea 0x1e060b386cf00aa 0x33c3cd83990d5d 0x203c3c746af81a6) (w 0x129c25484f906ea 0x34c2d887b500aa 0x1ec42e4879b02ce 0x13ea3c7c6cf0f02))) (q (q (w 0x129c254878f0726 0x283422747b580aa 0xdd435787b50f36 0x12a4256878f09f6) (w 0x1b3c0b38055094e 0x25aa02ac7810f62 0x1ec04d416784f2 0x12a61318926894f)) (q (w 0x1762256c60f107d 0xe5422b46af8102 0xf742c046cf87a6 0x91c2c147818ac6) (w 0x1994200478f8aca 0x1ec6217879b8c4a 0x1e6a3dac3d308ad 0xa3c162480f8676))))) (q (q (q (q (w 0x9e430b483f8442 0xe744ca492784f6 0x173420b8a1493a3 0x28562808482941b) (w 0x184a1bcc3fb06f1 0x65c2414a1d943a 0xfe42c24a37832a 0x288e06a8a229503)) (q (w 0x272554c08b0bb9 0xdc09d4ac3807a 0x2b4e17b80351597 0xf3a52cc43d14b1) (w 0x18e40834ad586ae 0x18e609d81370132 0x2b5e2f282f5079d 0xc7c16e83dd1305))) (q (q (w 0xbd445e4ad98c8a 0x8d411982ae95b7 0x9c44784add8c3e 0x185428648f18b92) (w 0x25920b0c4a502c2 0x239a4b2c64505ba 0x10bc1e58adf86b2 0x202c21d89cc95c3)) (q (w 0x1724138875b147e 0x1123adc05501be 0xdb417d4045819e 0xf624e6c30d00ee) (w 0xc3e187830d0726 0x2b2a571c43d0e15 0x2b2e2f283cf007a 0x25aa572c2a308c5)))) (q (q (q (w 0x249c2178ae7911a 0x586251816095d3 0x1a1e3438ae70c25 0x2b9e1fa85630b09) (w 0x2042575c2350c3d 0x492576c12d09a6 0x49609c813d031e 0x2bbe20384151235)) (q (w 0xec4578c4470135 0xdc09c4af3873a 0x2bd601e83cf006f 0x232257bc53b12f1) (w 0x198c20048c9852e 0x41c0aa861e95f3 0x16542af859c95f7 0x1c0e2e4870295fb))) (q (q (w 0x19ec57fc5651155 0xfd431087fd1603 0xc3257cc62115f2 0x215c3cc86ad072a) (w 0xe401f8041088e 0x27404d82f106ae 0xb6c165833b079e 0xe741d883b307c2)) (q (w 0x91457f4b038f8e 0xebc19a844e95ff 0x26ac57a4b0587e2 0x2b2e3038acb0bca) (w 0x1d4457b81190ced 0x1d2c18f83fd15ef 0x240838af4960f 0x260ab81610c06))))))) (q (q (q (q (q (q (w 0x55e2b4847f0b3d 0x26ac4bb82ab0272 0x166c15741618c0a 0x11f4083850d02ee) (w 0x58409d813d15ba 0xd5c2f18a210c0a 0xaac300868682c3 0x2b4c0b881ab1356)) (q (w 0x27c0b082f515ea 0x2b2c32783cf06ae 0x8cc28641618012 0x15a44b582b108f6) (w 0xaae0d78977124e 0x2b742cd847d0a19 0x181415582b30c72 0xf404c85e31442))) (q (q (w 0x10c458382ab82c2 0x2b2c004867300fa 0x7a40438081059e 0xf741ce83cf06ae) (w 0x241f88b030f8e 0x2b2c3e383cf06ae 0x2c0c0438081059e 0x2bda23fc39d03d2)) (q (w 0x10b418f833d10b6 0xc5c56c459b8e96 0x166c343c4310c73 0x1f1c1e7835700fa) (w 0x2041678acb0ce6 0xebc0f48b03010e 0x166e3a5839d08fe 0x241e783570555)))) (q (q (q (w 0xe740438081059e 0xf3c1ab80090d0e 0x2041678acb0ce6 0x1f1c2cd839d010e) (w 0x9ba004c1e91606 0x4f2137c0550dc2 0x1594128817702e6 0x9bc3a889950b12)) (q (w 0xebc19e842103d2 0x26604c844e82ef 0xbd457a89ab15a5 0x189c31585db0c06) (w 0x2640bb8acb0c9e 0x1d2c3a9831f066a 0xb3c56583cf06ae 0x7a458180870102))) (q (q (w 0x10a41ce847f075e 0x26600487c70846 0x34c227833505b9 0x2b2c32280090132) (w 0x2c0c0438081059e 0xe7423f83af03d2 0x98c29f893a8013 0x26ac09d409980fa)) (q (w 0x26400441778272 0x542ec40099606 0xd5c00a88568133 0xf84128c3cf013a) (w 0x1c7c389826f8f8e 0xe741d883b30676 0x9ba167c0090557 0xe741d883b30676))))) (q (q (q (q (w 0xff43ad872484df 0x8bc09687f688ff 0x784249846b08e2 0x1c74286854d08ca) (w 0x18ec17a83e305a2 0xb742ec8ad910ae 0x1b6438f8713073a 0x15416d835705e2)) (q (w 0x1c92117c53f03d2 0x19c442d811912f2 0xcf418b853f0862 0x11c408c86708b37) (w 0x19cc56b871d08ca 0xd5c29f87130b36 0x1f1c11782db079e 0x1f41d6839d079e))) (q (q (w 0x241678081010e 0x2b740aa8ae8845f 0x10c42b0850d0c22 0x1a1456b815f0802) (w 0xc7c32a86630cda 0x188431286230ca2 0xf3c1ab871f0e26 0xfbc23f83dd0e22)) (q (w 0x7a438d822f075e 0x1f1c1678081010e 0xc7a117c009073a 0xd42f2847f960a) (w 0x8bc0698423013e 0x21c38f87130e22 0xf3c1ab82cf0102 0x2600487c7073a)))) (q (q (q (w 0x1f400482631275 0x7e2004c53f059e 0x26e43a5422f8afe 0x15fe24f84a5059f) (w 0x1cf43998a590e7d 0xc7618e84008b37 0x176e165873704a1 0x129425181df0a19)) (q (w 0x189e04e826f0132 0x176a315c0490619 0xb2c1f08ac30c4e 0xe741d883b30676) (w 0x24622edc7c70012 0x1a7a313c97104ce 0x37c0b080411406 0x1cf420b872b0b36))) (q (q (w 0x22404084210e66 0x274418f4161873a 0x166e216842f0ac2 0xf8c3c089f50961) (w 0x2b2c341831707ba 0x193e1ce80810112 0x10c2331c2e905a5 0x166c339864f15aa)) (q (w 0x204565872902c2 0x1f1c3958737073a 0x5862ed80890012 0xdf41ca800d00b9) (w 0x2fc0c584bf0ade 0x9ac29b859108b6 0x3ac2e68417141a 0xc6c31c418b80aa)))))) (q (q (q (q (q (w 0xc7a31cc7370e56 0x1cac1ce864f95aa 0xc5421846878e6e 0x166c33986390d0e) (w 0x2b2c0b0818b0e7a 0x20439587370e66 0xe742ed807d0112 0x5863e384210012)) (q (w 0xd7430484810249 0x4f40c787fd0c1e 0xfc04e45db8272 0x113a0b0c161010e) (w 0x163434f463981a6 0x1624227824101a2 0x18e439489210e7a 0xfc41d78335067a))) (q (q (w 0x21c0408acb063e 0x1cac39b873f15e6 0x10a42138421073a 0x58400487c70846) (w 0x16340448af28b1b 0x1120b0c1610f8e 0xf3c04e809b006a 0x22415540458bde)) (q (w 0x2600481610e1e 0x152426e82a5117d 0x16362de8a3e8557 0x4da343c3930615) (w 0x91457c475b820e 0x183a3fbc3f50ffa 0x494304865715fe 0x63c0d787f705e6)))) (q (q (q (w 0x5400e813d0272 0x190c16e46098676 0xb1a49dc6050caf 0x1ff24b5c2650b9a) (w 0x4f24b8c2f3023e 0x2b8a4bcc0130032 0x128c286499581d2 0x16c44004a03894a)) (q (w 0x184a400c6d50ada 0x9240fc41ad835a 0x159c18f4acb8202 0x2b8e14782c08acf) (w 0x184c4b8860b0249 0x8c42d0460b8272 0x119454345698ad2 0x190416e4971899e))) (q (q (w 0x100619d84010cca 0x215c31d82f305a1 0x10042be850d05ba 0xc6418e44018676) (w 0x270c14886e08633 0xc7602a854b117e 0x15414886e10541 0xff41fa86548c83)) (q (w 0x6b60d881ac8ccb 0x4e20d8c4b308dd 0x184c0d6818f0aa2 0x1e920d6c6c10bba) (w 0x6b409b4551848e 0x4da0d6c6c10ed6 0x15ac0b9850d08fa 0x18a40d6824f04a6))))) (q (q (q (q (w 0x16220b9c6c10bba 0x262c1d781ad867a 0x1602129c5dd0cca 0x29c439e456b8a0a) (w 0xfbc53846298e7e 0x1e962d888ea8ed7 0x1724120873908e5 0x1ffa239c4b314de)) (q (w 0x146c48c8839046e 0x6c423580f70306 0x15b447d84b30a6e 0x10843ffc5b100aa) (w 0xe743b583af05b6 0x1b5400487c70da6 0xd401b48398012 0x37c51f4037879e))) (q (q (w 0x108436485c9082e 0x2441c87c70852 0x1d1a41cc0090da6 0x29e2475c5c90b96) (w 0x17343d04a79804e 0x3ec07c8218950f 0x16d42d9874695d3 0x2bd4543875295eb)) (q (w 0x2bd626787ac950f 0x176257bcad510ad 0x121a57cc6c103be 0x19ac08f8431118e) (w 0x195431187fd02be 0x2c0e32282dc95ff 0xb44243c11f090d 0x2c0c30c82dd0c76)))) (q (q (q (w 0x10042868aff06ba 0x7d408082470afa 0xfe457c8a0303ee 0xecc1f083b107fa) (w 0x22aa2bec39d0d82 0x7ac16e86430d02 0x7ae01b81010a0a 0x280c0fa8401079d)) (q (w 0xff41fc857d03d6 0x1b041d983e10762 0x182c2ed41eb873a 0x774127818f0d9a) (w 0x7e409c813d0a12 0x4081801503ee 0xecc1f083fd03d6 0x7ae1ce86c10762))) (q (q (w 0xeb42c3833d0bb1 0x7bc01b81ed0a0a 0x1b04041808b073a 0x177456a86648803) (w 0x20c045839d006e 0xebc49485098d82 0x15ec0f781ed0802 0x12c2200c1eb073a)) (q (w 0x2a6c2bec589067a 0x25d22c3c6830496 0x16a22ecc54908ca 0x28822edc54b0522) (w 0xf3c0f8824702e6 0xb7418a831704a6 0xa4322859b0b0e 0x280c041808b0d82)))))))) (q (q (q (q (q (q (q (w 0x7ac1d6839d0802 0x1a04258858882e7 0xeb404582dd0c86 0xe7401b81f10202) (w 0x5cc01b81f1035a 0x20e40f5839d075a 0x215a0b9c0090f8e 0x193a0d6c589067a)) (q (w 0x94e360839d0052 0x19ac21885611155 0x1b0432886230d02 0xf741fc839d1406) (w 0x4040f88ad507fa 0x280c0b983af0a12 0x1f1c00481eb0802 0xf3a0b9c39d1072))) (q (q (w 0x1b220abc43102ae 0x19ac0ab41eb947e 0x194430681250c46 0x6e2092c1390d82) (w 0x111c00282b100d6 0x56c1198125088a 0x187c575813d02aa 0xc00e8015002e)) (q (w 0x188430e863b05ba 0xcec1f086c10ca2 0x2b541ce83b10766 0x181457d4005873a) (w 0x1c00080370cae 0xec41d9833b000a 0x253c3994005873a 0x1200bc79f0e8e)))) (q (q (q (w 0x160b987c70012 0x1600280090d99 0x1e82035c33b11fd 0x1aa092c5b10b92) (w 0x1cca035c6c115aa 0x1ec403541398b92 0x1450180090d82 0xecc19d87c707c2)) (q (w 0x2bda002c39d0762 0x2004314406b8002 0x1b4c1ce83b107de 0x1f1c00480050852) (w 0x1b0442b400582e6 0x148423541578036 0x14ec2598a0f02b7 0x6e6364841705b6))) (q (q (w 0x6e4200c5c90d91 0xad40da86968373 0x29bc06680e30482 0xe741d783ef147e) (w 0x6e420084210d92 0x252c35f41b98d7a 0x1b4c0dc807d0d7a 0x140b987c70012)) (q (w 0x10843d2873e800b 0x1b0c36a41b98852 0x1436981b90852 0x160b987c70012) (w 0xa2a0dcc4c10235 0x1540b6428b80aa 0xa2602a828882db 0x213a200c05510e1))))) (q (q (q (q (w 0x15444d444580aa 0x95e02a82568a13 0x23a22c3c05510bd 0x15436f460b80aa) (w 0xa8602a82a08c1b 0x243a30ec0551211 0x154420461f80aa 0x191602a89008c53)) (q (w 0x702006c0550019 0x15406141c180aa 0x193e02a89068187 0x261a1c0c0550701) (w 0x154375465780aa 0x1bae02a899c8dbf 0x218a3d8c055138d 0x1540c4480180aa))) (q (q (w 0x20e602a89c28313 0x1dda3f6c0550fd9 0x1544c2477780aa 0x213e02a8a569083) (w 0x1cd202ac0551581 0x217e394873f1192 0x218e098857b0009 0x41a438c92d0f5d)) (q (w 0x8cc30a489b82f2 0x17f430182d10a1a 0xf8c3c08ae71136 0x140b0892d02ae) (w 0xdc003801b075a 0x4c43e3817315aa 0xb442864603873a 0x262c16e807b0c76)))) (q (q (q (w 0x1f1c1ce815707c6 0x4c400281610d82 0x1f1c56a86030036 0xe7409881610d9a) (w 0x26ac56983ce85a3 0xbdc1e74603806e 0x19b42ff864b0c06 0xcf442d84310cd6)) (q (w 0xe741688315062e 0x4c400281730f8e 0x1882168c01b075a 0x23436685f315aa) (w 0xbde36080070002 0x1b041e783570c91 0x2b6c4cb460385ee 0x4c40b086c102e6))) (q (q (w 0x19b62ea860c8c97 0x232609881610d7d 0x1a4a474c00d0d45 0x1af410d81e313ca) (w 0x4c4464817302c2 0x240608f8ad29193 0x17ac2f4860f0c8e 0x4dc09e8043079e)) (q (w 0x240409d4037806e 0x2340038043079e 0x191c2f085ed0bee 0xdc08385fd0c0a) (w 0x162406a824d055a 0x55c19a833d089e 0x108c213817302c2 0x250c43188710f8e)))))) (q (q (q (q (q (w 0x6c464813107f2 0x4da003c39d14ce 0x9343078107023e 0xcf42ff89770b12) (w 0x10c447f866b0cc2 0x1b040b987c705a2 0x6c4a1800702c2 0xe7409888c9075e)) (q (w 0x226c0d58136806f 0x2b6423e86070c32 0x1ec4fa83cf0a1a 0x192c18b83e30f02) (w 0x5cc3e382d1006e 0x250c00381610d82 0x4c446483af0036 0x1f1c1ce8ad5073a))) (q (q (w 0xf3c1ab88fe806f 0x1b0409dc39d011b 0x1f1c1ee800702c2 0x1b3401b83fd0262) (w 0x4da01bc13102c2 0x249c0da824d1376 0x245c021827b04f2 0x143423e847b02ee)) (q (w 0xbdc325807b079e 0x2744301842f0ca2 0xe740b9842d0ac2 0xdc2cd85ef0c0e) (w 0x23243e381610d82 0x6bc3fb40438262 0xebc02189790356 0x584360839d02ae)))) (q (q (q (w 0x1f1c217842d000e 0x232401b856113a2 0x4c40b086cd0262 0x584360808c800f) (w 0xff434587c707c2 0x4c41ce80070762 0x1a2c30483ce806f 0xec41fe83b300d6)) (q (w 0x1f1c464800707c2 0xe7409881610d82 0xdc21788568087 0xecc0b086c10086) (w 0xec41fe87c707c2 0x1b34098839d000e 0x4c4002813102c2 0x1e2f0892a800b))) (q (q (w 0x4b40e284d311d9 0x10e0068690806f 0x2600280090d75 0x20fa035c0dd0be9) (w 0x27a435f415783a6 0x27a436a41618e52 0x14fc40341738e7e 0x285c0044177821e)) (q (w 0x135c12b42d18f9a 0x16fc0e985ab128e 0x2435c82f7852e 0x22436e82f687c3) (w 0x5cc004842107c2 0xb463e682d1073a 0xbde08584b708dd 0x14a425789a50415))))) (q (q (q (q (w 0xebc16d847108de 0x1c44087875100fa 0xe740b0853f000a 0x2462168c7cd05a2) (w 0x10c21f0c54b0c82 0xaf218ac315062e 0x2482218c2890fda 0xec223dc2d10842)) (q (w 0x2423d8173142e 0x34338447b873a 0x25ac10287ec88fb 0xb0414387ec840b) (w 0x1fb43af45ab858e 0x9662d582590c3e 0x1c4403e8271140d 0x8741ce8161000a))) (q (q (w 0x58400287110f9a 0x586168847b073a 0x27fa168c9a90c89 0x143c3f5447b854a) (w 0x1cd40408ad68bd3 0xae22f5c39d0d7a 0x92c0d642b9866a 0xae431c86d30d7a)) (q (w 0x6c49a8423084e 0x5dc3e6839d075e 0xe741d782db00fa 0x220d6c0090f9a) (w 0xcd442b42b9843a 0x6c49a8423084e 0x17b63e6839d075e 0x12bc282822908dd)))) (q (q (q (w 0x92c2c482298b0a 0x17b431c86d30d7a 0xebc16d81ad0572 0x14401841ad873a) (w 0x17be12585888bdb 0xf3a0d6c1ad02c1 0x20404f85e5006a 0x7ca2fac39d01a6)) (q (w 0x179c35e45f78a0a 0x14a423845e78da6 0x3433e45fd8416 0x90c12486168c07) (w 0x182653b80088c0b 0x1cca31cc7cd00fa 0x232320c6c90112 0x2361ce8935035a))) (q (q (w 0x2a3c2f586730629 0xcf42f783cf05e2 0x6c49a81ad011a 0x5843e6839d075e) (w 0x2592046c0090c72 0xe741788a8f0bd6 0xf8c2f38089079e 0x24046831b062e)) (q (w 0xe741d7801b126a 0x23631c81610f9a 0x4120b0c5f70b09 0x14243e141ad9276) (w 0x2ba410c81270cfa 0xc560f1854b0546 0x1cf41d880890da5 0x2361ce808d0c72))))))) (q (q (q (q (q (q (w 0x14ec08782710bf9 0xebc16d83b100fa 0xc6e004808d073a 0x1ff21f1c4210f49) (w 0xf8c04645fd8492 0x2361ce831b02e6 0x18ca0b9c0870be9 0x14ec138831b821e)) (q (w 0xfe40048315862a 0x4ea1f1c2b9011a 0x49c28487c30592 0xf741518ae90432) (w 0x23400483fd0a96 0x4ee1f181e30572 0x4ec00482b90629 0xfe41fe88fe8277))) (q (q (w 0x6f403742c987ba 0x2dc05f80c7088a 0xf7447f41bd80a2 0x5ce0b98af2862b) (w 0x10841fc87a50e79 0x2321f1c13b011a 0x37c2c64315862a 0x1ccc2c6c3ef0842)) (q (w 0x4ee09d808d07c6 0xb221f1c0cd0135 0xfe43ae839d15aa 0x7240b642c9811a) (w 0x18e60a585f5837e 0x224323c7a50da5 0x191a09dc13b0842 0x4ee09d842115e6)))) (q (q (q (w 0x23409d876b0f3d 0x28c0b6413b8592 0x111405f80b900ae 0x2342c6813a8593) (w 0xc6e29f831a8277 0xa640b6458d84c6 0x2b5418a4299853e 0xfe41fe8775073a)) (q (w 0x1a2218ac13b011a 0x14ec0f182650ec6 0x1d4c3dd873f0442 0x192e07582588c8f) (w 0x22457987a1150e 0x1c9c3a982210c8e 0xc543dd870d000a 0xfc2323c13b0daa))) (q (q (w 0xeca0b9c42702e6 0x2b5403e879b0676 0x2341ee839d1026 0x4ec18a87bb0eea) (w 0x1b5432381730572 0xfc6046813b0eea 0xc543dd83ef08e5 0x2343ba81730f42)) (q (w 0x2241d982db0276 0x191c1f8873f073a 0x1ca2046c13b0daa 0x1f1a09dc2b90442) (w 0x135c27d408d811a 0xc56048869282e7 0xfc621f8441156d 0x13da239c39309f9))))) (q (q (q (q (w 0x232323c4cf0392 0x163400446619542 0x10c605184308cd7 0x19ac53b80910ced) (w 0x14a410c466b8012 0xa3c2a6812b0dd2 0x1d7e21880b88ce7 0x17ac1e782f10ce5)) (q (w 0x166c004839d010e 0x23435e872b0e52 0x71c3af46738cd6 0x175430e476b857a) (w 0x1b7412b82670376 0x2ec01286a284cf 0xaf43b581c70862 0xec41f7828f04ce))) (q (q (w 0x1ccc39480e50ce6 0x241ce866b0dba 0x96004813b0cc2 0xaf41a481d100b9) (w 0x10c4144875f016a 0x7464a587d480bb 0x19f2133c94b0f3d 0x80c07b810d041a)) (q (w 0x143c3a0867c8407 0xa3409381e30432 0x99c101826511ba 0x2acc3ea41d183a2) (w 0x5c08686948407 0x3dc4a78708802f 0x49c0a3867c841b 0xc6c12a88dd0fda)))) (q (q (q (w 0x80c00b820d040a 0x24330802503a2 0x78c3b18676802f 0x5c3a8853b04e2) (w 0x17343254017804a 0x1b7439987290e7a 0x943308009002e 0x5e3e380090276)) (q (w 0x26d2012c7cf09ed 0x82428482990a1e 0x78c08687c30f82 0xb342168250821b) (w 0x15844e8839d079e 0x4ee1ce83b3011a 0xc6c12089c90b05 0xecc16d8561021e))) (q (q (w 0x51e046839d00fa 0x1e6a0e8c2cb10ad 0x1f3419d8429028e 0xecc165842f085a) (w 0x1824046839d00fa 0x12c442d41478012 0x194434083ad13ea 0x1f1a101c56113a2)) (q (w 0x2bac48b4147828e 0x204423084c70a1a 0xf3c09582f10dd2 0x27442cd86510bd6) (w 0x10b4395839d0ac2 0x1af40438081085e 0x1ccc09c8a3e840b 0x37c102873d041b)))))) (q (q (q (q (q (w 0xe741d983af07de 0x1ccc21080050e1e 0x8160a3808d0852 0x1af439582030275) (w 0x5c216842f040a 0x83200bc147011a 0x1ccc210841701be 0x5c39e808d0852)) (q (w 0x7aa00bc7c7028e 0x7a4044864101be 0x1b2c4b1814c8277 0xbc417a804b061e) (w 0xe741d583cf0d26 0x13ac0a541478a9e 0x1b2c187881112c6 0x1a4c17882f50096))) (q (q (w 0x245a0a6c215079e 0x223415741eb924e 0x5340a342038b3e 0x153c1ce83ab0276) (w 0x5c04484290842 0xecc0448253011a 0x10b400b839d07fa 0x4ea0a3c3ef011a)) (q (w 0x224369813b8b92 0x108400b839d0766 0x51c1f7808d0852 0x7a432083b2828f) (w 0x5340a383ae829b 0x2342148017073a 0x17241c1845a828f 0x51e0a38008829b)))) (q (q (q (w 0xaba102c5d51001 0x10b4407420d9266 0x23421482cb085e 0x44128869284a7) (w 0x188431d839d05ba 0x10b4217856113a2 0x94604683ad0596 0x7e40bc801d0209)) (q (w 0x51a12ac24b0b06 0x37c102425184a2 0x1ae436486bf040b 0x7a412889e90bce) (w 0x2342b0857b0852 0x1f8a128c39d002e 0x5c002825504de 0x2342b0859b0c0e))) (q (q (w 0x95612881470596 0x2241d685e70d7d 0x1584128822104aa 0x5c0f4808d0af6) (w 0x94c0a34251828e 0x105c09d414784a2 0x10a436484210f9a 0x51c4f486d3011a)) (q (w 0x24128839d002e 0x14dc0ad40098f8e 0xc6a00bca0f0966 0x244086408d8482) (w 0x1438f86ff0cde 0x43600487370572 0x47409584830f45 0x86209dc4a30942))))) (q (q (q (w 0x8143cc41478546 0x160412583f90e96 0x129437f849f0b06 0x43404486cc84a3) (w 0x5425542538012 0x120c17a809d0066 0x9dc54187a30902 0x1b3452c87b30b3e)) (q (w 0x128c250815d094a 0xce38f813b0eca 0x10a43d9854b028d 0x51c0198798828f) (w 0x1ebc0ef82530766 0x1438f813b04a2 0x128c252850d03b6 0x1f1c004839d021a))) (q (q (w 0x11433483188067 0xecc4f4809d002a 0x1d2c4dc86cd0112 0x1c7c1ce80330442) (w 0x127c252810d000a 0x2244f48af10012 0x24086839d0d9a 0x6ec12b40058f8e)) (q (w 0x1af2004c5ab0b0e 0x1a00ac8b901a6 0xce0cb800782f6 0x2ac2022c53112a9) (w 0x173c4aa410d87f2 0x51e284831a8277 0x98c3e187e700b9 0x576269849080bb)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(3,32947139582506186584784942),(4,9445602261633785413792),(6,119860593524869),(7,9664757776),(10,54406274005577586855911476),(11,140754468700356),(17,118761216065669),(18,9445804921418463281204),(20,15089819494550180372486),(22,1121527164602957921),(25,274855635860936928313903366196),(27,15503581329),(33,1035947774888738918),(34,17181909161),(35,864784046919589952),(41,184665178586120209),(42,77078245480485829779751074),(46,58337460013469434954121364),(47,990912327162527892),(51,16040198287),(52,69827377856572),(53,10805051408),(57,936845489248239752),(60,69822476674246443893792855),(70,12148088893),(76,2804215883863232159750),(94,1004423675800354956),(96,1153060608667254963),(97,5192923330552646988809733282431138),(118,436884902009765913),(119,9445877009802451091630),(120,140754602811568),(121,9445872513900345131213),(122,137451705696443),(130,1315075283132653572),(131,1315079681447600132),(134,4686035998007800537120),(141,810742502202318980),(144,3837386660635610390535),(145,15101239489),(146,141304223744096),(148,1108012515215138985),(151,126455515512999),(156,1157564204535513140),(157,136905574064297),(163,99517480640674),(166,9335065933273747808416),(169,15973802159),(171,140750441750688),(172,4685909891720273322016),(173,138005085782212),(174,1108012517094187174),(175,26643054691),(176,563000534983155748),(177,4649056922773817245740),(179,69826370871355),(181,50583374045252),(182,102266259734690),(185,9445881513400602067119),(187,882806694182461588),(192,563000534983155732),(196,633901773896676362166604251298),(197,1139534415682609300),(207,139103388999853),(209,1108016912322150575),(210,1013432525396541492),(214,2804215871770080878596),(216,16980148388),(217,292766964148019217),(220,9335119953376042066052),(222,5131994374424251529034888687714437),(224,869296994543485073),(229,69825498669118),(232,3911115110478942609412),(240,1842004136921817106),(245,122106193817082702546346028),(257,906210496653136089734894305340),(258,123708011643042),(262,4686022469615054454831),(263,311992929939422362203222278210),(264,140204444541154),(276,7231686686777123766325),(279,4612176961917619044372),(286,1144052860663316671),(299,106115557081250),(300,77380587377133458709299360),(304,14295916708),(308,140204712665261),(311,3911101603527679746068),(314,9298023808193998979227),(319,174830805057599),(320,38085074315869460290191404),(321,25389877416323669033009156),(324,106115691282594),(325,1148524020670759074),(329,977380083239649332),(332,12819202210),(333,1148555905367113890),(334,1148555356550946997),(336,140200551743650),(341,1153061709319823535),(356,76472675441733133845823633),(359,7084112741335347060789),(360,77380661420849020724936866),(361,13221773444),(362,13355991172),(363,14161297540),(364,1859716),(366,178125984538628),(379,13154754729),(381,15436726471),(394,12147925016),(397,12617949353),(398,9445881522748464136256),(399,15053020595190753755202),(401,13758644356),(402,9445746397715535364256),(403,13892862084),(405,436884902143983641),(406,14698168452),(407,74357424264358696855126184),(408,119860593524899),(411,53332622811168),(417,140753461944496),(419,1153045214430666912),(429,38387453479846891496267846),(431,9445602264933595545769),(432,139104932823224),(433,9445804942310728138925),(435,5704802357),(444,563003284902903825),(448,8043699247229109936261),(454,1153045214564819104),(468,14631469267),(479,990910679573102740),(483,9445881522748330311893),(484,828759099801927813),(496,9445881505701604638784),(497,10804731924),(502,1126021967399051474),(504,1148541065248735328),(512,1153027619828400290),(536,477901681466855204862901354651),(537,1148553160883421371),(546,139100905914530),(554,1153045214564942037),(561,140204712976574),(564,127005942497455),(567,15839297700),(569,140753462108336),(570,6308945971),(573,140754602934447),(574,981897982156013608),(575,8275485590897981956027835883208736),(579,4058752127206894723113),(580,15101239432),(581,17181909173),(582,1153058410315284705),(586,135255434059942),(590,68726725238869),(595,28039694196755),(596,106115020226720),(598,3910998008641085620268),(600,200118431744044),(609,391859901389250585),(610,21104030009139818081447655068085469228),(614,1648378493358686254),(621,140203236540623),(625,1144045712428351662),(644,103915996954786),(658,262472305979671137239970709570),(680,68723436593188),(685,114362497958021),(686,292766963879641105),(691,123315119627687931564097602),(692,69825297096763),(693,68726725247027),(700,1144052860663316666),(702,13429792686196140769324),(703,105561505751093),(707,9445602261634255175840),(710,12953493673),(713,1153060608667254972),(715,382838957635182617),(721,1157563659545428159),(725,77378373745326615426252960),(726,1144045712428294318),(733,7674624745369370738828),(748,17114652838),(749,1153061709118423233),(750,1787965337157812228),(751,120960776315013),(752,1751958533056086060),(753,1823994134176776196),(754,1842008532686258180),(756,1112492474403037332),(758,7231862348606625349765),(759,563009333223759925),(760,139104597328068),(762,102266461036706),(763,67623992074276),(764,3318049),(765,3350817),(766,17614096554156082120668584884350394414),(767,3219749),(768,3252517),(769,1135026966690889852),(770,14905446628856040955950),(771,3350821),(773,9445602263833815302304),(774,1153027619626959008),(775,1769972931565568044),(776,1787960941393371154),(777,1783483730447679532),(778,1801471740275482642),(779,1819512527466643500),(780,1842030525603495980),(783,1139516821281816738),(784,14352044320389790793794),(785,14499618272979467206722),(786,14794766178158820032578),(787,77380661402821426129911970),(788,1139514621721690274),(789,936857587298738309),(790,140203236540585),(793,1098981675319500964),(795,3350847),(796,6862949995027451101320),(798,3219781),(799,3252549),(801,3318085),(802,77380661402821424854696098),(803,9445881513402145546409),(804,262474119257666047147430658054),(806,3318087),(807,9408947493955041632418),(808,14942340130748496445506),(809,123709823819986),(810,14610298737421724516418),(811,9408947485158948569250),(812,3318097),(813,3318109),(814,32039854998555396720312336),(817,1613986),(818,119688268305299409180672066),(819,572025879535558743),(822,1013416031178473632),(824,11275370536),(826,14228160596),(827,12885983296),(830,16912515196),(835,123709555261636),(836,17046732926),(837,563003285574426644),(839,1081430),(840,15436120166),(841,1081368),(842,15033466976),(844,120960574963860),(845,2150098844208105591415721020260358),(849,12080676916),(855,210472778815035258179799793668),(859,140754468438203),(865,17114833077),(871,8302034753247149031569),(875,1107989974488645798),(877,15053034108739421585474),(879,7859141737249454276770),(881,1148544912331382946),(882,1117012568181407864),(883,127008761233574),(884,127008761233577),(885,106115355779234),(887,1139547609687818408),(889,1148555359436914878),(891,136905573990569),(893,17114800312),(894,68725181653069),(896,140753462108365),(897,16980385973),(899,1153060609204068533),(901,9408852909568585629841),(906,77380587633871627382128813),(912,74357424277872794473447592),(918,1153061708178972848),(924,90713736257556),(928,73751264213560905203613829),(934,1643872141999194156),(939,7674566190327676338309),(941,722988416932649641539545645060),(947,572010485164728400),(948,382843355748802580),(951,16644079736),(953,9445881522749001416894),(955,1148517422661386385),(967,68726724976693),(978,17114833118),(982,9445881521099197178046),(984,1148544911525945506),(986,8302034753247149424800),(990,1139548160517644476),(991,46732801212441),(993,846777897163497605),(994,69827377741886),(995,6308946005),(996,16980582581),(997,69825297276990),(1000,130306355986516),(1001,139104933036216),(1003,314473646127153998484904353836),(1004,977386680309416000),(1005,119305065365528),(1006,119305065463832),(1007,9408979022452780179644),(1008,1116981226327769152),(1009,101709120864280),(1010,69826371108951),(1012,9445881522748867313852),(1015,118761551667348),(1016,136905640345652),(1017,1121515065813467188),(1018,140754468700348),(1020,139104663568468),(1021,139104663273524),(1022,262470492037476332793191841836),(1023,140204712902852),(1025,1139529467276443796),(1026,118761551708308),(1028,1153060607593390268),(1029,140754468577468),(1030,47834460618772),(1031,307041169819187842248950194242),(1032,130857387475110),(1033,139100570427540),(1034,123709823819924),(1035,121509256011858),(1036,1153027620231151792),(1037,46733808001044),(1038,136901815607460),(1039,129755526832261),(1040,9445881489759491399840),(1041,1153060606787821737),(1042,9224471042172615540923),(1043,65289225819766613115871252),(1044,69827377725500),(1045,136901613223960),(1046,16711876792),(1047,15168348324),(1048,45633759518740),(1049,436900847075991577),(1050,274854729019115366590001463342),(1051,21103746043025664075431042373938323519),(1052,9445881522748464136354),(1053,81919321194564),(1054,9003074081733309276242),(1056,76473561164703735578198178),(1057,130300517498940),(1058,103912238432364),(1059,136901345706132),(1060,572010484829143110),(1061,9003029029246576050236),(1062,1139544861311606980),(1063,1013429776952729733),(1064,436895897461628953),(1065,140754200477921),(1066,13355376725),(1068,139100570427525),(1069,69827377856604),(1070,122601385640006),(1071,76472749255711231345950772),(1072,382851601616109593),(1074,140753461969069),(1075,140754200477880),(1076,4612122903329531928601),(1077,1153058410315284693),(1078,563003285440167968),(1079,562985691106377760),(1080,16912310364),(1081,130300517498972),(1082,414377898519330836),(1083,136905037201604),(1084,1153027620231151761),(1085,103912238432348),(1086,572010484829167686),(1087,563017029805252677),(1088,22542136057873),(1089,1144051206965936180),(1090,1062957276078612647),(1091,32947139699609123953328172),(1092,9335178504563673677892),(1093,81919790981188),(1094,1648378493358686257),(1095,414377898519330841),(1096,67623992074260),(1097,4612100396326712680473),(1098,475423382946137693177195593753),(1099,563009333223923732),(1100,828761849185075333),(1102,68725651431484),(1103,563000536661000252),(1104,141303955308668),(1105,77380587498732848476881044),(1106,140202498285778),(1107,9002839869819446468756),(1108,1148553160883396798),(1109,13429792702689284948012),(1110,124259109470341),(1111,869298094524989600),(1112,13355376722),(1113,1126004373065261210),(1114,4612122915425703338009),(1115,572024229798330447),(1116,563003286044188704),(1117,136901613502528),(1118,5839167558),(1119,9445881522749001547966),(1120,1153058410315284673),(1121,136905708183736),(1122,9003029042995236151418),(1123,314470321470415540720478142508),(1125,121501739794500),(1126,238708374114467845),(1127,140204713132220),(1128,1098999269854716114),(1129,1144006670839177256),(1130,16711950520),(1131,1040437078246555688),(1132,572024229798355023),(1133,7674633757517434462344),(1135,9445881521099733999806),(1136,53332421550148),(1137,5839044627),(1138,9445746396616225038496),(1139,69827377872990),(1140,981897982156111924),(1141,141304223498304),(1143,9408965511654300860594),(1144,1139548161054613685),(1145,1126004373065261234),(1146,1148524020201046182),(1147,846777897163235461),(1148,1108012517094375535),(1149,140754468946108),(1150,1148548762367180966),(1153,8301827554674377588872),(1154,8117414159882596286597),(1157,76771438557433324471173196),(1158,16376414413),(1160,1108012517093662791),(1161,9445881518900173586611),(1162,135255904018630),(1163,69827377872958),(1164,77380661402821425928437922),(1165,981897982156210240),(1166,1144034165945630846),(1167,936845490254913669),(1168,140204712902849),(1169,121501739794452),(1170,1148524020469465248),(1171,14905541226988472623148),(1172,16912310332),(1174,8389484636),(1175,68725651243067),(1176,1117007068609519736),(1177,69827176046639),(1179,1098981675319459988),(1180,1153061705292939440),(1182,73752592523266994566766754),(1183,1139542110049312935),(1184,563000535318634528),(1185,68725651284027),(1186,73752592523266994566897812),(1188,382828510462550021),(1190,1153061707843240112),(1192,184724061036560),(1193,9445881489759759958192),(1194,140754200461481),(1195,8523702366),(1196,69825297129531),(1197,141295700901952),(1198,103913848479780),(1199,572024229395554336),(1200,572025876515348512),(1201,1613989),(1203,9003002017000365523125),(1204,1144020420103487504),(1206,9445881522749001441487),(1207,932341890627543180),(1208,17114652870),(1209,1837529677708247086),(1211,14905446628855839596585),(1212,468400752277233669),(1213,571992890025566240),(1214,135255434215599),(1215,119860593524822),(1216,9408947493957323702462),(1217,50583642480708),(1220,14295769269),(1222,131400163344478),(1223,136354073288824),(1224,7674638256168252850309),(1225,113809185407112),(1226,140202833838225),(1228,77380661402821424921804962),(1229,121502545199136),(1231,1098984424299995299),(1232,7674633752568625479820),(1233,562985690770808864),(1234,103912238317660),(1235,936844940499099788),(1236,1153061709118619823),(1237,1315079681783144452),(1238,490934145456111620),(1239,32946623168259260972310589),(1240,792726454291169289),(1241,468430992672694351),(1243,130304812490844),(1244,563017030878896181),(1246,981897982155816976),(1247,1153045214162182304),(1248,15436865735),(1250,9335065929974743072916),(1252,13154680941),(1253,140751448678576),(1254,69520909356178135445545096),(1255,9408979019154983493822),(1256,563017029469773901),(1257,16577495204),(1258,9003002020299101733012),(1259,134155586674861),(1260,2251609936497372893390938420232236),(1261,134156258173092),(1262,1148554810687914168),(1263,136905037242564),(1264,6457112614906776092808),(1265,136903963353236),(1266,101167217918085),(1267,140204712829121),(1269,1098981675319500948),(1270,126455716839591),(1271,140753327890608),(1272,563003285842878496),(1273,1153045214564909216),(1275,9224480056519031406770),(1276,69826371084375),(1277,68725986992195),(1278,53330676228116),(1279,1153061707239112879),(1280,9445746397716004733073),(1282,1108016365720846543),(1284,1153061709118496990),(1285,69825498636355),(1286,139104060448961),(1287,140754468946140),(1288,1153061707440578750),(1289,1067452079008948356),(1290,554003234286264358),(1292,1153061708313141438),(1293,140754602811582),(1294,32038674249289998237212676),(1295,15839436964),(1296,30830486412040401280090116),(1297,436884902143926289),(1298,2576128491667288936085707345477676),(1299,1076417492459208774),(1300,1153058410180960472),(1301,9445746397716005126337),(1302,8302007727800557535380),(1303,9445881507353825247377),(1304,139104597328036),(1305,1153045214564942040),(1306,9003074081739819655349),(1307,468430992672546863),(1308,1153052360450580625),(1309,1153061707239252158),(1310,15101239444),(1311,1153045214564941984),(1312,1153051260939149481),(1313,1153051260939018415),(1314,9445804952206936891567),(1315,134155922342052),(1316,8302025743848535875744),(1317,1153061706366836926),(1318,118761551691974),(1319,1013431976714764496),(1320,123153825849411),(1321,562985691106394148),(1322,923334691372802184),(1324,17114833121),(1325,4685909894469454929945),(1326,140753327743152),(1327,134156258173124),(1328,134156258173141),(1329,122602056712224),(1330,1153051260871901359),(1332,118761014722696),(1333,950367285595668612),(1334,123709555245192),(1335,139103322210492),(1336,17114833116),(1337,140204511707358),(1338,9335178535360133562461),(1339,12148088980),(1340,98967322140813),(1341,67),(1342,1022438075987951764),(1343,981901280825409620),(1344,563017030140862524),(1345,1040435979876712614),(1346,1076486769275961540),(1348,140753326710833),(1349,887308094182588581),(1350,16980582569),(1351,15503769769),(1352,9002970475858109022372),(1353,139104060408001),(1354,12876304794493026664514),(1355,563003285440069692),(1356,119860593524760),(1357,563000534513369133),(1358,1468229559052197894),(1359,15973802153),(1360,69825498636373),(1361,76775497444674020832575662),(1362,16711852216),(1363,130855843766437),(1364,119989023840511190087385094),(1365,14965989458),(1366,9076667380160198467753),(1367,15838257189),(1368,572010485164728352),(1370,436900846270357521),(1371,1008926177124515936),(1372,140754468847821),(1373,262470492037476332790507159556),(1374,139103053660184),(1375,140754468602032),(1377,22541666254855),(1378,130857387704518),(1379,563003285440184340),(1380,13355434071),(1381,292763115857453076),(1382,8781690634855623934039),(1383,4612122914324849532953),(1384,9003074081739215569064),(1387,123616465476733269268643844),(1389,56630687997959),(1390,14905261974123822055442),(1391,572025878461669447),(1392,572025877991931983),(1393,1153027620096901280),(1394,17114833127),(1395,68725584339004),(1396,135252682408099),(1397,1819488887564034066),(1398,15503769775),(1399,1013431426019229760),(1402,1153061709118496958),(1406,626471413061253009550160543838),(1408,14315236392937502236716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa72128c4070dc9 0x117a129c16d0536 0x10ec37242558732 0x53621d814c84cb) (w 0x116a133c4c102d9 0x135437241a5834a 0xa7627085ae851b 0x191215cc4171465)) (q (w 0x3ac00442cb9332 0x94620a82508013 0xc3e25a82e108dd 0x9218cc40711d1) (w 0x97c22285f509ae 0x832012c57b0dba 0xb6c41d420d84f6 0x92c44889b88693))) (q (q (w 0x128e174846e8903 0x743b444a58222 0xa060ca8280803b 0x26e2255c74d0961) (w 0xe2c27f44e1895e 0x2611080088a1f 0x13fa2cdc3d713e5 0xc0c0a745cd896e)) (q (w 0x2aea2f3c12b0dd2 0x1da2f5c2f505e6 0x203c1d8460980c6 0x17d4532461d8766) (w 0x297212fc25f088a 0x12cc12f86b70bea 0x18ee02689cc84bf 0x30e09484450185)))) (q (q (q (w 0x1912320c4450b21 0x163c55e84bb0882 0x15b44d484450b22 0x3742d546458d72) (w 0x192e4c6802c8b57 0x2302330c1a90279 0x19be2a3866b8a5e 0x2b8a2aac5470aa9)) (q (w 0x19bc35f467384d6 0x9a6134828a8cdf 0x15b42d3836f0ee5 0x19bc2e386be8dff) (w 0x1d3606888808cdf 0x19aa029c0d100a5 0xe7449145c78b8e 0x7a437780890cd7))) (q (q (w 0x1d8e26888108ebf 0x14bc4aa875f0cdd 0x13446d466f8b86 0x19bc3e487288ebf) (w 0x12ec15045c78b8e 0x151c2e3466f88c6 0x155611185548b8f 0x11c23b2c1991021)) (q (w 0x6e629b846b0372 0x1dae174811908e1 0x11b43b9c96308d5 0x1e6e29b8a308f03) (w 0x1e023e0c0f701fa 0x12cc29b88fb0a42 0x187c26e89ce8f03 0xb54547426984d2))))) (q (q (q (q (w 0xfbc290883c8c3f 0x14dc25987f511f6 0x28c2b888b28f93 0x76e0ed84688f9b) (w 0x1e023e7c393157d 0xa3c574478184d6 0xb6c49180168fab 0x23d200bc39d101a)) (q (w 0x172c3c047e78442 0x1d8e17c87628f03 0x1afa00bc089002d 0x1e0439480170f02) (w 0x191e25d8646802f 0x13d23f5c2e11099 0x5b448d84d306fe 0x1b8447d86b70ade))) (q (q (w 0xbf43b247ed8966 0x18a426984f509ee 0x67c23582e10fda 0x1b8424c874908ca) (w 0x18e217ec4b30a76 0x13dc27f893f060e 0x23ec314825d037e 0x43c0d8846d0a42)) (q (w 0x1b8425982fd0e22 0x171c3c0874f000a 0x23aa00bc0170a76 0x15ec00b895b1542) (w 0x25f41338592802f 0x9762c885210ae2 0x1654420852112f9 0x134450242fd8a9a)))) (q (q (q (w 0x171e0cc84f6860f 0x20e207ac0f502d9 0x18e6222827309ae 0x171a3b2c4d909e9) (w 0x5f427f41a18342 0x2b4423683050b8f 0x1fb631c87e8860b 0x23ec568818308d9)) (q (w 0x12cc29b85190a36 0xc1443b47f78b86 0x19ae33586ee860b 0x13d447d84d90889) (w 0x2af4182837f0a42 0x12cc33580890d72 0x170c3fb85530dde 0x26a4222466b8a6e))) (q (q (w 0x12cc29b856d0fd2 0x201e31c88fa9003 0x23ec31c8ab10e7d 0xc14399852101a6) (w 0x19ac36e86bd091a 0x1bbc1f787f70aa6 0x12cc29b80170b86 0x2b442e3846c8cd7)) (q (w 0x163c2058521131e 0x171e25985370b26 0x1fde568817d08d9 0x102c4c787650dc9) (w 0x2b442908a0f083e 0x14dc2e38273088a 0x107e33587050966 0x171e2b7840b0b29)))))) (q (q (q (q (q (w 0x5c3b2c9fd0da1 0x1b42407c5c90f3a 0x1cec40788398112 0x5b220fc66b083e) (w 0x19ae290857112fa 0x192e290855f0c95 0x282246c5450919 0x99a407c041019e)) (q (w 0xa6407a42678ae2 0x3ca07ac5950982 0x4040f940f3897e 0x130621f847c897f) (w 0x187241dc1df03e9 0x154a41ec42f085a 0xf404f45538a8e 0x16441338592907f))) (q (q (w 0x210620b8267888a 0x1e720a9c4dd02a5 0xfac1d444dd94b2 0xea60f38825047e) (w 0x1c1a1f5c5b312d9 0x14ec47845b38a7e 0x166e2e7859a8e0f 0x1f3a3b5c53f0ed5)) (q (w 0x15344be47cf8b92 0x3ce29b80f2909b 0x288202ac54b00a9 0xb3404c4857859a) (w 0x94e28482528133 0x962410c5bf1041 0x16c431c42598442 0x218e29b82668c73)))) (q (q (q (w 0x24f2420c5371081 0xb3432448818a82 0x176113805c8c93 0x2002166c2cd0bd5) (w 0xa5c31345eb8b62 0x10c606e84308c4f 0x1912012c5b10049 0x14c418246458b62)) (q (w 0x3d629b80f4860b 0x6f23ebc9570fad 0xd404c41bd8016 0x200611088208133) (w 0x189a02ec0dd00b9 0x9c401246278b7e 0x3d622280f4804b 0x1f4a0dec0db0379))) (q (q (w 0x171424648218a8a 0x27f400b448d8a5e 0x87c18a88129123 0x216434a48919122) (w 0x17142454859843e 0x216620f889110b2 0x22461bf84d909f9 0x21622e2c5c512a9)) (q (w 0x214400b4859951a 0x2164368879d1137 0x99621b82649183 0x15ec3dc883d0f8d) (w 0x1eac221876d073a 0x230422184dd10b2 0x99a26ec8590e76 0x56c2ca483d88f6))))) (q (q (q (q (w 0x1e720adc3ef05b6 0x1d9600b88590eca 0x23ec0b68521033d 0x13d40ce86290d6e) (w 0x1c141c987cf0966 0x1d942e484dd10b2 0x2a6054823e89bb 0x137403e821f1025)) (q (w 0x2a843dc423f883e 0xc3235bc23f0f3a 0x107a3b2c09f0072 0xa7220fc6b70d86) (w 0x116a14ec441054a 0xe1422d46b781be 0x228c08c876e9027 0x22420b873b04e2))) (q (q (w 0x107c26e807d0da2 0x8fe20f85c9047e 0x28a220fc3970ebd 0x2a3411f475f8b86) (w 0x228e331817690b3 0x216426e88390e75 0x230621483cc9073 0x228c41c821d047d)) (q (w 0x8fc38284dd00fa 0x276a11fc83910b2 0x1ea425984650ee6 0x14ec00287270932) (w 0x153c00b82a7045a 0x205c17e44dd847e 0x12cc232811508d6 0x9c449b87c1073a)))) (q (q (q (w 0x56c1d842fd8a76 0x1e5a0adc39d101a 0x1b2a3b9c71b0932 0x1dca40bc6bb0932) (w 0x8fc00282fd1542 0x153c00b82a7045a 0x12cc0ad42fd847e 0x137417e807d03fa)) (q (w 0xa9c116853b0d86 0x56e11f854f002e 0x7f639384990f51 0x5c15387030459) (w 0x56e0ad823f0a9e 0xc1c3f585c71239 0x276c2328ad10306 0x1f5a17ec5370966))) (q (q (w 0x10a44248afd06b2 0x16542af8017073a 0xc1c3f58ab689bb 0x247229dc4650a6e) (w 0x1b0e28c856f060e 0x201e2b685b1100d 0xbf241cc37d1491 0x12cc29b87f70e5a)) (q (w 0xbf617e85b108ca 0xbf40c185191111 0xb6c4ed839d15a2 0x12cc29b846508d6) (w 0x283c28c815c85fb 0xebc31483ef0342 0x119423582db0f92 0x1b0a0d0c4b30a6e))))))) (q (q (q (q (q (q (w 0x16c413888890fd6 0x11ac16d82fd0342 0x14dc3e0839d08ca 0x2aac3ff41a18966) (w 0x29c41f783af05b6 0x141ce81a103fa 0x15bc29d41a1847e 0x60c44484dd0a32)) (q (w 0xfbc4ed847702de 0x119423582db075e 0x6841ce84b30a6e 0x171c2f4853a85fb) (w 0x1f40ad8aa104e2 0x68423582db101a 0x14dc23282fd15a2 0x23043b942fd8966))) (q (q (w 0xe740d0800505fa 0x9c4444423f847e 0x60c56842fd85b6 0x32a0c1c46513b6) (w 0xdbc13b80cd0472 0xdc415782b502da 0x6a40bf819d09c6 0x60c1c987cf09ea)) (q (w 0x172425985370f82 0x1f3a11cc2410b32 0x8e431483931486 0x8fc2e481a10f92) (w 0x1f0400b839d0966 0x118c32382a0802f 0x215437441a18b62 0x68407e862c8473)))) (q (q (q (w 0x8e623282388343 0x2241f78a710da9 0x11ac16d880d075e 0x8fe2598537073a) (w 0x146c44d85eb0da9 0x1fb211fc7c1047e 0x14dc11f87a10b62 0x1fa211fc7c10966)) (q (w 0x8fc39f85b1004a 0x9600b84b30a6e 0x8fe1b3808904dd 0x1b22137c4790795) (w 0x945508799047e 0x945508732847f 0x6fc4204025847e 0x942e487c10f9e))) (q (q (w 0x148417e4025802e 0xe74087879b0362 0x23f200bc025002e 0x3e407e870d099e) (w 0x8fe00682d8804b 0xbf629085130b21 0x1f2c2ce895f106d 0x107401b826689bb)) (q (w 0x77c0fb40378d52 0x2a741ef83ca8a27 0xac21efc64d0ca2 0x12343bd453b924e) (w 0x12cc182448d8f06 0xc16232875f0b86 0x6e42c5802b13c5 0xb94417886b10ee))))) (q (q (q (q (w 0x11943fc848d0b17 0x1fe418245eb8a8a 0xb942f8462d802e 0x5c3c184650ff2) (w 0x6e401589c48c8f 0x1194172882f07a6 0x12cc0c18a6e8c9b 0x1b0e29584688307)) (q (w 0x217a316c62d0c8d 0x1b52323c4210852 0x1cb621084291242 0x161a339c0cd0ce5) (w 0x9a43ef40e781ce 0x6e4015890484d3 0x119420e82e5105e 0x1d7e01583be8373))) (q (q (w 0x1e1a0dcc26b0371 0x12e419847c995ca 0xbf42a6825d060e 0x1f7e2c8856f0b26) (w 0x14e42b68715078d 0xa7c03c8752878f 0x1074431812d0556 0x5c3a186e1045a)) (q (w 0x70203cc0d30a9e 0x1a9413582c30f9a 0xb0a38ac6ed051e 0x1f3613582670386) (w 0x1e400b81b90e29 0x18b404d80d1019a 0x5660ac844c80f3 0xb9c22286c30789)))) (q (q (q (w 0x6e60288093017e 0x1b8420e85390cee 0x5c11686a10e86 0x34406980cd0a9e) (w 0x18b403c809b0b96 0x10844cd83c680f3 0x15b42318a090542 0x16c400b86c50d72)) (q (w 0x1f2c1ac89d8878f 0xf341e887e50746 0x1b0e2148959066e 0x1b0436183c70da9) (w 0x76c0fa43c78d9a 0x24c05f8241088a 0x1a5c349841d00a2 0x2b2c1e380cd01aa))) (q (q (w 0x1b1435c86bf045a 0x5c2a786bb0d7a 0x1f2c2b489d883b7 0xd4413486d50fca) (w 0x112c19b844d07de 0x14e436686b90d82 0xf341d180170d8a 0x19cc10a849284d3)) (q (w 0x1f921e3c4650a9a 0xf1c2da86d511f2 0x7d4080846504d2 0xf4423a82f103ee) (w 0x1aec2a681db0e5a 0x1e631680790d7a 0x1b3a0edc1ab12f5 0x4b4431426981be)))))) (q (q (q (q (q (w 0x16d62348444878f 0x1aa434a841d0371 0x2fa0dcc5390dea 0x215a316c0510126) (w 0x77c23a83cf06ae 0x213c03846738a16 0x60a038c0a5018e 0x5c3bd84170a6e)) (q (w 0x1b3e232882e8d87 0x19cc0fb872d81fe 0x2b0c23b809d007e 0x1e4361871b0e66) (w 0x19ce03c86c30c9a 0x1b1403c864d0d91 0x230a03cc673002e 0x5b2339c54d044a))) (q (q (w 0x31422a419b8336 0x24c0de40c5868e 0x257c13d85fc88ab 0x140c1d187cb03ea) (w 0x23044ac83370a16 0x27f43a145fd8852 0x1f7a361c0170ef6 0x1fb636187df883a)) (q (w 0xad405081a91361 0xde37a80368fef 0x3fc3fb80d3019e 0x283a3ffc12b03f2) (w 0xfbc1ba88230cd6 0x34c2148a5b089a 0x1ffc36e87330e7e 0x23023ffc1a10a9a)))) (q (q (q (w 0x1ca43a387531062 0x6843f682410ffe 0x34c2fe41a18d86 0x1d543bf877b0f92) (w 0x1ce43fb45fd802e 0xe40de86a88d87 0x26c04e8093019e 0x27f42fe841d0d2a)) (q (w 0x140c1d184dc837b 0x34c21483371182 0x1cdc39587330e7e 0x6f623b85b1037a) (w 0x119426ec1111159 0x1e40de81a08bfb 0x131c56488108343 0x10a446085030b3a))) (q (q (w 0x19dc0238454837b 0x26c06886a1083a 0x6843a380170e86 0x29fa023c53700f2) (w 0x202c2c8814d0ade 0x6863ef841701be 0x5c36182410b92 0x5c0d044558256)) (q (w 0x29fc21b8a3e8343 0x116c27688108d87 0xe421082f10296 0x142c04e8475079e) (w 0x7d40fc80ff0297 0x4ac20b81a10482 0x68622a80cd0b92 0x1cbc20785c90189))))) (q (q (q (q (w 0x52a0d0c0170342 0x7e407f809b019a 0x172412e824103ea 0x1d0c207812b0a9a) (w 0x68439486e1002e 0x11e29b804700f2 0x1c602880df00e1 0x52e2e583e304b1)) (q (w 0x52a0d0c5fd0d45 0x153402382210faa 0x9dc479404780f2 0x1ae42fe861e8297) (w 0x1e402380170d8a 0x1e609581bc808f 0x2a0a12cc1dd03e9 0x131c13b84970a52))) (q (q (w 0xf443f287cb05e2 0x182212ec54d079a 0x107432043e3809a 0x2052155c2ab0a72) (w 0x1156023807d081e 0x125e1cd88b10dd1 0x2134293894514f9 0x153429c80c304ce)) (q (w 0x115437a80c3883a 0x2b32276c04700fa 0x17f6290855f131a 0xb4a062c40f0189) (w 0xbbe17782eb0662 0x99a0c1c40f0305 0x33c04f4267825a 0x1d1c01b840f8082)))) (q (q (q (w 0x14e4276864d0e36 0x13b61808a8e806f 0xae606f82b908b6 0x10dc2fe80f314fd) (w 0x5c15c84210876 0x3042da40f38256 0x53436184b91016 0x105c06f80f3045a)) (q (w 0x5c01b877b0dda 0x6f407b83c6806f 0x99a060c41d0d9e 0x10a412e80f381f2) (w 0x306060803684bb 0x12ec0b6829911e5 0x145c23484450b26 0x1e4116825d0a22))) (q (q (w 0x1bb4069844b07de 0xdc21480c10e86 0x29f424b4037802e 0x14e434a82e7078a) (w 0x30600b877b083a 0x103c35480db0371 0x1dec060822d0e36 0x1f400b88eb0b92)) (q (w 0x1652060c037008e 0x574248844509ca 0x215a0aec5230a4e 0x1f941ac81b9806a) (w 0x10a403f808507a2 0x974069809e84bb 0x19da133c47704bb 0x1074350806b0c5a)))))))) (q (q (q (q (q (q (q (w 0x99c388874d088a 0x1e40de80f9025a 0x99c12e874284cf 0x11c23b80170182) (w 0x164429186988183 0x1f429c826b083a 0x123a12ec0c1008e 0xd2c53f836906de)) (q (w 0xbf405c80bf07d2 0x105c0758a0d0316 0x15ec3e8418b84d6 0x34438a4267802e) (w 0x2a4c1f7844b019a 0x62c3bd842904ce 0x1f400b825d0a9a 0x3042e580c1008e))) (q (q (w 0xd641d1865c8183 0xf443a683cd0fca 0x1c3c22683370852 0x4e421480d300f2) (w 0x1cac39b8729006e 0x68439740378182 0x60c3974139802e 0x4e600b81390ff6)) (q (w 0x10742c880f30bf9 0x4e4399864704d6 0x1fec01b82a70b96 0x11dc00b80c10e5e) (w 0x1dea060c673006f 0x3042e2812b037a 0x30601b852f002e 0xdc2a780170bd5)))) (q (q (q (w 0x107407a40c18182 0x6f432580f9025a 0x30606080370852 0x6f207ac0170919) (w 0x3d401b8821042a 0xde01b854f0182 0xad4158827912ed 0x1e842b682aa8183)) (q (w 0xdc09280c50dea 0x3d631c880a818b 0x28241f5843514fe 0x1e1c3bd856d0a92) (w 0x5c09280c50dda 0x109c0dc40c5806e 0x171a092c3cd079e 0x204448e844509ca))) (q (q (w 0xbfc16f87630252 0x30c0ae8803078a 0x1c342a685390256 0x2bb2061c41d15ca) (w 0x200c1e282c905fe 0x49435a839b01b6 0x14e423b809f0e9a 0x34c572841d0e1a)) (q (w 0x1c9c03f80850ea6 0x11c03e80c50186 0x1f32061c03715ca 0x30c2e5828f01ba) (w 0xdc572870d083a 0xdc00b87c90a72 0x110420c88e88187 0x28244d48189087e))))) (q (q (q (q (w 0x15b436e85b108c6 0x1fec01b873f0a92 0xde06180170e5e 0x30e21683a30799) (w 0xdc36284550d91 0x36c16440c5802e 0x181401d83de8253 0x9ec15a813506ee)) (q (w 0x6d42258337089a 0x4a434b80d51446 0x107407985cb0d7e 0x1b3435c86c108ee) (w 0x1aec39684290a72 0x47400b86c500f2 0x11c03e81bd025a 0x1b5406280370d7a))) (q (q (w 0x14e43224047806e 0x152400b80370d8a 0x18644b94037808e 0x3160da8978808f) (w 0x276a06cc5fb01b1 0x141c1e540f38a6e 0x4e620e8a708253 0x286a0aec4351411)) (q (w 0x3e43f34183852e 0x148451a418981f6 0x283c1b087f50dde 0x88c2ab418b8966) (w 0xcc416b41a18a8e 0x6f611089528373 0x5b212ec8650541 0x247c3384267838a)))) (q (q (q (w 0x2a54201426b81b6 0xae601f88cc8557 0x13320acc42902b1 0x1d92164c59d032e) (w 0x9cc08d42fd85e2 0x29f43de8093012a 0xb940d8846b0a42 0x9ce29c84b3083a)) (q (w 0xad217fc5cb1481 0x64082434b9512 0x21403f85e48033 0xd862d8883c86b3) (w 0x1d4c39f809500b9 0xb94186405d8e1a 0x23342f1436f809a 0x9041a5844e86ef))) (q (q (w 0x12cc53888fb07de 0x21221a5c5b10ada 0xf1e1d189f908f2 0xf7e1d1826f13f1) (w 0xaae22583370555 0x16521f4c00d05ad 0x148429c8a7d12ba 0x100e16c846a87d7)) (q (w 0x12cc29c82e5094a 0x3fc1f5427384e6 0x10660728710881f 0x26a22ac3a71149) (w 0xe2c006446380fe 0xbd41e8447986fe 0xe961d283cc85eb 0x12361b4836d0195)))))) (q (q (q (q (q (w 0x16ba143c2871165 0x25434c44978882 0x123c1b1816c894b 0x14842b98575109a) (w 0x16fc26787b10f5a 0x8740a443638522 0x34c1a544bb821e 0xb3e16787368697)) (q (w 0x2832266c0d50ab9 0x134448a45078966 0x155e2ea8a2a8a2f 0xec22c8c0eb08b9) (w 0x173c3cf45b59062 0x10dc20284568b8b 0x26cc1a981288b8f 0x172e0e7816c8253))) (q (q (w 0x1bda0abc5d502ad 0x15844dc45eb8a62 0x146428f88f28bf7 0x147e0718a008a33) (w 0x1cbc2fec0170e61 0x18e621a85da8c5b 0x19064bf801714fd 0x26a22ac40908a9)) (q (w 0x2892009c09f0026 0x184a322c24d048a 0xbf2323c9411286 0x93c25f464b85ca) (w 0xcdc1f9831e897f 0x15844af842914b6 0x1864307862f050a 0x143a2428581a6)))) (q (q (q (w 0x1576067855c8c9b 0x11ba0abc0e502ad 0x7d407f850509c2 0x1dea339c24b03f2) (w 0x124a361c01704e6 0x18b2249c0f901fa 0x173c51446f784e6 0x11c450988768e2b)) (q (w 0x101c198472d8a62 0x3ce25980f28e73 0x149239cc4150e71 0x3dc4174525867e) (w 0x15b4467476581fa 0x1ec607b830e8adb 0xec23dec0831551 0x103447247c98742))) (q (q (w 0x1f362e888668f97 0x1f5607b80fb1521 0x11623efc41108b1 0x12bc42d4459880a) (w 0xffe06183fe8fcb 0x178a32dc65b0112 0x259a3f3c081010e 0x23ba3f6c54107de)) (q (w 0xf541de47f583c6 0x1fee2a089d48fef 0xe161c2838f1239 0x156202ec0d300b9) (w 0xb9429983c30a3a 0x1ee41ea81fb0402 0x5f40c380ee871f 0x17a42ac40ef82ca))))) (q (q (q (q (w 0x1ee439f80950a66 0xe3c44183d50f0e 0xe3e3c387b90e7e 0x29417783851491) (w 0x104404a83bf0172 0x29606680cf0d6a 0x2e61728a6b0ca5 0x1d4c2e885330341)) (q (w 0xbbe12581608343 0x3fc0d0841d0f76 0x1d7a0d0c7b907de 0xb945354385805e) (w 0xe161c2853311a2 0x6863dc81e90342 0x17a62a382230f99 0x6823afc4b508d5))) (q (q (w 0x1a220d0c7b907aa 0x1e1c1c781a10222 0x106c204800c8343 0x5ec0ba82b4871f) (w 0x200e08c86888fff 0x2a2373c4650dcd 0x5b448e81e70aee 0x297c4268307096a)) (q (w 0x7f414484650a9a 0x1a240178111022e 0x69a054c70d0a7a 0x4b426f86b50382) (w 0x1e8448e816d0e9a 0x106c20480a3018e 0x37405f80b50822 0x5b2063c70d0512)))) (q (q (q (w 0x185c051818d022e 0x9c01585e3016a 0x1dd43d9870d0022 0x7740ef809b019a) (w 0xf3c01a81f9049e 0x9cc3dd81f70a16 0x1e5439f809d01fe 0x4843d440358d12)) (q (w 0x88421840c7818e 0x184c2ee80c70e4e 0x91c08b816d031a 0xfbc0518161049e) (w 0x9c06e80bf016a 0x1f403f80850d12 0x1ecc38680a9006a 0x9cc3dd80ff0eea))) (q (q (w 0x1b6c2c140278e7e 0x2b5c3d4403582c2 0xd5c01a884d03be 0x11d453e8257079e) (w 0x7cc1f785050a16 0x44017802b02c2 0x1eec07f87750e1a 0x90439f879504e6)) (q (w 0x1e1c0d08803004e 0xf7448540278d12 0x34c23a83cf06ae 0x1cfc1e980a4806b) (w 0xacc120824b0f42 0x58a052c2af0656 0x4dc0528235032a 0x7f2052c0ff0f66))))))) (q (q (q (q (q (q (w 0x2a6098853d14c2 0x774063c8030e7d 0x1ecc258867b0bc2 0xe5c17e83ce825b) (w 0xcfc2c282ad05ca 0x6d40d586b5025a 0x1e5413987bb014a 0x142c28280270ea6)) (q (w 0x1e1c0d084af0152 0xe424487a0825b 0x6bc3ff813d01a6 0x1e1c07f80a9025a) (w 0x12bc0d080270ea6 0xd62858034825b 0xad4158819102c5 0x58419f80350ffe))) (q (q (w 0x43c39f824b03ba 0x3fc3d9812d0e4e 0x1e543c382730f76 0x184201ac0270ea6) (w 0x6ac1568613094e 0x12d43fd891c825b 0x119405482e5060e 0x4b405281fd0a9a)) (q (w 0x150404a89eb0e4e 0x90412682450e7e 0x15ac2c189b907de 0x1eec3d98505006a) (w 0x9c3a9878704e6 0xd4c1bd40358342 0x31a052c44f0896 0x1eec07f803514a6)))) (q (q (q (w 0x9c3a9878704e6 0xd617983ca804f 0x2fa013c0270da9 0x19ca054c0b704ea) (w 0x22405bc80d05b6 0x4b62988a46818f 0x1ed209bc4090781 0x16f44a641a18822)) (q (w 0xfe437e844e834f 0x77e25e850e8383 0x1cf211ac2eb1459 0x10743fb42758bfa) (w 0x1cf4172858b0a4e 0x151c13a872f0fe2 0x153c13a82930fe6 0x174c298855484eb))) (q (q (w 0x239c210832485d7 0x1439786f70e7a 0x1c3c24c84f5098e 0x216c1f781a485fb) (w 0xe4c17e84af096a 0x1bdc39e873501ca 0xb0a0d2c2eb0e76 0x131c48b8277108a)) (q (w 0x158427f84fd095e 0x6940e986f70e7a 0x6962ea80e50726 0x1002161c2570585) (w 0x70c12b42eb8dba 0x1b7417582fd8c16 0x88c39d80dd0ba2 0x24441e542238e76))))) (q (q (q (q (w 0xe2c4e542eb91ce 0xdee25a8a5e864b 0x113a050c0d10141 0xf0639983ef06ea) (w 0xf0406883970d3d 0xc621e0c6bd0e66 0xc661e0834106fa 0x28221e0c54b0cad)) (q (w 0x12dc52f44318b7e 0x12264e4858888eb 0xec400dc01b03a1 0x37439444a7875e) (w 0x16e02d834c897b 0x168226fc3971471 0xcc47342c98592 0x1f1441482310b02))) (q (q (w 0x16fc27140338ac2 0x129a287c4f909fe 0x22aa253c39d0846 0x15562b081550ad2) (w 0x1a8a2b5c4110bbd 0x1034474458b8126 0x1ff4126827c8ba7 0x168447381970ad2)) (q (w 0x17f632886350ac2 0xfb2305c5d50f95 0x269c2e546118812 0x95a2e5c0511322) (w 0x16405e86db934e 0x2f607086dd0b16 0x174a070c5330fed 0x15d42fa45d3880a)))) (q (q (q (w 0x4a23bac4fd0b4a 0x5fc0cd412986a2 0x9cc3aa417f846e 0x1dac33e419b8ee2) (w 0x1a3a1a8c465046f 0x56e10e867502b6 0x1a52079c0f701e5 0x1a3c34487b58cce)) (q (w 0x1c223e5c4650ed6 0x19ac1d440f381e6 0x1534234862902da 0x67c14c853f03c6) (w 0x1dac0ad419f88ca 0x8dc0adc465033e 0x3ce23287cb01e6 0x123c07c876b05a9))) (q (q (w 0x3e6232854d0922 0x108428f419f899e 0x216c2ce804f07de 0x139427380f3061a) (w 0x19f42358561095e 0x187c16a82d30d12 0x3e4263853f08ca 0x11943b5819f02b6)) (q (w 0x1bb442a849281e7 0x3ce2a680f30de2 0x1ed20adc53f13ad 0x139c1a8830b07a6) (w 0xb54347846b0966 0x1dac17286cf004e 0x1d9407c84c7099e 0x14fc23280f30756)))))) (q (q (q (q (q (w 0x3e6048803081e7 0x67e36280170d8d 0x8de38b80170e31 0x1cbc39d80050e61) (w 0x1e0c00b879086a3 0xd3653c834c8753 0x1ff418f80d90ffd 0x5d415740d98d82)) (q (w 0x245c1ae85a088d3 0x11a4258867b0c42 0x1b341b3824b0ac2 0x92c03483fd07ea) (w 0xd741ee883488d3 0xabc2d0859f0326 0x26e419f857b1252 0x124e12588290ac2))) (q (q (w 0x1676202840d08f9 0x11d629e82e508e9 0x1a2d0c2df14d1 0xd2423840078462) (w 0x3ec1ce853f0416 0x1b7434780fd01ee 0x3f600582410496 0x16f44ca80f10e71)) (q (w 0x34c06786f5001e 0x3f415782b10352 0x1ae4370800b04ee 0x1c2207ec7650dda) (w 0x3f607e82318f82 0x27da30fc0e90e15 0x88455646298a7a 0x140451385ae8cd7)))) (q (q (q (w 0x65c47345018abe 0x103437246c18f8a 0x28c06546e1880a 0x60e2df81828e17) (w 0x1f521f8c43d07e1 0x2542c547b58a82 0x162e29b87ea812b 0x1d7a31cc5730c71)) (q (w 0xf54526475f8a62 0x18461d386108f97 0x62a12fc7c104bd 0x152c1b1418b8a62) (w 0xe161ea838486c7 0x11a003c49f000d 0x14bc18240478942 0x144e03f8512860b))) (q (q (w 0x17f2323c92d0c8d 0x26445e45fd92ae 0xe741d8833b013a 0xd5c0e84099901a) (w 0x22f404c87c70006 0x1b4c044873c8133 0xeb411485ee8f83 0x1b9a114c24b05b6)) (q (w 0xd3418743ad90aa 0x7342e6434d896a 0x180c21b83ec8dcf 0x11ac1a685110a2a) (w 0x20341d882db07de 0xc1c1c9839d0f82 0x3cc11c84650a9a 0xcec04c43ed802e))))) (q (q (q (q (w 0x1b4c3e0880d0762 0x145600b87af073a 0x15dc12b80a7050d 0xf6c0798514814f) (w 0xc1c00b84b50c06 0xa1e23283ed0a9a 0xebc1d8892d0035 0x432488bc8037)) (q (w 0x62b089d103a2 0x362167c49f059d 0x25dc13d81350076 0x7bc35f846900d2) (w 0x2240ee802903da 0x366328831f0886 0x185456e888d02cd 0x143403d80d90e52))) (q (q (w 0x57c342880d0936 0x188c32880010cf2 0xb3c31086250caa 0x6c1f7855714f6) (w 0xbac210842d085e 0x474143856113a2 0xe74079854d075a 0x119423b8393000a)) (q (w 0x6c1f785568003 0x3661ce8421085a 0x7b626882f91589 0x1ada0f7c2e106f5) (w 0x2032143c407086e 0xc03d82eb83a2 0x2bac11982028007 0x1434001861500f7)))) (q (q (q (w 0x188c328815f0d0a 0x260a101c6550c4a 0xfd4573849d135e 0x25c2119c39d062e) (w 0x7b448e800d05aa 0x7b6000802508ca 0x14fc18bc4150699 0xe4c0f682e103de)) (q (w 0x15cc0ae41ed8472 0x31c36a415d8b7a 0x5c3dd85d50ea6 0x40f6815d0e7e) (w 0x1bac2e6423981e6 0x31c3a980a702da 0x941c982390daa 0x119442680170f76))) (q (q (w 0x40f6815d0e7e 0x232c22d400181e6 0x1c42012c2b3019a 0x94053c7490932) (w 0x7240be846f05b6 0xa8425b89ef0352 0x16a435c8277004b 0x152c31c8573086a)) (q (w 0x22f20f6c3930b7a 0x1af40458083059a 0x20344e8807d14ee 0xf6c36a86cd0ac2) (w 0x40f686d305b6 0x20e0028017073a 0xbc4186804b0659 0x1ae41c98083117a))))))))) (q (q (q (q (q (q (q (q (w 0x1b2c00284990d76 0x1ec0f040838002 0x1d2428680c70006 0x194406c815f0d0a) (w 0xf3418f86550c46 0x1ea42b089d115c2 0xe4c1ce87a30ec2 0xe04183db0002)) (q (w 0x188446386451601 0x24a203dc4cb0942 0x57e38f8737011a 0x1ee328807b03d5) (w 0x43c53b834908dd 0x75420f8aa283c3 0x128a0f5c1e10d3e 0x7ac38786710232))) (q (q (w 0x1a425787ff019a 0x57c03d824d0366 0x1424c8017018e 0xe74570856113a2) (w 0x904257806882bf 0xeca0f0c31b03c2 0x78439480890132 0x29ec0af874b0e22)) (q (w 0xca4000839301b2 0x20c00280030932 0xf6c2b089d115c2 0x9bc47341eb873a) (w 0xe7400281eb03db 0xff404c40038006 0x29dc03e83b10766 0x155c3a980c70e7e)))) (q (q (q (w 0xe7420387c70842 0x7f404183db0726 0xc3d98001000a 0x19f4025855a8007) (w 0x1e9c24c872505f6 0xe4c00280170006 0x92001c3290002 0x10d42d4827701fa)) (q (w 0x16f42a586390ae6 0xe4c002839d0006 0xbdc16540038002 0x1dd426a860305c2) (w 0x1b5a012c54b0e12 0x50c09f80838542 0xc3c19282f70bea 0x9421c860305c2))) (q (q (w 0x1c241c985bd0a96 0x4fe21683de804b 0x7ae03e8a770f81 0x7ac30e842f0069) (w 0x110c01287bb027e 0x1dc43d78003073a 0x43d384990e4a 0xf8a012c017000a)) (q (w 0x9340d9403583aa 0xf843738748827f 0x152c16541eb8df2 0x1354187804283fb) (w 0x1cd40fe8865022a 0x16f421e81eb018e 0xe4c36586f90f52 0x10e01280030002))))) (q (q (q (q (w 0x7240be830f08f9 0x12dc43289ef09aa 0x3f451d41eb8726 0x1b643d881890662) (w 0x3f624c81eb03fa 0x31c15a808d0e7d 0x74c35a8753019e 0x9423984df0352)) (q (w 0x31c0a3873e811b 0x243a941478e1a 0x6263868025028e 0x6fc26c83251239) (w 0x12dc0e489ee83d7 0x6240f5808c8473 0x126400187270daa 0x3f2046c0050086))) (q (q (w 0x10c001808d087a 0x49c25d4003800a 0x31c0a3873f037e 0x175439386d50ea6) (w 0x10c24c80030b7a 0x1a7a001c025000a 0x1ec01a824d0366 0x31c39580df02be)) (q (w 0x2b842cc80010726 0x784119856113a2 0xe74012800303da 0x2644064043800a) (w 0x274402187290112 0x15840f082cf0466 0x10e001839d004a 0x1af405b8adb0051)))) (q (q (q (w 0x29ec18f80430d7e 0xb3c11989d115c2 0xc2b0839d03c2 0x31c39a4029804a) (w 0x78401486cb0e92 0x940018001073a 0x1d8406382028053 0x274411987a30d96)) (q (w 0x10e1ce8ae10ac2 0x12408c805101f1 0x6cc34e867105d2 0x31c03d870f049a) (w 0x7b435d871f0e26 0xa405380430932 0x27445708001000a 0xe7400182330ac2))) (q (q (w 0x3641e64001804a 0x15844e88ae10002 0x941c9839d0006 0xe4e8801a8003) (w 0x148414d81990921 0xe0c1b940258a92 0xc7c21682c88053 0x1612021c5670d1a)) (q (w 0x95203dc56307ba 0x43a2408d8b9e 0x268204cc74f0e86 0x9cc3be40a78732) (w 0x2b7a05bc78b002e 0xd4c47340d986ae 0x9cc38b40f986aa 0x10dc22c40fd8e4a)))))) (q (q (q (q (q (w 0x110c2e28852828f 0x8743a0415f8a8e 0x1014329418983c6 0x34435941e1874e) (w 0x57c00087b683d7 0x80c550879e8407 0x2b5c092809e84ab 0x109c211847f073a)) (q (w 0x26c04380810f8e 0x1e7c1ce87710f5e 0x10fc30141258406 0x95c26b847b0686) (w 0x1c2443c81d70306 0x1d4406886b3052e 0x80c3cf812501a6 0x49406987510b7e))) (q (q (w 0x1eea092c2030f3e 0x496369812504aa 0x80e2b9843f0b51 0x1e4a12ac4090d31) (w 0xb263c2826f824a 0x79c2bb83a70c51 0x2134183816d0c06 0x11d423287090a9a)) (q (w 0xb2e164853d03de 0x34c1d7833510d9 0x1cc43168125073a 0x20fc35742cf8e5e) (w 0xebc16780d30e56 0x1cbc1ce83b1010e 0xfcc01942cf8e62 0x10a436040338852)))) (q (q (q (w 0x10442ef80b88653 0xfe416740b987a6 0x34c43642cf8756 0x7240ef88e8866b) (w 0x16dc50d89190406 0xcba1a1c5430dba 0x173c42943498346 0x99e0e7826686ab)) (q (w 0xd5e2e7854710a5 0x386070838504c1 0x149c5358021105d 0x98404a83c284c3) (w 0x4c407083190626 0x1ca4167872f0a66 0x1ccc13a854f0446 0xb9439740e186ae))) (q (q (w 0x1ca413a82cf01c2 0xd5c399854f0446 0x3842f5870e81c3 0x5ae1fc816a81c3) (w 0x38641680e11055 0x1a0c18f84b10939 0x88c00a87288633 0xa4c1ab873304ea)) (q (w 0xd0a00ac0e10a9e 0x1cfc00a84210546 0x34c167870f021a 0x38414987310d7a) (w 0x88c39483570e66 0x1a200ac2750a9e 0xa141f985fd0ffe 0x257c3e2844b066e))))) (q (q (q (q (w 0x158406989610652 0x1c2c240e18852 0xf42003c56110b6 0x1cf4111c42901b2) (w 0xfcc1fd8835006e 0x199c19487c5000e 0x1cac39b842901c2 0x1cfc01b873d08ee)) (q (w 0x17540728346800f 0xb9c1cd83bc84eb 0xbc435183cf07a6 0x1cec000872f0dd2) (w 0x1cbc29e8465002a 0xa1600a873b0002 0x2e2149c0570b75 0x1cec000872f050a))) (q (q (w 0x1cbc2088733002a 0x5439d87330002 0x1e35e8731000e 0x148c1cd885d0b5d) (w 0x16f438088e88173 0x2092142c4cf02ba 0x11d429e816d0536 0x274214dc15308ca)) (q (w 0x109c2d784a70abe 0xe741fc83cb0842 0x1ccc05c829b0e5e 0x133c4b8828505e2) (w 0x153439b86dd09b6 0x1bdc39e8731000e 0x1e00382a308ca 0x1cdc00080e10e65)))) (q (q (q (w 0x1cc400a873b0e56 0xa1637b873d0d7a 0x16f421e823903f9 0x12744d688e08473) (w 0x26c2538087041e 0xfe40e0894106a6 0x1ccc06988b9066a 0x1cf4142873f0472)) (q (w 0x1b7424c86f70e1e 0x1c39a872b0e6e 0xd4400a873b0d7a 0x682107c0150756) (w 0xf4c2b5423981be 0x83c39786a3050b 0x1ccc07086bc8537 0x1cc437b873d0536))) (q (q (w 0x192a070c72b0e6e 0x23c22a88e308f2 0x23e04d80130e5e 0x1a7c03180db0ead) (w 0x1884199837911d2 0x23c22a85f308f2 0x1cbc3958737084e 0x34c04f803913e2)) (q (w 0xa0a047c6f70e7a 0x1a8c04783a505ea 0x1cac39880130136 0x1cfc10780070e6a) (w 0x1ccc35e80d301c2 0x83c39784110027 0x83c39780130ca6 0x149c26e86a28027))))))) (q (q (q (q (q (q (w 0x23e107872f0026 0x4c398839b0799 0x29cc1168348813f 0x1084214873f0546) (w 0x14741538007013e 0x4c398852b0a46 0x23c14d8733002a 0x112419c85808027)) (q (w 0xe5c1b7408f87f6 0x38600984bc813f 0x1a7a107c0110d45 0x23a4029838b017a) (w 0x189c40084550e1e 0x140c46c873f0a96 0xa0c18f83cb069e 0xe9410785e5059a))) (q (q (w 0x1cac39b86dd05ea 0x4c39480070e6a 0xfcc1fd83ef01c2 0x1cf41fc86bd0e5e) (w 0x152c313420f8dee 0x1084214873f045b 0x4c39486dd041e 0x157c43d8924841f)) (q (w 0x16fc32b85db039a 0x1084214873f0a96 0x38400987290dba 0xa0e10786f70e7a) (w 0x4c39486dd0459 0x161401985fc845b 0x1cdc07c8561011e 0x1bdc39e80130e56)))) (q (q (q (w 0x106c05e40338892 0xd4435e80d10d3e 0x80c38788e90932 0x16fc0c18801045a) (w 0xdd4019873f0a96 0x83c141844b0892 0x5439d80070e6a 0x3840098729051e)) (q (w 0x12c1e440338e62 0x4c0ab8728817b 0x1c39a84990e1e 0x116a070c0150e76) (w 0x175421e81830ba6 0x384072839306a2 0xcc39980130e52 0x69439f4015802a))) (q (q (w 0x4c3948007002a 0x1e39880330e66 0x193a009c43d0471 0xcec43f4015950a) (w 0x38637882568067 0x269a0abc1290cb9 0x18406d80cb0156 0x17e204805e8157)) (q (w 0x4920d2c0f3000d 0x224107c0170d16 0xbf42e88586845b 0x91c49742398ba2) (w 0xa6e19e89ac8507 0xed408180331359 0x140c54d858110ea 0xb3e56383f90a16))))) (q (q (q (q (w 0xc5a17ec1cd03bd 0x7a417183930442 0x1b1a171c00b040a 0x19b218bc6c50002) (w 0x2c171800701ca 0x18e4508800c85c7 0x29b219dc5d50522 0x3420283bf003e)) (q (w 0x1a1a1a1c2e707a6 0x27042c8434785f2 0xd0c1a383930baa 0xf4c01183d305ce) (w 0x43c343438726 0x19c38543478f2a 0x27bc27a88790dd6 0x216c2c284af0482))) (q (q (w 0x3421d855707de 0x2c1c985d5050e 0xd1c14780e50ac2 0xb8c19d83430592) (w 0x12bc55740678a0e 0x216c1da887505c7 0x25fc21d855707de 0x1c33a80010112)) (q (w 0xb241a380e50c1a 0xe4c2ea82870a0e 0x1bb400086f08677 0x29fa19dc3170676) (w 0x28441a1c97f0002 0x175419d82910c72 0x22091c0670246 0x46c18740098baa)))) (q (q (q (w 0x81410d85d505fa 0x8d2004c7b10012 0x43be423587a6 0x2409142fd8f16) (w 0x5e40fc400980ce 0x48e127806900cf 0x1c82167c089059d 0xcee0e186eb0a32)) (q (w 0x1a1a8c0dd0951 0xcec1a8436f8b1a 0x14fc4cf828f04c6 0xdbc003821b01e6) (w 0xcee2aa827c8437 0x1e221a8c3ef0d31 0xfec262436f8d86 0x76c30280c086f7))) (q (q (w 0x11427585e68183 0x9a022c465044a 0x277c09684af0bf6 0x2b3c23282110cc6) (w 0x1bb21c1c0f3000e 0x1c56783830eca 0x199c36a438381e6 0x84401684c7070b)) (q (w 0xb2c1c186c708ca 0x8a6114889e8707 0x3cc1c18a8d0609 0x11602285ea8707) (w 0xc143a886670e89 0x8442f48753008a 0x119401684c701e6 0x57c3cf402d8706)))))) (q (q (q (q (q (w 0xe0e00b878882bf 0x1e82182c0f30609 0xeb600387470bf6 0x1c2c006836d0a2d) (w 0xdb62298451080e 0xa641b680df0151 0x29e4015816d075a 0x1d7c25784b701ee)) (q (w 0x15144ef812d0e5a 0x213410885e901e6 0x2a6182815f08ca 0x153c3c484c30fb9) (w 0xb6c1ea83d70ef6 0x2a607980070152 0x1d1c23284e115a1 0x1a52079c0f3000e))) (q (q (w 0x12dc43b846d005e 0x8443d0856101e6 0x17a4182815f08ca 0xb429880a90e2a) (w 0xb40228a9e805b 0x1f42848206805b 0x1160488674805f 0x602054c0490d11)) (q (w 0x3ce1fc824b0452 0x4da096c3830ef5 0xa940654137874e 0x15c129415f80c2) (w 0xfa2108c15f016a 0x6e2114c38906fa 0x5c3a241b9801a 0x2b3c3bc42a58e86)))) (q (q (q (w 0x8e606e8238860b 0x138a115c22b000d 0x34435084df083e 0x98c003436d819a) (w 0xdf62a187cc84c7 0x11f211dc23b0af1 0x10640a3860b137e 0xda43e54147854e)) (q (w 0xe264f382368707 0x169427d855f10e5 0xefe3f68006875b 0xa1e1c4a5000d) (w 0x9cc11b4003873a 0xe2c16f834c8793 0x26240c1845508fa 0xf2439283f90e2e))) (q (q (w 0x110426042df87de 0x86c45a86ba8793 0xe261c487250e32 0x1a7443c80590db5) (w 0x112c22480d106ea 0x189c0c1842108fa 0x115406e86d90b7e 0xb7c1c487170d76)) (q (w 0xb7e393854b0522 0x117422f84390b39 0x438c438987a6 0xe261c983890e2e) (w 0xe221e6c4b70a1d 0xb7c38d85c10832 0x17a439182a70e4e 0x1c5c1e9814685bf))))) (q (q (q (q (w 0x1c8c2ea87190002 0x19ec19d41478bd2 0xfcc31186210c5e 0x1f14194844b066e) (w 0x1a740eb826a8713 0x3f41c4826b81a2 0x1aec38c88d30f8e 0x1664153871f0e26)) (q (w 0xd3c16f81470e36 0x8cc00d438986fe 0x3641fc856113a2 0x8dc43e839d0e4a) (w 0x51c38d83ab0e32 0x15a43fe40d985be 0x1c644698329011e 0x5ec2cc871f0e26))) (q (q (w 0xb7c2b085810b0a 0x1aea1eec1470e36 0x197c4a883df81a2 0x11242b481970c1e) (w 0x10940e588e70896 0x16042c2817b0e3e 0xb7c2b081470e36 0x3e4215844882f7)) (q (w 0x51c38d817b07ba 0x9ac35d417b85be 0x65e0a3871b0716 0x17c0e5c0930ce1) (w 0x1c5c1c4819708fa 0x1a7202fc0dd01b2 0x12bc27c839707be 0x90412b85830386)))) (q (q (q (w 0x257c47384c700be 0xb7c2b086d90856 0xcea02fc1470e36 0x1c6446987c50652) (w 0x19ec16f8599054e 0x17c31186210c5e 0x1c4c0bd83f307f6 0x3f40a3871b0e3e)) (q (w 0x8a422b405f81b2 0x3660f083d30ca6 0x3f612585f71371 0x51e38880d30d75) (w 0x29142d3405f80be 0xf543f7417b89ae 0xb341e741978396 0xec44f880870102))) (q (q (w 0x1c4438f86bb01a6 0xb438e83330bd2 0x1c5c39283f9073a 0x1c62040c719032e) (w 0x92c0c04087841e 0x34c03e809a832f 0x72e35d85e90e22 0xf9423e83650705)) (q (w 0x177c33841e18102 0x9ae1f9844a8453 0x7860f083d50451 0x17a438888330d75) (w 0x78438b83f90842 0x72c4f141e18e4a 0x1c941fc871707de 0x51e2f481468453)))))))) (q (q (q (q (q (q (q (w 0x68c46985730b5d 0x78c017844b053e 0x21c44a8535043e 0x151c35d85e90db2) (w 0x1c5c2998136805f 0xbc38b4087805e 0xbe23e808707aa 0x16dc1bf825d1435)) (q (w 0x112a043c6d909aa 0x51c017808711a6 0x2040e581e10452 0x16dc50d402f8e4a) (w 0x21e15182028103 0x51e3d782730efd 0xad44dc81710bed 0x29fa0b8c2490ffe))) (q (q (w 0x269c22241a3871a 0xa1c53f880b00b2 0x1bb41cc85c9029a 0x1a0e5c41701c6) (w 0x44c00341e184da 0x42608480068227 0x1a104c209000d 0x87c0034207840e)) (q (w 0x82e1058006843f 0x1a114c7c3000d 0x24400342498a7e 0x25e04b80068123) (w 0x1a12ec535000d 0x7fc003426d8a82 0x89e113800683ff 0x1a10ec21d000d)))) (q (q (q (w 0x79400341e383c6 0x96e12d800683cb 0x1a087c10f000d 0x4640034115822a) (w 0x46e0f4811a8233 0x1a0fdc1fb000d 0x9c400342018402 0xcee40e800684e3)) (q (w 0x1a1b2c509000d 0x122c0034383908e 0xf3e47b80068713 0x1a1eec8a7000d) (w 0x24dc00343df9132 0xfa636f800687c7 0x1bba1f6c9e5000d 0x29dc003441983d2))) (q (q (w 0x10ae3bb8006883f 0x1a21cc881000d 0x16cc00344518e06 0x115e0f48a8a88a7) (w 0x1a22cc633000d 0xc5400344698e0e 0x5de0bb8006862b 0x1a129c253000d)) (q (w 0x1dac003431b8636 0x11de3da800688e7 0x1a01bc1e9006d 0x7a453c447b8fea) (w 0x11fe3fd800688fb 0x1a1a6c1e90699 0x7a4130415b82b6 0x6260c4800683d3))))) (q (q (q (q (w 0x1a022c045000d 0x21841d940078422 0x22c00e81f88423 0x95c15b8172803b) (w 0x12cc290887682e7 0xa9c45d426191f6 0x79412d820a856f 0x1c0af836483cb)) (q (w 0x10d4203861e800f 0x96e2de8a2e82bf 0x68a21ac0df0719 0x68e2de8287087a) (w 0x23641fd83f3110d 0x122e2b085850b06 0x246a092c0170249 0x6f2202c40d080a))) (q (q (w 0x22ba0dec1d30b7e 0x46a206c0dd0482 0xcfc2584491830e 0x92c2c289b90937) (w 0x128e4af87fc893b 0xafa252c10f08dd 0xc4a253c5bf0386 0xadc1be44a988f2)) (q (w 0x22fc0bf84f686fb 0x12ee37d87948963 0x5560aa849b0f1d 0x16fc14b80e11031) (w 0x1a9c1ba8ab48937 0x25fa25ec4df09fa 0x13061c88a4b087e 0x79c2ba80e111e5)))) (q (q (q (w 0xa44378849b0dd6 0x1f41a8877883cf 0x34402988b90896 0x126e36387190d4e) (w 0x39c120884302e5 0x16fc37888790982 0x70c3c4849b0522 0x157c29189ff0842)) (q (w 0x240f384d70b4e 0x1e4c2a582910b7e 0x79c0b284d7063a 0x19aa073c7450b7e) (w 0x6f407084d71226 0x16fc148854b01ce 0xdf43c840e18e8a 0x160a070c74501c2))) (q (q (w 0x1b427e40e78a0a 0x7a4402406d88ba 0x7e172804b003e 0x5ce19081ef05f5) (w 0x1d941de85df05ad 0xb5a0dec2e50a7a 0x34441341c38eca 0x1a541858397001e)) (q (w 0x201403e82d50d26 0x10441f787650386 0x12a20f3c2e5037a 0x6f420481e7003e) (w 0x11cc193401f85ca 0x201409b85270372 0x14f43b280950fde 0x1d9c35a401f803e)))))) (q (q (q (q (q (w 0x34435389bd08aa 0x11543b386d4826f 0x4de09b86c71532 0x2a641d3809504a9) (w 0x4de09b844e837b 0x26f40f3c09508fd 0x6f617281bd01a2 0xca409185fd0d35)) (q (w 0x1ad403e856111b2 0xe9c1fd84550d32 0x26f435982f507b6 0x34435686a70d56) (w 0xfbc0de8a7b088e 0x48c2fe848a863b 0x115436a856111b2 0xfcc1d3869900fa))) (q (q (w 0x1b3454c86cb07f6 0x29ec0de831d0da6 0x4dc1f7805f088e 0xdd41cb838b06fe) (w 0x10a422a86d480bf 0xc763638a99089a 0x14c35384290d69 0x1f4226845511a6)) (q (w 0xc741f783a70d32 0xdfc1cb813700be 0x11aa029c3750716 0x11e411f882f0922) (w 0xe2c172853d00a6 0xb5c1df405386fe 0xfbc02981e708f2 0xdd41728765026e)))) (q (q (q (w 0x9cc1bf838b072e 0xac08d809480a7 0x17e22783ef0d32 0x1a640de802b0235) (w 0x147402f885b07de 0x12cc27382cb091e 0x297c23a8027095e 0x14c23286cf12e2)) (q (w 0xdd4172853d0756 0xc041bf838b072e 0x13b400f4053803e 0x16ac3a2405f80a6) (w 0xdb435f41378852 0x4dc22680cd058e 0x13cc2cc837f06ea 0x9042b089b909de))) (q (q (w 0x17f209bc4af00d2 0x1d120dec4bd15c2 0x142c0de84290442 0x1f409b87e303ee) (w 0xfbc1fd83f30d32 0x1d9442d80691372 0x3fc53d805f0262 0x12bc2b08053021e)) (q (w 0x4de27784e709e6 0x1f4355812306f5 0xfbc2268a7d01a2 0x6f63b384290cce) (w 0x1a9c0688a630c21 0x6f62908551037a 0xdec53e807d0245 0x1b2c3b386670812))))) (q (q (q (q (w 0x8fc2a881bd0d8e 0xdd429e813708d6 0xb941bf838b072e 0x43c07f8a7b00be) (w 0x115448d413780a6 0x1f41a841bd8442 0x92c33981e782c2 0xdfc1c581bd058f)) (q (w 0x14c08780ff05ca 0x6f61d58137004e 0x7e2163c2e5058d 0x229448d41e783ce) (w 0x16fc14b835e8597 0x246c20482ca8603 0xb1c0f382410602 0x43c07f837f0716))) (q (q (w 0xeac09b802700a6 0xa842d34137837a 0x17436a41bd8eca 0xf0c1f7885b089e) (w 0xb2e210861080bb 0x1134110836d0fc5 0x1a6403e82cb0ce6 0x5440de805d0812)) (q (w 0x12bc27984e709de 0x20bc2378521047e 0xe2c1ba813713a6 0xbdc098830906fe) (w 0x7c02f82e500a6 0x17e0f586d280bb 0x103c235413784e6 0x14f425981b1094a)))) (q (q (q (w 0x11543dd41bd85ca 0x6f43c986030852 0xdd4227844d07de 0x4dc029837f0716) (w 0x6e2029c39700ba 0x2f434a405d874e 0x6e6339874703a6 0x1d1a0dec07d04a9)) (q (w 0x6f433981b90442 0xdbc3cf8ab705ca 0xe2c1bf805d00a6 0x5420dcc01f07a6) (w 0x43c25284f3043a 0x7c18482e50372 0x1040de809c82a3 0x1aa455b86c90e36))) (q (q (w 0xdfc02e8053072e 0x54400f83d30716 0x1a64049869480a7 0xf4c0dcc40902a3) (w 0xa742eb41bd803e 0x89c2fa816d1122 0x1d9404a817703ca 0xf4c1b783d50a7a)) (q (w 0xb944e982f7003e 0x2adc087882f0a42 0x7c1e9810f061e 0x24c1934177837a) (w 0x16fc27e41e58eca 0x13542f7874703a6 0x1a641f7885b0f42 0x11bc55b84af03ca))))))) (q (q (q (q (w 0x1e7c02982e5061e 0xf4c0bb81bd06de 0x52c0b641e5803e 0x4443b283268297) (w 0x16fc19241eb83ca 0x19ac287425583a6 0x14a4163874703a6 0x24340f784b50a36)) (q (w 0x79407f81eb156e 0x14c29e81bd02ee 0x7c1e9836f0f3e 0x149c26e81c282ef) (w 0x22c4186417782ee 0x14c172839b03d2 0x7c1e981770f12 0x1e842df83e0837b))) (q (q (w 0xc341f7836910b6 0x46c01580210d32 0xb943b284af096e 0x3fc163874700a6) (w 0xdbc3cf81bd02ee 0x8620f2c01f07a6 0x13d408e81e98576 0xbc41b5848509f2)) (q (w 0x207c0108289061a 0x1184294851b0eca 0x47629e82e508d6 0x1e8408f84ad122d) (w 0x2a9c26384d50906 0x154408e811b02de 0x297c23087970ee6 0xb9429e81e508d6)))) (q (q (w 0x1d1c38d879900a6 0x6f40bb80ff058e 0x7c1e9836f0f3e 0xb9420d834c823f) (w 0xf320b7c17700a6 0x24c08d8165039a 0x1d1c02984090d32 0x1e7c0de8177058e)) (w 0x3fc0b78ab706de 0x59608f801f07a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(1,37783433282891796420665422),(2,66527433515093),(3,631416521395998292612352188468),(4,15101075577),(6,119860593524869),(7,9664757776),(9,140202833780944),(10,5172623584951708923339307105001634),(11,16979255381),(12,1315075283132653589),(13,37782326469237425478156364),(14,46733271146501),(15,1769685),(17,118761216065669),(18,77078282337941328869294242),(19,139649050722388),(20,8781663611061588770958),(22,2040039),(23,1135044006570106920),(25,68727664648261),(26,936862533289246865),(27,139103723774005),(33,1010197459362812227416389943362),(34,116558232453172),(35,4095636594410358423596),(41,1745105),(42,9408965508355497230498),(45,8707854109071898083461),(46,117112150016204),(47,1134986279256858657),(51,490925348289355796),(52,69827377856572),(53,10805051408),(54,633897239502416522232036728969),(56,1013395138041413765),(57,936845489248239752),(60,1040424431178752087),(61,68725852823612),(64,140204444344510),(65,77078097640791171919036578),(67,140754603131099),(70,9187491979584290947217),(71,563017030140936269),(72,10000310324),(74,14295408692),(75,117107988668468),(76,1117016416874659904),(79,117111277297809),(80,436862909092601864),(82,12396648917279309037584),(83,8301823051074750234764),(84,139647708635262),(85,8191291221915823628433),(91,16980426854),(92,77078097870489597529219142),(94,101166882300037),(96,122106193731489567057715232),(97,8523571287),(98,3837215523848763613189),(99,4612077878328575827993),(108,8302034753247149047968),(112,17113464896),(115,68726724984883),(118,436884902009765913),(119,1153061158020030629),(120,140754602811568),(121,563003285440045109),(122,1153061709319610530),(124,69827377635407),(126,563009331411722276),(130,1315075283132653572),(131,1315079681447600132),(132,95119098552372),(134,4686035998007800537120),(135,11342749748),(137,95118829854772),(138,11611185204),(140,11074052148),(141,774711505958502453),(142,4787176091790310233341337887637607),(143,7859245311240964931637),(144,3837386660635610390535),(145,572025875709927444),(146,8322211925),(148,468430991934496847),(150,139103255036000),(151,126455515512999),(155,959345893789409313),(156,17114833109),(157,136905574064297),(159,562985690569318417),(163,8322375764),(165,75564800503422440938160191),(166,1139534415548506272),(168,1008927277105954912),(169,17114652847),(170,1639378990081204277),(171,2150192940648409084903259525103632),(172,572010484829118496),(173,15168020532),(174,140203236532443),(175,140202833830033),(176,563000534983155748),(177,4649056922773817245740),(178,8486461631344853909557),(179,69826370871355),(181,563003285574426692),(182,102266259734690),(183,117111746461749),(184,562985691106353184),(185,16376242375),(187,14295572576),(189,77380661420849021664755887),(191,105016045478050),(192,563000534983155732),(193,17114456257),(196,1098971227744149556),(197,1153060609539670184),(203,563000535318700052),(205,8322187331),(207,16980279320),(208,1013431976244936864),(209,77077322990143263223316564),(210,1892404),(211,1148544913673683120),(214,2804215871770080878596),(216,16980148388),(217,292766964148019217),(220,1008926727350141024),(222,117112149114933),(224,563003285440143392),(225,14295916676),(229,1139534415011127380),(232,3911115110478942609412),(237,571992889958408224),(239,140751247114413),(240,12684992564),(241,1466420),(243,7859258800045520494628),(244,77682560577623383208239270),(246,38388006931717495716503634),(253,103916265316404),(254,1153061707238965410),(255,134702859493428),(256,103914923008052),(257,1153061708849963198),(258,123708011643042),(259,9002857885867223187508),(260,9002839868169239298100),(261,9002857882567748780084),(262,572024227247915055),(263,53332153114644),(264,3136252766444759228436),(269,1581108),(270,12416524340),(271,16711622708),(273,572025878663061583),(275,106115288604724),(276,846777896357896244),(277,136901614182452),(278,436896998315434009),(279,4612176961917619044372),(280,1335420),(281,68725584355413),(282,123709353992340),(283,139102449369128),(284,136902151176354),(285,1144052860663316669),(286,1144052860663316671),(287,124809201172684),(292,2007092),(296,1117016417478754424),(297,1148513574035144756),(298,140201491439785),(299,106115557081250),(300,32989308690452),(301,1148541614534819985),(302,16712114228),(303,140754468593833),(304,1153060609539473596),(305,12953559092),(306,1117016417612955768),(307,102266460979345),(308,1013431976714739857),(309,563003286044237856),(310,16443416628),(311,16912449621),(312,16980090932),(313,2072789),(314,123709823819969),(319,174830805057599),(320,38085074315869460290175015),(321,68725651234869),(322,15101239429),(323,140752589643984),(324,106115691282594),(325,1148524020670759074),(326,9408956501705730130040),(329,936843840987472014),(332,12819202210),(333,59928014585860),(334,1148555360443424943),(336,140200551743650),(338,139102449565760),(341,2515281263461055152098503842873376),(347,136902151184470),(348,238713322386694149),(353,77378373754329416970027168),(355,7859258800045856038948),(356,16913170556),(358,262474421489161483201370275844),(359,4612122914324044128281),(360,77380661420849020724936866),(361,13221773444),(362,13355991172),(363,14161297540),(364,1859716),(366,178125984538628),(367,106114147401768),(369,7315431461),(373,262470492369558265114887618564),(375,563000535318700068),(378,56631157776391),(379,13154754729),(381,15436726471),(382,1035951623581409382),(383,1139540462057037993),(386,64077680562490220864774169),(387,135255434215631),(391,1679524),(394,9999646744),(395,123709286195224),(396,1010196854899825853960200667180),(397,12617850932),(399,15053020595190753755202),(401,13758644356),(402,17181548720),(403,13892862084),(404,572025878663061551),(405,436884902143983641),(406,14698168452),(407,74357424264358696855126184),(408,119860593524899),(410,4612122914325856264217),(411,53332622811168),(413,136901815468084),(417,8302016734450123636857),(419,1144038014638342265),(420,74357756485899307659444392),(421,1148556999710482457),(426,16712122593),(427,2040033),(428,15089733919008555704326),(429,38387453479846891496267846),(432,9408979022452914618530),(433,140203236270242),(434,103915527094324),(435,5704802357),(439,16980377696),(443,1002751381052680664796064972806),(444,563003284902903825),(445,2576175538225075449395465035399212),(448,8043699247229109936261),(449,136900204724276),(450,9371508999877523333144),(452,17181909044),(454,1153045214564819104),(455,121510330744965),(466,6308945939),(468,139104865648760),(470,5192928282312582728862953171296348),(479,959382182504931380),(480,1148539963723579554),(483,4685945929314459148375),(484,1148540514217558056),(487,846777894210412596),(494,9002839868169843277876),(495,828760197904244788),(497,1098981674178478132),(500,7859141735599918301236),(501,626468994877572400713564594212),(502,101167016222772),(504,140202699489376),(511,105181232211864157782966348),(512,1153027619828400290),(513,134156257886340),(514,8302030245798761463872),(518,106115221553213),(524,1139547609687719989),(527,11342610484),(533,1148515222631358516),(536,1148555359436914881),(537,1148553160883421371),(538,140752589668557),(540,8117526774614909534260),(546,139100905914530),(552,16980385844),(553,140754468642868),(554,17114554581),(555,887303695867617333),(556,1098981674514153524),(561,29139205824531),(564,139104999972916),(567,15839297700),(569,15167692852),(570,15503892653),(571,117110337724468),(572,14631444613),(573,9408965511654300860468),(574,92370050850869),(576,563009331411722260),(579,4058752127206894723113),(580,882795695307456572),(582,932354537024651418),(585,38388006918186353922916405),(586,135255434059942),(587,9408965512754617770174),(590,13429792702688546693164),(593,172883715272948064964789656042571206852640),(595,9408708776786176442543),(597,4021867631414518071340),(598,3910998008641085620268),(600,633902378470275651021328326818),(605,136901546721366),(607,562979093835259945),(614,436884902009708561),(621,140203236540623),(625,1144045712428351662),(640,631423777164660360175984369734),(643,16980385985),(649,29139474259987),(655,1153045214564941969),(658,269902968640626434002379194434),(669,122106193731489567527501856),(680,68723436593188),(681,140754200461528),(686,292766963879583761),(694,17114833084),(700,1144052860663316666),(702,13429792686196140769324),(703,105561505751093),(709,16980394189),(713,1153060608667254972),(715,382838957635182617),(717,136904298971296),(720,118761551667336),(721,1157563659545428159),(726,1144045712428294318),(730,414377898989232148),(739,8302021240249244057760),(741,62871005538427247334113413),(748,17114652838),(750,1787965337157812228),(752,1751958533056086060),(753,1823994134176776196),(754,1842008532686258180),(756,2040001),(758,7231862348606625349765),(759,563009333223759925),(760,139104597328068),(764,3318049),(767,3219749),(768,3252517),(769,1135026966690889852),(770,14905446628856040955950),(771,3350821),(772,7674777876553801015432),(775,1769972931565568044),(777,1783483730447679532),(779,1819512527466643500),(780,1842030525603495980),(789,936857587298738309),(795,3350847),(797,69520909356178136049647761),(798,3219781),(799,3252549),(800,1139530566720929996),(801,3318085),(803,14610384306913283522592),(806,864757655888633920),(811,9408947485158948569250),(812,3318097),(813,8214690355266556165292223898001429),(814,32039854998555396720312336),(816,797194311400980488),(818,119688268305299409180672066),(819,572025879535558743),(823,1148557009107083426),(826,14228160596),(827,12885983296),(830,16912515196),(836,17046732926),(839,1081430),(840,15436120166),(841,1081368),(842,15033466976),(844,120960574963860),(845,2150098844208105591415721020260358),(864,69827377741871),(871,15503892644),(880,9150598491986426708088),(881,1148544912331382946),(882,1117012568181407864),(885,106115355779234),(889,1148555359436914878),(894,68725181653069),(895,9445881522749001294014),(896,140753462108365),(901,999903583431557262),(924,123709890871459),(934,53329065615377),(941,722988416932649641539545645060),(945,15503843494),(946,1745059),(948,382843355748802580),(951,16644079736),(953,8486511172590022500448),(960,2072769),(967,68726724976693),(973,16980394148),(978,17114833118),(982,9445881521099197178046),(990,14647097636781151133702),(991,46732801212441),(994,69827377741886),(995,6308946005),(996,50583239294995),(999,16980385968),(1000,130306355986516),(1001,139104933036216),(1003,38387896237737305700835372),(1004,977386680309416000),(1005,119305065365528),(1007,9445746397715736731808),(1008,1116981226327769152),(1010,130300651741276),(1011,14942245541958624911366),(1012,9445881522748867313852),(1020,139104663568468),(1027,17114833058),(1028,1153060607593390268),(1030,47834460618772),(1031,292756517445337105),(1033,77379554490089513927573649),(1034,123709823819924),(1035,1035920281392979992),(1037,46733808001044),(1039,129755526832261),(1044,69827377725500),(1047,15168348324),(1050,274854729019115366590001463342),(1052,1013430876934627488),(1053,32988905766931),(1055,22542136057863),(1056,1153060607928680610),(1060,572010484829143110),(1061,9003029029246576050236),(1064,436895897461628953),(1069,69827377856604),(1074,140753461969069),(1075,140754200477880),(1076,4612122903329531928601),(1078,563003285440167968),(1079,562985691106377760),(1080,16912310364),(1083,136905037201604),(1090,1062957276078612647),(1091,32947139699609123953328172),(1093,81919790981188),(1095,414377898519330841),(1096,140751381332143),(1097,4612100396326712680473),(1099,563009333223923732),(1102,68725651431484),(1103,563000536661000252),(1104,141303955308668),(1108,1148553160883396798),(1110,124259109470341),(1115,572024229798330447),(1116,563003286044188704),(1122,9003029042995236151418),(1130,16711950520),(1131,1040437078246555688),(1132,572024229798355023),(1135,9445881521099733999806),(1153,8301827554674377588872),(1158,16376414413),(1161,9445881518900173586611),(1163,69827377872958),(1165,981897982156210240),(1167,936845490254913669),(1171,14905541226988472623148),(1174,8389484636),(1176,1117007068609519736),(1177,69827176046639),(1180,1153061705292939440),(1185,68725651284027),(1188,382828510462550021),(1195,8523702366),(1199,572024229395554336),(1200,572025876515348512),(1201,1613989),(1204,1144020420103487504),(1207,932341890627543180),(1208,17114652870),(1211,14905446628855839596585),(1215,119860593524822),(1216,9408947493957323702462),(1223,136354073288824),(1224,7674638256168252850309),(1225,113809185407112),(1226,140202833838225),(1233,562985690770808864),(1234,103912238317660),(1235,936844940499099788),(1237,1315079681783144452),(1243,130304812490844),(1244,563017030878896181),(1247,1153045214162182304),(1248,15436865735),(1253,140751448678576),(1256,563017029469773901),(1257,16577495204),(1262,1148554810687914168),(1264,6457112614906776092808),(1270,126455716839591),(1277,68725986992195),(1278,53330676228116),(1285,69825498636355),(1287,140754468946140),(1288,1153061707440578750),(1290,554003234286264358),(1292,1153061708313141438),(1294,32038674249289998237212676),(1295,15839436964),(1297,436884902143926289),(1298,2576128491667288936085707345477676),(1307,468430992672546863),(1310,15101239444),(1311,1153045214564941984),(1319,1013431976714764496),(1320,123153825849411),(1322,923334691372802184),(1324,17114833121),(1325,4685909894469454929945),(1327,134156258173124),(1338,9335178535360133562461),(1341,67),(1342,1022438075987951764),(1344,563017030140862524),(1346,1076486769275961540),(1355,563003285440069692),(1356,119860593524760),(1360,69825498636373),(1362,16711852216),(1363,130855843766437),(1367,15838257189),(1368,572010485164728352),(1371,1008926177124515936),(1372,140754468847821),(1375,140754468602032),(1377,22541666254855),(1379,563003285440184340),(1383,4612122914324849532953),(1392,572025877991931983),(1394,17114833127),(1396,135252682408099),(1399,1013431426019229760),(1402,1153061709118496958),(1406,626471413061253009550160543838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9c42d84310f41 0xac34c83ef07ca 0x297c23a84af0236 0x47c0b78ab702ca) (w 0x14f407f82c70e8e 0x5dc1b7879f05ca 0x47e0de801f07a6 0x7c1e981bd0371)) (q (w 0x216c1f7815082cb 0xb9423784af037a 0x7c1e9836f0f3e 0xa8424b4151823e) (w 0x2adc0a887a109aa 0x11bc29084b702ca 0x47c4e9830f105e 0x7c1e982e50eca))) (q (q (w 0x10cc032816c823f 0x19626a844106e6 0x14842b9890d156d 0x3fc33084f882a3) (w 0x16bc1f8830f096a 0x59426b825282cb 0xe4181806502a2 0x7c1e9871b0a7a)) (q (w 0x2312032c7650542 0x2e42d784390a42 0xbec4e084d50a02 0x1dcc032830d05e2) (w 0x1d940d282a10f2e 0x1e2402982e50a7a 0xf4c0bb836f0f3e 0x11ba032c11f003e)))) (q (q (q (w 0x19205cc4b7022a 0xb9408f80b90a96 0x1a6408c82d680cb 0xfbc120809507c6) (w 0x14f4257885b0b06 0x1e841b7879f0ac2 0x1d9400f83d300ca 0x46434a4065823e)) (q (w 0xb9408f806508de 0x16ba032c01f07a6 0xf2415082d109ca 0x146c4c041158e4e) (w 0x92c07f8488823f 0xedc1f782e5058e 0x59600f82730da6 0x15842c282210819))) (q (q (w 0x18ec02f416f83a6 0x10a403c844b019a 0x1e60e9816f0f26 0x1e411080bd0d11) (w 0x74c172806500a6 0x1624120893880f3 0x180a05ec5bf03a6 0x3c425780bd0812)) (q (w 0x1e42df825509fe 0x1e60e983ef00a6 0x14c03c84b305fd 0x6fc2d6830c80f3) (w 0x175c27f84f5028a 0x22140a18218817b 0x135420d823e81e3 0xa8420480f109f2))))) (q (q (q (q (w 0x11bc28d8529017a 0x14f43b2846b14be 0xb9417b805307a6 0x7c1ea8079083a) (w 0x157c2c0867c817b 0x180c163891a81e3 0x3fc3b283270812 0x2f425a8111076e)) (q (w 0x1e600f841d00f2 0x5163c98a5b0ea1 0xc3405680b10919 0xc616c804b0062) (w 0xa640188409047d 0x12d403c882f0776 0xb943b282f7017a 0x152018c053003e))) (q (q (w 0x102411f84d50882 0x1822056c52100f3 0x1ac35a89690152 0x1d4c204874d047e) (w 0x216c2f780ad0e4e 0xe0416c406b87de 0x33402f81d70812 0x10a452d844b0ea2)) (q (w 0x1e43dd405f87de 0x1484035879300be 0x169c26a8a9880bf 0x1b5414b85bf0812) (w 0x594369885b0d7e 0x148425784b700be 0xc3c0d8882f08de 0x14c172876513a6)))) (q (q (q (w 0x17e01883ef00ca 0x1ae26384d50709 0xf0408e87e50da9 0xbe41b488170d96) (w 0x2a9c08d8021061a 0x106c2048a9900d6 0x1b1c0b286d30d7e 0x19402982e50eca)) (q (w 0x1ae02f803107de 0x27b42eb828903d1 0x13e427a851b0a52 0x4dc225407988d6) (w 0x216c3c984291326 0xbe41b58079095e 0xc3423e853d0eca 0x14c172811b0042))) (q (q (w 0x9c1f783d50062 0xf4c03283ab00be 0x17c08d838f003e 0x1d3435940798062) (w 0x13c403985810e4a 0x47c2af846b095e 0xdac1b481fd0b5e 0xa842a58409001a)) (q (w 0x84186817300f2 0xb9429e87650236 0x11f41f7806500a6 0xc6035803100be) (w 0xc425b881f0805 0xc620e82e50a7a 0x674263814b0b3d 0x11ac27f84f50a42)))))) (q (q (q (q (q (w 0x216c2c284af0482 0x1b4a02fc3ef0ac2 0x17e1f7805f028a 0x1eec23789b707c5) (w 0x2e41f7805f004e 0x86c0f182730bae 0xf5429e87650756 0xeec032805307a6)) (q (w 0x17e1728031003e 0x14f423d847301e1 0xc400f83b707de 0x1ae257805f0272) (w 0x112c21080b3000d 0x133436986b301a6 0xf8c12080af0b12 0x1ac2908467022a))) (q (q (w 0x1d9405c854b0b32 0x17c09c83bb083e 0x7c03283ef0062 0x12d4257853d05ca) (w 0x904233820a800f 0x1c3a8858900d6 0xeec10d81e3095e 0xfbc018805f0272)) (q (w 0x8fa003c53d003e 0x94c20d8409053a 0x14f4003846b0a42 0x152c3b282e50172) (w 0x47a003c05f0062 0xc617d89c109aa 0xe434980a1001d 0x1d9416a830d013e)))) (q (q (q (w 0x46c032807d00a6 0x14f4172846b096e 0xb6202fc82f0056 0x186202fc05f0126) (w 0x93c18f837b090e 0x1a424c83f307f6 0x1e2c38c878f10b6 0x29ec424878d0f26)) (q (w 0x27041b58055004e 0xc1c010830d05e2 0x12bc25984b7069e 0xe6c02e81c30222) (w 0x11ac486851d0a46 0x17c53e8699105e 0xb9429e87650756 0x9e003806500a6))) (q (q (w 0x29f434c847305ad 0x9c17280070eca 0x82a003c027012a 0x14f43b78097134a) (w 0xefc23784af0a52 0xb9400f83d5000e 0x1dba013c82f0a4e 0x1c013811907aa)) (q (w 0x8042ca4027803e 0x149c20e853d0d32 0x12cc0d8846b0a42 0xb9429e80270f6e) (w 0x9e00f83d5000e 0xa32029c4af0bdd 0x16fc32b85a707ca 0x75c49840558516))))) (q (q (q (q (w 0x112c1ba80d10d62 0x1543dc84290892 0x148425b80530e9e 0x274c187882f08de) (w 0xeac3ed82e50eca 0xfbc3c883d30f3a 0xf54003841d0f6e 0x46a029c027003e)) (q (w 0x1ac401a81d70702 0x1b944c780cd01a2 0x1d435840359562 0x112c1b880cd01a2) (w 0xd40be8aa7030a 0x102420d898f0dca 0xd61f787b90852 0x102420d81830dc9))) (q (q (w 0x1e741d587db006a 0x1c013879107a6 0xd6029801f07aa 0x3fc01a82ef0fb1) (w 0xfbc20e87b700a6 0x7c1ea80070756 0x243402e4035804e 0xb9429e869914fa)) (q (w 0x149c4254053806a 0x14f40f981e70a0a 0x9c125802705ca 0x7c00383ab0fb2) (w 0x12cc1f5846a80ab 0xb9429e80550f6e 0x9c00f83d5000e 0x1dba013c0ff006a)))) (q (q (q (w 0x15600f83d5000e 0x270432b88490f71 0xdfc183830d05e2 0x29f4029851d0736) (w 0xac08b80210d32 0xb943b2802700aa 0x1c3c883d30f3a 0x9e01a801f07aa)) (q (w 0x20bc53e80930edd 0xf5401a82e5004e 0x205200fc007003e 0x20fc1ac4027812a) (w 0xe4c0d0402b8136 0x16f4508403581be 0x10c31b827c80a7 0x156089820a8087))) (q (q (w 0x17e215805112dd 0xfcc0ba89610945 0x34c10682b507f6 0x158412588291372) (w 0x1ce2e1818a80d7 0x2fa03ac24304b1 0x116a03cc0510122 0x1f1c38c40938b92)) (q (w 0x223a04bc01f0e2e 0x84204fc089045e 0x11ac23682db01fe 0x63c50a40a18112) (w 0x258c23640a99266 0x1bf419a86ba815b 0x1c6c1fc839d0036 0x7c38b81250002))))))) (q (q (q (q (q (q (w 0x108c16f87110e32 0x438d8429084e 0x7c38b8719012e 0x37c210859a8037) (w 0x6c391802f0e36 0x6e04b801f046e 0x492017c88b0415 0x1f410540038006)) (q (w 0x17241388592812f 0x2c62098808815f 0x1e42059c43b1025 0x72c35240bd8012) (w 0xae42f180c081a3 0x1324217835a81e3 0x90454040f981f2 0x440b86c90636))) (q (q (w 0x69400386c5000a 0x1e36a86d30ac2 0x1e0038273033d 0x225a089c31b0035) (w 0x5c3ca411587f2 0x5c35341178f0e 0x14842c7411d8d4a 0x47e25985c308da)) (q (w 0x47c13080ef08ad 0x170c297802d0ada 0x3c2077c1310482 0x107420c411f8242) (w 0x4c436380890ef2 0x4dc07781f8826f 0xee42da87788273 0x12cc039846f07de)))) (q (q (q (w 0x3bc09b813901fe 0x4c42e1852f0aa6 0x6a039c5c30712 0x258c43b40ef821e) (w 0x43e25985210f36 0x272c28d81430fa5 0xd141a081b110ee 0x25fa09bc4b30b86)) (q (w 0x283c09b825f0816 0x1cc00d85c3021e 0x534486897e80e7 0x105c50785210ade) (w 0x43e06f85c90a6e 0x1e0a09bc16b0249 0x12640024139803e 0x144426d81508287))) (q (q (w 0x152414885a70a42 0x11a0a2c5bf099e 0x49c1b2404786ba 0x8740f18ae90432) (w 0x14401089e08297 0xe0c1ee869304a6 0x97410f8219062a 0x546151854b03c6)) (q (w 0x5960f183ed0d25 0x184028804900dd 0x1240fd85ec80df 0xe3c54c80bf05da) (w 0x1b1422a805f00a2 0x1b1c18a8693000a 0x1b440b2821d102e 0x33406a869702a2))))) (q (q (q (q (w 0xa14349405f8d72 0x6241a48a18817f 0x1b4412e821f0b72 0x24405f86c50002) (w 0x1b1c151854b03c6 0x17e02f86c90d26 0x1a540f1821507d9 0x1be215806e817f)) (q (w 0x1bc129836500a9 0x1dcc002877b04da 0x2fc10c821f0f3a 0xa8c37a854b03c6) (w 0x1563c486950122 0x15410e814b0451 0x152c35486950546 0x237c288845880ab))) (q (q (w 0x49c12985bd0212 0x8740a58ae90432 0x1be151854b03c6 0x10ac000821f1261) (w 0x1ce420881a30692 0x14c4ca83991432 0x78c007868f0b7a 0x1be03782a30a96)) (q (w 0x14c21a82030019 0x152c037843d0b7a 0x17c06780d300aa 0x69402ac2a3019a) (w 0x1ac400086a480bf 0x4022406f8d4e 0x1c36340bf8d1e 0xf3c03880b4800f)))) (q (q (q (w 0xf7c33a407180a2 0xfb205ac1e3008a 0x2d4000868f03c6 0x2d42088026816b) (w 0x1a5c06986a8804f 0x33c06a86c8816b 0x78c1f6869481ab 0x17c013800701a6)) (q (w 0x844f08218804f 0x824028829906ca 0x151c010c3dd040e 0x1b4418a869304ba) (w 0x82084c1e30d72 0x1a5412e85470122 0x42406986f50f3a 0x3340f180d5016a))) (q (q (w 0xe544c84021804e 0x23543b7410980c2 0x1dba0a5c1990212 0x52c10c854707da) (w 0x1c20a5c1e3053e 0x8f419740718122 0x151c09d852d0c82 0xc9c16c802d04ba)) (q (w 0x1dbc19682d70646 0x78c1f4836500e2 0x1c446a870480e3 0x9c02f80cd0296) (w 0xfb400740218042 0x78c0108165019e 0x17c00386d08043 0x1902003c021043e)))))) (q (q (q (q (q (w 0x5342b784b908a6 0x33423480af0b92 0x94405d4027882e 0x73c149896f0192) (w 0xa7c14c836500ae 0x1e43b740578732 0x29c02c826480e3 0xe641b280ab00c2)) (q (w 0x1dbc38585ca815f 0x1054128826500c6 0x15c05780710732 0x25405f40578d62) (w 0x19d413683c480e3 0x1a3c16982d70002 0x14b2038c07900e2 0x8fc11d82d7042e))) (q (q (w 0x42421d843700b2 0x7140558061014e 0x7fc0f083650532 0x32a030c39903c6) (w 0x172c16a40798426 0x18c01480790146 0x1f1426384210686 0x15842c282a9122e)) (q (w 0x105420882c9068e 0x18403883ef080e 0x33c02b80270732 0x334010821f000e) (w 0xa14007402780be 0x8410f802700de 0xcc2013c007019e 0x25411a81a1086e)))) (q (q (q (w 0x87c38280010dda 0xa421d82688053 0x41cc86ed0822 0x2c38286f1001e) (w 0x8410f80cd004e 0x1e5a007c007019e 0x1943ce4027834a 0x143c44029843e)) (q (w 0x1e74014877b00af 0x34c010821f001e 0xdbc3cf4029800e 0xa40d2877280bf) (w 0x1c069800f0f3a 0x1e010821f043a 0x17c2007c5c90161 0x14dc25980ad0a6e))) (q (q (w 0x1d94169402185b2 0x41ab87048053 0xb4c34780290cea 0x18603d826a8053) (w 0x2a5c1da8241012d 0x22435c406587f2 0xfe40328071876a 0x8c4169406581f6)) (q (w 0x194038824880f3 0xb6c33a807907f2 0xb4c014869512c6 0xf12014c2d30eca) (w 0x19629c807d083a 0x66a010c0210cf9 0x4940a34071824a 0x11604a804480f3))))) (q (q (q (q (w 0x2d203dc54b010d 0x434092408781aa 0x25e14a84a6812b 0x492051c0e30165) (w 0x274409240a79172 0x2b63b280d88157 0x492057c49f0955 0x128441a40b18466)) (q (w 0x2d624f88868167 0x832054c1930151 0xe6403640bb8ac2 0x2fe2d884b080db) (w 0x6a064c2f301f1 0x72400d40cb838e 0x3660dd801a81ab 0x6a071c1d30035))) (q (q (w 0x88400d40f9844a 0x426113801a81f7 0x6a086c1d50035 0x13400d413b837e) (w 0x51e10e801a809b 0x6a093c1270035 0x42c00d412b8256 0x446088801a8217)) (q (w 0x6a025c04b0035 0x8ac00d41418282 0x5260a4801a8297 0x4ba00dc14f0035) (w 0x4c408d412f8262 0x53e09881d88237 0x11c2027c131009d 0x19d2098c24901de)))) (q (q (q (w 0x61c08d4151803e 0x596298887708e2 0x5063b781411549 0x5ae2a589130431) (w 0x5be4b8885b0d11 0x5ce07180fb0589 0x4fe067813f0a75 0x27720bac1230959)) (q (w 0x20fc07841778a86 0x25dc0aa8646830b 0x1a6c03f85e30bba 0xac41f82b90d06) (w 0x3e4433402b8496 0x1a542e781878a8e 0x842f48677159e 0x626349801f0cea))) (q (q (w 0x1a4c000822d0d29 0x62e00f86750d1e 0x622036c9c100d9 0xa40c5876f02ca) (w 0x1b4027416585b2 0x52c1898a850616 0xa446a839307ae 0x13e2e7802d02ca)) (q (w 0x1a22036c21f10cd 0x97410f8177012a 0x17a433b80d302ca 0x13e349804f0d2a) (w 0x1b62a3816500d9 0x5a419d812f0281 0x168c2bc823b0432 0x11dc16b832d0a5a)))))))) (q (q (q (q (q (q (q (w 0x151c10f806d0b6e 0xb64027867503c6 0x97401680210af6 0x13e34781650ede) (w 0x12bc34882d502dd 0x11c4235849901ee 0xb6401482490262 0x1a541fc800502ca)) (q (w 0x84347804f0002 0x240a014c1510043 0x13e028810d01d2 0x1463f387c90bc5) (w 0x17ba036c109057d 0x16c407a40f787f2 0x42601b80b681eb 0x7742a8801903e9))) (q (q (w 0x662ff860f048e 0x22b2098c01f0ef5 0x1562088c4650222 0x12fc05740f981f2) (w 0x52e12382588283 0x9a041c54b0105 0xcfc05740278932 0x8640bf814882a3)) (q (w 0x9ec26589168293 0x151c1ea80f882d3 0x10a417a40f98a66 0x38c14b806c82df) (w 0x734097808280db 0xafc04b80e30dd6 0x5aa04bc0fb0522 0x1d0a097c4d7024e)))) (q (q (q (w 0x2194012416b8a0e 0x3ac1614025834e 0x36006802881d7 0x1f7a0b2c00b02c9) (w 0x1d0a0bbc43d07a6 0x180433f417f8c9a 0x49c1b24105820a 0xed2089c1130292)) (q (w 0x224447811505c6 0x3bc089414987f2 0x2de05b87a681df 0x1272089c10f0591) (w 0x80c0064105820a 0x32029c5bd00a6 0x13541d6406380c6 0x25c09782568313))) (q (q (w 0x35606a81de812f 0x1da41fe81790359 0x224c240801d03f2 0x1542097c0890496) (w 0x4160b18565020a 0x5e60a580af0901 0xde40bc80850209 0x64400c861b036e)) (q (w 0x34c0b880ed0562 0xb2200cc7850496 0x90412581058ada 0x63e40382c88317) (w 0x1b220c9c16501e6 0x64c1b7879f025e 0x4bc52c82c88327 0x4be0c980010d8e))))) (q (q (q (q (w 0x1d1c16481490d7d 0x153c0978099054a 0x52617485ec825f 0x1dec362834b0031) (w 0x4bc3a1877f0b32 0x14c06a81fc8033 0x152c21e82a30b7a 0x3200cc01902ca)) (q (w 0x14a401740d5850e 0x924237846d05b6 0x78c077402f895e 0x82077c54b028e) (w 0x4be07780218016 0x64e44f82db0911 0x3ba097c019025d 0x6609780190dda))) (q (q (w 0x25a017c241005d 0x16fc0b2829101f6 0x16fc03640978032 0x3be21f800c80db) (w 0x1b2010c0210dd9 0x6600c809704c6 0x16c433780bf0fd1 0x452036c4cf0a92)) (q (w 0x4ac2ec40978112 0x2abc1da40198032 0x11942c540bf83ee 0x4640248148822b) (w 0x4be16e83b28093 0x49436341498742 0x3b4120810482cb 0x41609281650f12)))) (q (q (q (w 0x416082812501c1 0x58407b81010535 0x604045889d075e 0x41400c824b07f2) (w 0x1e2406386c881ef 0x1d6a063c10501ee 0x58c18c81950c0e 0x22e412681c106a6)) (q (w 0x3b4069894910da 0xfe44a189fb0f1a 0x642cc80050d8e 0x4dc16d80b881ef) (w 0x1e8c0b1818d04a6 0x126401085990f16 0x91407b81a50032 0x41400382b5049a))) (q (q (w 0x9c02b40b9818e 0x2e600c80c70172 0x31e10d81a50e91 0xec0f882810269) (w 0x141406b8589097e 0xb7405581c1067a 0x4dc438808b0f7a 0x15ec1b3822d041e)) (q (w 0x18f42fc80c707f2 0x9fc31786350c62 0x166407080050932 0xee05c81050032) (w 0x5143cb849900ad 0x6405c803b0e8e 0xfe42be8a968077 0x14e21a805280af)))))) (q (q (q (q (q (w 0xec2de8277087a 0x9457a403b8a96 0xbf41c985bd099e 0x9600c80210932) (w 0x17e02f832b0d8d 0x17c045c24b000d 0xacc04582ae80bf 0xacc02f82ae8117)) (q (w 0x17e002803b01c2 0x44a05cc00501c1 0xec045805f000a 0x154159405f8172) (w 0x1e2c3cb812501e6 0x62c157408b8932 0xec04581a50076 0x1b2a01dc01900be))) (q (q (w 0x1e5c3a4821b045a 0x22e07080190932 0x109c379855f0005 0x25c417883cb0842) (w 0x4941b1874707f2 0x8405882a3073a 0xec001c08b01c2 0xa8c012403b80be)) (q (w 0x292012c03b00be 0x19ec02b82ad0382 0x250c30b85e10cb2 0x840c7403b87f2) (w 0x6d40d581af0076 0x143c680e10f12 0x2afa02bc0250032 0xec3d3405f8b62)))) (q (q (q (w 0x6bc355839700be 0x1e5c3d181b50356 0x6402b84990116 0x1b201dc0250352) (w 0xec01082c90a6e 0xec07981a480bf 0xe02b800300be 0x9c092809f01f9)) (q (w 0x5143a387890d92 0xec02b81330006 0x44a001c0250032 0x3201dc0030002) (w 0x28fc1c683ef0312 0xe6401d85bd0352 0x153c037815f01d2 0xc0128019036a))) (q (q (w 0x962a58003087a 0xc012800101c1 0x960d789a28007 0x3b401281ab0055) (w 0xee12586c501a6 0x1e943c287550efe 0x15e00180190ef6 0x28dc129846102b5)) (q (w 0xa202fc021031a 0x6a406d8397123e 0x133415a86a500db 0x9402f8163048a) (w 0x1dfc2cc805700aa 0x1dec3d287850efa 0xaca02fc0030032 0x1a9402b805500da))))) (q (q (q (q (w 0x643bd805f1446 0x3d407740578006 0x16c42a580210dfe 0x17e15180030f0a) (w 0x92c226806102ad 0x1b606986c480c3 0x1104006833300c2 0x1dfc12584cd087e)) (q (w 0x17c210877d0eaa 0x643bd877900ae 0x31432e40618006 0x20fc1d2809b0bca) (w 0xfcc3628129063e 0x154225844d066e 0x15c210805f00c2 0x1df43bd87550efe))) (q (q (w 0x15600c80030ef2 0x21bc0d5802b0d89 0x1e143aa877f02e2 0xc00c805515ca) (w 0x694001877b00da 0xa8c029402b80aa 0xac029c54b0b7a 0x32015c02b087a)) (q (w 0xec3c240558e02 0x1d543bf81a515ca 0x6401584990efa 0x57402a403b8006) (w 0x1dea02ac4cf0b7a 0x25c417c80550076 0x6401584990efa 0xb8400a40198006)))) (q (q (q (w 0x841c585bf064a 0x3400180190e86 0x152c1ec818300f6 0x643a185bf0a9e) (w 0x1b8c00640158006 0x1eb42b980210306 0x643a185bf052e 0x560018015099e)) (q (w 0x54010c0090e85 0xa2001c0030032 0x7c001400b8016 0x29540318076802b) (w 0xe1c006401981b6 0x36c0868a550032 0x269c27184f48033 0x36c1c88059096a))) (q (q (w 0x1d1c1fc87508057 0x2c07d82048077 0x91c127861280ab 0x166005816c80af) (w 0x100202fc00b0511 0x2c22240618016 0x1b6005825680c7 0x99a03bc00b1081)) (q (w 0x2c11c408b8016 0x2960058360813f 0x20a058c00b01d5 0x17c160400b8016) (w 0x17e03080dd0196 0x20e3be8acf0f4d 0x108421480350f39 0x1f1436084ac806b))))))) (q (q (q (q (q (q (w 0xe4c00940b9885a 0x37403682bc8027 0x1b441168138818b 0x26fc37040c78f22) (w 0x32e2ea827507a6 0x2c419288910dc9 0x10404e40b18baa 0xa1c05881d70d62)) (q (w 0xa3c2ea81730726 0x1b4406587830112 0x1d3c063879d0fc2 0x20a429285828163) (w 0x2943dc40cb8ac2 0xea43fc841d006a 0x10843c887b7024a 0x1ac4027876e806b))) (q (q (w 0x27401c87bf019e 0x37c0d087830112 0x10a43ce83930842 0x29636880b10f22) (w 0xf401f883b0bb9 0x224c332809d014a 0x37c0d087830112 0x10a4217879d0726)) (q (w 0x1b443c887ab0eda 0x2c401a824b0842 0x1b445678138807b 0x14a01ac0b1006a) (w 0x1e7401e87b90842 0xa140144035806a 0xf43e38782807b 0xd43c880c70f3a)))) (q (q (q (w 0xfe21e8052806b 0x14e15881b3124d 0x18402f80d900d9 0x1ec27488a880bf) (w 0x1b62e0817680c3 0xd2039c0730f25 0xfcc141409d81f2 0x12e0258028814b)) (q (w 0x1e82058c5c70019 0x1e22063c787045a 0x20c3cb40d7860a 0x1d1415b809e8107) (w 0x7c3bc409f806a 0x10dc015800c81b3 0x35a015c51f0146 0x3641d5809f06ae))) (q (q (w 0x1d0a04fc03500e6 0xd42f480a3803e 0x3662f4803481af 0x5c01dc03b0761) (w 0x36404f8089073a 0x2bbc22f40db81ae 0x37c1eb8393137e 0x36606d80d9006a)) (q (w 0x3642e785d10075 0x35c00b839d0112 0xd201dc09f006a 0x7c3c340d7830e) (w 0x170c07c82c881b3 0x20a06dc03501ae 0xf4206ec02d01f2 0x27f4042807f059a))))) (q (q (q (q (w 0x10a455883fb04d6 0x27c567809d0efe 0x170c2e780dd01b6 0x27601a803b01ae) (w 0x27407c87bf0ef5 0x27601a80d70b9e 0x4341cb891f0d29 0x27406680d3010e)) (q (w 0xd406b85cf0076 0x2b3c07c8786810f 0x173c04388a10f42 0xd401d80d70b6e) (w 0x17a411680a2810f 0x1a6a04ec09f006a 0x1dfc07840a38176 0x29c41f84630eaa))) (q (q (w 0x10a404e80d3003e 0x1d1a04ec09f010e 0xd42a385e906aa 0x173c01540a7813a) (w 0xd401680830d56 0x203c00b801f0b32 0x29c125818107de 0x1dea00bc1250112)) (q (w 0x7c01a854706aa 0x37c046402b813a 0x5c015408387ae 0x22da00bc087013e) (w 0x40c0fc408d885e 0xff417540cd8496 0x224125818107ea 0x158404680cd024a)))) (q (q (q (w 0x5c04381250112 0x5e04f802b014e 0x5c3cc80830d59 0xd4407818107de) (w 0x92c044809d010e 0x29c04f802b024a 0xbec315811a802f 0xc9418782e1039e)) (q (w 0xa8c040807b001a 0xd42db8087005a 0x5c06c402b872e 0x14840bd814e805b) (w 0xc3c48684b502fa 0x21c298802b064a 0xe2c01d82a70a8e 0x1ec1518081001a))) (q (q (w 0xb4015c0350b6e 0x151c1aa87a0805b 0x4945678017006a 0xac016803b013e) (w 0xae00f86c5002f 0xd2016c4370019 0x3cc364403b86ae 0xd42f486bf0076)) (q (w 0x5c363802b024a 0xae00f86c4802f 0x1d5201ac5070e89 0x5ac3c2403b86ce) (w 0x165c50e81f880f7 0xd601a87928103 0x1a02041c0e703e9 0x1e3c0aa833f0cb6)))))) (q (q (q (q (q (w 0x2360708794810f 0x12b448b80470f89 0x312023c1230296 0xa3c07d809d831a) (w 0x12843338798813f 0x1dec0888694814f 0xa9c2bf806b0f2e 0x35e00a8752819b)) (q (w 0xcaa06cc0150f41 0x342054c0a904f6 0x19c04140db84e6 0xd43c44067849e) (w 0x20e3c08744806b 0x13400c40dd8f26 0x11e425c805a8033 0xb9c03283a700ba))) (q (q (w 0x16e20e868f0136 0x125402d87bf0ef1 0x2dc3c9812b0a9a 0x134c031405b81a6) (w 0x3e2e4800f1572 0xe4c2e4849501aa 0x1e4c3c4812b0a9a 0x16e06e805b016e)) (q (w 0x1e2202ec7810e85 0x136c0064063821e 0xc22a8465022a 0x7c164400d8f2a) (w 0x16e02d810900cb 0x162067c0cf01a1 0x4ac07d800b02a6 0x2dc01b80828017)))) (q (q (q (w 0x1fc41f85e280b3 0x34c4fe80c10572 0xb2060c7590f1a 0x3a4049814d001e) (w 0x22440786a7072a 0x1e2420b803d0ef2 0xdc02d80590182 0xdc006400f816e)) (q (w 0x19405b800f002e 0x34c1d28184801b 0x90453a400f8852 0x148404481f5017e) (w 0x172016c5370142 0xde041812504e6 0x14a01ec0790f19 0x21443bc40538c0a))) (q (q (w 0xe41bb805280b3 0xbc400c8311023a 0xdd41ed83a31092 0x5641d2844d0556) (w 0x164092842902de 0x7c01d80d30152 0x5641e382aa8073 0xe402c81250852)) (q (w 0x153c00f803b07b2 0x3401b80d30886 0x45a01cc03d002e 0xe4029c2730006) (w 0x144c08f4039802e 0x206a02cc0170932 0x1de416d802d0112 0x3fc00f81b10966))))) (q (q (q (q (w 0xf4069800f00b2 0xb60388758801f 0xe401b800d001e 0x3e0298016801b) (w 0x9cc03d400d801a 0x5c1b780350002 0x1f3c09d8076806b 0xde006836f0b92)) (q (w 0xd440780db06dd 0x205406781848073 0x105c01c807d00fe 0xdbc01a802d007a) (w 0xb40008062805b 0x5c006803706de 0x49c00d400d801e 0x3ec14780c50096))) (q (q (w 0x3400f8784801f 0x17a006c00d04de 0x3a00dc0fb0b7e 0xb63a2800f81c6) (w 0x10a01ac14b02e9 0x23c11180b3014a 0x10a419486670f8a 0x110c0168a0b014e)) (q (w 0x1d62016c00d0ac2 0xa9c2bf806b1416 0x1e52016c00d005a 0x5600b802d002a) (w 0x2e005810b0d9d 0x7c01bc0030f0d 0xb400a822d0073 0x12bc50f4015802e)))) (q (q (q (w 0xf60448778805b 0xed41cf80330169 0x1de456383f9012e 0x158446c803d0246) (w 0x5400f803b001a 0x17c2df87948067 0x5c01980d701f6 0x15fc3ac806a8067)) (q (w 0x3fc016403d854e 0x5c01b85510f1e 0x5c40c8803d02c6 0x2b3c434857f01da) (w 0xcc153824b01a6 0xfcc414402d801a 0xd642ee831f00ae 0x1f140478035010a))) (q (q (w 0xca4214806b074a 0x5bc50588d9014e 0xe4019c4430ac2 0xb40068017045a) (w 0x2f43a24015802a 0x5c00a854f0f12 0x1e840058002805b 0x2e00b87970e8e)) (q (w 0xd63a380e3013d 0x1d8c1e98405149d 0x243a488d70132 0x1b0421080350726) (w 0xd600b854f008e 0x2c01cc0010071 0x1d1a005c017006a 0x1543a1400f801e))))))))) (q (q (q (q (q (q (w 0x3e044800f003e 0xb400a800d0016 0x7b404e8a248017 0x4c4002839d0156) (w 0x1d1c071828f01f6 0x19c0a585610eba 0x7c0104035802e 0x5c01a803d8002)) (q (w 0x6c3d0400f801e 0x3c00b803d0e8e 0x54006802d0016 0xfbc21080ac8017) (w 0x1b43d9892d12ae 0x3943c680010efe 0x5c005874b0f32 0x28f2005c015001a))) (q (q (w 0xfbc40a400f80fa 0x1f412588290037 0x1340278028805b 0xb432d813f0d4a) (w 0x1a419f82a70afe 0x5c000824b1052 0x186433483fe805b 0x4016807500ce)) (q (w 0xcfc05d82a70afe 0x5c125882900d2 0xd604480cc805b 0x28942858ae10fad) (w 0x9e401a806703ea 0xa9c2bf875d0926 0x1a419f80bb0ac2 0xb6016824b1052)))) (q (q (q (w 0x36401ac039002d 0x2c00b802d0073 0x6a016c00d002a 0x64352401b80fa) (w 0x32c32d83db027e 0xa9c2bf801b0076 0x20a4034833f0192 0x6e00b80010496)) (q (w 0x5a403a8067015d 0x92c4148069067e 0x4fc00c86a8807b 0x1d74065865b07b6) (w 0xcfc01e80890036 0x92c41480690192 0xda00cc2a70afe 0x6401c401b801e))) (q (q (w 0x2c00a8017005a 0x3c3bc4019801a 0x543c480190112 0x1684058400f8032) (w 0x37c41c804b0726 0x202016c3d30822 0x74033878d0176 0xb43bc401d8496)) (q (w 0x2c0078019003a 0x6400a8789001a 0x3e00987948017 0x3c009c0030f29) (w 0x5400c800b01b2 0x2ec0bc400b802e 0x2240cb83fd00ce 0x1d12007c7790496))))) (q (q (q (q (w 0x3400f800f0012 0xb3c3bc4009802e 0x34005801f0f12 0x92c05140098012) (w 0x32a007cac300ce 0x50428580c315c2 0x2ec19f800f010e 0x8412588291372)) (q (w 0x1dfc01d84430ac2 0x2400f80170002 0x1a5200ac00d0016 0x2ac57081d10022) (w 0x7c3bd839d101a 0x19c0a580b90ac2 0x11a008c0a7001e 0x3c00883290066))) (q (q (w 0x224098400f814e 0x23c06180b28023 0x199c21480330446 0x3c00885610652) (w 0x34004801514a2 0x96c35340098016 0x3e1c983d30f2a 0x203c0078003068d)) (q (w 0x22400d400f802e 0x232008c0170012 0x240058011001e 0xc1678786801f) (w 0x3c06c8017003e 0x24005800d002e 0x3600480350017 0x7c00b8003018d)))) (q (q (q (w 0x26004800b001a 0x7c18b400b8d8e 0x3600480170d92 0xc3628aa10da9) (w 0x5c004800b003e 0xce405a4009801a 0x20a40a880688017 0x64c017885a801b)) (q (w 0x1094005400f8012 0x2e4af844b089e 0x122008c0d30129 0x2410540158012) (w 0x660048248802f 0x41a00dc00903c5 0x2408c401d8012 0xb600482708043))) (q (q (w 0x1142017c00907d9 0x244d540338012 0xe60048472806b 0x86a01dc0090349) (w 0x24022403d8012 0x116004821e8087 0x1a023c0090121 0x240a340078012)) (q (w 0x2600480268093 0x9e00b80210051 0x1e4201bc0370f05 0xbc01440138026) (w 0xbe02480298036 0x522005c00b10b5 0x1f9c02885e307ee 0xfe400540498c86)))))) (q (q (q (q (q (w 0x4ba005c9fb0ac2 0x178c02883a107fa 0x5a025c1210fce 0x1ee2026c021008e) (w 0xbc01d87a90286 0x12ea027c01f006e 0xd40904051808a 0x184c30b86010092)) (q (w 0xe5c27c84c702ce 0x6a40d781b50d4e 0x1e344a481db0932 0x1b1c01d878b0eb2) (w 0x1de40098791005e 0x1a3a01ac007003e 0x26c03e80170042 0xad4120801b0032))) (q (q (w 0x7c259812d006a 0xb2408780070d8e 0x740254017803e 0x184c30b86010c7e) (w 0x252400b802512c2 0x1e44009849903b6 0x1e3400f8779000e 0x1b1c01d878b0eb2)) (q (w 0x840074013805e 0x173c3c483f90d1e 0x114039805110ce 0x7c3bc80130a8e) (w 0x1b2c0a186d0801f 0x3c015802f0076 0x4f4020811c8027 0x13e407f81a90116)))) (q (q (q (w 0x14842b884c70f36 0x7c00c859515fa 0xfbc1ba802d005e 0x1c2148a5b089a) (w 0xec00f877d0932 0xcc3bd4017805e 0xdc16487d1002e 0x4c007801f0f06)) (q (w 0x640218026802f 0x9400682410036 0xdc0ed801712c2 0x360178007003e) (w 0x14012800b0011 0x34092802f000e 0x443ce4005801e 0x3c0068013000a))) (q (q (w 0x6c00c804c800b 0x1bc120855c800f 0x1dbc0238015000e 0x14000802f003e) (w 0x6009800d001e 0xa8c2a58061131d 0xe40188022800b 0xa8c01d80050ede)) (q (w 0x4027800307b2 0x13c01f800f003e 0xa2000c00f0002 0x60008003808a) (w 0x1d243a7849902fd 0x4017803b003e 0x3007a 0x0))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h75 h78 h79 h91 h100 h114 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u120 (R u114 (R u100 Z2685 100) 114) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1331,(R Z2353 u14 14),Z3491⟩,⟨Z463,(R Z1577 u15 15),(R (R Z2615 u59 59) u179 179),Z3816⟩,⟨Z894,(R u100 Z1849 100),(R u57 Z2923 57),Z4008⟩,⟨(R u85 Z1106 85),(R u100 Z2044 100),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4119⟩⟩,⟨⟨(R u65 Z64 65),(R u91 Z1425 91),Z2382,Z3559⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u91 Z1597 91),(R u37 (R u21 Z2716 21) 37),Z3903⟩,⟨Z946,(R u101 Z1889 101),(R u121 Z2939 121),Z4029⟩,⟨(R u85 Z1168 85),(R u57 Z2074 57),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4140⟩⟩,⟨⟨Z158,Z1500,(R u79 Z2428 79),Z3637⟩,⟨(R u79 Z754 79),Z1655,(R u114 Z2797 114),(R Z3926 u76 76)⟩,⟨Z1017,(R u101 Z1933 101),(R u121 Z2982 121),Z4066⟩,⟨Z1216,Z2166,Z3300,Z1216⟩⟩,⟨⟨(R u79 Z334 79),Z1537,Z2488,Z3694⟩,⟨(R u79 Z811 79),(R u114 (R u100 Z1750 100) 114),Z2852,Z3988⟩,⟨(R u21 Z1057 21),(R Z1983 u167 167),(R u57 Z3106 57),Z4089⟩,⟨(R Z1256 u27 27),(R u37 Z2287 37),Z3323,(R Z1256 u27 27)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1338,(R u78 Z2362 78),Z3500⟩,⟨Z475,(R u79 Z1582 79),Z2632,Z3823⟩,⟨Z920,(R u100 Z1862 100),(R u57 Z2927 57),Z4014⟩,⟨(R u85 Z1111 85),(R u100 Z2048 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4124 u107 107)⟩⟩,⟨⟨(R u65 Z68 65),Z1433,Z2388,Z3601⟩,⟨(R u79 Z660 79),Z1609,(R u101 (R u85 Z2742 85) 101),Z3909⟩,⟨Z969,(R u101 Z1895 101),(R u121 Z2943 121),Z4035⟩,⟨Z1182,(R (R Z2112 u73 73) u107 107),Z3260,Z4153⟩⟩,⟨⟨(R u100 Z180 100),Z1511,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u79 Z764 79),Z1659,Z2823,(R Z3931 u76 76)⟩,⟨(R Z1037 u116 116),(R u101 Z1940 101),(R u121 Z3036 121),Z4072⟩,⟨(R u120 Z1221 120),Z2181,(R u120 Z3304 120),(R u120 Z1221 120)⟩⟩,⟨⟨Z353,Z1541,(R u114 Z2586 114),Z3749⟩,⟨(R u78 Z818 78),(R u114 (R u100 Z1754 100) 114),(R u120 Z2893 120),Z3992⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u57 Z3118 57),Z4093⟩,⟨Z1288,(R u101 Z2317 101),Z3351,Z1288⟩⟩⟩,⟨⟨⟨Z35,(R u91 Z1372 91),(R u78 Z2368 78),Z3519⟩,⟨(R u78 Z502 78),(R u91 Z1586 91),(R Z2642 u116 116),Z3866⟩,⟨(R u114 Z925 114),(R (R u100 Z1869 100) u116 116),(R u121 Z2931 121),Z4019⟩,⟨(R u21 Z1131 21),(R u120 Z2053 120),Z3207,(R Z4130 u107 107)⟩⟩,⟨⟨Z87,(R u21 Z1449 21),(R Z2406 u15 15),Z3609⟩,⟨(R u78 Z712 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2776 u50 50) u56 56),Z3915⟩,⟨Z989,(R u101 (R Z1904 u69 69) 101),(R u121 (R u114 Z2974 114) 121),(R Z4040 u107 107)⟩,⟨Z1194,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3292 120),Z4159⟩⟩,⟨⟨(R u78 Z284 78),(R Z1521 u14 14),Z2462,Z3661⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),(R u120 Z2838 120),(R Z3937 u76 76)⟩,⟨(R Z1041 u116 116),(R u37 Z1959 37),Z3091,Z4077⟩,⟨Z1225,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R u120 Z3308 120),Z1225⟩⟩,⟨⟨Z401,(R u78 Z1545 78),(R (R u114 Z2591 114) u116 116),Z3756⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,(R u120 Z2900 120),(R Z3998 u107 107)⟩,⟨(R u21 Z1077 21),(R u101 Z2000 101),(R u121 Z3138 121),Z4099⟩,⟨Z1305,Z2330,Z3384,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u91 Z1389 91),Z2372,Z3525⟩,⟨Z576,(R u91 (R u79 Z1591 79) 91),Z2656,Z3898⟩,⟨(R u114 Z929 114),(R u37 Z1876 37),(R u121 Z2935 121),(R Z4024 u107 107)⟩,⟨(R u85 Z1156 85),(R u120 Z2057 120),Z3211,Z4135⟩⟩,⟨⟨Z141,(R u85 Z1481 85),Z2416,Z3613⟩,⟨(R u78 Z720 78),Z1647,(R u120 Z2793 120),(R Z3921 u76 76)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1908 37),(R u121 Z2978 121),Z4045⟩,⟨(R Z1206 u56 56),Z2154,Z3296,Z4166⟩⟩,⟨⟨(R u78 Z288 78),Z1530,Z2484,Z3668⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 (R u65 Z1704 65) 101),(R u120 Z2842 120),Z3982⟩,⟨(R u21 Z1049 21),(R u37 Z1970 37),(R Z3102 u116 116),(R Z4083 u107 107)⟩,⟨Z1229,(R (R Z2272 u76 76) u107 107),Z3317,Z1229⟩⟩,⟨⟨Z405,Z1557,Z2600,Z3793⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1797 100),(R u120 (R Z2908 u116 116) 120),Z4004⟩,⟨(R u21 Z1083 21),Z2026,Z3155,(R Z4114 u107 107)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2341,Z3473,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1335,(R Z2354 u14 14),Z3493⟩,⟨Z469,(R (R Z1578 u15 15) u27 27),(R (R Z2616 u59 59) u179 179),Z3817⟩,⟨Z897,(R u100 Z1853 100),(R u57 Z2924 57),Z4011⟩,⟨(R u85 Z1107 85),(R u120 Z2045 120),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4121⟩⟩,⟨⟨(R u65 Z65 65),(R u91 Z1427 91),Z2383,Z3560⟩,⟨(R u79 (R u78 Z647 78) 79),(R u91 (R u79 Z1598 79) 91),(R u37 (R u21 Z2719 21) 37),Z3905⟩,⟨(R Z957 u27 27),(R u101 Z1890 101),(R u121 Z2940 121),Z4031⟩,⟨(R u85 Z1170 85),(R u57 Z2076 57),Z3241,Z4148⟩⟩,⟨⟨(R Z163 u36 36),Z1501,Z2435,Z3639⟩,⟨(R u79 (R u75 Z755 75) 79),Z1656,(R u114 Z2798 114),(R Z3927 u76 76)⟩,⟨Z1026,(R u101 Z1934 101),(R u121 Z3026 121),Z4068⟩,⟨(R u120 Z1217 120),Z2167,(R u120 Z3301 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1538 78),(R Z2511 u50 50),Z3742⟩,⟨(R u79 Z812 79),(R u100 Z1751 100),Z2858,Z3989⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u57 Z3111 57),Z4090⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u37 Z2290 37),Z3325,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1339,(R u78 Z2365 78),Z3501⟩,⟨Z479,Z1583,Z2636,Z3824⟩,⟨(R u114 Z922 114),(R (R u100 Z1865 100) u116 116),(R u57 Z2928 57),Z4015⟩,⟨(R u85 Z1112 85),(R u120 (R u100 Z2049 100) 120),Z3198,(R Z4126 u107 107)⟩⟩,⟨⟨(R u65 Z69 65),Z1435,Z2390,Z3602⟩,⟨(R u78 Z705 78),Z1614,(R u101 (R u85 Z2745 85) 101),Z3911⟩,⟨(R u91 Z971 91),(R u101 Z1896 101),(R u121 Z2944 121),Z4036⟩,⟨Z1187,Z2117,Z3261,Z4156⟩⟩,⟨⟨(R u100 Z183 100),Z1513,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3647⟩,⟨(R u79 Z774 79),(R u37 (R u1 Z1666 1) 37),Z2824,(R Z3933 u76 76)⟩,⟨(R Z1038 u116 116),(R u101 Z1941 101),(R u121 (R u91 Z3038 91) 121),Z4073⟩,⟨Z1222,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3305 120),Z1222⟩⟩,⟨⟨(R Z375 u136 136),(R u78 Z1542 78),(R (R u114 Z2588 114) u116 116),Z3752⟩,⟨(R u78 Z819 78),(R u114 Z1755 114),(R u120 Z2894 120),Z3995⟩,⟨(R u85 Z1068 85),(R u101 Z1996 101),Z3129,Z4094⟩,⟨Z1293,(R u101 Z2320 101),Z3352,Z1293⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u91 (R u75 Z1373 75) 91),Z2369,Z3521⟩,⟨(R u78 Z503 78),(R u79 Z1587 79),(R Z2644 u116 116),Z3868⟩,⟨Z926,(R (R u100 Z1870 100) u116 116),(R u121 Z2932 121),Z4020⟩,⟨(R u21 Z1133 21),(R u120 (R u100 Z2054 100) 120),Z3208,(R Z4131 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1452 21),(R Z2408 u15 15),Z3610⟩,⟨(R u78 Z713 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 (R u114 Z2790 114) 120),Z3916⟩,⟨Z1002,Z1905,(R u121 Z2975 121),Z4041⟩,⟨Z1196,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3293,Z4160⟩⟩,⟨⟨Z285,(R Z1524 u14 14),Z2474,Z3663⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),(R u120 Z2839 120),(R Z3938 u76 76)⟩,⟨(R u21 Z1045 21),(R u37 Z1960 37),(R Z3099 u116 116),Z4078⟩,⟨(R u120 Z1226 120),(R u100 Z2260 100),Z3309,(R u120 Z1226 120)⟩⟩,⟨⟨Z402,(R u78 Z1546 78),(R u114 Z2592 114),Z3757⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R u120 Z2901 120),Z3999⟩,⟨(R u21 Z1078 21),Z2009,(R u121 Z3143 121),Z4100⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2332,Z3412,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u91 Z1421 91),(R u78 Z2373 78),Z3546⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R u91 Z1592 91),(R (R (R Z2670 u36 36) u50 50) u56 56),Z3899⟩,⟨Z930,(R u37 Z1879 37),(R u121 Z2936 121),Z4025⟩,⟨(R u85 Z1157 85),Z2064,Z3227,Z4136⟩⟩,⟨⟨Z147,(R u85 Z1482 85),(R u79 Z2417 79),Z3632⟩,⟨(R u78 Z721 78),Z1650,(R u120 Z2794 120),(R Z3922 u76 76)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1910 37),(R u121 Z2979 121),Z4047⟩,⟨Z1213,Z2156,Z3297,Z4167⟩⟩,⟨⟨(R u78 Z291 78),(R u78 Z1532 78),Z2485,Z3670⟩,⟨(R u79 (R u78 Z805 78) 79),Z1712,Z2849,Z3983⟩,⟨(R u21 Z1050 21),(R u37 Z1971 37),(R Z3103 u116 116),(R Z4084 u107 107)⟩,⟨Z1235,Z2276,Z3318,Z1235⟩⟩,⟨⟨(R u1 Z414 1),Z1562,Z2606,Z3810⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1817 u67 67) u107 107),(R u120 Z2909 120),Z4005⟩,⟨(R u21 Z1085 21),(R (R Z2034 u36 36) u56 56),Z3158,Z4115⟩,⟨Z1325,Z2343,Z3475,Z1325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1336,Z2356,Z3495⟩,⟨Z473,(R (R Z1579 u15 15) u27 27),(R (R Z2618 u59 59) u179 179),Z3820⟩,⟨(R Z906 u50 50),(R u100 Z1855 100),(R u57 Z2925 57),Z4012⟩,⟨(R u85 Z1108 85),Z2046,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4122⟩⟩,⟨⟨(R u65 Z66 65),(R u91 Z1429 91),Z2385,Z3561⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1599 79),(R u37 (R u21 Z2720 21) 37),Z3907⟩,⟨(R Z962 u27 27),(R u101 Z1892 101),(R u121 Z2941 121),Z4032⟩,⟨(R u85 Z1171 85),(R u57 Z2080 57),Z3258,Z4149⟩⟩,⟨⟨(R Z164 u36 36),Z1504,Z2437,Z3641⟩,⟨(R u79 (R u75 Z757 75) 79),Z1657,Z2799,(R Z3929 u76 76)⟩,⟨Z1027,(R u101 Z1936 101),(R u121 Z3027 121),(R Z4069 u107 107)⟩,⟨(R u120 Z1218 120),Z2168,Z3302,(R u120 Z1218 120)⟩⟩,⟨⟨(R u79 Z346 79),Z1539,(R u121 (R u114 Z2516 114) 121),Z3746⟩,⟨(R u79 Z813 79),(R u114 (R u100 Z1752 100) 114),(R u120 Z2887 120),Z3990⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R u57 Z3112 57),Z4091⟩,⟨(R u121 Z1268 121),(R u101 Z2304 101),Z3327,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1340,Z2366,Z3505⟩,⟨(R Z480 u14 14),(R u91 Z1584 91),Z2639,Z3825⟩,⟨Z923,(R (R u100 Z1867 100) u116 116),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4016⟩,⟨Z1129,(R u120 Z2051 120),Z3205,(R Z4127 u107 107)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1446 u76 76),Z2394,Z3606⟩,⟨(R u78 Z706 78),Z1620,(R u101 (R u85 Z2746 85) 101),Z3912⟩,⟨(R u91 Z980 91),(R u101 Z1898 101),(R u121 Z2945 121),Z4037⟩,⟨Z1188,Z2135,Z3262,Z4157⟩⟩,⟨⟨(R u100 Z186 100),Z1515,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3649⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R Z2829 u56 56),(R Z3934 u76 76)⟩,⟨(R Z1039 u116 116),Z1957,(R u121 (R u91 Z3040 91) 121),Z4074⟩,⟨(R u120 Z1223 120),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3306,(R u120 Z1223 120)⟩⟩,⟨⟨Z396,(R u78 Z1543 78),(R (R u114 Z2589 114) u116 116),Z3754⟩,⟨Z830,Z1756,(R u120 Z2895 120),Z3996⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),(R u121 Z3132 121),Z4097⟩,⟨Z1294,Z2325,Z3357,Z1294⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u91 (R u75 Z1375 75) 91),(R u78 Z2370 78),Z3522⟩,⟨(R u78 Z504 78),Z1588,(R Z2645 u116 116),Z3872⟩,⟨(R u114 Z927 114),(R u37 Z1873 37),(R u121 Z2933 121),Z4021⟩,⟨(R u21 Z1140 21),(R u100 Z2055 100),Z3209,(R Z4132 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1458 21),Z2411,Z3611⟩,⟨(R u78 Z718 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 (R u114 Z2791 114) 120),Z3917⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1906 37),(R u121 Z2976 121),Z4043⟩,⟨Z1199,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3294,Z4161⟩⟩,⟨⟨Z286,Z1527,Z2482,Z3665⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),(R u120 Z2840 120),(R Z3939 u76 76)⟩,⟨(R u21 Z1046 21),(R u37 Z1961 37),(R Z3100 u116 116),Z4081⟩,⟨(R u120 Z1227 120),(R u100 Z2263 100),(R u120 Z3310 120),(R u120 Z1227 120)⟩⟩,⟨⟨Z403,Z1548,(R (R u114 Z2593 114) u116 116),Z3765⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,(R u120 (R Z2906 u116 116) 120),Z4000⟩,⟨(R u21 Z1080 21),Z2011,(R u121 Z3144 121),Z4101⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2335,Z3417,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1422 91),(R u78 Z2374 78),Z3550⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R u79 Z1595 79),Z2700,Z3900⟩,⟨Z936,(R u37 Z1885 37),(R u121 Z2937 121),Z4027⟩,⟨(R u85 Z1159 85),(R u57 Z2067 57),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4138⟩⟩,⟨⟨Z149,(R u85 Z1488 85),(R u79 Z2418 79),Z3633⟩,⟨(R u78 Z722 78),Z1653,(R u120 Z2795 120),(R Z3923 u76 76)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1911 37),(R u121 (R u114 Z2980 114) 121),Z4048⟩,⟨Z1214,Z2164,(R u120 Z3298 120),Z1214⟩⟩,⟨⟨(R Z296 u69 69),Z1533,Z2486,Z3689⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R Z1735 u36 36) u50 50),Z2850,Z3984⟩,⟨(R u21 Z1052 21),(R u37 Z1972 37),(R Z3104 u116 116),Z4085⟩,⟨(R u57 Z1242 57),(R u37 Z2278 37),Z3321,(R u57 Z1242 57)⟩⟩,⟨⟨Z459,(R (R Z1574 u15 15) u27 27),Z2610,Z3811⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1845 100),(R u120 (R Z2910 u116 116) 120),Z4006⟩,⟨(R u85 Z1103 85),(R u100 Z2042 100),Z3168,Z4117⟩,⟨Z1326,Z2346,Z3488,Z1326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1337,(R u78 Z2359 78),Z3496⟩,⟨Z474,(R u91 Z1580 91),(R (R Z2619 u59 59) u179 179),Z3821⟩,⟨(R Z908 u50 50),(R u100 Z1857 100),(R u57 Z2926 57),Z4013⟩,⟨(R u85 Z1109 85),(R u120 Z2047 120),(R (R Z3183 u58 58) u190 190),Z4123⟩⟩,⟨⟨(R u65 Z67 65),Z1431,Z2387,Z3598⟩,⟨(R u78 Z654 78),Z1606,(R u101 (R u85 Z2736 85) 101),(R Z3908 u107 107)⟩,⟨(R u91 Z967 91),(R u101 Z1894 101),(R u121 Z2942 121),Z4033⟩,⟨Z1180,(R u121 Z2096 121),Z3259,Z4152⟩⟩,⟨⟨Z179,Z1507,Z2439,Z3642⟩,⟨(R u79 (R u75 Z761 75) 79),Z1658,Z2806,(R (R Z3930 u76 76) u107 107)⟩,⟨Z1036,(R u101 Z1938 101),(R u121 (R u91 Z3029 91) 121),Z4070⟩,⟨Z1219,Z2169,Z3303,Z1219⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u78 Z1540 78),(R u114 Z2574 114),Z3747⟩,⟨(R u78 Z817 78),(R u100 Z1753 100),(R u120 Z2888 120),Z3991⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),(R u57 Z3117 57),Z4092⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u101 Z2310 101),Z3328,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u91 Z1369 91),Z2367,Z3517⟩,⟨(R Z484 u14 14),(R u91 (R u79 Z1585 79) 91),(R Z2641 u116 116),Z3854⟩,⟨(R u114 Z924 114),(R (R u100 Z1868 100) u116 116),(R u121 Z2930 121),Z4017⟩,⟨(R u21 Z1130 21),Z2052,Z3206,(R Z4128 u107 107)⟩⟩,⟨⟨(R u65 Z71 65),Z1447,Z2399,Z3608⟩,⟨(R u78 Z707 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2753,Z3913⟩,⟨(R Z985 u67 67),(R u101 Z1901 101),(R u121 Z2973 121),Z4039⟩,⟨Z1193,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3263,Z4158⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1518,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),(R u120 Z2837 120),(R Z3935 u76 76)⟩,⟨(R Z1040 u116 116),Z1958,Z3052,Z4076⟩,⟨(R u120 Z1224 120),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R u120 Z3307 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z400,Z1544,(R (R u114 Z2590 114) u116 116),Z3755⟩,⟨(R u21 (R u1 Z836 1) 21),(R u114 Z1758 114),(R u120 Z2899 120),(R Z3997 u107 107)⟩,⟨Z1076,(R u101 Z1998 101),(R u121 Z3137 121),Z4098⟩,⟨Z1296,Z2329,Z3359,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u91 (R u75 Z1377 75) 91),(R u78 Z2371 78),Z3524⟩,⟨Z505,(R u79 Z1589 79),Z2646,(R Z3895 u76 76)⟩,⟨(R u114 Z928 114),(R u37 Z1875 37),(R u121 Z2934 121),Z4023⟩,⟨(R u21 Z1144 21),(R u120 (R u100 Z2056 100) 120),Z3210,Z4134⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1475 85),(R u79 Z2412 79),Z3612⟩,⟨(R u78 Z719 78),Z1643,(R u120 (R u114 Z2792 114) 120),(R Z3920 u76 76)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1907 37),(R u121 (R u114 Z2977 114) 121),Z4044⟩,⟨(R Z1205 u56 56),Z2144,(R u120 Z3295 120),Z4165⟩⟩,⟨⟨(R u78 Z287 78),(R u78 Z1529 78),Z2483,Z3666⟩,⟨(R (R Z798 u14 14) u15 15),(R u101 (R u65 Z1703 65) 101),(R u120 Z2841 120),Z3981⟩,⟨(R u21 Z1048 21),(R u37 Z1969 37),Z3101,Z4082⟩,⟨(R u120 Z1228 120),(R u100 Z2266 100),Z3313,(R u120 Z1228 120)⟩⟩,⟨⟨Z404,Z1553,Z2594,Z3769⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1788 u36 36),(R u120 (R Z2907 u116 116) 120),Z4003⟩,⟨(R u21 Z1081 21),Z2020,(R u121 Z3150 121),Z4102⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2340,Z3418,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 Z1424 91),(R u78 Z2375 78),Z3557⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R u91 (R u79 Z1596 79) 91),(R u37 (R u21 Z2710 21) 37),Z3901⟩,⟨Z943,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z4028⟩,⟨(R u85 Z1166 85),(R u57 Z2070 57),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4139⟩⟩,⟨⟨Z155,Z1496,(R u79 Z2424 79),Z3635⟩,⟨(R u78 Z723 78),Z1654,(R u114 Z2796 114),(R Z3925 u76 76)⟩,⟨Z1016,(R u37 Z1913 37),(R u121 (R u114 Z2981 114) 121),Z4049⟩,⟨(R u120 Z1215 120),Z2165,(R u120 Z3299 120),(R u120 Z1215 120)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u78 Z1536 78),Z2487,Z3690⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1749 100),Z2851,Z3987⟩,⟨(R u21 Z1053 21),(R u37 Z1974 37),Z3105,Z4086⟩,⟨(R u57 Z1245 57),(R u37 Z2281 37),Z3322,(R u57 Z1245 57)⟩⟩,⟨⟨Z462,(R (R Z1576 u15 15) u27 27),Z2613,Z3813⟩,⟨Z883,(R u100 Z1846 100),(R u120 (R Z2911 u116 116) 120),Z4007⟩,⟨(R u85 Z1104 85),(R u120 (R u100 Z2043 100) 120),Z3178,Z4118⟩,⟨Z1327,(R Z2351 u14 14),Z3489,Z1327⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
