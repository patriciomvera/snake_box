import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2741017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125355600674856) (lf 57349) (lf 57349)) (lf 26391030841352) (lf 1679555) (lf 9445818464107210014896)) (node (node (lf 9740061023700435124228) (lf 15301697636) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1450033) (lf 5839151123) (lf 9445881521099734106302)) (node (lf 12147925139) (lf 9076653869361651925142) (lf 106993846205060452603936802) (lf 3309873)) (node (lf 417827) (lf 17114325175) (lf 110016382146554406048989228) (lf 10939924496))) (node (node (node (lf 1089541) (lf 131953475846196) (lf 1089541) (lf 1089541)) (lf 483375) (lf 3984911095072614285324) (lf 2056419)) (node (node (lf 13758734477) (lf 138554572243056) (lf 13758734477) (lf 13758734477)) (lf 132503030849681) (lf 47834259308566) (lf 3293443)) (node (lf 10256777044238822162438) (lf 8254906427) (lf 1062977070777794724) (lf 3227973)) (node (lf 88255274378863047984037892) (lf 565315) (lf 1957999) (lf 1335320))) (node (node (node (lf 11074183301) (lf 786499) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 7449862223) (lf 17114833147)) (node (lf 1187857) (lf 3691405331) (lf 68725987057741) (lf 3326229)) (node (lf 1269907) (lf 12685107381) (lf 9076843046387410583718) (lf 3260753)) (node (lf 1368103) (lf 125907840311429) (lf 140203907735759) (lf 11275624488))) (node (node (node (lf 13355786375) (lf 786518) (lf 13355786375) (lf 13355786375)) (lf 3288719375) (lf 53331750412305) (lf 141304224653533)) (node (lf 1543675923) (lf 846777897163571364) (lf 69825364451415) (lf 3326245)) (node (lf 14966546583) (lf 1432213954964701230) (lf 876643) (lf 3342691)) (node (lf 127005875314855) (lf 14027382921) (lf 62129789829200) (lf 876579)))) (node (node (node (node (lf 286727) (lf 131952670539816) (lf 286727) (lf 286727)) (lf 101716168319113) (lf 1925327) (lf 9445818463007429755056)) (node (node (lf 92918464454789) (lf 139653278580836) (lf 92918464454789) (lf 92918464454789)) (lf 26941055115281) (lf 1810643) (lf 9408965512754617893054)) (node (lf 1220741) (lf 12416639157) (lf 55531981545509) (lf 3244349)) (node (lf 1466531) (lf 17248542897) (lf 132507057823949) (lf 9664225296))) (node (node (node (lf 1409392645) (lf 13087719478) (lf 1409392645) (lf 1409392645)) (lf 1433773) (lf 15906480325) (lf 1859763)) (node (lf 1216014783430656015) (lf 11879686289) (lf 6241869907) (lf 3211529)) (node (lf 18143619768341) (lf 16845873339) (lf 56631493189671) (lf 3227975)) (node (lf 125905692598437) (lf 1614019) (lf 69826572574799) (lf 548888))) (node (node (node (lf 1006706695) (lf 15435874371) (lf 1006706695) (lf 1006706695)) (lf 11879686309) (lf 14966989007) (lf 17114816699)) (node (lf 2951695233922430500872) (lf 12148170899) (lf 1810651) (lf 3195163)) (node (lf 10403094669) (lf 16980091061) (lf 15638257893) (lf 3277139)) (node (lf 56628540153895) (lf 47834057990151) (lf 140203773452463) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 1925206) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 12396644407632502292496) (lf 1139548160517701820)) (node (lf 10134659219) (lf 846777897163456660) (lf 17114587343) (lf 3260711)) (node (lf 104463940632718) (lf 17114325179) (lf 1925347) (lf 3342701)) (node (lf 127005338427527) (lf 1712325) (lf 62129655382064) (lf 16107044899)))) (node (node (node (node (lf 1335429) (lf 12080144436) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 1679437) (lf 811091)) (node (node (lf 1155085) (lf 138553901154406) (lf 1155085) (lf 1155085)) (lf 11215841098488869093392) (lf 1810581) (lf 17249050865)) (node (lf 30238247673875) (lf 101717040857256) (lf 55531914428452) (lf 3211583)) (node (lf 24741763391493) (lf 17248493745) (lf 132507057627309) (lf 125353990062096))) (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 1433763) (lf 8707854109071898083468) (lf 17114783927)) (node (lf 113809185431687) (lf 132503030800529) (lf 14967087323) (lf 3178765)) (node (lf 17593863946260) (lf 1548349) (lf 56631426072614) (lf 3195211)) (node (lf 99517413499013) (lf 1613893) (lf 61029808201775) (lf 15301640216))) (node (node (node (lf 1543626759) (lf 1597547) (lf 1543626759) (lf 1543626759)) (lf 12684992677) (lf 16040714439) (lf 68727732019293)) (node (lf 97316511015053) (lf 29140480991253) (lf 2072797) (lf 3326235)) (node (lf 14832279693) (lf 12685058221) (lf 15638257833) (lf 3277149)) (node (lf 88858040197222780681601030) (lf 12027736546106338197510) (lf 8855513644349823500462) (lf 704547))) (node (node (node (lf 1122313) (lf 15301640288) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 132505178595473) (lf 69827243532351)) (node (lf 12013723795) (lf 34088551858214) (lf 53332689952801) (lf 3195179)) (node (lf 122058542596238) (lf 1564847) (lf 62129722662989) (lf 3285391)) (node (lf 1384489) (lf 1712265) (lf 141303419347177) (lf 17046683683)))) (node (node (node (node (lf 1597575) (lf 125356405981236) (lf 1597575) (lf 1597575)) (lf 385069) (lf 6241755205) (lf 2056439)) (node (node (lf 11611021453) (lf 16912449643) (lf 11611021453) (lf 11611021453)) (lf 97318524493969) (lf 47834326425623) (lf 3195139)) (node (lf 47832447000599) (lf 4094124059) (lf 1062977070778040516) (lf 3326271)) (node (lf 55528088969221) (lf 140750240579760) (lf 139104127393965) (lf 131951059927056))) (node (node (node (lf 13221568645) (lf 138550679928886) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 7449747535) (lf 8389615707)) (node (lf 11745222791) (lf 3691421747) (lf 14967070875) (lf 3211535)) (node (lf 1269787) (lf 1423205656064114732) (lf 131407143297191) (lf 3342667)) (node (lf 6641602578041397330052) (lf 1876165) (lf 110621361574202983892762670) (lf 16107044888))) (node (node (node (lf 4765048839) (lf 16912449603) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 16040714383) (lf 68727664902236)) (node (lf 936845489248256140) (lf 29140413874196) (lf 69825498701915) (lf 3326241)) (node (lf 120958896783500) (lf 69823216705591) (lf 16175145129) (lf 3318163)) (node (lf 100617059377319) (lf 1035941177349128326) (lf 62129856946257) (lf 15301640227))) (node (node (node (lf 22541129293829) (lf 16107044960) (lf 22541129293829) (lf 22541129293829)) (lf 16040452263) (lf 16174948497) (lf 69827176415294)) (node (lf 29138736029715) (lf 101717107859607) (lf 53332622835744) (lf 3326251)) (node (lf 158336117121040) (lf 140200551866551) (lf 68726792429645) (lf 3187075)) (node (lf 26940786647049) (lf 745549) (lf 132507057660081) (lf 11274838056))))) (node (node (node (node (node (lf 155653) (lf 126455112319016) (lf 155653) (lf 155653)) (lf 26391030824968) (lf 1794253) (lf 8892402629997261095088)) (node (node (lf 92918464454791) (lf 15772450916) (lf 92918464454791) (lf 92918464454791)) (lf 26941189333009) (lf 12470404365078690807826) (lf 9445881521099733975230)) (node (lf 1220755) (lf 9076626847213796245654) (lf 15504023779) (lf 3326257)) (node (lf 811043) (lf 17114325167) (lf 110016824881924623630434348) (lf 92368640737296))) (node (node (node (lf 1409359877) (lf 138550545711156) (lf 1409359877) (lf 1409359877)) (lf 483363) (lf 14832771277) (lf 2056403)) (node (node (lf 918828891648401540) (lf 139654083887216) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686313) (lf 51682885550102) (lf 3326211)) (node (lf 12282159251) (lf 4501284810151336230938) (lf 1892455) (lf 3342661)) (node (lf 88255274414894044026257412) (lf 581699) (lf 69826572574823) (lf 11274616856))) (node (node (node (lf 13221798021) (lf 1597536) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 7449731087) (lf 16980599003)) (node (lf 26940249612297) (lf 92484965266054652776169490) (lf 1567305453124927564) (lf 3211543)) (node (lf 1532059) (lf 16980091067) (lf 9076870068535266164902) (lf 3293521)) (node (lf 30239724216359) (lf 15369543813) (lf 140203907735727) (lf 12080021539))) (node (node (node (lf 10134610055) (lf 15301640278) (lf 10134610055) (lf 10134610055)) (lf 7449485359) (lf 62128917192781) (lf 1153060609606910172)) (node (lf 5570207763) (lf 846777897163571348) (lf 69825364418639) (lf 3162407)) (node (lf 12819062927) (lf 1432213954964668462) (lf 1007723) (lf 3178861)) (node (lf 127004935774343) (lf 1908935) (lf 62129789829168) (lf 1925155)))) (node (node (node (node (lf 286739) (lf 138549740404776) (lf 286739) (lf 286739)) (lf 128105521160357) (lf 1794243) (lf 1007715)) (node (node (lf 9731907717) (lf 15435915366) (lf 9731907717) (lf 9731907717)) (lf 62125695672361) (lf 1728661) (lf 141304359002353)) (node (lf 1482901) (lf 101717107974313) (lf 59930162274341) (lf 3309885)) (node (lf 1859747) (lf 12685090993) (lf 132507057823917) (lf 13087408144))) (node (node (node (lf 2483134469) (lf 12214517814) (lf 2483134469) (lf 2483134469)) (lf 1417379) (lf 15906611405) (lf 1728691)) (node (lf 1216014783430647814) (lf 16174686381) (lf 8255152219) (lf 3227913)) (node (lf 13745439023113) (lf 12550824091) (lf 61029808136231) (lf 3293511)) (node (lf 99517145063557) (lf 1630403) (lf 69826572574767) (lf 1597464))) (node (node (node (lf 1543577607) (lf 15436636262) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 16040730831) (lf 16846119099)) (node (lf 2951695242168969052172) (lf 12550856883) (lf 16980353243) (lf 3244315)) (node (lf 12684845197) (lf 1548461) (lf 128108608659625) (lf 3293523)) (node (lf 56627600613383) (lf 56630687883271) (lf 131407143362735) (lf 548899))) (node (node (node (lf 13355901063) (lf 16107044950) (lf 13355901063) (lf 13355901063)) (lf 4228243471) (lf 12396716465226540220432) (lf 1153060608667254972)) (node (lf 10403094675) (lf 1499191) (lf 139652943790286) (lf 3309863)) (node (lf 122056126677134) (lf 12819292335) (lf 2056427) (lf 3162479)) (node (lf 127005875298439) (lf 1908933) (lf 141303419363565) (lf 16107462768)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 5436448837) (lf 811059)) (node (node (lf 1206988890464952324) (lf 139653412798566) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 11216124826914795126824) (lf 1613973) (lf 141304291885296)) (node (lf 47830433718291) (lf 1531963) (lf 59380406452260) (lf 3244351)) (node (lf 55528357437477) (lf 104466222612656) (lf 139104127590605) (lf 126453501706256))) (node (node (node (lf 9463472261) (lf 12214689846) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 1695823) (lf 16577781943)) (node (lf 11745239183) (lf 16174686353) (lf 16846135515) (lf 3195149)) (node (lf 13745371906056) (lf 68723570860085) (lf 60480052314150) (lf 3244363)) (node (lf 125906229502117) (lf 1459208065340948484) (lf 69826438094895) (lf 15435874328))) (node (node (node (lf 2617368583) (lf 1925315) (lf 2617368583) (lf 2617368583)) (lf 11611185293) (lf 13893165199) (lf 68727732019261)) (node (lf 792713258540826760) (lf 33538661720085) (lf 16980353229) (lf 3178785)) (node (lf 103364428988556) (lf 16980091061) (lf 16175145189) (lf 3293533)) (node (lf 88859811120685952419553314) (lf 15503843527) (lf 9372026984762365821102) (lf 1335382))) (node (node (node (lf 13745036271623) (lf 15435874400) (lf 13745036271623) (lf 13745036271623)) (lf 12819243183) (lf 16174948557) (lf 69826438225983)) (node (lf 14161207443) (lf 34088551858198) (lf 53332555735073) (lf 3244331)) (node (lf 999903581216882830) (lf 17114325167) (lf 62129722662957) (lf 3309935)) (node (lf 26940786663461) (lf 1908873) (lf 132507057856721) (lf 17046986878)))) (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 368675) (lf 7315497029) (lf 2023651)) (node (node (lf 13758505101) (lf 16913358972) (lf 13758505101) (lf 13758505101)) (lf 132503030849705) (lf 52232641372183) (lf 3227907)) (node (lf 47832446984211) (lf 8254890043) (lf 1062977070778040484) (lf 3350935)) (node (lf 55528894341157) (lf 140750240546992) (lf 8855504637150434525356) (lf 138548129792016))) (node (node (node (lf 10000375941) (lf 139650191573046) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 6375989319) (lf 8389615675)) (node (lf 13892706439) (lf 3959857203) (lf 9224371956933029675162) (lf 3178773)) (node (lf 155035032051730) (lf 12685107381) (lf 9076870068535266394310) (lf 3178833)) (node (lf 8412526040113757855906) (lf 1613957) (lf 140203907735783) (lf 16912449560))) (node (node (node (lf 2582715319200744800263) (lf 16913031292) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1433647) (lf 8781650092566125265038) (lf 68727664902204)) (node (lf 936845489248256136) (lf 32988905898004) (lf 53332690001999) (lf 3178789)) (node (lf 120958896734348) (lf 69823216672815) (lf 1925227) (lf 3162467)) (node (lf 96218610196615) (lf 1630405) (lf 62129856946225) (lf 15302156388))) (node (node (node (lf 22541666164741) (lf 16912449632) (lf 22541666164741) (lf 22541666164741)) (lf 16040583343) (lf 1080978823360118928) (lf 69826371108926)) (node (lf 29138736029701) (lf 100617327796375) (lf 53332488618016) (lf 3178801)) (node (lf 1335331) (lf 17114325179) (lf 68726792429613) (lf 3219847)) (node (lf 216195324652584968) (lf 745551) (lf 141303419314385) (lf 13087604776))))) (node (node (node (node (node (lf 286725) (lf 11275165736) (lf 286725) (lf 286725)) (lf 101716168335525) (lf 1925325) (lf 9445818464107209818288)) (node (node (lf 9731907719) (lf 131956697071716) (lf 9731907719) (lf 9731907719)) (lf 62125695688745) (lf 1794259) (lf 9445881521099197104318)) (node (lf 12147925139) (lf 9076653869361651826838) (lf 1876069) (lf 3227955)) (node (lf 1351843) (lf 12819341489) (lf 110016824868412175078228012) (lf 98965710602256))) (node (node (node (lf 2483101701) (lf 139650057355316) (lf 2483101701) (lf 2483101701)) (lf 876603) (lf 15906513101) (lf 2056371)) (node (node (lf 1171471) (lf 139654889193596) (lf 1171471) (lf 1171471)) (lf 97318390276241) (lf 1794139) (lf 3350935)) (node (lf 12282159239) (lf 12819341499) (lf 61029808365639) (lf 3162439)) (node (lf 99517413531813) (lf 680003) (lf 62129856897103) (lf 12080021528))) (node (node (node (lf 7231862348606289805445) (lf 15301640259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234853) (lf 4058707078566841466894) (lf 16980598971)) (node (lf 44533509529617) (lf 12282405043) (lf 1567320846287716428) (lf 3227927)) (node (lf 1794203) (lf 12685058221) (lf 9076870067985174806694) (lf 3162451)) (node (lf 56628003282983) (lf 1630279) (lf 132507191861423) (lf 12080930868))) (node (node (node (lf 11208351879) (lf 15435874390) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 53331750395921) (lf 1153060609606910140)) (node (lf 5570224147) (lf 828761849185206420) (lf 12913288357382577635406) (lf 3211559)) (node (lf 14966546575) (lf 12819325111) (lf 1941739) (lf 3195245)) (node (lf 100617059360903) (lf 1630345) (lf 508967238280806448) (lf 1335403)))) (node (node (node (node (lf 9518817198302440767492) (lf 139649252048936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 1925339) (lf 1007699)) (node (node (lf 11342520453) (lf 15772467302) (lf 11342520453) (lf 11342520453)) (lf 62125695672337) (lf 14161584277) (lf 17249067261)) (node (lf 12147925125) (lf 12416639145) (lf 59380406698052) (lf 3326269)) (node (lf 1351717) (lf 17248526521) (lf 139104396091597) (lf 9664380944))) (node (node (node (lf 2483200005) (lf 12214599734) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 14832738445) (lf 1126035161941164210)) (node (lf 9731956871) (lf 11879653521) (lf 6376087635) (lf 3293449)) (node (lf 18143619768329) (lf 16845856923) (lf 60480052543558) (lf 3342663)) (node (lf 125906229469349) (lf 1728707) (lf 69826438291535) (lf 704536))) (node (node (node (lf 2617319431) (lf 876611) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 14027448463) (lf 9372081034554964132026)) (node (lf 2951695242168969052168) (lf 12282388627) (lf 16980353229) (lf 3277083)) (node (lf 14832328845) (lf 16980091053) (lf 16175145191) (lf 3342675)) (node (lf 56628540203047) (lf 12027736550504854511682) (lf 140203773255855) (lf 1335363))) (node (node (node (lf 13356032135) (lf 16912449622) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 16174948559) (lf 2089087)) (node (lf 14161191059) (lf 34638307680295) (lf 53332690051153) (lf 3326247)) (node (lf 122058542629014) (lf 1564855) (lf 1941613) (lf 3211631)) (node (lf 6715398561535624495238) (lf 1613961) (lf 132507192107217) (lf 16912449571)))) (node (node (node (node (lf 1204359) (lf 12080300084) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 6241787981) (lf 679987)) (node (node (lf 1207006484530044932) (lf 16107044971) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11216124826914795126800) (lf 120960373522580) (lf 3162371)) (node (lf 30238247673863) (lf 4228358203) (lf 130307766132901) (lf 3277119)) (node (lf 29139809902597) (lf 1153025970829459632) (lf 139104127590573) (lf 9664552976))) (node (node (node (lf 10000343173) (lf 15772074038) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 5436465223) (lf 2056315)) (node (lf 13892722831) (lf 8855234388183685070992) (lf 14832853147) (lf 3260685)) (node (lf 17593863946248) (lf 68723570810925) (lf 495452590436827174) (lf 3260747)) (node (lf 125905692565637) (lf 1679557) (lf 110620845065368920025317422) (lf 876568))) (node (node (node (lf 2617434119) (lf 16107044931) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 16040845519) (lf 68727731888189)) (node (lf 936828446616682632) (lf 32988906012708) (lf 1826911) (lf 3211553)) (node (lf 120956615032972) (lf 16980091053) (lf 132506789388457) (lf 3342685)) (node (lf 88859811084653856798556166) (lf 13893165191) (lf 9372022478413690945710) (lf 786467))) (node (node (node (lf 22541666164743) (lf 876640) (lf 22541666164743) (lf 22541666164743)) (lf 16040468655) (lf 14027432081) (lf 69827176546398)) (node (lf 7748434236364146507923) (lf 30239925518358) (lf 53332622934096) (lf 3260715)) (node (lf 53328528744465) (lf 2089151) (lf 68727060930637) (lf 3342703)) (node (lf 22542605918217) (lf 1044949476048404616) (lf 132507057856689) (lf 98967321215016)))) (node (node (node (node (lf 1597587) (lf 12080472116) (lf 1597587) (lf 1597587)) (lf 483373) (lf 7315628109) (lf 2023635)) (node (node (lf 11610988677) (lf 17046683755) (lf 11610988677) (lf 11610988677)) (lf 11879702673) (lf 51682885648454) (lf 3252619)) (node (lf 47832446984199) (lf 4228341811) (lf 1044961022799544484) (lf 3178821)) (node (lf 55528894275589) (lf 140750106329264) (lf 9298240007368015970476) (lf 139647641436176))) (node (node (node (lf 11074117765) (lf 704579) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 7449731143) (lf 8523833435)) (node (lf 13892968591) (lf 3557187603) (lf 1810525) (lf 3227925)) (node (lf 155037179535378) (lf 1548475) (lf 9076870068535266394278) (lf 3211601)) (node (lf 8412490009117514285188) (lf 15369543813) (lf 132507192058063) (lf 17046683672))) (node (node (node (lf 10134560903) (lf 17046683715) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 1712209) (lf 68727664771132)) (node (lf 936845489248239752) (lf 99517816152213) (lf 69825498701911) (lf 3227941)) (node (lf 10403111055) (lf 1432179320012849198) (lf 893035) (lf 3195235)) (node (lf 127005338443943) (lf 13356277897) (lf 62129856716849) (lf 15435874339))) (node (node (node (lf 22541666230281) (lf 17046683744) (lf 22541666230281) (lf 22541666230281)) (lf 16040452239) (lf 1728595) (lf 140204578824383)) (node (lf 1243006692703223812) (lf 7010591510958326464662) (lf 1859683) (lf 3211569)) (node (lf 303139) (lf 12819292335) (lf 59930162339885) (lf 9663873040)) (node (lf 26391030841380) (lf 12175328519692063703106) (lf 141303419314353) (lf 11274993704))))) (node (node (node (node (node (lf 155655) (lf 15771959336) (lf 155655) (lf 155655)) (lf 101716705222821) (lf 1695939) (lf 9445818464106941382832)) (node (node (lf 11342520455) (lf 138553766936676) (lf 11342520455) (lf 11342520455)) (lf 62125695688721) (lf 1728659) (lf 9445881518900173848766)) (node (lf 12147925125) (lf 9076653868811560468630) (lf 59930162520101) (lf 3178813)) (node (lf 1368227) (lf 12819308721) (lf 139104396091621) (lf 100065222246416))) (node (node (node (lf 4630585349) (lf 12214362166) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 14832738501) (lf 1859795)) (node (lf 1216014781417381894) (lf 132503030833321) (lf 6376104027) (lf 3178761)) (node (lf 100065692762246) (lf 12685107379) (lf 61029808365607) (lf 3211591)) (node (lf 95119098552453) (lf 811075) (lf 62129856897071) (lf 12214255640))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 14027448519) (lf 17114816731)) (node (lf 2951623176328392572936) (lf 12550840499) (lf 16980353243) (lf 3277079)) (node (lf 14698373275) (lf 1548469) (lf 132506789404901) (lf 3227987)) (node (lf 30239321546759) (lf 56630687948871) (lf 140203773452495) (lf 12214255651))) (node (node (node (lf 13355835527) (lf 876630) (lf 13355835527) (lf 13355835527)) (lf 3154436111) (lf 62128917192721) (lf 1153060609606779068)) (node (lf 3025491222364862709779) (lf 846776247694688404) (lf 17114587355) (lf 3227943)) (node (lf 14966513807) (lf 1564859) (lf 1958123) (lf 3309933)) (node (lf 127005875364007) (lf 15637995657) (lf 62129789599792) (lf 1925283)))) (node (node (node (node (lf 1106053) (lf 100067638165556) (lf 1106053) (lf 1106053)) (lf 8560118009301034123428) (lf 1053962173398220994) (lf 1007667)) (node (node (lf 11342585993) (lf 131956831289446) (lf 11342585993) (lf 11342585993)) (lf 62125695639569) (lf 1810629) (lf 17249067249)) (node (lf 1237015) (lf 12416622761) (lf 59380406698020) (lf 3162431)) (node (lf 29140078370853) (lf 17248526513) (lf 139104396091565) (lf 9664462864))) (node (node (node (lf 4630683653) (lf 125356540198966) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 15906480269) (lf 17114783975)) (node (lf 96216999387271) (lf 16174686377) (lf 4501428942933745877018) (lf 3326217)) (node (lf 18143619751945) (lf 9224227824150620029082) (lf 60480052543526) (lf 3162443)) (node (lf 125905424130181) (lf 1859779) (lf 69826438291503) (lf 786456))) (node (node (node (lf 4764803079) (lf 1925187) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 14966972615) (lf 2072701)) (node (lf 2951695242168969035784) (lf 1482805) (lf 1810637) (lf 3293467)) (node (lf 12684796045) (lf 2072765) (lf 132506789404841) (lf 3178845)) (node (lf 56628540137479) (lf 12027664488512300269574) (lf 9372026984762366017710) (lf 1597603))) (node (node (node (lf 7305658333200028598407) (lf 17046683734) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4058562945784431820814) (lf 14027448465) (lf 69827243663423)) (node (lf 10403111059) (lf 34638307581975) (lf 53332690051105) (lf 3162411)) (node (lf 122058542629006) (lf 17114325175) (lf 68727060930661) (lf 3244399)) (node (lf 8486285992611741450374) (lf 1908945) (lf 141303419363537) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 12080382004) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 7315529805) (lf 67076786634802)) (node (node (lf 9731940485) (lf 16108052592) (lf 9731940485) (lf 9731940485)) (lf 11879702697) (lf 52232641470535) (lf 3187075)) (node (lf 47830433718279) (lf 4094124083) (lf 130307497435301) (lf 3309887)) (node (lf 55528894308389) (lf 140750240579768) (lf 130307497500845) (lf 15771762704))) (node (node (node (lf 11074084997) (lf 131953610063926) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 6376005711) (lf 8523849851)) (node (lf 113811198713999) (lf 1466419) (lf 16846151899) (lf 3162383)) (node (lf 17593863929864) (lf 1423171021246464044) (lf 128108608413863) (lf 3293515)) (node (lf 125906229436549) (lf 15369609413) (lf 110621361578709332567638062) (lf 1925144))) (node (node (node (lf 4764917767) (lf 16107724912) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 14966972559) (lf 68726792364093)) (node (lf 7674638247921714299016) (lf 32988906012692) (lf 53332690034775) (lf 3244321)) (node (lf 120958896783508) (lf 1564735) (lf 15638241449) (lf 3211615)) (node (lf 88859811120685952352403462) (lf 15503777927) (lf 1974385) (lf 1335392))) (node (node (node (lf 13745036271621) (lf 1925216) (lf 13745036271621) (lf 13745036271621)) (lf 11745419407) (lf 132505178579089) (lf 69827176546366)) (node (lf 1220629) (lf 34088551759894) (lf 53332622934048) (lf 3309867)) (node (lf 158331889188880) (lf 12819325111) (lf 68727060930605) (lf 3252619)) (node (lf 26940786663433) (lf 647245) (lf 141303419347153) (lf 100066832859176)))) (node (node (node (node (lf 873787397950718084) (lf 15772057652) (lf 873787397950718084) (lf 873787397950718084)) (lf 385059) (lf 6241755149) (lf 2023603)) (node (node (lf 13758472325) (lf 17047576702) (lf 13758472325) (lf 13758472325)) (lf 16174686383) (lf 51682885648406) (lf 3260675)) (node (lf 10256632912558071889926) (lf 4228341787) (lf 1062975421309026468) (lf 3195205)) (node (lf 88253503491431971867082756) (lf 1597507) (lf 9298226494919463764140) (lf 286744))) (node (node (node (lf 13221601413) (lf 1597526) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 5302181903) (lf 8523833403)) (node (lf 927837190414786694) (lf 3959873587) (lf 68725987057755) (lf 3277077)) (node (lf 155037179789339) (lf 16980091067) (lf 8781695141208057757862) (lf 3244369)) (node (lf 8412526040113556504708) (lf 15369609413) (lf 132507192058031) (lf 11274616867))) (node (node (node (lf 11208302727) (lf 17047249022) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 62128917192783) (lf 68726725247036)) (node (lf 1204243) (lf 101716973625493) (lf 69825498701903) (lf 3309861)) (node (lf 12819062935) (lf 1432213954964701238) (lf 909419) (lf 3228003)) (node (lf 100616656707719) (lf 1712327) (lf 62129722499121) (lf 15436374118))) (node (node (node (lf 9739988966106397196292) (lf 126459138850916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8781505959783715618958) (lf 6107619411) (lf 9445881521099734106334)) (node (lf 1243022085866012676) (lf 9076653869361651925158) (lf 6913040483) (lf 3260721)) (node (lf 319523) (lf 140200551833775) (lf 68726792233005) (lf 9663963152)) (node (lf 22542538801160) (lf 1695949) (lf 9445818464107210014928) (lf 11275075624))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x229e1e384db0939 0xc12454c4d10cd1 0xc0217ec2fd0c3e 0x6ac1744305858a) (w 0x18dc33c48ab820e 0x9441298152915b 0xda41b98238915f 0x22c6306867886d3)) (q (w 0xbd2459c55107e9 0xbc245ac5310c26 0x684113835b0386 0x1a5c34e86db0de6) (w 0x22de00686950d36 0x14f245cc27d017d 0x19da45dc61f0c52 0x183c17948bd8b46))) (q (q (w 0x230630a849e917f 0x54a461c2b905e5 0x1ba2462c1410202 0x161c40c46e98ee2) (w 0x8e2463c8211046 0x14b2464c36706e2 0x1a3433348cb89fe 0x1dec39848cd8c82)) (q (w 0x23461c082fc919f 0xc02469c6110a21 0x1e8a46ac6310702 0x19d246bc7a7061a) (w 0x236e24e88d98c1a 0x199246ec30f0f45 0x220c11c48df8c82 0x23860c281a5035a)))) (q (q (q (w 0x47a364c77b0d91 0xa8c11c411f8d86 0x9ac13382f08d87 0x238e15c82d884cf) (w 0x239625e856d0cd1 0x1992473c5870cd5 0x1d6439b48e98c4a 0x23ae11383fd0dee)) (q (w 0x23b62b385c30471 0x23be08282c905c5 0x236a478c105003d 0xe5221fc43f0886) (w 0x6941744443855e 0x23ce1a4866691b7 0x1be611386a50df1 0xbf247ac6310601))) (q (q (w 0x144247bc36d03be 0x191411c48f98c26 0x1b163bb86c491f7 0x23f6269858d0cd5) (w 0xb8a47fc141003d 0xbf2480c10b06a6 0xde411c490383b2 0x2416315849486f3)) (q (w 0x241e0d683b905ce 0xe72484c56d0cd5 0x19e2485c2af0d22 0x1bdc113490d8c7a) (w 0x243e2d1867a8def 0x24462a881e30429 0xe6a489c4510ba9 0xa9c3044915855e))))) (q (q (q (q (w 0x22c424f49178b1e 0x156415782149233 0x23c608688f09237 0x197248ec2b905ad) (w 0x65c16a491f8c6e 0x248e25c84ea9243 0x24960b88169089e 0xb6a493c3b90a39)) (q (w 0x183c32e492981ee 0x24b626e849c9257 0x24be1fe88cf0ed9 0xae417849318b6a) (w 0x24d63bb869a9267 0x167249bc00d0de6 0x24e628c851d04aa 0x1cca49dc19703f9))) (q (q (w 0x24d61fe800d126a 0x13d249ec56d0cb5 0x1894344493f8982 0x250e2b785e89283) (w 0x1cca4a2c2b905a9 0x182c28749478eee 0x252e2c985189293 0xd0e1a183550471)) (q (w 0x1a8a1aac1970a21 0xb2407a46a38d4a 0x2536165862c8d4b 0x8e24a7c0ef024d) (w 0xcc41cc49518596 0x111c2c8840e92a7 0x111e1d586070c02 0x8e24aac11905ed)))) (q (q (q (w 0x46425149578c92 0x256e15c82f492b3 0x23224acc4dd12b1 0x25761ce839b0696) (w 0x324afc46709f1 0x167a34dc69d0d36 0x1a763008607084a 0x4d24b0c3310cb9)) (q (w 0x106c32c496380fa 0x79c4a8830092cb 0xb141704967830e 0x25ae0ee823892d3) (w 0xe4a4b6c14302b1 0x24dc113496f855a 0x25c62b68658926f 0xbc2379c6f3044d))) (q (q (w 0xd5c34449738c26 0x25de305850c92eb 0x8e2399c73307f9 0x1a221a8c3510676) (w 0x1894173497989aa 0x25f60a284ba92f7 0x4da4bfc64709ce 0x944171498180e2)) (q (w 0x261615b82e69307 0x19e24c3c5950a35 0x1a5400649898c1e 0xdb41c946958d2e) (w 0x262e08c84a08d2f 0x128a4c6c36f0d01 0x15ac4ab498f821e 0x25e631a897892af)))))) (q (q (q (q (q (w 0x1e324c8c4e70d11 0x45409a499380fa 0x265e0ca81fe932b 0x4da4ccc6410d01) (w 0x46417a499b81f6 0x128430a82f4933b 0x14724d0c119133f 0xe0434449a38786)) (q (w 0x269e0a08156934b 0xb5a4d4c09901b1 0x25c47f49ab9256 0x124c247815b02ae) (w 0x124e26e84f4891f 0x13ea47fc3c5131d 0x3ac0b9498f897a 0x1ff426e880c82e7))) (q (q (w 0x121c166862c935b 0x26c623f892c935f 0x26ce081814101e9 0x5c24dac487059a) (w 0x1a224a7c16f129e 0x5140ab49b786f6 0x3ae075816a9373 0x18b24ddc56f0cb1)) (q (w 0x196a195c32d0656 0x1d5a196c577066a 0x139627283fd119e 0x2fa3abc649136d) (w 0x16ac33a48cf84ee 0x26f6309850e936f 0x109430049bf85b2 0x184429649c18c0e)))) (q (q (q (w 0xd424e2c4a11387 0x271e1cd8397053a 0xe5c1ce82a906d1 0x272e05980da9393) (w 0x8e24e6c5a30ce9 0x226c1a849cf8b92 0xd2c11c49d18692 0x13fc29749d3867a)) (q (w 0x1c7e3bd871e93ab 0x23aa4ebc4510ba5 0x14c24ecc5ad0b5e 0xeac47849db8c22) (w 0x2776281853c91e3 0x27524efc1c90a65 0x168c29749e18b46 0xe741b589d293c7))) (q (q (w 0x182c29649e58736 0x27a631b867493cf 0xe5c1ce82ab1191 0x27b62b7865a93d7) (w 0x27be2d083c50a89 0xe6a4f8c10f0605 0xd141a888c904e2 0xe7415488c893e7)) (q (w 0x2cc13f49f5872e 0x27cc464829d13ef 0x27ce4fa834506a2 0xd941b582ab0471) (w 0x15024fcc397073a 0xbfa4fdc1c1078a 0x276c25049fd83ce 0x27fe0a1832e93b7))))) (q (q (q (q (w 0x2806318836f05fd 0x55a501c3b10a21 0x1842a04a058286 0x281e2d189e880c3) (w 0x32504c62905c9 0x18bc29e46a38d46 0x283631b86589417 0x283e451828f0f39)) (q (w 0xde2508c0ad01b5 0x6dc172437986fe 0x28562b686049427 0xb924fec63313f9) (w 0xd5c17e49839306 0x168c2f14a178382 0xbf413b81709433 0x9c417e4a1b86fa))) (q (q (w 0x287e01e815a943b 0x19a2510c4ff0a61 0x1ee2511c56d0c6a 0xc12512c77d051e) (w 0x116a182c36f0c62 0x255c3404a27816a 0x1e6c14788a09453 0x17c03280d29457)) (q (w 0x16241db8518945b 0xd0c13a8998945f 0x28ce31286809463 0x28761b58a1d0735) (w 0x255a51ac6370ced 0x28de34386830b86 0x251e1fe89470e41 0x1a0a51cc6210a3d)))) (q (q (q (w 0x28ee4ab823906f6 0x1a1634286190d0d 0x1a1e01e82530379 0x233a45cc4591171) (w 0x61434348cf80ca 0x19362b5864c8d0f 0xf622eac5670ba9 0x159c2e843d98756)) (q (w 0x173e2b385ce8ba3 0x7ba0f6c18703d9 0x159c2e941ef830e 0x166e2b2859a8ba7) (w 0x167a2cec5650b39 0x6140de459f8aca 0x6e60c281b8837b 0x6ea0dfc185037d))) (q (q (w 0x159c48941bb830a 0xc1618483049227 0x16124ebc56713ad 0x15742c145858aba) (w 0x16062ae85808b07 0x75a0e8c17f03a1 0x5fc0e941d782fe 0x7560bf81d483a7)) (q (w 0x120a161c1810585 0xe8c1e74483874a 0xf361d183cc879f 0x67a1e8c3a307a1) (w 0x157c2db419f82fa 0xece1d083b28b6f 0x16d22dcc55f0b71 0x158428045b58abe))))))) (q (q (q (q (q (q (w 0x6860be81a08a03 0x23da0d1c17d0345 0x21c48848f7824a 0x259e31989669223) (w 0x10fa223c22f088d 0xe3c518443f89c6 0x27662af89d89463 0x22da247c3a9091d)) (q (w 0x1a8400648b782fa 0x1a6634c800c8d43 0x89a006c69f0019 0x1bc4113469f8dde) (w 0x89e37a82268ddf 0xff2161c7050585 0x1cc41fe46f18e5e 0x1c1639a83fc8deb))) (q (q (w 0xff2397c73707f9 0x1d2c24143fd8e72 0x1cd63a384828e63 0x120a39bc7490905) (w 0x1d1424147398e9a 0x1d163af85008907 0x14023a3c7610a01 0x1d6c28047498eba)) (q (w 0x1c3e3bc870e8a03 0x1b8a35bc7790d6d 0x1de439246e38ef2 0x1d2e3bc876a8e4b) (w 0x1bc234fc7790d3d 0x1de424146f18ef2 0x14063bc85008907 0x1d92359c77b0d65)))) (q (q (q (w 0x1dec34c474d8ef6 0x1bbe3bd86ee8d33 0x1d2237ac77b0de9 0x1ddc35547498ef6) (w 0x1af63bb86bc8d57 0x1b9a36ec7770db9 0x1ddc39046e78eee 0x1ca63bb87288e43)) (q (w 0x1cd2161c7770585 0x1ddc3a247358eee 0x1ad63b886b48e8b 0x1d0237fc7710dfd) (w 0x1dc400647418ee2 0x89e3b88226801b 0x1ab2382c7710e09 0x1d6436746ad8eb2))) (q (q (w 0x1cae3ac872a8d9f 0x1d4a3a1c7590e85 0x1d6435047538eb2 0x1cbe3ac872e8d43) (w 0x1c62398c7590e61 0x1c6c37047198e36 0x1b4638d86d08dc3 0x1aba376c71b0dd9)) (q (w 0x1c6c36046af8e36 0x1c3638d870c8d83 0x1c0a36cc71b0db1 0x214c00f47038e36) (w 0x101e203801e8e37 0x7a1d6c3ad003d 0x214400f43a98752 0xe7e1cf801e8eb3))))) (q (q (q (q (w 0x7a1d5c3ab003d 0x100400f43af875e 0x102e205801e8803 0x7a3adc7fb003d) (w 0x216c00f475d908e 0x1d8642f801e8ebf 0x7a3b2c857003d 0x20a400f476b907e)) (q (w 0x1dde425801e8ee3 0x7a3bcc7ab003d 0x204c00f477b9086 0x7e3c5801e8f57) (w 0x103a00ec01d081d 0x4c207478b8f9e 0x6600c840e8027 0x1c6a207c7e70f15))) (q (q (w 0x1f943ac471b8fce 0xe7e3e6839e8eb3 0x23da1d7c18b075d 0x60c3a3478b861a) (w 0x14060c185008e8f 0x1d123a4c1830e91 0x1f043ad47458306 0x1d763ed875c8eb7)) (q (w 0x1d823afc7ef0ebd 0x1fac3b247618fe6 0x1dae3e9876a8ecb 0x1dda3b8c7c90ee1) (w 0x1e843bc47778fbe 0x1dee3eb877a8ef3 0x7a3d5c7c50f55 0x259c17e401f8f02)))) (q (q (q (w 0x1f3e1c28a308f03 0x144a3fdc197137d 0x23e416a4813832e 0xaec49b4829832e) (w 0xb5c0ca883f857a 0x26f416a484385b6 0x212e3198540908f 0x9240df485183c2)) (q (w 0x78c2a889110426 0x215e1bc88f490a7 0x216e41085a31035 0x14f242fc1ab05c9) (w 0x140c2dd88f783c2 0x80a47cc6310aaa 0x259e147891180fa 0xd0c3e783730735))) (q (q (w 0x1f3e1b5839a86e7 0x12524dec4d10ccd 0xdcc1cb49bf8762 0x27b4307892086e7) (w 0x28f602082e09463 0x1bc40cc871d0765 0x196251fc50f0a1a 0xba2520c50f0c16)) (q (w 0x93c47d4a438216 0x24da47dc66b0cce 0x1a0a522c1c50396 0x7040fe4a478c82) (w 0xa7411c4a49831a 0x44434d4a4b8552 0x168c0e4852e949b 0x13644864a4f89fe)))))) (q (q (q (q (q (w 0x117c23183fc921b 0x294e31e84ae94a3 0x294452ac63d0ce9 0x166c312866894af) (w 0x1a1c04c809b05ce 0x15c42f04a5982b6 0x295626c8a5494b7 0x17a252ec1c913a9)) (q (w 0x27fa472c4fb11ca 0x292c3228a5f858e 0x19cc27c4a618732 0x157c2f14a638bce) (w 0x5f40fe4a658aba 0x2b43b84a6782fe 0x1cbc3b3858494d3 0x1ec03a86a294d7))) (q (q (w 0xafc08882f294db 0x71c0e186f90d46 0x80c10081990326 0x29c616082f294df) (w 0x29b45374a738222 0x11041fe4a6d94e6 0xd7c110836294df 0xdb41ba883a86bf)) (q (w 0x1994215859a86c7 0x29de30a82f294eb 0x199a53cc0710405 0x42c52c4a7b8c8a) (w 0x5d453ec78d09a2 0x1afa53fc5d703e2 0x3607f8115001a 0x143428781990765)))) (q (q (q (w 0x1bc43a784c49503 0x14c2542c4a71507 0x4341cf4a878392 0x119c53e4a89820a) (w 0xff2545c5d703e2 0x107422084a714da 0x13e42f485e714c6 0x2a2c5328a6709f6)) (q (w 0x218c41e8a7f10de 0x13541ba868494c7 0x12f42f184f70b42 0x190446f86670ada) (w 0x298e53f8a630d1a 0xc0c30c84910cd1 0x95409881c1021e 0x1040de80f703fa))) (q (q (w 0x7c44b482e3031a 0x298c41582c514fe 0x298e531882b0612 0x29fe27f85a30a59) (w 0x19d2531c35314c5 0x2a2e2f08a239446 0xbd2546c60f05e1 0x643b04a8f838e)) (q (w 0x372548c89f0026 0x2a5604b8a938116 0x284254bc68d148d 0xdd41cc4a11810a) (w 0x1c6431f835c9533 0x4c23780dc9537 0x34a54ec0970116 0xc0254fc0ad0132))))) (q (q (q (q (w 0xc2434b4aa18612 0x15742af85e09547 0x60c28787d8954b 0x4545264aa782fa) (w 0xc240c68968949b 0xe9c42288270a22 0x168c2f04aa98742 0x175c0f88a7c9557)) (q (w 0x298e1a98a63051e 0x216453ec56f0a19 0x2ab61d083a7108a 0x15742b1865b1131) (w 0x2ac631b89ec955f 0x1a7c559c707066d 0x1a4a55bc31b156b 0x2ae61ce839306de))) (q (q (w 0x1c5255dc6f11565 0x2af618a8361044e 0xff42f3844109f1 0x28fa55fca6514a2) (w 0x2ada51fc60b0c72 0x2ade32f86590ac6 0x19da560c5630cb1 0x1cbc27286f7062a)) (q (w 0x144c03d83b29587 0xc544564ac58406 0xcda563c5b90df2 0x2b140c98ac70442) (w 0x1c743b68a8109fe 0x2afc37886f50e1a 0x196425f84f309da 0x117c2318a3f13da)))) (q (q (q (w 0x299c2b785e90bc6 0xafc30b4a3f94ca 0x2b1e31d865c957f 0xfa41f680af01b5) (w 0xb2424a82390ed6 0x264173862b058e 0xd1c0ad8687012e 0x1e3455b84bd0216)) (q (w 0xa0414782850516 0x1f4c43481f1059e 0x28fc431856f0fa2 0xb3c556886310da) (w 0x71429740af94c6 0x98c33b4a3f8b4e 0x16843024a6384be 0x2b2e07b81369593))) (q (q (w 0x2b3637887630b05 0x2b3e2ae8241082e 0x2b32568c07b03fd 0x23241cc4acd8aba) (w 0x9745468a6295a7 0x1a3c54c4a8d84be 0x2b5e2da867495ab 0x2b6614a869f0df5)) (q (w 0x1cea56dc02f0a25 0x2b7e2358add8de2 0x2b64570c35905e1 0x144c309823d03e6) (w 0x2a02571c4130a1a 0x1cf438f86f5074e 0x160a540cae308d6 0xafc5704ae38482)))))))) (q (q (q (q (q (q (q (w 0x1d8c288869f03e6 0x160c3e583a1074e 0x1c8a566c55d159a 0xe8401783b30d46) (w 0xe9c0cc893495c3 0x2b8428685130ac2 0x38408a8acd154e 0xb1418482e2926b)) (q (w 0x24d626c8934959b 0x2b9634a86bb01fd 0x291a4fbc37d13ed 0x6344c24ae78702) (w 0x158428749858c2e 0xc7416186f295d3 0x4dc49a81348587 0x2a0403e828908ca))) (q (q (w 0xa2654684d9086e 0x15e414a870307f9 0x1964531823f0aba 0x18dc48f84d909be) (w 0x97c12e82f68e07 0x2b6418b8616926b 0xe943e5884d074e 0x247c3818a63047e)) (q (w 0x97c178484d8c6e 0x2b062ae8ac09503 0x3fa575c34715a9 0x1aec36381210002) (w 0x2aa407086f10e0a 0x213403e8137026a 0x13ec21b8ac1059e 0x15e448f833109b2)))) (q (q (q (w 0x185a363c6370cb2 0x2b0c15f85b509fe 0x2aa6397877311d6 0x2b0e0bf817d03fd) (w 0x2aa638287371551 0xe941d389850a21 0x4545618ae11552 0x4dc09a80f701c2)) (q (w 0x15e4363884d00fa 0x19645318331047e 0x2bc31b891f09b2 0x1b1e27d84371582) (w 0x1962426c23f0cbd 0x26162bc841312ee 0x14c2554c5070c2d 0x9744ea4aed80ae))) (q (q (w 0x13fc2874aef84c6 0x10ec220852c95e3 0x2bd61a48acc95e7 0x31a576c05515d9) (w 0xbc2884af7812a 0x104c1d94af98332 0x2bf620b8ae295f7 0x2b4e3f9889f15a5)) (q (w 0x143257fc5bb0c0d 0x66456d4b0189fe 0xc241a4896895b7 0x2c1637e82949607) (w 0x2c1e1fd83f908d5 0x20da584c36f0729 0x144a585c8390d22 0x120a586c419083a))))) (q (q (q (q (w 0x8e2587c4a901c6 0x163c4644b118132 0xb9c31286669627 0x2b8c37c8768962b) (w 0x157c33a4ae38aba 0x1a444514b178ac6 0x1a3c4524b198d1a 0x3258ccb191142)) (q (w 0x3609a81370222 0x180a58dc5bb0d09 0x13fc5764b1d88f2 0x2c8623c83f4963f) (w 0x120c58780e50265 0xc5432d85070c2e 0x2c5c37d8ad9063a 0x5d42778295115a))) (q (q (w 0x8f431b8a63097e 0x13b42308ad6961f 0x1bfc04a8295018e 0x1aec35f874b0d6a) (w 0x2b9407f8051163e 0x2c3c09a813701c2 0x130411e81f90332 0x19d235fc63714c6)) (q (w 0x1d2e26f84f90872 0x196a56bc55d15d1 0x2aa2574c57b047e 0x25dc32d46518ca2) (w 0x2a861628aa092ef 0xea2587c0e115c9 0x25245744b238086 0x79c1834b258af6)))) (q (q (q (w 0x265603a8994964f 0x1d72594c02d03fd 0x2cae009801d0032 0x80a426c2411099) (w 0xbd2596c19900f6 0x1545874b2f83ea 0x299c1008135026e 0xd243f789d0961f)) (q (w 0x2cc6347839893a3 0x3741b583651621 0x42c24a4b118726 0x2cd61ab86789667) (w 0x228a591c1851645 0x19da59bc79d0566 0x11c406c4b398c7e 0xaac1cc4b3b816a))) (q (q (w 0x2cf63478375146e 0x2cfe39787670b01 0x18225a0c7750b69 0x14f2589c3991626) (w 0x21aa5a1c5bf03ce 0x2d161408aeb95d6 0x2bac03e82b30f19 0x21ac59682cf161e)) (q (w 0x2bae4318b45107a 0x7400980190ed5 0x195c1914b4590d2 0x2ba4475851306b2) (w 0x130431b8a8d0d7e 0xacc06d46bf897e 0x2cb4587807d0f1a 0x1dac5a280bb0d7e)))))) (q (q (q (q (q (w 0xeec1da83e907da 0xadc31584950762 0x4e40a2814105ce 0x20ac0ad81570d0e) (w 0x12f41a3810b159a 0x1f4443581f1059e 0x18dc3a58867107a 0x1afe575886f10c6)) (q (w 0xcc4574c10b1599 0x29b41ac8336968f 0xcdc5a3882a866f 0x15ec39783fd0e16) (w 0x196426c86c7130a 0x1afc27b84fb123e 0x1f4416786370e96 0x2bac4378867107a))) (q (q (w 0xe5235fc863015e 0x32363c30906d6 0x36a006c13715b6 0x1f43c6846d016e) (w 0x1b1c415800d00e2 0x190c5a28239053e 0x15b42c6858f0c8a 0xb3c25e866b0cce)) (q (w 0x20f43e887d310d2 0x36348834910c6 0x2de184836d0729 0x2b3c05b82891055) (w 0x219c41e87d10502 0x13ec21b86910692 0x21b400684f709b2 0x2bac437886310d6)))) (q (q (q (w 0x14dc5108864816f 0x181c22d81c1078a 0x23242e280bd04fe 0x19143218b450472) (w 0x19ac333858d0b1e 0x134434887d310d2 0x13dc26a886b0692 0x2c3a144c4fb08ba)) (q (w 0xa24159878d00fa 0x2cb441e886b059e 0x1afc436800d016e 0x3643180af10d6) (w 0x11c424a83eb0c05 0xb9c2cf8b450c56 0x1a1c04c809b028a 0x1684085815b02ae))) (q (q (w 0x193c25e84ef0cea 0x1c2c19b40b78c6e 0x1364381872f07fa 0x15ec2bc891f09be) (w 0x2ad2144c6370cb2 0xa24456835906b6 0x2dc48f86590af6 0x1f440f882cf0c6e)) (q (w 0x2b544378867107a 0xacc1a38aa31056 0x218c43581750f1a 0x19dc2388ac8816f) (w 0x134c2658635168a 0x23242c7866b0cca 0x21b43488a6106ae 0xacc56a886f016e))))) (q (q (q (q (w 0x340ba878d068e 0x2bc43588690fa6 0x2be3108688801b 0x19a205bc1c103fd) (w 0xda451b42898c8a 0xda451443378d1e 0x14de34782ab053e 0x2ba235fc4ff0a21)) (q (w 0x105c32c46c7868e 0xbdc3398a5c8e07 0x298615983989453 0x1a4415984791625) (w 0x15342dd89c094db 0x270634785bb0a6e 0x35255ac5a10ce9 0x2c8a564c0b508e2))) (q (q (w 0x188429d4acf8032 0x137c26c872e95d3 0x137c26c873295d7 0x227c00e8a90961f) (w 0x2c4e26a84f89523 0x27cc4e3827b06a1 0x119427d49c793ea 0xaac14f823893e7)) (q (w 0x6240c282e0968f 0x1e625a5c3471693 0x1d925a6c897138e 0x2d3e44b801d0032) (w 0xb9a209c4130a19 0x18e432c4b518216 0x14ec13c81ec96a7 0x28f41714b558a82)))) (q (q (q (w 0x2d5e0e481fc947b 0x178a326c4b30c99 0x2d6628789d503e6 0x3625adc09b02b5) (w 0x1a025aec2a10166 0xb9a5afc5c30706 0x2d625b0c6870c56 0x13e25acc4ff0b46)) (q (w 0x73c17a4af395e6 0x1bcc3508a4d16c7 0x10d42964b658dee 0x2bce5798b678872) (w 0xce06d803301b1 0x67a5b4c1d905fd 0x16842974b6b848a 0x2dbe28b849496db))) (q (q (w 0x178a5b8c44f07b1 0x135424e4b738ade 0x2dde2c3866296eb 0xdce1b7863106e5) (w 0xcfc1a18b470f9d 0x15bc4bb49f993f2 0x18bc2dd853696f3 0x18602f80608a6f)) (q (w 0x14325bdc5890c11 0xdca5bec4ff0ada 0x14e40f743738d1a 0x266229cc06d04f2) (w 0x1a444fc4b7f8d1a 0x2e06059816893f3 0x13ea5c1c4670bd1 0x282428e4b8588ce))))))) (q (q (q (q (q (q (w 0x2e1e24284949413 0xe4a5c4c631152d 0x15bc5064b8b8552 0x48c092875a971b) (w 0x35e02e80d6971f 0x79c2e48a331401 0x2e4e03481ee9723 0x2e5619e8a4b12b9)) (q (w 0x2e5e1a784d11199 0xe525ccc5a90ce9 0x10fc2224b9b849e 0x111627f8a7c887f) (w 0xe4a5cacb9513e9 0x9c40f74b9d9496 0x284e0838a12973f 0x2e8625f84d709ed))) (q (q (w 0x2e8e1d283a31315 0x2c8a5d2c5030c59 0x125417482e30592 0x2ea615c8616974f) (w 0x1ea25d5c3a7074a 0x170c3424bad9316 0x2ec61a78666975f 0xe941d18bad1079)) (q (w 0x2ece1e9853a975b 0x19fa5dac62f0b8e 0x24b233fc62f0b76 0x2afa5dbc3a50746) (w 0xe8c2504bb98636 0x11340b84bbb874a 0xe9c1d08354977b 0x2f0612a81b8977f)))) (q (q (q (w 0x2a1a5e1c34f0cd5 0x14425e2c3a70746 0x83a5e3c3a70742 0xd1c1734bc98ab2) (w 0x209e5d688269797 0x17045d6c4e90d09 0x2f3e1578ad4979b 0x1654320834d0cc9)) (q (w 0x2f4e36e81a097a3 0x14825eac503124d 0x2edc4204bd78772 0x2f6e2d0852c97b3) (w 0x12725eec1b71345 0xbca5efc3a50746 0xee428c4be18232 0x2f96158860697c7))) (q (q (w 0x257a5d1cba30f51 0x14c44244be782ea 0x2fae157860897d3 0x14725f6c2590b39) (w 0x112c3424bef8a06 0xe8c2964bf18892 0x3725f9c5a3074e 0x2fde23b8bf58136)) (q (w 0x18025fcc46d0c0d 0x1af43844bfb8896 0x2ff61eb853a8e13 0x189c28e8bc10a31) (w 0x2ffe0f082129783 0x18ac600c381060d 0x9a42db4c038c62 0x2e6e5cd88de980b))))) (q (q (q (q (w 0x75a603c4a11079 0x94c0dc4c098dce 0x16840e085349817 0x18843148689060e) (w 0x209c31883a70746 0x7040f08be88a6b 0x2fa641383a70746 0x3002606c6311349)) (q (w 0xd8c5c44c018c62 0x127449684d510ba 0xe941d1883d1082 0xe7a5c4c82705d6) (w 0x18a41668927035e 0x21741b188f50f16 0xe8c250892d021e 0x209c18682eb074a))) (q (q (w 0x3743c44c0f8aae 0x10940fe89670502 0x6e442a8939007a 0x14640c68255066e) (w 0xee442787cd124e 0x209c31887a90ff2 0x140c29a88489823 0x12540e08c028a6b)) (q (w 0x10401b842b1822 0x95419b81b91272 0x213c3e689270a32 0x209c18286310772) (w 0x16844a08c009807 0x2506298852d0382 0x14d460185491092 0x135442e83630c62)))) (q (q (q (w 0x128424e892d021e 0xe8c41e8841181e 0x209c17583a7074a 0x43c60345359712) (w 0x2a241b581e505fa 0x6344b482e506a2 0xe8c1628309178e 0x209c1d2884f0f9a)) (q (w 0xabc5e44a89908a 0x2ab25e4c827061a 0x2f225c4c5351712 0x21545f48bc7031a) (w 0x20445df87f91712 0x14d629a88451512 0x2a262a8808d0425 0x297a5c4c8c105e9))) (q (q (w 0x9d42e9437b86f6 0x6b416382e094bf 0x1b0e14b86c2978f 0x14ea5e4c63305fd) (w 0x129c1fe4be98c5e 0x18cc4a64c03883a 0x16ec3178542929b 0xd641ad88ea980f)) (q (w 0x304602181b8981f 0x14b4298826903a1 0x305628188509827 0xb92513c46f144d) (w 0xd0c1444c178216 0x743bc42898472 0x30663db80130032 0xbca075c0e901d5)))))) (q (q (q (q (q (w 0x307608c8c1b9182 0x2d3e44b8013169d 0x196c01686a31805 0x307e16a865d05ae) (w 0x308626784c9169d 0x197241fc83f05ad 0x165c28f4c23866a 0x30562a58c14984b)) (q (w 0x1742613c2450cbd 0xb5213ec27d08b2 0x1282613c335184e 0x30a608e82f500b2) (w 0x2da2615c43507a1 0x15bc5534b6986d6 0x278c3ee4c2d8fb2 0x5fc2a985490fd2))) (q (q (w 0x11fc1e749e38306 0x14bc29885ad0de2 0x1c742a687250fba 0x15e42b783b30fd2) (w 0x185c3ec8aa70a22 0x140c0817f13c6 0x1f2c0c1817d0012 0x217a004c6370fc2)) (q (w 0x251c57d485f821a 0xc2c1628900928f 0x278e5b687dc9203 0x13e25b6c56f1481) (w 0x30c626e8c2f82ea 0x217a501ca030929 0x30ce185885f858a 0x30d634484d5093d)))) (q (q (q (w 0x25c24eec1e713b9 0x2c724b8c519097a 0x60c0bf852f0b42 0x236646c849e963b) (w 0x267261bc07d026d 0x1e7c4cec18102fe 0x30ee4ce87c69873 0x30f62dd862f1331)) (q (w 0x1f443638c390f8d 0x30fe38287369873 0x299c620c2810725 0x13543424c438f7e) (w 0x1c40ff4c458b42 0x18dc26e89cc988f 0x18dc26e86749893 0x31362c0865a9897))) (q (q (w 0x2f1a627c62f0d05 0xeca19dc30f0676 0x14288850f0af2 0x24525e3c18302fa) (w 0x176c32c491586de 0x1f7425e8a670a5e 0x155c2a484950f7e 0x11f40bf8c2d0772)) (q (w 0xb6407b81830c2e 0x5f461c87c30302 0xe541408a6698a3 0x1fa42ac868f0f7e) (w 0x243f8836f18a2 0x30e43e182d50662 0x2c42629c18102fa 0x1c403e877f08f2))))) (q (q (q (q (w 0x5fc53381ff0502 0x2c460be87e302f6 0x13d43ee84970a61 0x160428c84170a06) (w 0x12f43ea86590ada 0x2f1c3ec83b9092a 0x86c0bf871f0e9a 0x3dc0c1861708fa)) (q (w 0x1f0c0be818105b2 0x5d427b4c559872 0x2c7424b877f18af 0x146428187dd0a62) (w 0x12f43ea86590ada 0x60c0bf83b9092a 0x4a4251477f88fa 0x13d427b8435163b))) (q (q (w 0x1c7437887d509b6 0x2a9c2bc8bc70cae 0x1efc157877f0fb2 0x11fc3f087cb1622) (w 0xcc407b81830c2e 0x5f40c082d905aa 0x1e7c6298c390f86 0x176424b84f48f97)) (q (w 0x140c3ee852f0a62 0x15bc3ec83b90a32 0x12f432c87d50ada 0x12523ecc18302fe) (w 0x1f6461687e18772 0x11f462987cb0fd2 0xb6407b81830c2e 0x30e43e1817d0302)))) (q (q (q (w 0x1dfc3ec87e88f97 0x2c123bfc47d0fc2 0x86c3bf8c2d18aa 0x1f45338281043e) (w 0x185c16c80f703fe 0x6040c18c390f86 0xc343df817d02fe 0x2cc23bfc79f0f96)) (q (w 0x31443f887e906de 0x299c140877f0012 0xc3416a87bf0662 0x30e43e1817d0f96) (w 0x263cf8c3b0302 0x1fa23bfc5c117f1 0xfd4347845d0bc2 0x12842d083c50732))) (q (q (w 0x1c409583b9186a 0x1efc53381ff0502 0x1f1c318836f061a 0x1e7c0be817f133a) (w 0xb541988653154e 0x1f0c0be818105b2 0x1fc430686351872 0x310a3e5c0090c6e)) (q (w 0x168429787dd182a 0x5fc2508c35078a 0x1f661b786310306 0xb2c3df86c30725) (w 0x43c09588f51586 0x26743e3836f0fb2 0xcc43298aa70f3e 0x5ec0c082d905aa))))))))) (q (q (q (q (q (q (q (q (w 0x30e43e1817d0fc6 0x18dc3f8860d0c6a 0x1f2e3e5817b8012 0x4ac2a489e31869) (w 0xdbc18687bf03fe 0x1e7c4ce87c70c62 0xb6416a8653154e 0x18dc3f887cb02f6)) (q (w 0x5fc00486350c1a 0x1f0c0c1817d0302 0x109428c40099872 0x5fe08c8b8882f7) (w 0x24223cfc2cb05fd 0x9642cd47bf8662 0x60416c47c7885e 0x1f2e61c87c302fa))) (q (q (w 0x12523ecc3311251 0x19044de47dd8c46 0xa6614c89ca8fc7 0x1419c870901f9) (w 0x24111821b0016 0x11fc31e8616800b 0x1312005c1830302 0x1416a4183882a)) (q (w 0x1f0c0be81810f96 0x4940b840059872 0x1c3c1ae88b08e13 0xce40948707093e) (w 0x1f2c4ce82d509ee 0x5f40c087d509ba 0x24111821f0436 0x1fa60028c390f86)))) (q (q (q (w 0x13e4094835d1231 0x1c2c38787530306 0x87c10d83390e0e 0x86e26e80090446) (w 0x1d2c21a860d1259 0x267410d82d4843f 0x5f40c087cb0016 0x1fa40028c390f86)) (q (w 0x2e31989dc800b 0x27fa002c0050fa9 0x2e5c3f8417d8596 0x1600487ed000a) (w 0x18a425189ef11b1 0x18cc17e82ff021e 0xcc41ce400989ba 0x1600287d08303))) (q (q (w 0x1d1a10dc3a70e89 0xe9c2804223874e 0x1c3e1d387488a03 0x2bf23a2c42f17d9) (w 0x1a345e847478bbe 0x1a2e3458c3c8e93 0x300a3e1c2b315a9 0x3c42947cb8aba)) (q (w 0x1f562ae8a6a8fa3 0x2d323f4c62f1381 0x18cc5c847ed8fd6 0x214e11e8b248fe3) (w 0x14fe29f861b0a85 0x1fa22a1c0870fa1 0xdfc3f847d1880a 0x1fa620a898486ff))))) (q (q (q (q (w 0x2c0a3f8c19711c5 0x13fc1aa48f5834a 0x2c543118b6e86ab 0xd4c26886670cd6) (w 0x7456749098216 0xfa430385c51233 0x6f42cd820b040e 0xb8c11c80430852)) (q (w 0x190c0c28255092a 0x15ac31186250c8a 0xd4c4798b150cd6 0x56a021c4d10216) (w 0x2bb449b420b8f8e 0xb5412f831501c2 0x24cc17a81fd05b2 0xfa600281c90572))) (q (q (w 0xfa40fe823f05a9 0xb621f4c1c90572 0x209c15c83e90046 0x13fc0e481ff05d6) (w 0x29742af83e9832e 0x24a639083b291e7 0x15cc2db49378e66 0x143b7855f0de6)) (q (w 0x26761118616930b 0x7fa4dec19d05b1 0x1d9a4e0c1cb00ea 0x10a433547438e86) (w 0x278e0e48b8893bb 0x27be24081130941 0xbc2533c63115cd 0x14ba535c315062e)))) (q (q (q (w 0x25ce131825f12e6 0x313a553c1190265 0x2caa561c6410d1a 0x18c43164acf9106) (w 0x4d40708ae095cf 0x127a57ec005026e 0x135c23f8b058226 0xecc38e86f10d2a)) (q (w 0xf6c24a4b11800a 0xb0417a4b1591e2 0x15bc5784b258236 0x15bc4a489ec9657) (w 0x15142b389ce9293 0x7400f49cf8c5e 0x2cc63cb80190026 0x2d361b6830d05f9))) (q (q (w 0x2dbe25484ad09e9 0x2e4612e82690bcd 0x1cda5ccc60d1731 0x15cc4754bc7895a) (w 0x14288850f0836 0x18f4270867497a3 0x2fe645f867697db 0x23aa601c72d07a1)) (q (w 0x30b600284e109c6 0x13da61cc6270929 0x276261dc4f9082a 0x1442149d9800a) (w 0x29160028a449087 0x1a6234ac0050d29 0x143514699800a 0x1a6e002869a8d47)))))) (q (q (q (q (q (w 0x1bda350c0050d41 0x1437c46f7800a 0x1bce00286f28df3 0x1bba34fc0050d3d) (w 0x1411346ef800a 0x2ade0028ab6844f 0xb0a475c00511d5 0x1456c42c3800a)) (q (w 0x2b860028ae095b3 0x2b8a572c00515c9 0x1455e4ae3800a 0x29360028a4c957b) (w 0x303a5b2c00516c9 0x1441f4c0f800a 0x160028c1e907f 0x307e2d485ad111d))) (q (q (w 0x30f635086eb03a9 0x310e0c187050ea1 0x2f564318bd510c9 0x1dba627c6a10ded) (w 0x65c3fe4c518d36 0x9243014c5390c6 0x1a543534c5584aa 0x1b7a62dc08118b3)) (q (w 0x74262ec1a10d42 0x1dea62fc6f30dce 0x21dc00e80130032 0x318e35183fc98c3) (w 0x319626984cb1831 0xbd4633c6130a5d 0x7341ad893298d3 0x109e21389dc98d7)))) (q (q (q (w 0x83a4eec19705b1 0x56a636c215006e 0x25aa637c25904ae 0x1d3c261496b830e) (w 0xb462e4c718de2 0xe6262ec2d505ae 0x1482639c257049e 0x10dc2f04c75836a)) (q (w 0x47a63bc5a90cea 0xc2c4b4411f8d32 0x136c26b873298f3 0x215c0ec895098f7) (w 0xde4344495185fa 0x1884314832e98fb 0x22f631b88bc98ff 0x1992640c2b917c1))) (q (q (w 0x23aa641c5650ad6 0x15245f14c858666 0x22b2643c5690aca 0xdd444f8c8989ba) (w 0xacc44b4c8b86ae 0x1a7c38e4c8d8f2e 0x178c0138afb04d2 0x24ec10185130bd2)) (q (w 0x15bc51883350666 0x322c43b4c8f832e 0xe144348c831136 0x18cc47b43858712) (w 0x322e2a3853c91ef 0x2ff62b4856717f9 0x3246399872907a1 0xbc2649c61f1479))))) (q (q (q (q (w 0x226a64ac2b90392 0x1f46464c979906 0x15a42b28be29933 0x32760e482009937) (w 0x159464fc5530a31 0x147a650c3b90ad2 0x32960c68ca38772 0x201c2b4856503fa)) (q (w 0x3a4092871a994f 0xbf411781b9159a 0x70440381c9106a 0x2b7656e84689953) (w 0x2fb426e84e3082e 0x168c50c88d90bce 0x54a655c84f0ab6 0x227c318868902c2))) (q (q (w 0x43c2b3856b1956 0x10401e886905fa 0x72441a80c11952 0xee428f81c1100e) (w 0x329c44b85690aca 0x8bc15a83850502 0xe3c4418ca1046a 0xcc41cb41618722)) (q (w 0x306403a83ce856b 0x1ca40e282010a66 0x117c26c8b0f11d6 0x19d42ba8577062a) (w 0x286448f8c4b0bce 0x10142d18637117a 0x213c2ad840d0812 0x15a42b28ca2994f)))) (q (q (q (w 0x2d5e5ab88349947 0x159c2b586810c62 0x32b61a78c829953 0x19d42f384ed194d) (w 0x226c63086370b46 0x634654889f195a 0x102420282811946 0x328444b8385081a)) (q (w 0x5860b088071106 0x256a650c57711d5 0x32a608c8ca78392 0x20d40e4817f0f6d) (w 0x1a1431884d510d2 0x159c1c288070d02 0xb8440f4cad8ad6 0x7240fe818d032e))) (q (q (w 0x32be30f8631106a 0xbfa658c1c902fd 0xb14659c12503de 0x30646588835060a) (w 0x1a2426a8523046a 0x10342028409195e 0xe3c0cb881f0502 0x226c2b7880715e2)) (q (w 0x15ac2b383850d1a 0xe44347889702c2 0x10142048b45195a 0x3e45704cad881a) (w 0x10242068b44995f 0x2e4c1804cb5880a 0x1f41004b9385fe 0x326265cc1c9196f))))))) (q (q (q (q (q (q (w 0xa0457882030ade 0x305a64cc80702c2 0x32cc5504c17831a 0xb1460b4cb3858a) (w 0x324e64981bc982f 0x326444d89d11606 0x8d41178cb3182e 0x30642828523070a)) (q (w 0x5842028409081a 0x32ee33982f6982f 0x72465881191451 0x101460c8c17106a) (w 0x227c403840d0812 0x28a60b08cb5195a 0x1e5c1598cab112d 0x227c403828100fa))) (q (q (w 0x43c3db8cb5195a 0x7f410181c105fa 0x5840cb83850502 0x2d5c514881f100e) (w 0xa04514881f032e 0x325a514c80702c2 0x10140cb8c191932 0xe44403840d0812)) (q (w 0x2d5e0b08a290716 0x32e40e489e11919 0x207c1848c19106a 0x32b444f8a2916ae) (w 0x1014140880702c2 0x21da0b0c40d0812 0x15bc2f489e188ce 0x1a341a786649453)))) (q (q (q (w 0x15ac2b28a291136 0x10241568b310502 0xabc44b8405081a 0x1a346414a2982c2) (w 0x274611a889b13a2 0x220c5abc5571935 0x320e199891c982f 0x582646c0f70fc1)) (q (w 0x179a514ca29182e 0x27842f34c1788ce 0x10241568b310502 0x225c2d18405081a) (w 0x28a444f8161055e 0x2786317868082c3 0x7b415680bf129d 0x28a61c28409046a))) (q (q (w 0x28a4032806902e1 0x2b3a64bcb8909aa 0x2a84643881f1276 0xf1440384a3021e) (w 0x14f429d81c103c2 0x102420282810c66 0x278444f84dd081a 0x15a4434856b070a)) (q (w 0x2a860b0888d0ace 0x21da64cc3c50a7d 0x326e08c84a309ba 0x326c41a8aa110ed) (w 0x278444f83c510d2 0x22342b58567070a 0x46464b4aa182c2 0x704319883510d2))))) (q (q (q (q (w 0x15a4550853f0a76 0x159c1c28161111a 0x1014204840d1832 0x325e006881e9543) (w 0x1a62601c6a31805 0x201c5678727165a 0x10f42a8854907a2 0x2e2446c848100b2)) (q (w 0x46426e849f0946 0xa0441a8c6110d2 0x22344f0889f109e 0x15ac2b3838502c2) (w 0x1014204840d1832 0xcc45584cab9542 0x2c0c18489691136 0x7f449d818d103e))) (q (q (w 0x207c647889a995b 0x241c583090cca 0x156c1408cad0382 0x22344f0889f0aca) (w 0x15ac2b3838502c2 0x23fe47f83068ccb 0x2b3a656c6330a8a 0x152440388970cca)) (q (w 0x102420285510a9a 0x19960b0888d081a 0x2d1265ac93b103d 0x103420484050cca) (w 0x19966558aa110ee 0x207a4b4c969103d 0x2b3c0c681971486 0x290e2048405081a)))) (q (q (q (w 0xf5c170861f0a89 0x414086871b037a 0x2a862b48567045e 0xb8c30f83e30a89) (w 0x15242b485671542 0x323c454889a87c7 0x15ac14083e3103e 0x2b3c40385650ab6)) (q (w 0x1024202840d0a92 0x152452181fd0382 0x225c1c8838f0502 0x17f44038161111a) (w 0x58444685510cca 0x20d464d889e87c7 0x14fc319862f078a 0x15a41f188690a7a))) (q (q (w 0x30640b0888d0ace 0x17f62028409081a 0x2b3c0de82e11969 0x1024206822f0502) (w 0x19941c8838f080a 0x7b4007861f0382 0x8d40b0888d0c66 0x223464388070bfa)) (q (w 0x65c4b44a4382c2 0x321c56781fd031a 0x7045218bfd03da 0x8d414088070bfa) (w 0xf8c3328391071e 0x10242068161111a 0x18544c545fd880a 0x268441a466585ea)))))) (q (q (q (q (q (w 0x14ec0e081e1078a 0x159c2b488690a7a 0x2e2426a8a2892d3 0x20d408c81c103c6) (w 0x30642fe89690c66 0x21a42028409081a 0x28a60b0888d07c6 0x128c05f84d5129d)) (q (w 0x28a429f83c507ae 0x20d408c82ad046a 0xe142fe89690c66 0x22342b383e310d2) (w 0x10242068c1902c2 0x321c44140bf880a 0x146c608851882c3 0xf8e2408616870b))) (q (q (w 0x185a202c21b0c2d 0x4e40b644098ce2 0x103624f80e709aa 0x17f604b83c30089) (w 0x2dfa4a7c11b093d 0x13544d24a298c5e 0x23da4d2c5670ad6 0xbc247bc5690ace)) (q (w 0x29dc4c54a439312 0xb40cf4a778232 0x90c123850e9543 0x56401d815697fb) (w 0xaec15e8a44990f 0x326e34d8b0e991f 0x1fa655c5af0de5 0x4744ed407f98b2)))) (q (q (q (w 0x1b7437949db8796 0x32d630f82e098b3 0x16dc65cc6f90ee9 0x32fe24b8616997b) (w 0x23aa660c18d05a9 0x65c5784cc38b4e 0x18dc32d4cc58ade 0x332613288ea998f)) (q (w 0x17a2588c0311621 0x12fc4ec4ccb94a2 0x333e31c88ea999b 0x33462b9857111d5) (w 0x1a3c2b5837513c1 0x18c44c64cd38ace 0x18024c6c5670ad6 0x2fc2b285670ab2))) (q (q (w 0x46464b4cd58d1e 0x5d40ff8135032e 0x11e4441879700fa 0x2fc30086050aa6) (w 0x201c0e485650ace 0x1a3c4c6883519aa 0x325e43b8cd3111a 0x334e07d80f916c9)) (q (w 0x159c30283ef0c01 0x335644b80bf0aca 0x6e266bca4d0de5 0x30c43cb4cd98082) (w 0x180c22e847910d2 0x227c2b28567017e 0x13744344c31992e 0x337625f84f499b7))))) (q (q (q (q (w 0x213c2ad8b0f0e66 0x225c618887699bf 0x1ce635187389863 0x2dae2888b6b0a19) (w 0x1c6e06f80ad0e35 0x123a670c0f918c5 0xaec16a4ce3808e 0x137c2d6867499cb)) (q (w 0xb6407d83b299cf 0x5d45318ad899d3 0x1a6c03d899b165a 0x1c8467482bb057a) (w 0x325c44f884f0ab6 0x315a674c197112e 0x2c3c399846b097e 0x15ec674873f19be))) (q (q (w 0xd5457889c10af2 0x339c427855b032e 0x225c64b889f0c6e 0x32cc6498cb499bf) (w 0x22b441a83570612 0xd1c00684dd1962 0x201c4468cdf103e 0x154c2ac854d1106)) (q (w 0x1a4443b889b1862 0x8bc64b889f19aa 0x225e44b87b7046a 0x1d406d871b0d45) (w 0x2fc427807100f6 0xb3409189b28e37 0xf2c51049b3890e 0xb428841cb8396)))) (q (q (q (w 0x10d45cc849c9863 0x27540f98af09927 0x32ce03e8468992f 0x223444b856f02c1) (w 0x32d60c68ca282c3 0x1a6a66ac2650401 0x22a266fc6f3038e 0x15942b58ce9869e)) (q (w 0x27340b045659136 0x58666d8637112e 0x22b4675c3570731 0x19b43278693017e) (w 0x58432d83310bae 0x159466d8637112e 0x120434d416190ee 0x7244f0888c99b7))) (q (q (w 0x15ac60e8b8906ae 0x2232676c1190ace 0x20d2677c2f70392 0x1962676c86919da) (w 0x33ba253c639094e 0x33be41a862f0232 0x227c346898d19d9 0x33b640387b702c2)) (q (w 0x4b409788c105b1 0x328c4414cf18406 0x207c678818d032e 0x1edc4038ca38d8e) (w 0x13e425f8a5099e3 0x1c646788cf389ee 0x213c2ad82eb06be 0x226c44b887702c2)))))))) (q (q (q (q (q (q (q (w 0x273c4464ced99da 0x2e241e281c10392 0x1f9c11781190946 0x20d2678c569046e) (w 0x58444f8cf119da 0x33b643488070f6e 0xc441a783750729 0x226c4e8868d131a)) (q (w 0x26360b0889f017e 0x33b460e8ca31069 0x1a8a4e8c7b7100e 0x266c651c113022e) (w 0x1b1c38d881f026a 0x119c5288797152a 0x13dc27c84bf08ba 0x156c60e883513a2))) (q (q (w 0x225c4c680bf109e 0x33b43db880710ee 0x91437b471b90d2 0x294429785e904da) (w 0x1a843518613057e 0x1d40fe8b2505ea 0x46464e81c900f6 0x21a441a888d09ae)) (q (w 0xd5c34486310c5e 0x213c2ad85670ad6 0x201c3db8161113e 0x1c6c26a889710ee) (w 0x1a243188cee8f2f 0x13542b3856b06ea 0x1c6c3cb886913a3 0x201c3db8161113e)))) (q (q (q (w 0x1a6c1e484a28e37 0xb5c0ca812901f2 0x13e4363881f05aa 0x15d42ef84bf07fa) (w 0xc8418e865b0cba 0x1c4438987190dde 0x2dfc44d8abd06be 0x159c67888350c62)) (q (w 0x58444f884f0ab6 0xa2c14288770f6e 0xd5c44b88070e36 0x10f464243c990d2) (w 0x213c2ad85e10cb6 0x220c65a82d48f2f 0x18343cb856f0cae 0xa1424f84a31182))) (q (q (w 0x13d426084bf0516 0x225c403871b131a 0x75c4cb479790ee 0x23ac372869b0b4a) (w 0xccc2f086ef0de6 0x4b409488430cae 0x13043cb8113022e 0x213c2ad84f5097e)) (q (w 0x1b1c40f828b050a 0x307441a871b131a 0x21dc40387b70792 0x18ec6674797912e) (w 0x117c2ef84f30cb2 0x213c2ad879708c6 0x2634145828510ee 0x1e5e44b88070e36))))) (q (q (q (q (w 0x1b1c32d8333103d 0x117c2ef88eb0c76 0x13dc27c8c3b097e 0x156c60e88350f2e) (w 0xa1443b87b7109e 0x1c6c1e4898d0516 0x196a1e4c897100e 0x21a22efc63b0666)) (q (w 0x130447543c98792 0xbd430782bf0cba 0x20d444681190392 0xd5c34486310c5e) (w 0x136c26b89d1157a 0x213c2ad85670ad6 0x263443484d5113e 0x1c6c142828b0792))) (q (q (w 0x1edc403816110ee 0x154447b43c9912e 0x1e5e11f88ea8e37 0x273444685510a7d) (w 0x7041e488970ace 0x15444b448078c1a 0x226e3db83c90c66 0x14bc08781c11699)) (q (w 0x27342d1860b11b2 0x225c1e4889b111a 0x16458848f790d2 0x13fc4ea850d0a5a) (w 0x25a6427855b15e2 0xc457d893f0765 0x15bc27f8af114fa 0x1c4438f8b571106)))) (q (q (q (w 0xbac38d888d06be 0xf242b28877112e 0x4a461a471b91ee 0x207c307860d05ae) (w 0x2ae419886c70cb6 0x175c05f85670ad6 0x159432787b7112e 0xdbc1e4830d0c62)) (q (w 0x2bcc25f89468e3f 0x1c7c27b84f91876 0x13fc5788a7d0062 0x22345ab88830ade) (w 0x213c2ad88691136 0x1c6c456889f0792 0x1c6e2b2889710ee 0x15bc32c84c112d1))) (q (q (w 0x2d5c29583c71106 0x201c44f89cf111a 0x127c0e083c50c1a 0x8bc08c8b890946) (w 0xf242b482370fce 0x225c43b87b70aca 0x8be434871b106a 0x26922b4c30d0735)) (q (w 0x1c6e26e889f0c62 0x464027804d0cc9 0x1f9e37786e48e3f 0x201e19889ed11c1) (w 0x15d432c84150bc1 0x1f9e3f381d4882b 0x220e27789610725 0x3dc171880705c9)))))) (q (q (q (q (q (w 0x8dc11a88830262 0x1a2430f87b7017e 0x58444f830f0ad6 0x225c2b3822f09aa) (w 0x8d61e4856510ee 0x8de52885750bc1 0xd8438887190dea 0xbd44c582650a56)) (q (w 0x8d4307860d0c76 0xd5c344862f111a 0x213c2ad85670ad6 0x227c44b856509aa) (w 0x46426b84db02c2 0x8bc43b871b106a 0xdd411a48078f6e 0x20d408c8807117e))) (q (q (w 0x1edc43b822f0e36 0x8d64348161113e 0x105460785691069 0x137c3398693065a) (w 0x156c336863709b2 0xf242eb80bf109e 0x225c2b2864f045e 0x3e400240bf86ae)) (q (w 0x156c1968abd123a 0x73c13284db109e 0x21a408c82b905ea 0x18bc4468631106a) (w 0x8bc26a83570d12 0x2fc44f85670ad6 0x15943db8235103e 0x309a002c877112e)))) (q (q (q (w 0x1c4437a86ef0982 0x994002863b06c2 0x46426d84d705ea 0x18c441a88690572) (w 0xd5c05f889f0d12 0x213c2ad85670ad6 0x1edc43b822f09aa 0x1611a881f0aca)) (q (w 0x2fe2b3856b1819 0x2fc41a8c8110d1 0x207c0028161113e 0x8bc26a87b7046a) (w 0xf9c1ee8520800b 0x5860e08532817f 0x14ba117c1c105ed 0x168c4e682358c16))) (q (q (w 0x1a7c38383388793 0xf9e26089f287bb 0xff22adc26d0bcd 0x47434d456589ae) (w 0x1a5435d80fc8acf 0x15a60e789da81fb 0x15ae132826d0a5d 0x4ca35dc2470bd1)) (q (w 0x80238dc075022e 0xf4402787b780b2 0x110421b85e6900f 0x20d612186f6903f) (w 0x328c35183cb0941 0x21a62ba85e8909f 0x27a243bc4ab0c2d 0x138c24e8883887a))))) (q (q (q (q (w 0x114c05683d8911b 0x127244bc3f501b6 0xe04345489b9856 0x80c12e81d6913f) (w 0x1d409948e183fe 0x24fe02c81fe91ef 0x2b0a4a3c71106c1 0x18d433a496986ea)) (q (w 0x18ec32d498d8cd2 0x26961a48aa2932f 0x20924e7c14302d1 0x9b41ae49d191aa) (w 0x2cf41a58a3693b7 0x2b0e292861693e7 0x2c461e381c511d5 0x243a59ecc090de5))) (q (q (w 0x150250bc3c9142e 0x2cd41804b5783d6 0x2ca25bfc6190c6a 0x30261778b298046) (w 0x3216011802d0405 0x32d62b185610c2d 0x1782603c54d180d 0xff2667c435087a)) (q (w 0xdb41cb4ced8c7a 0xae40c788b699df 0x2b403748b7832e 0x1e9457a87a699e3) (w 0x18fc18a867895eb 0x80413485e499eb 0x140c5f445e5850a 0xc1a5f4c5470b76)))) (q (q (q (w 0xdbc4cc4cf78c62 0xa1437949998c62 0x10742c24cf98516 0x161c2a9852099f7) (w 0x33961998ce499fb 0xbc467fc3210c2d 0x340e30786589a03 0x7fa49fc04f127d)) (q (w 0x24fc25080550096 0x302e01e8c0a927f 0x3416318836f152d 0xbfa683ca450a5d) (w 0x21f2684c189030e 0x46c0734d0b8d1a 0x724338899c9a1b 0x27824cec2f505e6))) (q (q (w 0x7142994d0f8b76 0x140c2dd8c8a9a23 0xdbc3414c8b8c5e 0x188428c4d138c62) (w 0x345e30d85189a2b 0x29c268cc5470a31 0x16540dc4a718236 0x34760e483d09a37)) (q (w 0x208468cc5031a31 0x231e40c881b118e 0x8e21b4c00506d1 0x144644239800a) (w 0x1e0600287809193 0x1a724aec00512b9 0x141a1469d800a 0xd4600283508687))))))) (q (q (q (q (q (q (w 0x274a49cc0051271 0x144f249d3800a 0x27ae00289ea93cb 0x27d21bcc00506f1) (w 0x1451d49f5800a 0x215e00288569477 0x2722009c0050025 0x1447d49c9800a)) (q (w 0x292e0028a4a91f7 0x7200cc0050031 0x14536401d800a 0x2a760028a9c94db) (w 0x271a19bc005066d 0x145a349c7800a 0x14de0028536968f 0xdca4fcc00513f1))) (q (q (w 0x145ce4373800a 0x2e560028b94973b 0xa22361c0050d85 0x1448c4289800a) (w 0x31f60028c7c9233 0x25424b5c00512d5 0xafc6804005800a 0x20944b4881a92a3)) (q (w 0xbb6176861692d3 0x47a680cac11131 0x2afa08fc7a901c2 0xd1c5664abf8c76) (w 0x4c3d54acd905a 0x348609282fc9a3f 0x348e13482651469 0x166a559c69f1565)))) (q (q (q (w 0x3496334842f18de 0x349e009801d0ee1 0x56a694c01d0ebd 0x643bb4d259a4a) (w 0x21e2695c013003a 0xae46144d2d8d1e 0xe741a283689a5f 0xda41cb43458736)) (q (w 0xd1414b82a306a2 0x6b42aa8a08868b 0x34c631d8ab29413 0x1a1456a85c313a5) (w 0x34ce1ba868f055e 0x347e00e80191a3d 0x15540d4858b0a35 0x6a42c585209a6b))) (q (q (w 0xe040024d378aaa 0x18c41b78a36800b 0x34e63618392946f 0x743ad4d3b9192) (w 0xd943614d3d8026 0x1f3a1b2c39d072e 0xd9419f83430d86 0x2d7e5af8a3a8f9f)) (q (w 0x304a69fc383175d 0x183c16a4d4195da 0x2fbe2a58bee9a87 0x34a600980191a51) (w 0x166a6a2cd430cb9 0x56c33480990136 0x11bc1e988b29a8f 0x352e23780da9a93))))) (q (q (q (q (w 0x144a6a6c6570bc5 0x2cc0694d4f8ade 0x354e03981349aa3 0x84414d82a70471) (w 0x50c11c42a78ab2 0x56c0ab80991aab 0x6b463c4d578686 0xdf41bb82389ab3)) (q (w 0x34e60a18d3886ef 0x1ba6adc5c30c09 0xfd2037c1db0172 0x41c3bc40b9884a) (w 0xb343d54d5d8202 0x139c2748c609abf 0x34f600c8d3c9ac3 0x8e2693c0191a4d))) (q (q (w 0x7526b1c343140a 0x2c945388d6584ca 0x35a60f08bc89acf 0x55c69dc1431a75) (w 0x35b61c982a31ad7 0xe4c21682ad0145 0x34ec4648d6b02a6 0x155c3618216885b)) (q (w 0x232219dc1ad0676 0x4943bd4d6b8546 0x16ac33b4d6f8246 0x35ce12282d49ae3) (w 0x178a69cc9d31a71 0xd3c6774d758b56 0x15542c38d1499df 0x61c5a64d1596ee)))) (q (q (q (w 0x2a6e1328a9a9aef 0x31b663681bf041d 0xe626bcc1a105b1 0xa5c4e94d7b968e) (w 0x14f21b2c36513ca 0x1d140224d7d93ae 0x91c5594d7f8a42 0x240a6c1c26d1b03)) (q (w 0x6a44c34d8586ee 0x361e02e8126930f 0xd1c45588db0859 0x22ae2df853c885b) (w 0xdee11c895706f5 0xa6e14d81db0429 0x2a7a46dc1190261 0x168c4f34a9f8106))) (q (q (w 0x36262ca823893cf 0x35d26c5c69b18f5 0x1d9c2c14d8d94c6 0x69411c45838d42) (w 0x363e17182e9058e 0x14ba152c2a5153d 0x36462d38a9f839a 0x1e72650c5751941)) (q (w 0x10e42f14d9382ea 0x2740224d958bd2 0x16241db85209b2f 0xd2c2e1869c9b33) (w 0xb44288469d93a6 0x36762d0853e9b37 0x1a226cfcca307f9 0x14826d0c17104fa)))))) (q (q (q (q (q (w 0x368e2ab81af077a 0x14c26d2c61b0a39 0x4943af4da7809a 0x57c0ab4da98246) (w 0x152c5ff415f9ada 0x36ae14085e697ff 0xbd46d6c2651579 0x2e126d8cc811b5f)) (q (w 0xe243cf4b8582ea 0x226c27a43898d86 0xdf61be83069137 0xfd26d9c4730c11) (w 0x5526dac071078a 0xcd46d64db7828a 0x36ee19e89fe9b73 0x36f60c28187041d))) (q (q (w 0x318a6dfc2431579 0x313a6e0c3cb078e 0xf146ce4dc3839e 0x371605a80da9b3b) (w 0x1a5a62ccc590341 0xcc40ad4dc7855a 0x372e14b88fa9b93 0x266a6e6c0771945)) (q (w 0x22ac11c4dcf80ee 0xddc18386290596 0x90c1ee4dd18c66 0x1f3a6eac3151ba7) (w 0x23c44b47cf861a 0x45c1e589c49baf 0x139c2748d269bb3 0x37760c6851c9bb7)))) (q (q (q (w 0x35ae4ae8d6b072d 0x23ea45bc195116d 0xa041014ddf84e6 0x19ac2b688129bc3) (w 0x127c0878a169bc7 0x1d263a48368942f 0x19043408455148d 0x258e0ba89628c83)) (q (w 0xaa43228a7511f5 0x291e1cc8a4b053a 0x33e253ac175186d 0x30de47082030dce) (w 0x1efe16d87bf0ff5 0x14fa6f2c46f07e9 0x22dc16c4de78b7a 0x37460f38dd09bd3))) (q (q (w 0x15026f5c58f1191 0x346c28e4ded83d2 0x17245144d1b8a32 0x37be2e4853c9453) (w 0x2fbe1de81af17dd 0x28a6becd7d0a81 0xf4c29f4df19496 0x23d41bb8bc89be7)) (q (w 0x37d618782c503c2 0xd0c1a683691451 0x23d647a83769453 0xe626fbc60b1399) (w 0xdb46844dcb9b96 0xc340ec8c6c9a13 0x379e1e98de698db 0x18bc11c896b1bdd))))) (q (q (q (q (w 0x252e1db894a9bdf 0x37e62dd85bd1521 0x19ac6fdc58f0471 0x199c31086451686) (w 0xa8615089ca9bfb 0x8e25d9c5bd1765 0x92428d4dff82fa 0x7046ce4e01870a)) (q (w 0x380e23780d49b3b 0x1e02533c4d514cd 0x118427c4e0586ee 0x36263228d889c0f) (w 0x19a42ca83771bfd 0x38262738d3c9bff 0xe1633186210709 0xe601c80370a39))) (q (q (w 0x35d2705c0750269 0x139c6954d758ada 0x8e42e5800a9a57 0x19142c985951522) (w 0x1fcc333866b0c86 0x199c6c4866a9c1b 0x44c5224d898686 0xdf60f3837c9c1f)) (q (w 0x330a2e4c5c90015 0x26c2184cc38b4a 0x164c1db84d308ea 0x384e0c782d49c23) (w 0x36621bec63306f9 0x15346f34d998aa6 0x385620c8ae09bcf 0x2d0a6a4c08f1a91)))) (q (q (q (w 0x15345d94b438c66 0x2b8e1208ae29767 0x1fa63ec63118f9 0x193c463407f8f52) (w 0x300e1d18c02918f 0xcea686c2c11a19 0xd441bd433b861e 0xd16187834486f7)) (q (w 0xd9248ac68f1229 0x2d246c74365861a 0x32461d18c909b1f 0xe22216c30f0859) (w 0x157465043898722 0x33462ae8cd09943 0x330a6e0c3a31b81 0x7344b94cc38abe))) (q (q (w 0x2dfe3128b7e92e7 0x359a4f9c37513e5 0x1a343e74d67800e 0x2c461d18b109c2f) (w 0x1a72649c4371925 0x2b5c5e8469d8d1e 0xfac14d859a97a3 0xb1c11c842907da)) (q (w 0x3c12a81bd1692 0x18ac24a8517174e 0x134417186250cd2 0xa6e1a9810b05d2) (w 0x3432021c9090085 0xc3448a43ed8902 0x145e34789f28853 0x37fa34ec34f0d39)))))))))) (q (q (q (q (q (w 0x19146fd49098686 0x24561a186670cd6 0x27ce23685c50c0d 0x199c47e86431a4d) (w 0x2d261ea83f491fb 0x2e9e30c8625060d 0x300a686c0a302b1 0x178a6fdc5a90b46)) (q (w 0x71c6484dff848e 0x20d635088349c33 0xb6270dccb90b71 0x17c1fa4e1d832a) (w 0x29661a98a589c3f 0x388609a807107e9 0x388e34d8c7b09ed 0xa22701c0b51c05))) (q (q (w 0x367433d4e258b36 0x290e26e892d1486 0x389e30d86290601 0x168418383570cf5) (w 0x43c2a0853f0c52 0x18cc496849f078a 0x4943b04e2989ba 0x1fcc2dd8a0a9c57)) (q (w 0xeba505c1870316 0x38b600c801d0026 0x37ba717c6210ccd 0xde45e486290596) (w 0x10f46484def83c2 0x2b8e15d8ae29c63 0xb623dfc1970f7d 0x44c0984e33857a)))) (q (q (q (w 0x30ac254849c9c6b 0x127a71bc72b0e5e 0x12046fd4e39822e 0x38f609187aa9c77) (w 0x38fe26384cd1a79 0x494720c08519e1 0x1902721c1eb07ae 0x13744b44e4586de)) (q (w 0x34144d6496989aa 0x34143de4e4789aa 0x2f0a724c4d509ba 0x28a44664bc389a2) (w 0xd0c2df86069c97 0x287a536ca6d0566 0xee44938d1b0082 0x393628184d10a92))) (q (q (w 0x393e1cc829d11f5 0xd3c7274e518662 0x299e53388a29ca7 0x37f45d9858d081d) (w 0x19ac71786330a9a 0x2dfa2c6c6670c86 0x15345364b7f89ba 0x299c3ce87f314db)) (q (w 0x135426e845d1a0a 0x299e53a84f709f6 0x341444e885d1c45 0x44c26a84dd08c6) (w 0x4c427b84fb00f6 0x299e533871b026e 0x1fcc451847914d9 0x1fac7254dfd8f3a))))) (q (q (q (q (w 0x39561b18dfd0d16 0xb5c303860f1569 0x15342c683310716 0xe2c4e583429caf) (w 0x395c3f587991c9e 0xd3433349cb86da 0xdb44e5878116fe 0x2cc1a149cb89ba)) (q (w 0x2084536878496ff 0x13e422e89cb0f8a 0x1c40878e5509ba 0x272e53a81370262) (w 0x1a8c0fc8a6514a1 0x18541d2847f05b2 0x13e422f8c03093a 0x38345bf817094db))) (q (q (w 0x1e743f988890a92 0x1efc53684d51a0a 0x20925bfc36d0a46 0x2dfe5bf87c51c96) (w 0xe9423f86a314a1 0x13e422f8c03125a 0x2dfc706c4dd162e 0x4c403d810f0226)) (q (w 0x272c53a871b026e 0x272e53384bd0a46 0x16341a68dd10685 0x394416d458d8a9a) (w 0x119c7068783004a 0x392c406858d1012 0x13e4025810f097a 0x38d409b813109ee)))) (w 0x1f043fa8e4706da 0x2c6c5231396 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,77075810226505036154028182),(4,571985728915503451014106456151),(5,8781695141208258961583),(6,8412530502476195242009),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(25,936845489248256133),(28,1044961022799061125),(33,17181941941),(48,9076843046387410083975),(55,7305698876042572267655),(63,885524789128048197636),(87,9408947493957323702462),(91,91811972677640),(92,8744801638765108428936),(95,1062975419496824969),(107,62870636553997930703454343),(117,122055791108238),(126,2435078315666797805572),(143,1992356458997481521156),(175,66497856883331570441838740),(176,91816603738182),(185,8191210135129613820046),(189,8560320698774741164228),(190,1126004373065261239),(191,423386197419933721),(192,140749837828157),(193,1567320846287716433),(207,10773132750418941878276),(208,10773348923201055662084),(209,10773348927599370608644),(220,810742502202318980),(221,1026919682631073957),(222,1026915284316102788),(223,1026919682631049348),(229,463926292795170823),(232,10846928735012546469894),(233,10847144912193109426215),(234,10847144907794660253702),(235,10847144912193109417990),(246,819750800968704134),(247,1035923583082487942),(261,8855504633851362640020),(269,218259904036963),(271,4685909891720273322016),(273,224307217989731),(275,1806001728584532012),(279,91813382119446),(282,67627347927078),(283,8275532637455916043283586448203842),(284,102266259734690),(307,30239925592079),(318,131957436235919),(324,9335115471767049961634),(332,936844941103079560),(333,16980050101),(336,1085481871150817416),(338,95119098388615),(339,72844643581776435227148424),(346,140750240546877),(353,262462330902642123870004674578),(374,4501446951832817950759),(382,855785096552431766),(386,140200014946454),(405,1108009767241474203),(406,563017031214342189),(411,9408947495606255190178),(413,1031423831812882568),(417,139100905914530),(418,1153061704487477410),(424,103915996954786),(426,463926291520200745),(431,174830805049398),(433,12818825270),(434,140749770662050),(436,140200551743650),(441,1148557005549920418),(443,105015642783906),(444,1148522920622260386),(445,1148517422460141730),(446,1040432131183337622),(447,9445881510650212442287),(450,5192923327529889708908190853595304),(452,77682560532580239504883874),(463,80273342496835),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(473,178125984538628),(484,572019281996005414),(486,1468229559387799623),(487,1468220762757849094),(488,1468229558850871302),(492,126457663250566),(494,4575269945379467411500),(497,549493036447842323),(499,563003284902903825),(500,3911173669917072728105),(502,391843405895991315),(510,15053020595190753755202),(512,923326993851793540),(514,14647264289761727758386),(515,932334193106534532),(516,4685914399718014181426),(517,986377388634980484),(518,470462552856782844539892301843),(519,119860593524899),(521,486444291670548557),(522,563017031214809165),(531,1153060606586691772),(532,140203907276969),(534,99517145038996),(543,38387453479846891496267846),(545,9445818437715709329577),(546,563012082741321796),(547,633898146676441616215547707565),(577,1751949738842415122),(583,887312491557822598),(585,572010485164728400),(595,68726725271643),(626,311992929939422362203222278210),(640,213861857525859),(651,1148553161084747938),(666,67),(667,1148550411634221218),(668,131404995559591),(671,1071984270166769830),(673,8523422683936004055175),(685,508950742586228783),(690,1010191112170186332089059213378),(691,119989097627488584571437060),(692,56630687752199),(693,56631426015279),(704,13429734148748914294828),(705,2515296122367639844610651296153604),(706,13429788191944442740780),(710,2854839789552414256797703566007628979994042388),(717,1080994217999302828),(718,1135039063399170220),(719,1135037413527748780),(730,13503521126143398363182),(731,13503584177088541343790),(732,13503584176538181550126),(740,9408884439714383716527),(743,1144046262788341934),(744,1080995317645164718),(745,1144046262788145326),(746,1144045712428351662),(751,68726724976693),(754,4169450593401734242312),(766,8449347457471455756421),(800,9445881522749001294014),(806,1144052860663341242),(808,37782953708079925550268453),(818,3210048751038498021398),(831,9445881521099398504670),(834,1153061708313116862),(835,125355601207437),(837,1148557009375518910),(842,1751936540138848260),(843,103366442541232),(844,1769950938648330244),(845,1787965337157812228),(846,77077913376036608451936418),(847,1751958533056086060),(848,1823994134176776196),(849,1842008532686258180),(850,7748447747163028619411),(853,3252489),(854,3318025),(855,3350793),(857,3219725),(858,3285261),(859,3186959),(861,508950742452011053),(862,3252501),(863,56631627382820),(864,3350805),(865,102266461036706),(866,3252503),(867,1499317),(868,3219739),(871,3318043),(872,3350811),(876,3350817),(878,3252517),(880,3350821),(881,3186983),(883,3252519),(884,3285287),(886,3350823),(887,1769972931565568044),(888,14352044320389790793794),(889,1783483730447679532),(890,14499618272979467206722),(891,1819512527466643500),(892,1842030525603495980),(895,3285297),(897,563017029805285453),(898,14794766178158820032578),(900,999903583162974343),(902,3350845),(903,216060880781411),(908,3350847),(909,391835709247488007),(911,391843405828792327),(912,3252549),(914,3187015),(916,3252551),(917,3318087),(919,14942340130748496445506),(920,1824007332880343058),(921,14610298737421724516418),(922,1787978535861379090),(923,1801489334743490578),(924,27204004155144888637243396),(928,3285329),(929,2990417),(930,138554573168781),(931,1639378441399312433),(932,1148557008569884834),(933,572024229395554336),(934,3219821),(937,3318109),(939,1148553160883421371),(940,80273342496875),(941,756685010740740136),(942,1026900988382969956),(943,1134987379439861884),(944,1143994578694602878),(946,1080944183911415920),(949,80273342496854),(952,819735405523927094),(955,1035908187637710950),(956,80273342496792),(957,80273342496864),(959,9445881516150992003248),(960,8523251547150365327510),(965,12282306695),(971,2150158270771006118243477641109550),(975,9076653871010986516646),(981,810728206269186100),(987,319781964573900807),(991,77380587498685011130130452),(993,140203907317905),(995,131957302001805),(997,15053034108739421585474),(999,1153060605110067362),(1000,1148550411634450594),(1002,307042076661112988414421516332),(1004,103913848479780),(1006,138003474841748),(1008,125908847050900),(1009,140754603188412),(1011,262474118076930293647676858374),(1012,68726255394893),(1014,9445813930817076723728),(1016,454893802491289620),(1021,486444288650321940),(1027,12027736546106338050089),(1033,486444289657053225),(1039,62128782958640),(1043,1491011),(1044,454900949786730537),(1050,2150098844510521513756265575137284),(1055,2150098844208105591415719610859524),(1057,2150098844208105591415721020260358),(1059,486444289120182308),(1061,8560329705973257527462),(1062,68725651152941),(1063,1012666085185398941849200246788),(1064,8560329705973257527465),(1065,68726255132717),(1067,77075810226508334890238102),(1069,8855473082259450224692),(1071,828762948898201733),(1076,563012081197621296),(1083,441403896880578610),(1089,572025878461669447),(1094,572025877991931983),(1099,70126183976778884971634824),(1101,807167736801559851526183862278),(1103,1148557009375518903),(1107,463924093772251215),(1108,139105000063164),(1109,74357830281905344559308966),(1110,69827377741886),(1111,95118830026900),(1112,69825297276990),(1113,8523332619641111781512),(1114,463909248217432086),(1115,21103644531929143198848045331077283846),(1116,131401304367238),(1117,1071984270166614182),(1118,572025879736934462),(1119,67624126308374),(1120,51682885394454),(1121,34088551882774),(1122,103366240919692),(1123,76471790025011701868167220),(1124,12819202210),(1125,60480052568134),(1126,140204712886460),(1127,113260906021007),(1128,1148519072331514006),(1129,55530907795492),(1130,1148519072331612310),(1131,101708449775640),(1132,572017632124526614),(1133,391843406298685460),(1134,101716972601368),(1135,1153061709319864508),(1136,88859811120683203371794438),(1137,30240126828564),(1138,626473224678613065226743316512),(1139,9445872508951536042172),(1140,1153060608666992819),(1141,262470492037476332793191841836),(1142,9408924976506190790818),(1143,103366442524819),(1144,896315842521899142),(1145,463926290647785513),(1146,9334912789443322912930),(1147,184661330094096391),(1148,9408924972111030050985),(1149,77380587498732848208527522),(1150,633901773564526874751992774710),(1151,609126650398519927660924878935),(1152,139100503318697),(1153,7010591510958125162646),(1154,120959433859220),(1155,8449599681043237249172),(1156,76473782494107423305220258),(1157,1139543209493856425),(1158,69825498669118),(1159,572019281996005438),(1160,216195324518277137),(1161,1144045712428294318),(1162,9445872508950931685538),(1163,77380587593332631719485609),(1164,981897982156251301),(1165,1085468676608802952),(1166,32989040254996),(1167,69827377725500),(1168,454896551270432809),(1169,139652943691931),(1170,1144023719510982798),(1171,127558718603428),(1172,218258158952452),(1173,68725651243059),(1174,572010484829143110),(1175,13540387581146570522690),(1176,2271904730338006202848682145497134),(1177,34088551882790),(1178,30239858483222),(1179,32039854985043497856811012),(1180,76171182117838041390874820),(1181,454892702644117542),(1182,130300517498940),(1183,391858250309730311),(1184,5172623582532897940802930366758982),(1185,563012082606932016),(1186,32989040255012),(1187,1765480327390117934),(1188,563012082606768164),(1189,1139538264443338957),(1190,9224412492627606724791),(1191,423386199232012307),(1192,441397847418920998),(1193,140750240481341),(1194,391847256132993049),(1195,1148555905367113890),(1196,4685909891719534927897),(1197,30240126844950),(1198,140749837828258),(1199,508960090515308561),(1200,103912238432348),(1201,436871705521209361),(1202,563017029805252677),(1203,508929300297359377),(1204,76471199377912325420539956),(1205,1040433780048076967),(1206,120958897053836),(1207,855787295642820753),(1208,70126147164369276082561146),(1209,56628540219439),(1210,9408965512754617892927),(1211,563009333827764284),(1212,9408947493954839863391),(1213,1130506872711053460),(1214,1126021967399051474),(1215,140202498285778),(1216,75318694191124),(1217,828761849185280148),(1218,980486596373007170792585642030),(1219,9335097462319832473769),(1220,69825297104947),(1221,391858252256043033),(1222,76473265944723366846775390),(1223,121502545084448),(1224,9408965512754617868478),(1225,648565628093014025),(1226,247720521641435143),(1227,68726724984891),(1228,1153061709319880887),(1229,238708374114467845),(1230,8275537585286510760625446454632470),(1231,391851654179504150),(1232,391851654179504153),(1233,1044961022799282309),(1234,139100503318704),(1235,120958896734355),(1236,936845491127328910),(1237,563000534983155732),(1238,1144006670839177256),(1239,1126035161940942995),(1240,572010485097619526),(1241,1499283),(1242,12282151059),(1243,572024230469419055),(1244,120960977436820),(1245,563017031214735452),(1246,454892702778163205),(1247,120960373129285),(1248,463893304023654407),(1249,60480052420678),(1250,495452589698629654),(1251,1153022671824634001),(1252,9445881487010712273041),(1254,572024230469492830),(1255,104466155225230),(1256,55617340021349719261298740),(1257,12685000866),(1258,60480052568102),(1259,1144046262788087982),(1260,314470321470415540720478142508),(1261,1432205708627492918),(1262,454892702778335252),(1263,495452588557656105),(1264,9445881521099197178046),(1265,3800452665381587591190),(1266,1153022671958966434),(1267,572024780225306694),(1268,69827377872990),(1269,1153054008375967906),(1270,563017031214735420),(1271,47833453633555),(1272,9076626847213796245527),(1273,9445818460806728515759),(1274,1153024871049216145),(1275,8781474434586324025489),(1276,1139543209225412770),(1277,9076843046387409543207),(1278,8523251547150365376687),(1279,1126004373065261234),(1280,1148519072331612326),(1281,8117513229724589768740),(1282,120958897053844),(1283,572025879736934494),(1284,72846230123373860933148820),(1285,1085495069048594558),(1286,69827377856604),(1287,9372026932528314458153),(1288,114361021636743),(1289,1031425481885761669),(1290,9445818464105330507885),(1291,455617247499249268558897274962),(1292,572019282331623472),(1293,999900284628361366),(1294,1153022671958958230),(1295,990895283188695173),(1296,56631627399206),(1297,76472675504764283819761758),(1298,1080943078694789144),(1299,1071978770998018193),(1300,1148557008704086178),(1301,9298239956233342033961),(1302,792725353370058887),(1303,1085495068914893005),(1304,4612194980714644938793),(1305,9445881518900173586611),(1306,69827377872958),(1307,77380661380303427321823394),(1308,1130533264211607716),(1309,77380661402821424854696098),(1310,846777897163571333),(1311,508963389318750249),(1312,563009333827960868),(1313,574473998380409084108373213239),(1314,2150190453584585897409895756611588),(1315,633901773527669406605499449489),(1316,91820294275113),(1317,102266460979345),(1318,14647012062339038109700),(1319,4685981958111746252841),(1320,123314603042287727034376258),(1321,4685896383670841393178),(1322,69826371133531),(1323,8275537589216073184804686313168962),(1324,626470203840285485896094089361),(1325,508967237811044429),(1326,495452590638030889),(1327,1144046262788145329),(1328,1153054008510218385),(1329,69827176046639),(1330,7584178224),(1332,6715272448100063543350),(1333,33539064520742),(1334,10322992783699805480569208592516531254346565861380),(1335,123314529255310332684501058),(1336,47832917008403),(1337,34088551653395),(1338,436871705521192977),(1339,391851654649405465),(1340,75319768064036),(1341,1153060607593251003),(1342,563012082607079492),(1343,572019281996062790),(1344,247725470584791078),(1345,37480611536681379444654146),(1346,37480611545690227966836802),(1347,463924642386993193),(1348,8523224517305122979973),(1349,626464157735029014700822872144),(1350,69822679752751),(1351,247725470047715335),(1352,1144034165945630846),(1353,936845489248239749),(1354,114361021636741),(1355,1148557009710989502),(1356,140754602655920),(1357,15090008677071282683943),(1358,981896880765149317),(1359,495452590436704303),(1360,10773132750418941878293),(1361,103366375415984),(1362,7584178256),(1363,391843405828882440),(1364,4501496501875354517541),(1365,572019282331623504),(1366,138553766846531),(1367,16912310332),(1368,572025879736918076),(1369,3910984495093021786156),(1370,131400163344478),(1371,4612172457768168833068),(1372,9298239980426625474736),(1373,2150158270771006118243477641134124),(1374,4649056922774018572332),(1375,563003834994483255),(1376,8389484636),(1377,4501505510174121058354),(1378,802217790180640615974389973017),(1379,68725651243067),(1380,1085481319381696648),(1381,81915763957768),(1382,99515735212086),(1383,1026940575633997924),(1384,184668477859241989),(1385,9445876983410548113534),(1386,140203907317936),(1387,7181475876),(1388,33853833920188962826453008),(1389,486444287844851717),(1390,262472305868950137102397882384),(1391,277330608654923736974124138512),(1392,342311506240749574),(1393,307042983687456028572718080046),(1394,2435204416456364179460),(1395,9408965501757622247602),(1396,9261373541367982907590),(1397,122408425186410819356295234),(1398,56631425687559),(1399,56631627227183),(1400,59380540940324),(1401,463924644199129120),(1402,1139492073209495576),(1403,5435883867156147364742822828769284),(1404,454917441185816581),(1405,178126320082948),(1406,2804215865172004241414),(1407,77380661380308928101482672),(1408,59380540940356),(1409,139100503318692),(1410,423386199231766547),(1411,1513271053555212304),(1412,9445881487010712445104),(1413,1157525168114761782),(1414,55531578957860),(1415,119688342092277903713206338),(1416,17614360255194815450199064448174727207),(1417,122602056712224),(1418,8117513257767505510534),(1419,8523702366),(1420,141295700902000),(1421,9445881516150925017278),(1422,3468379737510098706453),(1423,56631627014151),(1424,8892375587506359509128),(1425,108312969494662),(1426,47832447107091),(1427,74357461157846294518423702),(1428,22542538678277),(1429,563012082741321764),(1430,454889953395154949),(1431,2029367050631890780169),(1432,981897982155816976),(1433,120960373522613),(1434,105011884277854),(1435,1144011620587798544),(1436,69826370846779),(1437,1085481321462112396),(1438,262474118076966323544475885574),(1439,2271899778577775274351287710793772),(1440,15053047628335000698926),(1441,8892375605650314944687),(1442,119860593524822),(1443,132503634845858),(1444,8560226112736332939399),(1445,12349513891),(1446,100616656699542),(1447,1080983771162443888),(1448,103366241173668),(1449,68726725247067),(1450,609136625549358428175966994566),(1451,74357498236005667501957255),(1452,4685981960860659916841),(1453,990904630581035153),(1454,1085481871150817420),(1455,633902378359595188227398795426),(1456,68916557090809215412502669),(1457,463901001544548359),(1458,144296838723706290810476723457673614475268),(1459,56631426162767),(1460,9076626847213796319401),(1461,88255311515560969450618884),(1462,563012082607030308),(1463,53332421533776),(1464,126458804101254),(1465,563012083211083824),(1466,122601385640006),(1467,9445872513900143747292),(1468,563012082606833724),(1469,77380144830940816776732848),(1470,130299040931908),(1472,855780146803818641),(1473,508966138030718993),(1474,508960090381033489),(1475,120960977502356),(1476,423386197419933718),(1477,855787295642853521),(1478,572025879736918108),(1479,824251100920053800),(1480,62127776063527),(1481,609136019573626447386241253544),(1482,140749837713553),(1483,2089213),(1484,572019281391935567),(1485,77380661434329030999867565),(1486,7010609527006506008721),(1487,1035925232349929606),(1488,563003285842878496),(1489,5839020087),(1490,9224480049372071608498),(1491,1130507972356915350),(1492,549493036112338997),(1493,67074706038837),(1494,1153061708312993982),(1495,9445881516150320775343),(1496,140754468946140),(1497,1108018014988288207),(1498,1148545463832297679),(1499,69825498636355),(1500,441397847553171511),(1501,5839020054),(1502,999914030134444182),(1503,55529833930793),(1504,70126147096801536703266948),(1505,17181941996),(1506,56629345574953),(1507,1801492083522560018),(1508,8523251547150365376678),(1509,99517749035156),(1510,1153061708514320574),(1511,140203907317929),(1512,2292162378722577750530310229311524),(1513,14647165178680061501444),(1514,1044925280349356118),(1515,129757943210148),(1516,8523538499),(1517,131398552535110),(1518,1044961022799421573),(1519,6308945987),(1520,391847256133091353),(1521,129757943210210),(1522,77380144857964063808102545),(1523,508960090515251217),(1524,1148550411634647238),(1525,9445818463007429755049),(1526,69826371084375),(1527,127008962322565),(1528,1153061706366836926),(1529,69826572509251),(1530,936861434247258248),(1531,1085480221950484616),(1532,572017629976780822),(1533,77380144848956864620781744),(1534,55531914371117),(1535,69823915520293541906776200),(1536,1148518522240155798),(1537,3763487110841554223108),(1538,13503584177088541343783),(1539,1148550411634393254),(1540,2324537473808440926213),(1541,98967322140813),(1542,1148555359906676919),(1543,2576128490155799620174094440783916),(1544,887308094182588581),(1545,88859848212345678522023942),(1546,1040457421293019305),(1547,508967237542346769),(1548,119860593524760),(1549,423386197889835030),(1550,423386197889835033),(1551,1080990362929848399),(1552,131956228079728),(1553,563017029805056045),(1554,8449626711987856973988),(1555,563000534513369133),(1556,391858251249369095),(1557,1468229559052197894),(1558,2576128491667288936085707345477676),(1559,436900846270357521),(1560,454917442997755909),(1561,100617462030469),(1562,631424986976139899957829845014),(1563,2292174759330715724226834555011078),(1564,124809335308436),(1565,53332622811168),(1566,252559716987521837668862312452),(1567,262470492332655769768214151186),(1568,104466222612529),(1569,307041169708493862060008505410),(1570,1153061705090981983),(1571,75319298277412),(1572,4686036006804967399511),(1573,572025879535558743),(1574,901258132033129809412350246956),(1575,262463237744553761983627837444),(1576,1652857348336697348),(1577,1026913079789002789),(1578,8892402627796626940069),(1579,436900847075663889),(1580,262473513614020486333089488900),(1581,19948751844240868136501252),(1582,2028404386586195586886435954900998),(1583,262460819745340580137078677510),(1584,119860593524832),(1585,262470492037476332790507159556),(1586,139103053660184),(1587,60480052158502),(1588,495452587550883862),(1589,572013781216305199),(1590,574473093752453557095543177385),(1591,130306893258900),(1592,32040076413534073967444034),(1593,140753394712749),(1594,8707908163811694452869),(1595,572024230469533775),(1596,846777347407683748),(1597,119687567288493311217205314),(1598,77078245444448234050519202),(1599,1022421581635739802),(1600,391847256133115929),(1601,562982392705753108),(1602,26391030702085),(1603,120958896783493),(1604,572025878663061566),(1605,1148550411634647206),(1606,125908847050773),(1607,2150190453584401461496005454520324),(1608,32040297760945562395926534),(1609,572019280922157135),(1610,463904850171043881),(1611,4058770141607484596265),(1612,1071984270166507591),(1613,2576128492272046993798198600974340),(1614,463901001410486280),(1615,1085497267938148548),(1616,309519165997544756919495245870),(1617,15089828501747556081668),(1618,129757741858853),(1619,463901001746030614),(1620,3800421122591875735577),(1621,119688342114800850189107244),(1622,4827785482278566801817606686490711),(1623,2804215876716876439558),(1624,3800452665381587591193),(1625,831924723608170158328480210953),(1626,7181320242),(1627,216195324652494865),(1628,1652879341253935148),(1629,4685972946511357853718),(1630,311994743918519647700338982956),(1631,4501446958981254275122),(1632,90713736257586),(1633,279808000370424893023302664236),(1634,4612194981816908029993),(1635,69827377856572),(1636,2150158270771006118244577152696359),(1637,1010193228196248572405989523504),(1638,21104030009139818081447655068085469228),(1639,62129655373895),(1640,279807395833728110513388732462),(1641,144296838723706290810587421937615168020501),(1642,283753167957860360),(1643,2150098843603716468584700197396484),(1644,810742502202318997),(1645,14647106653327127003140),(1646,563003286044237904),(1647,17613609726801645310645872814238875652),(1648,17614096554156082120614521895129235460),(1649,887312491557822471),(1650,68723436593188),(1651,572024229798355023),(1652,16980590828),(1653,140750106263615),(1654,123315119627687931564097602),(1655,140754468405431),(1656,7305658333200229924999),(1657,1010196855158174857030877593632),(1658,69825297096763),(1659,9408695262138332397718),(1660,14610330271413866733609),(1661,13429788191944442880044),(1662,1139543212245418148),(1663,441397847687389234),(1664,16912310364),(1665,68726725247027),(1666,140204712902839),(1667,18279035132505849540092631231546671108),(1668,135252279746723),(1669,141304223744096),(1670,66498447197157976387485828),(1671,9445881521099398504638),(1672,495452588557590569),(1673,1153061709118423223),(1674,77380587593330983257538729),(1675,1112518865903722692),(1676,1085497268072390852),(1677,626467786025566774630070681732),(1678,98530332310453589293457414),(1679,981897982156111924),(1680,855785096552431751),(1681,69827377356839),(1682,76473782543651419735949460),(1683,981897982156128310),(1684,1135026966690889852),(1685,9408875428115539132518),(1686,141304357847136),(1687,391858251249393671),(1688,37783470239414393355223084),(1689,1148550411030175906),(1690,1085493419445690537),(1691,1085493417432424617),(1692,7010591506009920127131),(1693,6936804528615570292891),(1694,981897982156013608),(1695,1153061708514443439),(1696,88859848212345678522023959),(1697,67623992074276),(1698,563000534983155748),(1699,626473226597592430476897976465),(1700,1040445326530781329),(1701,932341889620885640),(1702,4612194985664661921840),(1703,563012082606833700),(1704,792729751416569992),(1705,144128933447737351),(1706,95669055668379),(1707,9335043388883439091857),(1708,1031427681043259561),(1709,77380661380311125580972207),(1710,99515802632216),(1711,6752319077325906935860),(1712,140202699489376),(1713,9335043388884110295188),(1714,10847144917140509089798),(1715,10847144930335655264275),(1716,8523251547150365376681),(1717,1153024871049273506),(1718,66497930688330510596587668),(1719,100615448461408),(1720,572024230469156911),(1721,490925348289396781),(1722,1067422938258866223),(1723,100616656674966),(1724,722987208043732522256977526788),(1725,9445818437715709345954),(1726,628947897750361596845895303334),(1727,5111761501465224958596606862622853),(1728,4021867623168180912174),(1729,33551713361930227492012084),(1730,55617339998828423864926358),(1731,100065692762249),(1732,9445872502353861918882),(1733,2150175607069896720337864199553028),(1734,572024230469533743),(1735,6936804533563708219540),(1736,508963389318815791),(1737,9371594577066535952409),(1738,62129655373872),(1739,7231902889799566033029),(1740,132506520756388),(1741,3726683693039764267029),(1742,1044962114592628775),(1743,2150158273491163044391430960373764),(1744,631424986976148929156377723030),(1745,129757741392005),(1746,1112516666678870180),(1747,463924642386616327),(1748,1135007721545826428),(1749,97314363261008),(1750,4649056922774018555943),(1751,311992928758700120052307689494),(1752,20937491084450417059085756914458632214),(1753,9445818463007429730480),(1754,1044949475913162761),(1755,120960977109132),(1756,38085775481295445602770983),(1757,137451705688242),(1758,1044936280432255139),(1759,4649056922774018572325),(1760,262474421489161483201370275844),(1761,17614360195764928077432756408097587204),(1762,936862533758886024),(1763,846777897297715345),(1764,120956212314173),(1765,77380587498733948458311842),(1766,123615875086315979421130761),(1767,238708374114541573),(1769,4575269945379467411493),(1770,4575269946479180365861),(1771,70126183976778884971831441),(1772,495452589698260999),(1773,1148540514217672758),(1774,1044961022799544357),(1775,77380587498734498214191266),(1776,97309530816520),(1777,633901772789619450735701172265),(1778,8560221604188903317640),(1779,132506654990502),(1780,172881056005563541084963227886780913172486),(1781,1139543212782248098),(1782,74357498236005667501891719),(1783,631419546256306113692793381026),(1784,61662079786373210780573828),(1785,1071984270166843558),(1786,9335092933428417732770),(1787,572019281996046430),(1788,8892407130847169839230),(1789,38387564236863727164506116),(1790,77380624540863419407794192),(1791,508967235126427693),(1792,71335183677961894102442152),(1793,113809185407112),(1794,8523224525002107011222),(1795,436900846203306001),(1796,9408843893572164190248),(1797,184665178586136583),(1798,2576145824943828100137532698705924),(1799,144296839149656700434263349706304727998468),(1800,139103590523025),(1801,270245118056177705),(1802,418872699906048006),(1803,1148557005482696866),(1804,2150187984958800258231751212867623),(1805,311994441502579288907440308268),(1806,238718270792957957),(1807,8560226107788530868359),(1808,70125372275003635812999190),(1809,17614238565688953697295509570730377220),(1810,626470203840285498540880658594),(1811,1022421581367271574),(1812,574474000446755190729370951762),(1813,9371770231199187894398),(1814,124809201172684),(1815,1153060608063275196),(1816,33551602663466231138934790),(1817,29139474219027),(1818,391830761445163027),(1819,551275048751903001356574278560723528859654),(1820,423386199231766535),(1821,314470926228459746264162025476),(1822,6752319061932744146996),(1823,1139532215585407016),(1824,891803995751981191),(1825,127005875118215),(1826,9445881522749001294007),(1827,9334876752394328989736),(1828,9334876713361531920408),(1829,1148557008704340130),(1830,9335092958717655023784),(1831,77380587498733948458254481),(1833,9445872497404046229649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2741017,get4 s2741017 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2741017 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272e3c3834f13e9 0x1fdc3e4831114ea 0x12244a6458d8b1a 0x291c52585030c8a) (w 0x394c3cc49f58732 0x245414f8398948f 0x13746564a67869e 0x1e7413a81e70c4a)) (q (w 0x393c1cc88fb0cce 0x9d61a78e4b1c5e 0x1efc1a78e4d0fb5 0x13441b682750f8a) (w 0x1344729427582ea 0x9d43e0878306da 0xc444e5427582ea 0x16340ba82750f92))) (q (q (w 0x6240c3830284eb 0x20843fd88848b1b 0x2c642318e229397 0x13ec26e889d10ba) (w 0x39344e54b7f89ee 0x20943fd88889ba3 0x148c6e88e0d1c9a 0x160e42a85829c47)) (q (w 0x217434d8c7b14d9 0x160a536ce0d104a 0x29b40c382890476 0x19a43128ba706fa) (w 0x388c2ae856d083a 0x148c25e864f069e 0x87c27c437d86da 0x44c1be8b7e843f)))) (q (q (q (w 0x4dc098807b021e 0x1a34348864f0e36 0x160e4ed867486fb 0xb6467a860f1312) (w 0x38dc012871705b6 0x13e4025845f1c1a 0x4dc09884f71876 0x391c404880d1c6a)) (q (w 0xdf43fc88050fea 0x9d429186910d1a 0x1a34706883a86fb 0x4c403d81131616) (w 0xdf43fb871b026e 0xdf613a85230c9e 0x276e16d8cf5186d 0x19a40cb80b7174d))) (q (q (w 0x3744726856d110a 0xaec16c40b79042 0x22240cb8a6d986e 0x30de291889d1c9a) (w 0x13d444d847f14a1 0x33e467a88429137 0x13cc67d85e90bca 0x1a6c39387631136)) (q (w 0x2c5c34c86950d46 0x65c5db85e589ba 0x2c5c4ed818f032a 0x148c3278c3709ba) (w 0x7ac1eb8e40986f 0x143420c84c499f7 0x37ec496861108fe 0x26c26e8c64f0bc2))))) (q (q (q (q (w 0x15c44c684c51bf6 0x226c2798dd10ada 0x1a5435187270e9e 0x8444dc64f0d32) (w 0x33ec40c87ab1ba3 0x25a43c288251c9a 0x2dc61b881d1022 0xc1a05bc9b50a46)) (q (w 0x134405b4c37856e 0x5d40878113025a 0xdb438d868d0d22 0x2de13a837d069e) (w 0x1204711c43d1805 0x137424f84a311b2 0x38d6291864f1632 0xb642b88c7b1181))) (q (q (w 0x227444481970ff6 0x128c6fd88d89c83 0x39347204e5189ba 0x39065dd869b1ca2) (w 0x390424082bd0819 0x127c2408e50881b 0x1d82729c969104a 0x13740ac879d012e)) (q (w 0x39c092849f0272 0x103406f8481057a 0x134471a8e531c82 0xd3c05b813300f6) (w 0x148c38d868d02ea 0x2de13a837d06da 0x63c0ca81970bc9 0x193c089812d13b6)))) (q (q (q (w 0x1ec71d40df89ba 0x4cc24f84a311b2 0x37443ad40df81be 0x148c7268cfb1002) (w 0x202426888050ff2 0x43c0898117136a 0xd3c0ba87831c8e 0xc540128834881b)) (q (w 0xb6416b85ab0bcb 0x236402784811162 0x4cc24f84a31182 0x1a34404880d081a) (w 0x20143fa8e470d22 0xdf413a80b70ff2 0x137438d80de816f 0x20cc585868d1076))) (q (q (w 0x2dc41387f7101e 0x148c327827506fa 0x15b43fd87b0816f 0x9d63d1866b11ce) (w 0xb5c1bb81e7186d 0x18cc198834d0686 0x16540f3823886fb 0x1fec1ab87b1060e)) (q (w 0x18d4322856d0cf2 0x1e8c333866b0c4a 0x2632206c6330f42 0x9d241ac56d0bb2) (w 0xdb44fa427589a2 0x12f427a84670efa 0x9d43dc8e49081a 0x319213ac7a106fa)))))) (q (q (q (q (q (w 0x9d43de88cd1c8a 0x9d63d0837d0c66 0x1c1c206c26d0d3d 0xce44c4898d136b) (w 0xb642b6857319ea 0x193c0cb87fb05b6 0x276c72687b093b7 0xdf472487b50f46)) (q (w 0x1ef43d287a1021e 0x1a4434687b909a2 0x1e9c3d2810f04ea 0x15242a049f5816e) (w 0x18cc677827505f2 0x152429d42758a06 0x1a343de88d90b42 0x65c3d8850304ea))) (q (q (w 0x128c46083c505b2 0x1e9c3198e4913ea 0x2de05b87a50f46 0x1b8c13ac19511c1) (w 0x1b5636a86d30d32 0x1636319858d1c09 0x27d604b810902b5 0x2304250843b1805)) (q (w 0x5c261bc615057a 0x13447274cef816a 0x144267dc36d0fae 0xb642b886130766) (w 0x4a6e8c1970ff6 0x1214702c0d3016a 0xf42c687e10722 0x249c4a585950082)))) (q (q (q (w 0xee42a48d1b0a32 0x13446e888710a06 0x1c8c67d869110f2 0x1f403d878f1946) (w 0x21043ff813700e2 0x205c3eb810f06fa 0x140c2a489268b1b 0x5c422480da99f7)) (q (w 0x1b540bc4d1b816a 0x205c42087ff0a46 0x23ec0f38ba68dab 0x242247dc3990cce) (w 0x1b945d381d704b6 0x80434c88710382 0x29b41478195032e 0x134447d869110f2))) (q (q (w 0xdb42c6812d0daa 0x21d4087811306fa 0x1ffc38d87d71082 0xdf605b88170a46) (w 0x6340cb8cfb10e1 0x4cc03d8c3705b2 0x205c1be871b0a46 0x17a21bec0b70ffe)) (q (w 0xe722c6c245047a 0x20b236ac3971bbe 0x2dc3d780b706fa 0xdf652f8210816f) (w 0x1252139c2730471 0x22ec47f48fb8212 0x19d41ab85a10a7e 0x1374714860d1162))))) (q (q (q (q (w 0x11441be48ff8c66 0x22ec16c8851031a 0xdf60f082b70c52 0x2144030808d0755) (w 0x62431482cd06fa 0x13c601437d8c66 0x138423f8a5290a3 0x24260878b4c9177)) (q (w 0x1c41be89f10265 0x1a443468389042a 0xc340f086330f9e 0xc346848e1686fb) (w 0x23fc41243898c66 0xe240f0837d102e 0x18cc1868d090aa2 0x13346ed437d816e))) (q (q (w 0xd8c3178e4b152e 0x9c28849f19076 0x297e1ab89fe94a7 0xb5c16c826d0bc9) (w 0x236424088b1009e 0x137424f84a31182 0x209c0998b971076 0x26d419c45e59066)) (q (w 0xaec4c48bfd0cea 0x26f416d860f0c26 0x193c417889b033a 0xd3c41b8833104e) (w 0x29a244dc4dd09a2 0x5143f081690206 0x23246a48d27090a 0x140c4c383b91296)))) (q (q (q (w 0x13444fa883b1136 0x5d43c3834f172e 0x43c2a887c90a46 0x20b42f281170226) (w 0x262438b85829137 0xb6471b8cf50c1e 0x30ec012845f05b6 0x137470684f909ee)) (q (w 0x261e3e489f08b07 0x13445e18deb14cd 0x226c4f8c691136b 0xd0c53d489b8f92) (w 0x181c48b85bf0472 0x160c41b8b0b055e 0x13e427b845d097a 0x261c26e889b026e))) (q (q (w 0x20b42f28113022e 0x203c3e488330aa2 0x148c327837d104e 0x1b2409f437d816e) (w 0x179615d82d68b07 0xd5c2a286291791 0x236445883c50b42 0x3924319849f0946)) (q (w 0x1ef418681e10f5e 0x1e9c0f089090712 0x29da05bc0b706fa 0x4645fc85a11932) (w 0x30f2117c119045e 0x32d4377437d8902 0x75461e86e50902 0x9438f8243062a))))))) (q (q (q (q (q (q (w 0xbd4553891d04ca 0x209c15c88e31902 0x23621c4c11905d6 0x25645c4889b9b3a) (w 0x148c40b89691213 0x40c3d549878232 0xe242a8898694d3 0x29b629180b703e2)) (q (w 0x133468f83750c81 0x1a343178e4b098e 0xe243e28a6d104a 0x29b605b852303e2) (w 0xae44718b2f0711 0x394c40b4a7b8232 0x19b44c3854d1042 0x2a9c53d81190e3e))) (q (q (w 0x28a44e449878a46 0x1e144c388250d1a 0x1fd43e2807d00f6 0x29b41888aa714f6) (w 0x261e05b82eb0a46 0xdf24d3c103134d 0x30745c4849f06b6 0xdf608c82eb104e)) (q (w 0x242626e81191211 0x112413f8d5502dd 0x154448449c98896 0x127c2408de89453) (w 0xbac41384dd06b2 0x2c5c15c82f5038e 0x1ec2536cc1d09ba 0x1e8c3f88a7b99f6)))) (q (q (q (w 0x25ac2cc8c18952f 0x168429d853d07a6 0x18d432286430cea 0x199c3358e2f0c32) (w 0x1ebc26e84d10aa2 0x238c0c68a970b33 0x261c3d2891d0662 0x19046324645816e)) (q (w 0x18bc320c3751c96 0x261c3d086450f7a 0x13744588a428c8b 0x2a5e02c84a29487) (w 0x359a597c11d05ea 0x1bdc37986a10dce 0x1e8c2a88a4306b6 0x1ec44de8b2f0fe2))) (q (q (w 0x1ef426e8cf519f6 0x247412186450d1a 0x148c3d788e3031a 0xae43da82eb104e) (w 0x2de05b89870f4a 0x189431a8ab51959 0x18d459a86458c42 0x211e0cb8846930f)) (q (w 0x103c00c801d0751 0x24521dfc3c3077e 0x78447f43c383ce 0xf0e0c383c2956b) (w 0x214259ac54f1569 0x4ac25188d9087a 0x30de26e80f901f6 0x1d5461589b10305))))) (q (q (q (q (w 0x34243e749b18e5a 0x30ae4168633061a 0x1f841d8881310e1 0x199c2b68623092a) (w 0x1ffc1a784d11786 0xc4426886d498cb 0x319236ac7c9069e 0x30ae05b80f71856)) (q (w 0x1544632c3db0a75 0x18d424a86750b42 0x38bc33386190c46 0x326626e834f09a2) (w 0x3ec08b81291c19 0xfac6324cad81f2 0x18d424a86750b42 0x134471786670c46))) (q (q (w 0x137407b8633069e 0x3dc6158c990daa 0x57c5a646d5816e 0x1f5c0afc1e1061a) (w 0x31845ab84069857 0xed401f83eb07b6 0x19a43108623092a 0x56c0a28e4d0416)) (q (w 0x18cc3eb89a702ae 0x134461584d1069e 0x2dc07b882d069e 0xdda615c6d50d22) (w 0x342400488a918de 0x13740f0830d130e 0x2631984d1069e 0x5d424a848f0f05)))) (q (q (q (w 0x127c09a804708fa 0x20246568c371ca2 0x3e407d80f70f82 0x19a2632c4d109ba) (w 0x1f8410583eb15d2 0x11f41e285a1092a 0x32b424f84a311b2 0x134426e80f70a46)) (q (w 0x300c671849495d3 0x23643cc847d087a 0x13744b1849f0946 0x13e2637c7eb09a2) (w 0x4a46518b7f1362 0x2ba442a8c6f022e 0x193c319800918ca 0x3ec33680f70a46))) (q (q (w 0xd3c26e869101f2 0x26c623e849e8013 0x5d424a848f0f0d 0x127c09a804708fa) (w 0x20dc6568c371ca2 0xd3c26880090f92 0x3e407d80f70a46 0x2dc61584dd0d22)) (q (w 0x45c70540098daa 0x1f1407b815e891f 0x191236ac4d1069e 0xdb46a38d6303ce) (w 0x56c72687850132 0x13441a781750c8b 0x148c3e2881712d2 0x2ba44af864495d3)))))) (q (q (q (q (q (w 0x134436a881712d2 0x3dc2918821069e 0x2440787c5016e 0x199c1e189868c8b) (w 0x205c4b4834f09a2 0x2440786450d22 0x12144be40098a46 0x2b92322c4d10c86)) (q (w 0x153411746d5838e 0x269c1dd877a95d3 0x25641a784d1092a 0x11c697805908fa) (w 0xbac41381f1187a 0xd6c15c811905ea 0x2e743c74b7f9902 0x55c101814300fa))) (q (q (w 0x71c45b84d10502 0x1ffc43a87d70726 0x388a615c2eb104e 0x13744ac88d9165e) (w 0x2dfc188834f1856 0x320417a835706b2 0xae4175811901ee 0x355a5bfc0f901f6)) (q (w 0x30de1c98c2b853a 0x2dc004852316fd 0x2e2454b837c96ff 0x28a440b437d8232) (w 0xd3c2688c369453 0x30743c28357152f 0x46407b896912c6 0xc443fa88170f8a)))) (q (q (q (w 0x241758b7f1452 0x2322004c0b70a46 0x393a1c3c3871352 0x2e5c43e496986e2) (w 0x1d82514c0091353 0xfac1dd854103d6 0x1884311849507b6 0x57c726820b1152)) (q (w 0xd3c26887f3134e 0xeec24a43db8c66 0x11c697876108fa 0xc4454b879c87d7) (w 0x2a5e61e81f112c6 0x21743f989a707d6 0x9941ab834f09a2 0x320408c82b905ea))) (q (q (w 0x3dc29183db1076 0x2dc07c80fb0012 0x136c42843db9452 0x30f21f5c49f0942) (w 0x1252428cd2f04ca 0xf6a5bfc47d076a 0x11bc22d43db972e 0x299a61bc0b507a6)) (q (w 0x1fcc268869106c6 0xbac1ed8009113e 0x299e21a8a82913f 0x4d40ba8b191bf9) (w 0x2a5c08c864f0e3e 0x320417a835704ca 0x1fcc41d81190572 0x3ec00480f70a46))))) (q (q (q (q (w 0x175c51480b701f2 0x227e44f882707b6 0xf6c44f83750d15 0x245cb882487b7) (w 0x11fc24f400987b6 0x1eba44fc4e10d17 0x1ea407e4a298012 0x3f401682d481fb)) (q (w 0x7ac1dd8778952f 0x22a43118987092a 0x57c4d38e4d0416 0x2dc07b84d1069e) (w 0x29ea0afc0090f42 0x57a4c3c18d032e 0x243de8a2909ba 0x253e240894e82bf))) (q (q (w 0x23646b1810f00dd 0x14fc10885a104a6 0x154436181e3010e 0xd3c0ab814302b6) (w 0x176c4c6406f87ae 0x32143d8820b15b6 0x1de403787a31c9a 0xd3c4d380fd0042)) (q (w 0x1e8405b80f709a2 0x2cbc4a780090f72 0x13740af87a70572 0x243d287bd1452) (w 0x134434883c280df 0xa9a0afc54d11fe 0x634303853f07c2 0xd0c16a896b0b7e)))) (q (q (q (w 0x1664198834d067e 0x1a442a687a1055e 0x261c15a82d4854f 0x1a4415387a30622) (w 0xae42a68a4306ae 0x28a4037815f0f4e 0x1be00487a50f7a 0x3f408f8481093d)) (q (w 0x57e07080fc823f 0xa9e1ad81c31265 0x18bc3d0868d0c81 0x33c215ac06f0012) (w 0x2b406a433f924a 0x267413286f88787 0x46c5928a71129e 0xae43f888b70902))) (q (q (w 0xf86471891d0486 0xf842ccc11d151d 0xcc441443e18572 0x21c42b688468c83) (w 0x26fa423cb770cc6 0x1efc414896b81ee 0x267637c8b40931b 0x26fe15c8a971239)) (q (w 0x3912514c2b91241 0xaf45704a438c62 0x15345054a7b85b6 0x187431582fe951f) (w 0x2d06308849c952f 0x204a632c7f31369 0x1844501496b92d6 0x248c0b84a0388fa)))))))) (q (q (q (q (q (q (q (w 0x248e0598d1b02d2 0x2092637c11912c5 0x13445d84c998086 0x345432183be9763) (w 0x188c4234b7796ee 0xec44094847931a 0x19ac311856d092a 0x3dc42383310cce)) (q (w 0x336424a48478f7e 0x15644f9498d8a3e 0x32d63eb89b493e7 0x31825e6c3751799) (w 0x13365bb84c7099a 0x1dba47ec34f11f9 0x16845d64ce38dce 0x34260e489a0975b))) (q (q (w 0xeb24d8c9b10929 0xc345844d15881e 0x351e1ac86f69613 0x31126a4c043102d) (w 0x139c5674d9d86ae 0x24fc3504dd189d2 0x37a602187f49bbf 0x26d2695c4e91a55)) (q (w 0x1f6c4da4deb8f82 0x1ffc26888469bfb 0x2b8425e8de2908f 0x31926f1cc3b09ee) (w 0x2b843204e0b972e 0x127c49f80e11bc6 0x12f43df80f71406 0x19060cb8c3b09ee)))) (q (q (q (w 0x280c24f81290f41 0x13440cb87bf01ee 0x190626e8641136a 0x190402187c51369) (w 0x19066fe8e0b1bd6 0x3524320884710e1 0x13fc57946418c82 0x26d61dc898c908f)) (q (w 0xd241a685530709 0x190426888e70b0e 0x166c1278a98870b 0x190646f88cd0856) (w 0x2734401804300dd 0x203440486670c6a 0x19062688641135a 0x32643dfc96b0f7d))) (q (q (w 0x199c444856d0c46 0x190426888cd0cd6 0x272c4e6887e91cf 0x3dc05b885b0f7e) (w 0x31cc2cd8427092a 0x137433c867506ae 0x18d4311866b0ada 0x239c32080430cce)) (q (w 0x109e2688385069e 0x3f22cdc0431041 0x2eb42f140fd929e 0x15b471f8a990502) (w 0x20343a488df119a 0x1f8a320c7c11012 0x2e0c3ce4749869e 0x393c46fc8a3141e))))) (q (q (q (q (w 0x19ac2b685951192 0x19043a484d10fe6 0x19062138385069e 0x243c4e6832106b9) (w 0xf2454d89cc8e93 0x285a473c3fd121e 0x200a4b5c9cd0c1a 0x1f844e680f7016e)) (q (w 0x12f433386230c6a 0x37a426e82cf09ee 0x29d452340b79012 0x188c1bb87e101ee) (w 0x12f433586670b2a 0x223c65484f7106e 0x1fac26e82cf07b6 0xd3c05b859b0f72))) (q (q (w 0x2de1c284270c82 0x166e3c987df1c9d 0xd5c2cd80430569 0x199c31a89cd0cf2) (w 0x2dc27b895f097a 0x2de1a7864109ba 0x1e6426889691b11 0x166e3f587b902ea)) (q (w 0xd5c0ba8e4f0f25 0x273433c87b30fbe 0x1d224b4c6670c6a 0x25a24e5ca510e32) (w 0x1374336806f09a2 0x280e0e483c892d3 0xe142cd804312d1 0x2dc1a78641084e)))) (q (q (q (w 0xad4654888e816f 0x31a2213c7b91042 0x188c4da459b8392 0x28642b686630c42) (w 0xd3c3f1887c8c83 0x32ec0bf4663816e 0x19dc1408cea8fc7 0xad443985a30c82)) (q (w 0x19ac33385950c6a 0xd3c1c280b710f2 0x168c2cd43858cc6 0x1efc1c288708c83) (w 0x2ec42b688170c46 0x1ffc2688bc30086 0x126446c40b7816e 0xe162d18a7f142e))) (q (q (w 0x1d240e886e90e29 0x23641e582650232 0x168c53f89d5121e 0x1a1c4bd88a88933) (w 0x82e085815b0416 0x1e8c24c8803056a 0x26b440484d1069e 0x2dc3468691101a)) (q (w 0x373c58346639002 0x2a54508875a8ccf 0x1efe5b0815a8cd7 0x2da4b4cb0d1505) (w 0x29ec414497b8d22 0x22224dac1971242 0x13446924a0f8d1a 0x291e03d8ca2942f)))))) (q (q (q (q (q (w 0x389253dc07b1335 0x36c04d8099053a 0x1d8404280ad0786 0x1e7422e89a713ea) (w 0x13443f98b8509ea 0xf1c4654a9b869e 0x29625d6c5a516c3 0x224c15a8a598216)) (q (w 0x13e40ba879d175a 0x2ec626887bd08be 0x65c46f8a591049 0x193c54189690ae2) (w 0x1a525e1c4d1113a 0x2e9c38381c115a2 0x15cc15d88a90672 0x2bc430b89b50ada))) (q (q (w 0x2094449819709fe 0x20ec1b186c700de 0x15c08781190226 0x11fc255849d093e) (w 0x2a6c5d88bc307f2 0x193c58c87bd069e 0x1a344bd8bdf0cc6 0x5d456f4a9b816e)) (q (w 0x2f7c54184f709ea 0x29662688a5895a3 0x1bc4478c1f16c1 0x87c0ba879914b2) (w 0x106c5784b618f72 0x2084447819706aa 0x5d43cc8a5900de 0x25ec3dc86631876)))) (q (q (q (w 0x185c571893a94b3 0x65c27f8af10a56 0x1b1c0378821111e 0x127c1368119106e) (w 0x18f44868bed125a 0x2d8452c8ad108fe 0x1a34331864f0f72 0x25ec54d8b17016e)) (q (w 0xd3c268820a94b3 0x168c5118b588417 0xd3c105806f0f66 0x2bea511c68d09a2) (w 0x206c4ed881301f6 0x13441a7883516b2 0x1c741058b1700de 0x193c54186f109ea))) (q (q (w 0x288c58b868d17be 0x198c4bd8a9b14b2 0x1a7c3a74835816e 0x1314142828b0c7e) (w 0x16a427a85e70cea 0x198c327883508be 0x20d652c8a9b162e 0x13441a78cad13b5)) (q (w 0x2fb458b806f10b6 0x18f44e6847f093e 0x2964511868d0416 0x2dc331897b1536) (w 0x15c0898dfa93b7 0x1434308892d093e 0x17844b484190332 0xfdc231857109ea))))) (q (q (q (q (w 0x296451189db106a 0x198c3278a9b162e 0x20d64bd8bdf016e 0x2fb454581c51395) (w 0x21fc2d18ca90792 0x82c444806f1032 0x1ec434684d1069e 0x2f7c41a8881110a)) (q (w 0x20d605b866312f6 0x27d43b080ad0e11 0x20ec1b18b850f3a 0x224c0cb88f312d2) (w 0x82c4d3806f104a 0x1ef444e84d1069e 0x1354327868d10ba 0x25ec26b84db09ba))) (q (q (w 0x20d426e8b190cc6 0x137450780b70c9e 0x2272331c0b7106a 0x12042504709962e) (w 0x87a41acca30d46 0x9943a448f389ba 0xad23a4c3c9121e 0x46440187f70d8e)) (q (w 0x18f43d1849f139a 0x13dc27c8c4308fe 0x20143fc864f043e 0x202434689ad101a) (w 0x26b461d80b70d22 0x23624b4c0b70d1a 0x9b42da49cb85de 0x183445885b58cea)))) (q (q (q (w 0x127c02b8c909163 0x1a3444e49db893a 0x5a40a18a4a941f 0x1d8405d808501b6) (w 0xd8c4fa89a71522 0x1e7408c834f1c22 0x43c34687bd0fe6 0x129423f849f1447)) (q (w 0x283c22f84671886 0x12f45ef864f1632 0x29ec34c4a5988ba 0x185c15d835d0e22) (w 0x3934410888f0a4a 0x44c08c8b0b0d8e 0x9b4327834f0f72 0x29e41fa4a7b80ae))) (q (q (w 0xee467d8549031a 0x75c03d820094f3 0x29e43d981191946 0x38dc1e886eb0e5a) (w 0x15c53d89cd0bba 0x127424f826d078a 0x11fc31e890d17da 0x296458b821f1886)) (q (w 0x2f7c27b84f908ba 0x198c4b4897b0c9e 0x30ac06d4a59816e 0x4c405a808501ee) (w 0x27d45118a910ec2 0x13ec3ce845d1c22 0x19144d38a83170a 0x1fcc42e84d1069e))))))) (q (q (q (q (q (q (w 0x1354327868d0f7a 0x283c26b84db09ba 0x193c52c84dd1632 0x289a507c663016e) (w 0x2a443b08a2387aa 0xd3c3228a9d134e 0x137426a868d11be 0x17a42f082810b42)) (q (w 0x118c27d84bd083a 0x30ec26e8b190bae 0x2dc3278a0f0822 0x1a4440448df92d2) (w 0x11d42378d3c92d3 0x11d42378a90941f 0x229c5f688e694b3 0x273430685a31406))) (q (q (w 0x118c54548e789ba 0x239e26e85a311ce 0x127c00c810f1a35 0x11f42428371053a) (w 0x280e26884951aae 0x5240a18a4b1459 0x4940b4892519e2 0x109c585836d14f3)) (q (w 0x2140568a030216 0x27d44d38e110eca 0x5d4268834f0f32 0x1ee44b487eb09ba) (w 0x1a44346864f1632 0x29e2213c3b9016e 0x224c654883b06c6 0x280c085806f104a)))) (q (q (q (w 0x38443b08085015a 0xd3c3ce89f5134e 0x1fcc3de817509a2 0xee405b868d101a) (w 0xd5c087833e92d3 0xf2448788d90382 0x42c03788030b46 0x1d6c04280ad1406)) (q (w 0x1e0c4d38e1113ea 0x1f043d18175069e 0x18742a0433f8772 0x358c24a83d703d2) (w 0x6dc0d9810b0ef2 0x140c67d8549056a 0xee43d087b3134e 0x37c08c8a6c94f3))) (q (q (w 0x11c0428a0301ee 0x38444fa89a70eee 0x1bc3ef87931036 0x5d43848bdf0772) (w 0x20c206fc34f14f2 0xf146b187711bda 0x61428a81b70232 0xb9c24f849d0b2a)) (q (w 0x18ac23e84871152 0x125461c861d0c46 0x29e406f810b0d8e 0xee419f834f11ce) (w 0x109c4b4870917be 0x237c05b868d0cc6 0x15242e740df89a2 0x36c1fa8a27053a))))) (q (q (q (q (w 0x1d8405a808507aa 0x296470889f51522 0xd3c322879d134e 0x13743de817509a2) (w 0x1a441dc80df09aa 0x237c33180b70d1a 0xcfe66d8c7a81bf 0x109e1e2849b1c41)) (q (w 0xb7631682dd0fc1 0x2faa28ac5a317d9 0x263c5bb45cf8d22 0x173c300845d0896) (w 0x161c2aa8691055e 0x46e08d85668897 0x2a0a2b3c2990685 0x1a8a331c5e1083a))) (q (q (w 0x247446fc0fb01f2 0x209c38c8361062a 0x11bc6e248e785d6 0x60e23f818292d3) (w 0x241a331c66309f5 0xd4e268810b06a6 0x12ac5f68ac30939 0x1bc3d98a8308fe)) (q (w 0x209c32782cf0572 0x13dc10f87b505d6 0x2e5c3de84dd1876 0x1e9446e829a931f) (w 0x37c0f8898f1407 0x30ec23f8a66931f 0x128c24f84f909ee 0x149c2864a278e12)))) (q (q (q (w 0x198c62e84190f96 0x118c10e831509f6 0x1c443998b1906c2 0x1a6c351839904ca) (w 0x1b0c17a83570d32 0x224c15c8c8101f2 0x55c03788250286 0x1fcc268834f085a)) (q (w 0x137426d84d7113a 0x3dc38f8023144e 0x263c08c8131026a 0x209c06f81f10c9e) (w 0x27c2331cb9705d6 0x272c487498f8f42 0x263c3dc83c90b46 0x1374167806f0f66))) (q (q (w 0x7c45018b970f7a 0x2c64632498f81be 0xe22501c64f1397 0x10f42958c0301f6) (w 0x272c4514a2780b2 0x7c43278a2711b2 0x464251894f01be 0x193c58c8c989397)) (q (w 0x22c467181d494cf 0x299c46c843d0a56 0x127c06f81f11396 0x272e08c84a300b2) (w 0x13d42f0841d07f9 0x239c4498a51078e 0xb3c513806f11b2 0x11fc02c82eb104e)))))) (q (q (q (q (q (w 0x307413284a3093e 0x1c244a781191712 0x289e085842c91cf 0x1baa533c7f3104a) (w 0x7541e88a6d8e56 0x239c5338b99139a 0x99402c860d1396 0x30745c484a3093e)) (q (w 0x4645cb80df03e2 0x296406d48e7931e 0x27d43b08083015a 0x13444d38645055a) (w 0x135426e879d069e 0x198c4c7817511ce 0x37a322cb9701be 0x31b2331c7a11c2e))) (q (q (w 0xabc2ac8915122e 0x1ee2225c44b0d22 0x246c3dc48e792d6 0x77c17e805d070a) (w 0x1ecc6ac87790f62 0xd2447a8c33020a 0x1e843d28af51bea 0x235c33187bd1c92)) (q (w 0x19143d380df03e2 0x1ecc4fc88e6870b 0x1ef41c282cf00de 0x7c446b8e490cc6) (w 0x19143d387a101be 0x155c1dc83f480df 0x184424b852c870b 0xabc4f988fc8cc7)))) (q (q (q (w 0x1f2441b8b0b122a 0x239e27b84bd0c9e 0x1c5434c87410ccd 0x185c15d835d0e22) (w 0x9b429281170226 0x24345f6849f093a 0x87c621847f0956 0x13e427b8c3b1406)) (q (w 0x2e5c3278bdf0e12 0x1d9210fc64500de 0xd3c4d38d6d0212 0x1fac186878b06da) (w 0x191406f88e7043e 0x1bd210fc4f7097a 0x1d242d1871117da 0xab41a783928957))) (q (q (w 0xd8c3ce830d0a4b 0x119c255883b0ccf 0x13e461d821f08be 0x191406f8bdf0e12) (w 0x12f4225421f972e 0x37c27c84f708ba 0x1d063e28645101e 0xc343a0896b1041)) (q (w 0x2e5c10f880f104a 0x112a10fc64501be 0x191441880df0fbe 0x13dc25e84f908ba) (w 0xe4a225c21f056a 0xab4047836d0ace 0x112c447895f0f26 0x1f7c18684f908ba))))) (q (q (q (q (w 0x191406f821f1062 0x674529421f856a 0x136c541444b9336 0x280c451456789ae) (w 0x17a41a78c408e83 0x193c27d8567083a 0x13741b1885d113a 0x119c292879c8acf)) (q (w 0xc341b187410ace 0x191406f8b971076 0xa6a10fc21f09ba 0x87c06f8525861e) (w 0x159e2ab8926843f 0x144a3a0c1231c55 0x2a2a3a4c025004e 0x2c2c15a88310b46))) (q (q (w 0xe4c6e5845d061e 0x20c05688c901b6 0x20ec3b884dd054a 0x2e5c4fa89a7055a) (w 0x1f241a7878709a2 0x5d432280df0c9e 0x1e62152c06f043e 0xd3c485830d1b8e)) (q (w 0x87c0ba80df061a 0x25ba3e4c2a500de 0xd3c4b5879d06c6 0x37c5cb87c9061a) (w 0x1bc10f81750c8a 0x341433347c9854a 0x371a333c4d509ba 0x1f243c9834f061a)))) (q (q (q (w 0x191406f82b50cce 0xa94037821f02ea 0x1be06f82a51202 0x186c7138205060d) (w 0x1f6433440df8c52 0xeba10fc6211872 0x323416c42a5824a 0x87a322c2b70c56)) (q (w 0x6b415a421f831a 0x12e4630466799f6 0x1f6603787fe8f93 0x32fa473c06f0f5d) (w 0x12ac31f8b39063a 0x2fb42b985711622 0x2d6453f8a4f13aa 0x2eb427f8d0b0b46))) (q (q (w 0x210443a887910e2 0x2dc4bd806f0fb2 0x1cf46598202863b 0x324c3ea86f5048a) (w 0x2fb450c85e7082e 0x1f240b444ab8b46 0x2140568d1b02e2 0x38444fa8d6f0ef6)) (q (w 0x20b41b6834f134e 0x1f2603782811952 0x269441681190c81 0xa3c3c787c9102e) (w 0x193c68584ab0502 0x141403788751082 0x1906242897e8957 0x1bc43c84ab016d))))))))) (q (q (q (q (q (q (q (q (w 0x25ec473831d09a2 0xc7603788730fb2 0x12ae03786911969 0x168c24c86630811) (w 0xae46408b9710fa 0xbb23e4c4ff00de 0x275424b82ed8ce2 0x168c24c8a7f17f2)) (q (w 0x1f2440b834510fa 0x1bc3eb81f10232 0x1f3c416434589fe 0x21e43eb831d068a) (w 0x12ac473806f10e2 0xbb61768bf8868b 0x185c37282bd0d31 0x7462b5867103a2))) (q (q (w 0x1f5c07b834f1ad9 0x317c1408d748f93 0xcc45fe83930cd2 0x21d40f887c905ae) (w 0x1344416836d061a 0x2ce433b860f0c6a 0x84619881703a2 0xbb44168b4d1ade)) (q (w 0x126c24b83cb0382 0x168c24c8a7f13aa 0x21e427f83451a16 0x7c4037884110e2) (w 0x74625588e7063a 0x4a176c23d1431 0x128a1a2c46d08e6 0x2c1224cc1170796)))) (q (q (q (w 0x2fcc42a44ab8902 0x1f2603789a88cd3 0x1f3e4e282ef0a65 0xabc2e78bfb0999) (w 0x13362aa85870d22 0x236429484970811 0x2e5c43e85a30f9e 0x46464082b905ea)) (q (w 0x5845a6440980de 0x37a0b0c10f0936 0x368c28c85211ade 0x3143c747cf8aae) (w 0x11741c28427011e 0x1f3c2b68a190bc2 0x155c0b089c5078a 0x168c4b5836d0772))) (q (q (w 0x1024416830d0f92 0x31603784cd10f2 0x1bc0628353102d 0x271433984a2818b) (w 0x239a0b0c11914ee 0x31618e81d1018a 0x316062806f10e5 0x1a44473820b0011)) (q (w 0x220e8c0c5016e 0x3140e888e70a4a 0x74627486888013 0x3792105c2b50189) (w 0xeb40308c6107ae 0x18630e8487090a 0x18418ec10b0fc1 0x1ebc33089670f1e))))) (q (q (q (q (w 0x1bc05b87ff10f2 0x252c333818d030a 0x15241dc85190b0e 0x33ec10581b70a06) (w 0x1bea030c009018a 0xd6433c406f8d3e 0x111c11c40b78c7e 0x191c3248b430a76)) (q (w 0x16ec29b89e10c42 0x2b5a062c36f0d1e 0x14ba105c881032e 0x337a1a9c5610abe) (w 0x111e49984098386 0x2d02266ccc31a0d 0xbd2292cb67086e 0x3e407d8409149a))) (q (q (w 0x1b40f646618572 0x27fa333c53d0a76 0x240a30cc6190c3e 0x1b4183461f861a) (w 0xddc59382388f93 0x1f6603087d28f9f 0x5640ab803b0145 0x137c2d4867a8077)) (q (w 0x1906264864082b3 0x239e1dc85570a41 0x23d62bb856f18b9 0x8e09a80230261) (w 0x23f60e783cb1341 0x322a480c3e707f9 0x384a485cbe900da 0x3f408f4917866a)))) (q (q (q (w 0x47e12181fc81fb 0x14c24afc4bf07f9 0x2c7c09a804d009e 0x12f427689b092d7) (w 0x22fc66482f492f7 0x340c121863b0c72 0x25ec32f8a410cb2 0x19624bdc7e908be)) (q (w 0x12524bfc65f1a62 0xd1c4bf84bd0f7e 0x17842f482630516 0x7c41cf875912f6) (w 0x1d74004875f059e 0x1da42c240098ed6 0x118c52d45858df2 0x18ec31c8ca08f7f))) (q (q (w 0x263e66185e092f7 0x1ff24d0c9d3072d 0x18440a49a5801a 0x26c61578dbc9353) (w 0x64c578824103f9 0x278626086589397 0x23aa4f9c41d18e1 0x1c3419c49f98876)) (q (w 0x6142a989268e1b 0x2d443e24a038316 0x1be0378290949f 0x17a42f08a5384c6) (w 0x293a52dc56f0666 0xcc426088eb0bbe 0x6140c4865b0cb2 0x2ce2527c7e50f9a)))))) (q (q (q (q (q (w 0x6245e54a7986b2 0x1f1407b8a7b830a 0x2a2e63d849e94ff 0x1c8c39087d31946) (w 0x143c26086110766 0x1f943e68a410a26 0x1c8408b8a8a9537 0x130470a83b30fa6)) (q (w 0x25dc4f6865f0c1a 0x3ec07c8a9b05a6 0x1f943e6856f14fe 0x1c863d087d90fde) (w 0xff453fc4bf16a5 0x1f8423e88a7109e 0x15b42ce84110856 0xee43e987770a3e))) (q (q (w 0x8ac07d80f919f6 0x61400b80110036 0x1fbc3f287cd0316 0x29ec3e24a8b81ee) (w 0x1e8439087db1516 0x1c863ec85d701ee 0x30d253dc10b14f5 0xd8c6008631021e)) (q (w 0x19643f986350c1a 0x1dc40c38189141a 0x2a2e00d80170022 0x1956307865505ad) (w 0x178c22f8285149d 0x19541968cc30bc2 0x1f4c6548a8b097e 0xffc20885d10bbe)))) (q (q (q (w 0x1d6c28f856d0b3a 0x33ec2b383b90eee 0x62c0c2822b0bae 0x1f643f787cd0462) (w 0x4453d87ab0e42 0x1e843ed80170036 0x1fec53d87c48317 0x1c840c5856f0eb6)) (q (w 0x6c00887d90fde 0x364437b422b802e 0x13fc0cd83330463 0x1dc43bb88e3123a) (w 0xc3c18685510f56 0xab4356820d0422 0x61c0c2801f0102 0x1c843ec87ef0fca))) (q (q (w 0x5c00d80110316 0x1746038822b03e2 0x43c0888d770ee1 0x293e00b80110036) (w 0x1c2e881750261 0x1c843d0822b149e 0x1c843d08a4f0266 0x15443ef4a4f8456)) (q (w 0x13402782111442 0x1c400f8c5b055a 0x6c098813302ea 0x61c0c280170022) (w 0x29ba53dc1f10f9a 0x2e1427c85e1097e 0x1a8c2e8846707ce 0x1f943e6804b025a))))) (q (q (q (q (w 0x1e841158a4f14f6 0x62c3ec87ef0ade 0x66c11845d18e42 0x1ddc2ef88e309fe) (w 0x1a8418785510f56 0xab408a820d0422 0x35dc00f8771011e 0x43c2e8813702ea)) (q (w 0x1f340c3818514f6 0x62c2b787a10fca 0x443ec87ef0e42 0x293c11580170036) (w 0x1eac15c89bc8463 0x23c156820d061e 0x5d46bb801f0ee2 0x1d240998137021e))) (q (q (w 0x15bc3d0822b0462 0x1f643f787210316 0x61400b80110036 0x2d2c3e24185830e) (w 0x8ae3a984c28317 0x1a8423f84e11c71 0x1d4c07d80f90986 0x6160c287d68463)) (q (w 0x15b43a28dc90cb5 0x1c862ba86588ba3 0x24723a4c0b313a5 0x54a3a9c8e31b7e) (w 0xa3c2f447cd8132 0x15bc3fd47d788ce 0x1bcc51f87768fcb 0x24fc49c869b0a92)))) (q (q (q (w 0x183456780fb01f2 0x290461382d90c16 0x175c25e8d030cb2 0xea41cf8759075e) (w 0x1843af85df0ef2 0x102c2008407168a 0x24fc5704a4f830a 0x143c20c80f90c22)) (q (w 0x1d746a787e51482 0x1d7c1d68a4f0fc2 0x102c3bc8b4500c2 0x293e0c28401080e) (w 0x93c5c280dd003d 0xfbc1f9859d0e8a 0x1f84493851f097a 0x175c0c68197159e))) (q (q (w 0x1841d683a9075e 0x10042038b4518c2 0x29be3bc81850816 0x9241f783f301b9) (w 0x147c49c81b904a6 0x7c2b6856f159e 0x175c5378967149e 0x7c416783a9075e)) (q (w 0x1de45a280610ebe 0x61420084070816 0x26412480dc949f 0x3724c6c98d0a3e) (w 0x26342ce8745049e 0x2b3c49c83ef07e6 0x124453a87e5003e 0x1d7c3bc8a4f01ee))))))) (q (q (q (q (q (q (w 0x175c0f88c6100c2 0x2d141d683a9075e 0x61420084070816 0x26041fa43ef859e) (w 0xfce00f847b02ea 0x17842f4885314a5 0x30404783f508ba 0xea43ac85d707e6)) (q (w 0x177c630875b0756 0x2d14030875f0ade 0x6142058401080e 0x25ac0898c5a87e7) (w 0x11ee27f81370262 0x32046c88abd1239 0xc3434987710cda 0x264464896f0732))) (q (q (w 0xa6415689d301ba 0x66c27f87590bae 0xfcc2a8877715e2 0x1d7c2b783ef0eb6) (w 0x10042038b4500c2 0x23aa14cc1850816 0xa1c14683f389b6 0xf9c2f484f9097e)) (q (w 0xa360ba8467170a 0x98c26084bf07e5 0x17842f484fb09f2 0x316c07c847a87e7) (w 0x2c044b5844b15fa 0x118c459877709fe 0x23c1d583a908ba 0x15bc2ef828d003e)))) (q (q (q (w 0xe7c5a280610ebe 0x1004203840b0eb2 0x11ee1f7875b030a 0x11ec2f4885307e5) (w 0x15bc2ef839f0eb2 0x101c5a280610ebe 0xfce0c2840b0802 0xcb419a819b1a85)) (q (w 0x184c52d82d488f7 0x15bc520850f09e6 0x4a424f48b388f6 0x197c306865509de) (w 0xa6232ac56f13da 0x195452d82d308ba 0x23c1f9847b1166 0x15bc2ef828d003e))) (q (q (w 0x31843bc80610ebe 0x102c5a2839f0eb2 0x1d6c0c28401080e 0x155c49c428d87de) (w 0x175c1468acf00c2 0x102c5a283a9075e 0x1d6c0c28401080e 0x12f4599428d87de)) (q (w 0x178420686da8533 0x46422e819f05e6 0x29f43b883f50062 0xc6c121860b18f2) (w 0x26ec681818d0662 0x1d742b78a410cbe 0x7c41d585d71272 0xa645c2801f011e))))) (q (q (q (q (w 0x1d643bc8c61075a 0xebc1d4828d0f56 0x102c5a280610ebe 0xc6e0c28401080e) (w 0x1dc436d8d910d3d 0x2ff41988c79033e 0x197c0c6863b0062 0x29044dd8b0109fe)) (q (w 0x15443ae87770ade 0xeb414c831b0aae 0xea4030875f03e2 0x102c2008407168a) (w 0xa343d58759030a 0xa3436387aa8637 0x169c65043ef8ee2 0x31a426b82bf1a06))) (q (q (w 0x4640bf83c705ea 0x72463087791a12 0x24e42a4877707de 0x193c1cf83af0bae) (w 0x10045a2831b0eb6 0x61420583a9080e 0x42c08c800887df 0x31841f7875d0ade)) (q (w 0x1eac3bc831b0eb6 0x101c2008b45051a 0x260c2840b0752 0x1dc218dc2c515cd) (w 0x18d43b0831b0012 0x1d742b789bb141a 0x6141d683af07de 0xea414c828d0f56)))) (q (q (q (w 0xa343d58185075a 0x24030875e8013 0x1004203840b168a 0x129c24e4009830a) (w 0x330428f428d88fe 0x2134131897e8637 0xfbe32985e10bd2 0x24e21f9c60d0941)) (q (w 0xdc1fa417b82f6 0x146412a84250372 0x1a450044019272 0xc161628309060a) (w 0x2b92205c0f90d31 0xbac4138a711902 0x2d3c0098008881b 0xf0e04283c28ca7))) (q (q (w 0x13ea32ac92b1241 0x1afc44948b38982 0x37e42368c549243 0x63447149199232) (w 0x133c2648e049257 0x133c26480129303 0x24864908888931b 0x14c446582691979)) (q (w 0x77c3b049bb89fe 0x140c4254a4f91de 0x34c4b1879c94a7 0x9240a9815d10fa) (w 0x6ee087880d0376 0x1ac6b480f10ec1 0x6a41868c1506ee 0x3bc0a940f18fe6)))))) (q (q (q (q (q (w 0x292c13f40ef81d2 0x258c0f385cb0f3a 0x57443e8a910472 0x54c26784c90286) (w 0x1fcc1bb810f02b6 0x6d40d381ba94b7 0x50c12d82390377 0x10435081530dee)) (q (w 0x22743f98021007a 0xcd415d82bd10ba 0x1284027807105b6 0x18445282d90c2a) (w 0x20940878133031a 0x6ea537c74110de 0x224a0ddc03d006e 0x34ea52dca5b1382))) (q (q (w 0x1a6c52d880d061a 0x6ec11c825b0de6 0x50c6a283350666 0xf40ad8153097a) (w 0x3dc07c80fb0e82 0x217444e87f314de 0x21bc03088a5031a 0xf2c70a41bb904a)) (q (w 0x35a444989211a8a 0xadc16d81af061a 0x24860c682d5057a 0x296e6a287cb0cb5) (w 0x2484406893f0d46 0xaf446084a10876 0x217416a860f0c2a 0x21bc03088a5031a)))) (q (q (q (w 0xddc1988825021e 0x1fcc36381bb04a2 0x10ec52d49218042 0x230407d84a1109e) (w 0xb6c3078615057a 0x3c44498a5b85aa 0x94449081bf0372 0x1b1c41281bb0662)) (q (w 0x22940c6885d021e 0xe4a078c86f00c2 0xc3417582af06c6 0x1fcc3498d6a8377) (w 0x21bc03081bb061a 0x9446c289d28377 0x6ee3f9830d0376 0x224c0ff812b14b5))) (q (q (w 0x187418387cf0382 0x12f415b80f7092a 0xb5416d83771822 0xcc4128833d1a8a) (w 0x2294412885d0fe6 0x1f3e406818d00c2 0x112427b80d51b25 0x8e405e817109aa)) (q (w 0x133c43e8a910286 0x54c0ad84b5097a 0xddc0dc80370082 0x13da490cc0b0fe6) (w 0x266c65185658aca 0x1f44b1817507ce 0xe643498b3b0f3a 0x21f4548843306c6))))) (q (q (q (q (w 0x56c25a84bd099e 0x229442e889d115e 0x21f225ac24900c2 0x13aa457c80d14ea) (w 0x5a406c84b90892 0x1e741b180ad02e2 0x1040818761115e 0x248412484b501ee)) (q (w 0x6ec4068c0b0f9e 0x6ee175886f104a 0xd4403e89230f39 0x7fc14080711546) (w 0xd8c17e81c103fa 0xc24175818d0fe6 0x293a25ac80d0376 0xddc48182fd06a2))) (q (q (w 0xc2425a81a50356 0x3c63f980f10376 0xe4c08582971b1d 0x6943f988c9061e) (w 0x36e44a241bb868e 0x209415c8c8105ea 0x22940c6889d0376 0x20ec437811900c2)) (q (w 0xccc20441bb81e2 0x251448b80f901f6 0x12d615c82f511c6 0x63442e889d104a) (w 0x203408c8061114a 0xf5c04283f48f9f 0x2b4c2f5853e915f 0xbd419883c50382)))) (q (q (q (w 0x1964681865f07e6 0x175c59b8d190ada 0x225c0e48c469207 0x2cdc23c89031126) (w 0x12f443e89630f3a 0x229424381050fc2 0x175c437811900c2 0x16da44bc3b90aa6)) (q (w 0x31a449a807b18a2 0xf1c59281fd03fe 0x16de08c8d090392 0x21f2481c479115d) (w 0x240c3ce892192c6 0x11c2db88931207 0x154c1dc88970ec2 0x63442e81b3036e))) (q (q (w 0x225e2eb886f0232 0x3242481c54d1205 0x127c2508a4f8876 0x24643088579094a) (w 0xec41da85110a26 0x3c02381bd1206 0x2224406818d113a 0x1d82481c54d0a46)) (q (w 0x6c60d88251118a 0x1e7459b847901b9 0x6f401b89210bae 0x18445289030362) (w 0x1f3c44b86870232 0x16da0d8c80d10de 0x22240d888930396 0x20340c6885d112e)))))))) (q (q (q (q (q (w 0x6c62eb886f0f9e 0x6f6349834715a5 0x94e1a3815b04a6 0x6f42b781b31111) (w 0x227412984bd12fe 0xa2c45182cf114a 0x80c07b8281126a 0x228c0308119154e)) (q (w 0x6f60c687cf101a 0x21f423e81c907d5 0xa043f083ed03fa 0x55c12986870272) (w 0x1ec0c6811902b6 0xd1c085812f101a 0x7242a4889284a7 0xee463f81fd0a32))) (q (q (w 0x1d140a682811496 0x35406d83870d0e 0x2a4434980b5138e 0x94c26484cf14b2) (w 0x1e7403087f3068e 0x1f3c40688a312ce 0x94e0de8071031a 0x179c2ba8c7b08d1)) (q (w 0x1dcc39f85b90bc6 0x10ec403872b0e52 0x99425081c903ee 0x10342558481164a) (w 0x1ec03a811915ca 0x259c0de82530262 0x1f3c16781b11146 0x20ec08c81bb101a)))) (q (q (q (w 0x63442e889d01e2 0x3c64378061114a 0x1ef20d8cdaf05e5 0x8f416d40f181e2) (w 0x16446d941bb847e 0x8f64738818837b 0x4640bf89fb0945 0xfb620c8c7084a7)) (q (w 0x2732234c06707b1 0x1ca437a8b0f0c7a 0x13741e445918e4e 0x274c0f389f68793) (w 0x1cfe1478cb68b6f 0x274a3e7c4771a3d 0x1fce4ae89eb053e 0x3462403c47316f5))) (q (q (w 0x5d409b48978b12 0x239e0ba8134918b 0x1252481c1030929 0x28340dc84bd0082) (w 0x1474411856d0b16 0x148c28288c71a32 0x231e2a385d70a06 0xcda2b3c1af0acd)) (q (w 0x5d43d249198c62 0x11bc40b878509f6 0x108c25e845d1a3e 0x1a3c33f49218992) (w 0x31c01481368cff 0x162c68c402980ee 0x15b42b7823c92ff 0x271e5768b62847b))))) (q (q (q (w 0x380a4f5ca4b1529 0x1e024fbc08b012e 0x15645f247819716 0x16d433c49fb88f2) (w 0x19646c189e88b6b 0x18dc456891f062a 0x12b40718c3e94b3 0x182434785d4895b)) (q (w 0x1a4448a45d58c06 0x21c1ea8384922b 0xee4243890294b7 0x87467a8c4c9207) (w 0x4245344a6f8c6e 0x29c6121851294d3 0xd7253dc56b0ced 0x19e44f4826d19ea))) (q (w 0x2a2e39787170c6e 0x36da4bec4c912f9 0x25c3d54a918992 0x2a8e5ae89d29537) (w 0x1f14534809b02b6 0x1587 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,77075810226505036154028182),(4,80273342496881),(5,8781695141208258961583),(6,8412530502476195242009),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,17593863946245),(20,2951623180726640427013),(25,936845489248256133),(28,1044961022799061125),(29,8117486230121823289488),(33,17181941941),(48,2072663),(55,32038674262801896899411984),(63,885524789128048197636),(87,9408947493957323702462),(91,69825297080375),(92,8744801638765108428936),(95,1062975419496824969),(98,77078097884011944035672226),(107,62870636553997930703454343),(111,8375677594009993519254),(117,122055791108238),(119,103364227653772),(120,17047003262),(126,3468379712220525805572),(141,14647106643980540108804),(143,274745968568901670),(172,572019281593229374),(175,108099036849946628),(176,4685936913317299150873),(185,8191210135129613820046),(189,76171182117838041390915780),(190,1126004373065261239),(191,423386197419933721),(192,140749837828157),(193,12839492372788771709009),(194,1335409),(197,12349366324),(207,10773132750418941878276),(208,10773348923201055662084),(209,10773348927599370608644),(216,38085074302354262623354902),(220,810742502202318980),(221,29140346839060),(222,9445818460806594298029),(223,1026919682631049348),(229,463926292795170823),(232,9408965512754617770174),(233,10847144912193109426215),(234,10847144907794660253702),(235,10847144912193109417990),(246,819750800968704134),(247,1035923583082487942),(261,125351506649129),(269,218259904036963),(271,76473265976266161055375413),(273,224307217989731),(275,1806001728584532012),(277,1824010631885045836),(279,70126220505415531538866201),(280,67294743390343628106073905321132367893),(282,67627347927078),(283,8275532637455916043283586448203842),(284,102266259734690),(286,54407897620814292639916084),(297,609136625549358370994986082329),(307,30239925592079),(313,860289795288826018),(314,727939572700690847966047551493),(318,131957436235919),(324,9335115471767049961634),(326,563009333156831302),(332,115461875736669),(333,16980050101),(336,1085481871150817416),(338,1022417730861678724),(339,571987392802971689),(346,139103724535895),(353,262462330902642123870004674578),(366,619044377030223157378940313765),(374,4685981960860659458085),(382,855785096552431766),(386,140200014946439),(397,71335072983970152234524722),(398,125908847050933),(405,1108009767241474203),(406,563017031214342189),(411,9408947495606255190178),(413,1031423831812882568),(415,2150175607069896751868562370510852),(417,139100905914530),(418,132505782591621),(424,103915996954786),(425,7181492262),(426,463926291520200745),(431,174830805049398),(433,12818825270),(434,140749770662050),(436,140200551743650),(441,1148557005549920418),(443,105015642783906),(444,1148522920622260386),(445,1148517422460141730),(446,314467601055266492132563820548),(447,9445881510650212442287),(450,1031438677166071944),(451,7674705823907699630222),(452,30830818381368988665061396),(463,80273342496835),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(473,178125984538628),(479,125908712800453),(481,114358941220999),(484,4685981958111478079526),(486,1468229559387799623),(487,1468220762757849094),(488,1468229558850871302),(492,126457663250566),(493,9335092931772841107481),(494,4575269945379467411500),(496,2576128489248662452534512252690452),(497,549493036447842323),(499,563003284902903825),(500,3911173669917072728105),(501,252569087675446006927650267140),(502,32040076413534073967386690),(503,309522188459739811373667295284),(505,67625804152854),(510,15053020595190753755202),(512,41875550220003123967781196619742249125),(514,14647264289761727758386),(515,932334193106534532),(516,2150098843603716459575852614696964),(517,118779396986059571631013892),(518,26296424220595049344319492),(519,119860593524899),(521,486444291670548557),(522,563017031214809165),(531,574467049602587974962543591449),(532,140203907276969),(534,99517145038996),(543,38387453479846891496267846),(545,9445818437715709329577),(546,563012082741321796),(547,17613609736706072651375553358132822020),(549,3726683684792017559557),(564,126457663250575),(573,563012082606710829),(577,1751949738842415122),(583,391835709717291015),(585,572010485164728400),(588,463922444504342535),(595,68726725271643),(597,51682885181459),(598,262472003489930288054682533909),(602,2535563663694092707814497113546774),(614,1260136400556353030129405377748824362762518532),(626,311992929939422362203222278210),(640,213861857525859),(650,572019281995980887),(651,1148553161084747938),(658,463918595811434566),(666,67),(667,1148550411634221218),(668,131404995559591),(671,1071984270166769830),(673,8523422683936004055175),(685,508950742586228783),(690,8275485590898055752009130818682912),(691,125909249368197),(692,56630687752199),(693,56631426015279),(704,13429734148748914294828),(705,216060075130907),(706,307042076882518952194490089516),(710,62127776047141),(712,6632662411320140293001569326694466),(716,391843407506776071),(717,495452587550908438),(718,1135039063399170220),(719,1135037413527748780),(730,110621398517234025747955790),(731,71939609514113436407316625),(732,13503584176538181550126),(740,9408884439714383716527),(743,9335137998565172445353),(744,76171182140351086490263674),(745,1144046262788145326),(746,596758434119235748101247860910),(751,68726724976693),(754,32989308690452),(766,8449347457471455756421),(780,135802438254779),(783,855784546259771542),(800,2089179),(802,1031445272959819812),(806,1144052860663341242),(808,37782953708079925550268453),(809,8855419053362740609158),(810,4612140932571314167849),(816,65965089389670053909351535265074847765),(817,495452590235639891),(818,3210048751038498021398),(819,609138438975003871658447847592),(820,131949919002691),(821,7674638260566366494760),(831,1148555360108077278),(834,1153061708313116862),(835,125355601207437),(837,51683154124822),(842,1751936540138848260),(843,103366442541232),(844,1769950938648330244),(845,1787965337157812228),(846,77077913376036608451936418),(847,1751958533056086060),(848,1823994134176776196),(849,1842008532686258180),(850,7748447747163028619411),(853,3252489),(854,3318025),(855,3350793),(857,3219725),(858,3285261),(859,3186959),(861,508950742452011053),(862,3252501),(863,56631627382820),(864,3350805),(865,102266461036706),(866,3252503),(867,1499317),(868,3219739),(871,3318043),(872,3350811),(874,163424709834335950130238341124),(876,3350817),(878,3252517),(880,3350821),(881,3186983),(883,3252519),(884,3285287),(886,3350823),(887,1769972931565568044),(888,14352044320389790793794),(889,1783483730447679532),(890,14499618272979467206722),(891,1819512527466643500),(892,1842030525603495980),(895,3285297),(897,563017029805285453),(898,14794766178158820032578),(900,17046528094),(902,1842040421409570860),(903,216060880781411),(908,3350847),(909,391835709247488007),(911,391843405828792327),(912,563017031214661709),(914,3187015),(916,3252551),(917,3318087),(919,14942340130748496445506),(920,1824007332880343058),(921,14610298737421724516418),(922,1787978535861379090),(923,1801489334743490578),(924,27204004155144888637243396),(927,508929300431577105),(928,1144014920800567422),(929,2990417),(930,138554573168781),(931,1639378441399312433),(932,103914721648783),(933,572024229395554336),(934,3219821),(937,38085074311361462079438868),(939,1148553160883421371),(940,80273342496875),(941,756685010740740136),(942,1026900988382969956),(943,1134987379439861884),(944,1143994578694602878),(946,1080944183911415920),(949,80273342496854),(952,819735405523927094),(955,1035908187637710950),(956,80273342496792),(957,80273342496864),(959,9445881516150992003248),(960,69822476692270741766455441),(965,12282306695),(971,2150158270771006118243477641109550),(975,9076653871010986516646),(981,810728206269186100),(987,319781964573900807),(991,508967237811183693),(993,140203907317905),(995,131957302001805),(996,74356280566225577106915463),(997,15053034108739421585474),(998,846771848037433489),(999,72845824353563129039429684),(1000,1148550411634450594),(1002,307042076661112988414421516332),(1003,508966138030661649),(1004,2072739),(1006,138003474841748),(1008,125908847050900),(1009,38387490341792246518718486),(1010,4612194980714175078420),(1011,262474118076930293647676858374),(1012,68726255394893),(1014,9445813930817076723728),(1016,454893802491289620),(1017,140753663099042),(1021,486444288650321940),(1027,9445818460808205148336),(1033,486444289657053225),(1039,62128782958640),(1043,1491011),(1044,454900949786730537),(1050,123615875104352918053109764),(1055,2150098844208105591415719610859524),(1057,2150098844208105591415721020260358),(1059,463926293466570784),(1061,8560329705973257527462),(1062,68725651152941),(1063,1012666085185398941849200246788),(1064,138849662721518068680408353185193921757188),(1065,68726255132717),(1067,77075810226508334890238102),(1069,8855473082259450224692),(1071,828762948898201733),(1076,563012081197621296),(1083,441403896880578610),(1089,572025878461669447),(1094,572025877991931983),(1099,1085494519158907076),(1101,574473998380395573308752715798),(1103,69825095983126),(1107,463924093772251215),(1108,139105000063164),(1109,74357830281905344559308966),(1110,69827377741886),(1111,8560329696077518348423),(1112,110621398472192531379150926),(1113,563003285104599072),(1114,463909248217432086),(1115,21103644531929143198848045331077283846),(1116,131401304367238),(1117,572007736318550042),(1118,572025879736934462),(1119,67624126308374),(1120,51682885394454),(1121,34088551882774),(1122,436862909092601864),(1123,4888632711996954106111263505375284),(1124,12819202210),(1125,60480052568134),(1126,140204712886460),(1127,113260906021007),(1128,1148519072331514006),(1129,55530907795492),(1130,1148519072331612310),(1131,101708449775640),(1132,572017632124526614),(1133,391843406298685460),(1134,101716972601368),(1135,15089733919008555704326),(1136,88859811120683203371794438),(1137,30240126828564),(1138,626473224678613065226743316512),(1139,436862909226819592),(1140,1153060608666992819),(1141,262470492037476332793191841836),(1142,9408924976506190790818),(1143,103366442524819),(1144,896315842521899142),(1145,572010484829118496),(1146,20771479616315401206964439781539463174),(1147,184661330094096391),(1148,9408924972111030050985),(1149,120960373522565),(1150,463918594066161671),(1151,70126220757660545743331415),(1152,8275532635339816171544027934752785),(1153,15369732243),(1154,120959433859220),(1155,8449599681043237249172),(1156,70126220505421030774726681),(1157,1148550411634647175),(1158,69825498669118),(1159,572019281996005438),(1160,216195324518277137),(1161,1144045712428294318),(1162,1139543211641258146),(1163,562979093835259945),(1164,9408924967160140628130),(1165,1085468676608802952),(1166,32989040254996),(1167,69827377725500),(1168,121510062096436),(1169,76773800101006713975611528),(1170,1144023719510982798),(1171,127558718603428),(1172,218258158952452),(1173,90713400713236),(1174,572010484829143110),(1175,13540387581146570522690),(1176,2271904730338006202848682145497134),(1177,34088551882790),(1178,30239858483222),(1179,32039854985043497856811012),(1180,76171182117838041390874820),(1181,454892702644117542),(1182,130300517498940),(1183,391858250309730311),(1184,5172623582532897940802930366758982),(1185,563012082606932016),(1186,32989040255012),(1187,1765480327390117934),(1188,563012082606768164),(1189,1139538264443338957),(1190,9224412492627606724791),(1191,51682885427219),(1192,441397847418920998),(1193,140750240481341),(1194,391847256132993049),(1195,1148555905367113890),(1196,4685909891719534927897),(1197,30240126844950),(1198,140749837828258),(1199,1010196854899879905402200621122),(1200,103912238432348),(1201,436871705521209361),(1202,563017029805252677),(1203,508929300297359377),(1204,113811265822856),(1205,3800484196624749502471),(1206,120958897053836),(1207,855787295642820753),(1208,70126147164369276082561146),(1209,56628540219439),(1210,9408965512754617892927),(1211,563009333827764284),(1212,9408947493954839863391),(1213,37783470270965980770877486),(1214,137453853434066),(1215,1085494519158833325),(1216,8154253593838028390533),(1217,828761849185280148),(1218,980486596373007170792585642030),(1219,1040360653732487192),(1220,69825297104947),(1221,391858252256043033),(1222,14832746629),(1223,2292179711394285029385142635282476),(1224,9408965512754617868478),(1225,648565628093014025),(1226,247720521641435143),(1227,68726724984891),(1228,1153061709319880887),(1229,238708374114467845),(1230,277332120402588641210264829996),(1231,391851654179504150),(1232,1153025970560942242),(1233,1044961022799282309),(1234,8412530541509596594201),(1235,14765490323),(1236,16980017204),(1237,563000534983155732),(1238,1144006670839177256),(1239,1126035161940942995),(1240,1085495065894527139),(1241,1499283),(1242,3726584609449915523078),(1243,572024230469419055),(1244,120960977436820),(1245,2555860940669245102572236379209772),(1246,454892702778163205),(1247,2213857015963320467462),(1248,463893304023654407),(1249,60480052420678),(1250,495452589698629654),(1251,463924641380319239),(1252,517521505343009488080813179022),(1253,463926289976598566),(1254,572024230469492830),(1255,104466155225230),(1256,55617340021349719261298740),(1257,12685000866),(1258,60480052568102),(1259,1144046262788087982),(1260,314470321470415540720478142508),(1261,262474119405294048980687765580),(1262,454892702778335252),(1263,495452588557656105),(1264,563017030879158349),(1265,3800452665381587591190),(1266,1153022671958966434),(1267,572024780225306694),(1268,69827377872990),(1269,936850987947270277),(1270,563017031214735420),(1271,47833453633555),(1272,16980517026),(1273,32947139726638968994381890),(1274,120958896709765),(1275,13892722821),(1276,2150170653798176453410861072367660),(1277,1153054011731288209),(1278,8523251547150365376687),(1279,1126004373065261234),(1280,1148519072331612326),(1281,16175112355),(1282,120958897053844),(1283,572025879736934494),(1284,72846230123373860933148820),(1285,1085495069048594558),(1286,69827377856604),(1287,981899629007347752),(1288,114361021636743),(1289,1031425481885761669),(1290,9445818464105330507885),(1291,9335178533160573436052),(1292,572019282331623472),(1293,999900284628361366),(1294,1153022671958958230),(1295,990895283188695173),(1296,56631627399206),(1297,1071978770997584007),(1298,1080943078694789144),(1299,12148088994),(1300,454896551404675113),(1301,9298239956233342033961),(1302,792725353370058887),(1303,1085495068914893005),(1304,4612194980714644938793),(1305,9445881518900173586611),(1306,69827377872958),(1307,77380661380303427321823394),(1308,1130533264211607716),(1309,77380661402821424854696098),(1310,846777897163571333),(1311,508963389318750249),(1312,563009333827960868),(1313,1153061709319626935),(1314,2150190453584585897409895756611588),(1315,123615875086324775648419849),(1316,91820294275113),(1317,102266460979345),(1318,14647012062339038109700),(1319,32040297783470157602545670),(1320,123314603042287727034376258),(1321,8560329707622524969126),(1322,69826371133531),(1323,8275537589216073184804686313168962),(1324,4686036002956072681524),(1325,1031438677770051719),(1326,495452590638030889),(1327,1126003273486450751),(1328,1153054008510218385),(1329,69827176046639),(1330,7584178224),(1331,139649319157812),(1332,98966046818356),(1333,33539064520742),(1334,2679079),(1335,901258736606720081170403000379),(1336,486444289657118765),(1337,34088551653395),(1338,436871705521192977),(1339,391851654649405465),(1340,69826370822199),(1341,4686022494356817854511),(1342,563012082607079492),(1343,68726725288027),(1344,247725470584791078),(1345,37480611536681379444654146),(1346,37480611545690227966836802),(1347,463924642386993193),(1348,8523224517305122979973),(1349,21104029996757697347177748377106882614),(1350,69822679752751),(1351,132506654630014),(1352,14698053772),(1353,936845489248239749),(1354,114361021636741),(1355,950363987329343654),(1356,140754602655920),(1357,6641485471805091135540),(1358,981896880765149317),(1359,495452590436704303),(1360,10773132750418941878293),(1361,8892267496165218590860),(1362,7584178256),(1363,391843405828882440),(1364,4501496501875354517541),(1365,572019282331623504),(1366,138553766846531),(1367,16912310332),(1368,572025879736918076),(1369,3910984495093021786156),(1370,70126220757662195010773079),(1371,4612172457768168833068),(1372,9298239980426625474736),(1373,2150158270771006118243477641134124),(1374,4649056922774018572332),(1375,563003834994483255),(1376,8389484636),(1377,596753597530400968658549522484),(1378,802217790180640615974389973017),(1379,68725651243067),(1380,1085481319381696648),(1381,81915763957768),(1382,99515735212086),(1383,1026940575633997924),(1386,140203907317936),(1388,33853833920188962826453008),(1389,486444287844851717),(1390,262472305868950137102397882384),(1391,277330608654923736974124138512),(1392,342311506240749574),(1394,2435204416456364179460),(1396,72846303599548447181955097),(1397,122408425186410819356295234),(1399,56631627227183),(1400,59380540940324),(1401,463924644199129120),(1403,5435883867156147364742822828769284),(1404,454917441185816581),(1406,2804215865172004241414),(1407,77380661380308928101482672),(1408,59380540940356),(1409,139100503318692),(1411,1513271053555212304),(1412,9445881487010645278889),(1414,55531578957860),(1415,119688342092277903713206338),(1417,122602056712224),(1418,8117513257767505510534),(1419,8523702366),(1420,141295700902000),(1421,9445881516150925017278),(1422,3468379737510098706453),(1423,56631627014151),(1424,8892375587506359509128),(1425,108312969494662),(1426,47832447107091),(1428,22542538678277),(1429,563012082741321764),(1430,454889953395154949),(1431,423386197420032007),(1432,981897982155816976),(1434,72846303851795110653861975),(1435,1144011620587798544),(1436,69826370846779),(1438,262474118076966323544475885574),(1439,2271899778577775274351287710793772),(1441,8892375605650314944687),(1442,119860593524822),(1443,132503634845858),(1444,8560226112736332939399),(1447,1080983771162443888),(1450,609136625549358428175966994566),(1451,74357498236005667501957255),(1453,990904630581035153),(1455,633902378359595188227398795426),(1458,144296838723706290810476723457673614475268),(1459,56631426162767),(1460,9076626847213796319401),(1461,88255311515560969450618884),(1462,563012082607030308),(1463,53332421533776),(1464,126458804101254),(1465,563012083211083824),(1466,122601385640006),(1468,563012082606833724),(1470,130299040931908),(1471,120960037584979),(1472,855780146803818641),(1473,508966138030718993),(1474,508960090381033489),(1475,120960977502356),(1476,423386197419933718),(1478,572025879736918108),(1479,824251100920053800),(1480,62127776063527),(1481,609136019573626447386241253544),(1482,140749837713553),(1483,2089213),(1485,77380661434329030999867565),(1486,7010609527006506008721),(1487,1035925232349929606),(1488,563003285842878496),(1489,5839020087),(1490,9224480049372071608498),(1491,1130507972356915350),(1492,549493036112338997),(1493,67074706038837),(1494,508963389520404559),(1495,9445881516150320775343),(1497,1108018014988288207),(1498,1148545463832297679),(1499,69825498636355),(1500,441397847553171511),(1501,5839020054),(1502,999914030134444182),(1503,55529833930793),(1504,70126147096801536703266948),(1506,56629345574953),(1507,1801492083522560018),(1508,8523251547150365376678),(1510,140754603090127),(1511,140203907317929),(1512,2292162378722577750530310229311524),(1513,14647165178680061501444),(1514,1044925280349356118),(1515,129757943210148),(1516,8523538499),(1517,131398552535110),(1518,1044961022799421573),(1519,6308945987),(1520,391847256133091353),(1521,129757943210210),(1523,508960090515251217),(1524,1148550411634647238),(1526,69826371084375),(1527,127008962322565),(1528,1153061706366836926),(1529,69826572509251),(1530,936861434247258248),(1531,1085480221950484616),(1534,55531914371117),(1535,69823915520293541906776200),(1537,3763487110841554223108),(1538,13503584177088541343783),(1539,1148550411634393254),(1540,2324537473808440926213),(1541,98967322140813),(1542,1148555359906676919),(1543,2576128490155799620174094440783916),(1545,88859848212345678522023942),(1546,1040457421293019305),(1547,508967237542346769),(1548,119860593524760),(1549,423386197889835030),(1550,423386197889835033),(1552,131956228079728),(1553,563017029805056045),(1554,8449626711987856973988),(1555,563000534513369133),(1556,391858251249369095),(1558,2576128491667288936085707345477676),(1559,436900846270357521),(1560,454917442997755909),(1563,1071983719807049873),(1564,124809335308436),(1565,53332622811168),(1566,252559716987521837668862312452),(1567,262470492332655769768214151186),(1570,1153061705090981983),(1572,4686036006804967399511),(1573,572025879535558743),(1575,262463237744553761983627837444),(1577,1026913079789002789),(1578,8892402627796626940069),(1579,436900847075663889),(1580,262473513614020486333089488900),(1581,19948751844240868136501252),(1582,2028404386586195586886435954900998),(1583,262460819745340580137078677510),(1584,119860593524832),(1585,262470492037476332790507159556),(1587,60480052158502),(1588,495452587550883862),(1589,572013781216305199),(1591,3579060193706555678737),(1594,8707908163811694452869),(1595,572024230469533775),(1597,119687567288493311217205314),(1598,77078245444448234050519202),(1599,1022421581635739802),(1600,391847256133115929),(1601,562982392705753108),(1602,26391030702085),(1603,120958896783493),(1604,572025878663061566),(1605,1148550411634647206),(1607,2150190453584401461496005454520324),(1608,32040297760945562395926534),(1610,463904850171043881),(1611,4058770141607484596265),(1613,2576128492272046993798198600974340),(1614,463901001410486280),(1615,1085497267938148548),(1616,309519165997544756919495245870),(1617,15089828501747556081668),(1618,129757741858853),(1619,463901001746030614),(1620,3800421122591875735577),(1621,119688342114800850189107244),(1623,2804215876716876439558),(1624,3800452665381587591193),(1628,1652879341253935148),(1633,279808000370424893023302664236),(1634,4612194981816908029993),(1635,69827377856572),(1637,1010193228196248572405989523504),(1638,21104030009139818081447655068085469228),(1639,62129655373895),(1640,279807395833728110513388732462),(1641,144296838723706290810587421937615168020501),(1642,283753167957860360),(1643,2150098843603716468584700197396484),(1644,810742502202318997),(1646,563003286044237904),(1648,17614096554156082120614521895129235460),(1650,68723436593188),(1651,572024229798355023),(1652,16980590828),(1654,123315119627687931564097602),(1655,999912929481638033),(1656,7305658333200229924999),(1657,1010196855158174857030877593632),(1658,69825297096763),(1659,9408695262138332397718),(1660,14610330271413866733609),(1661,15504023716),(1662,1139543212245418148),(1663,441397847687389234),(1664,16912310364),(1665,68726725247027),(1668,3800421130838347161625),(1670,66498447197157976387485828),(1671,9445881521099398504638),(1672,495452588557590569),(1673,1153061709118423223),(1674,65894242622850078675615876),(1675,1112518865903722692),(1676,1085497268072390852),(1678,98530332310453589293457414),(1679,981897982156111924),(1680,855785096552431751),(1681,69827377356839),(1683,981897982156128310),(1684,1135026966690889852),(1685,1148544363783618662),(1686,141304357847136),(1687,391858251249393671),(1689,1148550411030175906),(1690,1085493419445690537),(1691,1085493417432424617),(1692,7010591506009920127131),(1694,981897982156013608),(1695,1153061708514443439),(1696,88859848212345678522023959),(1698,563000534983155748),(1699,122106193731488467680346156),(1701,932341889620885640),(1702,4612194985664661921840),(1703,563012082606833700),(1704,792729751416569992),(1705,144128933447737351),(1706,95669055668379),(1707,9335043388883439091857),(1709,77380661380311125580972207),(1710,99515802632216),(1711,6752319077325906935860),(1712,140202699489376),(1713,9335043388884110295188),(1714,10847144917140509089798),(1715,10847144930335655264275),(1719,100615448461408),(1720,572024230469156911),(1721,490925348289396781),(1724,722987208043732522256977526788),(1725,9445818437715709345954),(1726,628947897750361596845895303334),(1727,5111761501465224958596606862622853),(1728,4021867623168180912174),(1731,100065692762249),(1733,2150175607069896720337864199553028),(1734,572024230469533743),(1736,508963389318815791),(1738,62129655373872),(1739,7231902889799566033029),(1740,132506520756388),(1741,3726683693039764267029),(1742,1153061699789250623),(1743,2150158273491163044391430960373764),(1744,631424986976148929156377723030),(1746,1112516666678870180),(1747,463924642386616327),(1748,1135007721545826428),(1749,97314363261008),(1750,4649056922774018555943),(1752,20937491084450417059085756914458632214),(1754,1044949475913162761),(1757,137451705688242),(1760,262474421489161483201370275844),(1761,17614360195764928077432756408097587204),(1762,936862533758886024),(1764,120956212314173),(1766,123615875086315979421130761),(1768,1148543264271990884),(1769,4575269945379467411493),(1770,4575269946479180365861),(1771,70126183976778884971831441),(1772,495452589698260999),(1773,1148540514217672758),(1774,1044961022799544357),(1775,1002757728983297929059017834500),(1776,97309530816520),(1779,132506654990502),(1783,631419546256306113692793381026),(1784,61662079786373210780573828),(1785,1071984270166843558),(1787,572019281996046430),(1789,38387564236863727164506116),(1791,508967235126427693),(1792,71335183677961894102442152),(1793,113809185407112),(1795,436900846203306001),(1796,9408843893572164190248),(1799,144296839149656700434263349706304727998468),(1802,418872699906048006),(1804,2150187984958800258231751212867623),(1805,311994441502579288907440308268),(1806,238718270792957957),(1807,8560226107788530868359),(1809,4095636590559383044100),(1814,124809201172684),(1816,33551602663466231138934790),(1817,29139474219027),(1822,6752319061932744146996),(1825,127005875118215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2741017 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b0c568c0ad01b1 0x12f4561c2b30136 0x292c4e9896c95a7 0x1a3c58d496d853a) (w 0x2b8e4d4882295af 0x174a476c8ed18f9 0x25ac6274ae784f6 0x102a4b5c4ff15de)) (q (w 0x10d4292440b81f6 0xc941258272886b 0x3ec01288e28497 0x11d41e142739336) (w 0x292c1b389ce864b 0x33d41368cb886cf 0x13845f688ad0b6a 0x9c1d945258c6e))) (q (q (w 0x12743088d40939f 0x18442c4aed8946 0x18cc1eb8b5695df 0x12cc5d98d2895eb) (w 0x6cc24a842b0b3a 0x121c08289af0a32 0x1d7c31983b919f6 0x15242818af517ba)) (q (w 0xb8c17c86a48b3b 0x9ec18342f9858a 0x2e31981e70016 0x11444eb8a2f0039) (w 0x255c325884b0a7a 0x140c16284870c5a 0x8b4119801b0c66 0x9ec08282f884f7)))) (q (q (q (w 0x121c316832b0652 0x9ee16285030c66 0x95c082c10505cd 0x79c11c81b30a36) (w 0x9ec00d82c50a06 0x146c2c58ae683cf 0x18b411c82df0cfa 0x3b400583070606)) (q (w 0x9ec00d82c501d2 0x79c29e884b08a2 0xb9a076c6330a06 0x95e0d9851b04ae) (w 0xbe64a586430039 0x18b417c864d1629 0x8e42e4800b01e6 0x14f422880ed04ae))) (q (q (w 0x6c13d81e71096 0xb142818633002a 0x61450187ea802b 0x14744d183a881db) (w 0x7ac1d581b701e7 0x54281853d0a76 0x1d920f3c63301da 0x3cc0db827b8012)) (q (w 0x95c246851c81e7 0x19f41bc862d0366 0x1ac005830713ae 0x140c07981eb1096) (w 0x18cc0768015058a 0x312c3bd400b83ce 0x1dac28c85870b3a 0x2f741dc8cfb01e2))))) (q (q (q (q (w 0x168400585bb15ea 0x2e00a850303ce 0x2a00ac1850fd5 0x302c218400b8a92) (w 0x7ae1dc897e83cf 0x197412bc3151b01 0x127c132860d0cb2 0xbe608c8c1d02fe)) (q (w 0xc0e027804d133d 0xcae1e88a6d1ac9 0x100e1ff840309d5 0x6160c28a8f0fd5) (w 0x10c65108c051195 0xbdc01180590819 0x123608c8a7711b6 0x13ae1798d6505e9))) (q (q (w 0x1a222cec30d16d1 0x190e31a860b17b6 0x1936456826d13d1 0x37233ec14302dd) (w 0x282c00a40dd92da 0x1d963468a428d4b 0x523f5c68f1799 0x42c534484b9362)) (q (w 0x187e1b5861e92ff 0x25f2403c553100d 0x18c4062497d890a 0x16162ae8584818b) (w 0x95a2fec1090bf9 0x16419542578aba 0x26762af899c8657 0x38ca4cfc4491779)))) (q (q (q (w 0x11344e449af81f2 0x26c658b8a8a889b 0x331a1f7caa507dd 0x79c6cc49c98662) (w 0xedc44b41e78b12 0x1e7e1bc879e912f 0x280e3de877f1831 0x1dd41fe84e10b69)) (q (w 0x8fc663477599da 0x6460c881fd0482 0xcd466382451289 0x32842618a0c9417) (w 0x2e223a7c6f10e9e 0x28be08c89590656 0xbca521ca8103f9 0xc9218bc317062a))) (q (q (w 0x293c24f43258136 0xcaa527c1191316 0x4644c5849f09b6 0x220e21d888294d3) (w 0x10e621c843713d1 0x18a41658d350471 0x91c2ba8aba94db 0x29de32e8659062e)) (q (w 0x14ca540c0611015 0x22d2545c26504da 0x33fc53948b58392 0x1a7c34a82bf01c6) (w 0xb41228b6b0db6 0x2a3e27f86bf1602 0x236255dc1750f35 0x58426e8ae78a56)))))) (q (q (q (q (q (w 0x6bc10b41618232 0x46426e89e295f7 0x26140c98af093c7 0x1a8434d856b0dee) (w 0x254459282f70a5e 0x1a0a4a8c4ff0392 0x7ba341c64709ce 0x1a8a29cc5391c3e)) (q (w 0x12c1814985832a 0x2bfe3478afe8607 0x2e9431789591149 0x20e43af84b30592) (w 0x2c5ee88f1170e 0xf141dc85030fde 0x12145d248f1890a 0x8e469482cb0c96))) (q (q (w 0x1fbc3198b431766 0x2c1644b81eb0a06 0x21b43dd890910f5 0x2fa44528b051072) (w 0x2c2e26487e0960b 0x21ec47881b90082 0x225c3dd8d29090a 0xf5c4368cfb03d6)) (q (w 0x3362478cb0507a6 0x362a582c7e1162a 0x128424e893f0226 0x1d7c010887b0f76) (w 0x1044582847d090e 0x24e40c682550856 0x21b467d83b90a32 0x216444c83c507ae)))) (q (q (q (w 0x23c4281880b0fde 0x33ec1dc8400960b 0x2c1447884018a06 0xedc05c85189623) (w 0x22943178b548173 0x259c3cd8909010a 0x2e43dd887b10da 0x33ec1dc818d1272)) (q (w 0x2c14588800b1072 0x202c28188f11142 0x13e40c184f68173 0x1a6c3aa8c7b093a) (w 0x22640898ca3025a 0xcfc250418390b2 0x216444c81830946 0xcfe1a68b9a8307))) (q (q (w 0xd360988a47026d 0x135c1fe8a511165 0x34ca459ccf309b6 0x1fd43e28a4789aa) (w 0x10bc2cf4b059042 0x2ff4663459f84b2 0x12fc52c4b118af6 0x13743264b1b89ba)) (q (w 0x1d5c03188b8964f 0xdd430c816f02da 0x13744128143067a 0x119c0ba84f909aa) (w 0x3802031c8150f0a 0x20642b685490a06 0x22e61408b730bc6 0x140c67d8a490a79))))) (q (q (q (q (w 0x3fc38d4a498a92 0x17a452886a30d82 0x20742b78a7f165a 0x292440c46c19022) (w 0x1a2426a84ab0d82 0x1f1432483690c5e 0x205411689a91046 0xd3464286a2845b)) (q (w 0x17a42798a51091e 0x13746508a590956 0x20942d585a91636 0x1fd445c85a1045a) (w 0x20741898063055a 0x26a441188151022 0x2b92031c7a50502 0x29d408b8113190a))) (q (q (w 0x292c3fa878512c6 0x1f143d280630d86 0x18e14088151022 0x6640fc8ae5026d) (w 0xd3439189ce845b 0x1b0e2478ae115fa 0x1844116881f0939 0x27bc361850d1a9e)) (q (w 0xfdc6678815091e 0x207e571856f1022 0xff43f4822d0bd1 0x20744f7828d0d46) (w 0x123c0cc856f1022 0x1fa42f4422d95c6 0x4d425381f90dea 0x300c39381130956)))) (q (q (q (w 0x2074247822d07a2 0x207c571856f1022 0x129c648422d8332 0x2c3436189ef0956) (w 0x123c1168a411a9e 0x15bc408881d103e 0x203a116c81515c6 0xc5413d8c1d1c86)) (q (w 0xcc455989a713ea 0x1272146c815103a 0x27b4475860d199e 0x1304277828d132e) (w 0xa141458ab7097a 0x206c2eb8811103a 0x1e14571856f14fe 0xa36116881502ea))) (q (q (w 0x17a436084f10955 0x8b440a856f051a 0x8b63d2881715c6 0xa362b78c9716e5) (w 0x24da360c4c1156d 0x2074360856f14fe 0x169440b856f1022 0x28fc14681930332)) (q (w 0x13fc2b78b0115e2 0x8e2116cae3045a 0xe45e0428d83ca 0x184c54340398c4e) (w 0x207e0d38a888d83 0x26c42da85d9198d 0x12fc26e86371896 0x1d2c39787730982))))))) (q (q (q (q (q (q (w 0xbac408881d09f2 0x12fc26e86370a46 0x13dc15a88230982 0x95c32e477389ba) (w 0x1fd212bc637141a 0x1ba409681d703f6 0x1c5425180470f16 0x220c3d5823f0486)) (q (w 0x26c44fa8ab306ba 0x204440e8331062a 0x22e64d988ad05d6 0x91412081d703f5) (w 0x1c4438a86ef0dd2 0x8043fa41d786ba 0x16040cc88e083f7 0x1bec3a686990dc6))) (q (q (w 0x153447f474d8dfa 0x1d3414a81fb0382 0x45c09681d7043a 0x220c2d484a31042) (w 0x22e46638c4b0956 0x95c25e84bf0982 0x5d43c28b27115a 0xbac3b9852309ba)) (q (w 0xad4411881d1022 0x16dc1cc41d78fea 0x1f142eb80630d26 0x208c62585a106da) (w 0x75a0fdc825056a 0x7ec4108931166a 0x22b412b84bf0982 0x5d43c28c4b164e)))) (q (q (q (w 0x204440e84dd0ee6 0x209415a88230a46 0x75e3d28815102e 0x2fa0fdc1e111a2) (w 0x6a41078bff049e 0x78460a854b1bde 0x37bc40f8e3c817f 0x7ec05f85510a86)) (q (w 0xc340f081d70f8a 0x11f45ba8688817f 0x153406241fb8c46 0x1f141168821049f) (w 0xa5605f87f503ae 0x1e122a1c5470189 0x259c03181b91526 0x302c40b8255084a))) (q (q (w 0x33ec28c8939031a 0x140c4d487f50772 0x150c031c7a51042 0xa5440c87c503ae) (w 0x309468f40bf817e 0x152405f41d7877e 0x253205fc2951032 0x75a14ac23912ae)) (q (w 0x191c4ab81d7836a 0x2b43d543bf8f8a 0x150e42d8c4a884b 0x37022dbc6311281) (w 0x1c0c27a474d8046 0x121c3f047038982 0x207e4f688188ee7 0xe1623c808f0709))))) (q (q (q (q (w 0x284242dc6911af5 0x1f8245cc2b308f2 0x20642a983b91782 0x1b0c07b802d0d7e) (w 0x22e43c2817514ea 0x843d5878b0fea 0x12f405f881b1022 0x208c3d289b30982)) (q (w 0x2b0c3c246c39352 0x1fd468f8a7508e6 0x339c41284290c82 0xff424e84330c1a) (w 0x1b0c3518dc115ca 0x204440e84990956 0x130425e80bf1036 0x26a441187a5097e))) (q (q (w 0x209431885168d87 0x1f1436184d509ba 0x18d44b08ad48d87 0x1a3c19b8d130556) (w 0x135426e88250c62 0x1b0c4d488230f8a 0x197458d89b091a3 0x207421c86370e06)) (q (w 0x26a441182eb1022 0x133c56148e189ea 0x347c3d281750f0a 0x18c434787eb0d06) (w 0x13d422e88e1104a 0xdb436188d109ee 0x7ba361c821102a 0x27440328277061a)))) (q (q (q (w 0x18c46d08625174e 0x5941b680bf104a 0x150c40a406582ba 0x26a441180bf00ca) (w 0xefa032c6c30bae 0x258c40c8785016a 0x57631087f5045a 0x67c40c823d15e1)) (q (w 0x5740f88567034e 0x208c3e289570476 0x57601086211352 0x1e140b2c9630fe9) (w 0x1eac0ae80b30b3a 0x43c09181250c4a 0xdb440d816d181a 0x18c42eb80bf04fa))) (q (q (w 0x1e144d9842482bb 0x13e435184670042 0x57426a84990956 0x150c45988250dc2) (w 0x204440e8065102a 0x1b0c2eb89a91046 0x362032c0bf1036 0x1e1468f809b12da)) (q (w 0x117423384e709d2 0x281c27c84bd104a 0x206c3e284d509ee 0x1b0c4d48823017e) (w 0x67e04b80d282bb 0x28ec16583911725 0xaa414e8a4b055a 0x1eac3e2808b033e)))))) (q (q (q (q (q (w 0x20943188123024a 0x5740b888150a86 0x208c36185d706da 0x16720cfc0bf1352) (w 0x5941868d39120a 0x1e145c284bd12fe 0xeec4128631033e 0x49440a87ab0a86)) (q (w 0x5c40b7810f0246 0xdb43e2806502ba 0x1b0c2eb89a91046 0x2a6c0694065817e) (w 0x274c00280b30246 0x23c4b786930696 0x1e2c1868365055a 0x5764d4836d0f8a))) (q (q (w 0x34c06a892112d9 0x255c60640d38f8a 0x34c13e80b302ce 0x22c2fe8825036a) (w 0x20543d58543012e 0x208c3e28123024a 0x8b440c80bf1352 0x5d43c2815d0fea)) (q (w 0x34e36185d700ca 0x18a416581d70471 0x1f146068cf709ce 0x36aa0b2c36d174e) (w 0x281c2d1839909e2 0x208c1b688250d26 0x206c36185d71352 0x5946af419f817e)))) (q (q (q (w 0x274c0f7819f19ee 0x9f405680b3016a 0x206405f836d0f8a 0x1e140ae87f5045a) (w 0x1b0c2eb806502ea 0x26c06c415d81a6 0x20942748d1f08ea 0xd9c26a84b9140e)) (q (w 0x34c0ae817102d2 0x1f1403281750f0a 0x208c1b680bf1036 0x1963d286c31352) (w 0x2fe30f8a6d0601 0x205a069c08d15f5 0xfbc32f406580ca 0x14dc1ef8afe82bb))) (q (q (w 0x5962a987c517d2 0x5fc1ba8c4518d1 0x206c0e487a50232 0x1fd4407868f02ca) (w 0x130437a416580ca 0xd8465087110cb2 0x135c30782bf0b4e 0x5fc17a8c6905ee)) (q (w 0x67e08c81c9078e 0x67c40d85490801 0x193c408881d078a 0x205440c81651042) (w 0x1943fa880f104a 0x18e2a48062833f 0x1e940cf8d091036 0x209440a881902ca))))) (q (q (q (q (w 0x59603287f5101e 0x18bc3e886831a3d 0xdd43f5868f0f8a 0x135465887a4833f) (w 0x206c52e85a10d0a 0x1944078375033e 0x8b4410868f102a 0x20943fa881702ca)) (q (w 0x32c4441893082cb 0x312c59384dd12b2 0x24c40e489ca833f 0x67c3d241d7981e) (w 0x1c0c408881d045a 0x194407881509ba 0x231c40d419f8c6e 0x18dc4468ce708fa))) (q (q (w 0x64435141ef902a 0x24c41fe81c90ad2 0x204441081ef181e 0x22b44a78c4b164e) (w 0xee431b84dd0e06 0x205458d819f1032 0x1fd440e8065101e 0x175c03185428323)) (q (w 0x2c6c0cf88190322 0x59440e87f5102a 0x18e4d48823102e 0x19440789090f49) (w 0x156440b881502cb 0x5845c4419180c6 0x1e940cfc11902c3 0x205426e81911036)))) (q (q (q (w 0x646032880f102e 0x6442a1855102c9 0x205440b89a91046 0x11c43e7416580c6) (w 0x7be26d84f48323 0xd842818317103d 0x18bc389882104a6 0x206c3738c070aa2)) (q (w 0xf141e3860d09d6 0x23040e0826500b2 0x30740bf84a3093e 0x203c26d87a50232) (w 0x209403181f100ca 0x205c4d4882302ca 0x13cc14885e6845b 0x5d41b082f9043a))) (q (q (w 0x1a8c6b280230a56 0xff437d86eb0e2e 0x11fc38186f10e5e 0x127c13280590c1a) (w 0x2e2460e894f0946 0x18c0f88811103a 0x1e9408c822d02ca 0x208c032880f102e)) (q (w 0x25ec30b423d9352 0x14ac29482650bc2 0x359c59282c113de 0x1bac1818ae50902) (w 0x123409a81310046 0x130427784ed0e5e 0x18c0f88811103a 0x203c3d28119045a)))))))) (q (q (q (q (q (q (q (w 0x135c4d4882300ca 0x572129c817047a 0x22fc17a826512f6 0x204440e8a770c1e) (w 0x203c3d28119045a 0x135c4d4882300ca 0x5761298817047a 0x8c35783030101)) (q (w 0x5742788a51026a 0x8f426b8253170a 0x18c0f88811103a 0x203c40b87a50232) (w 0x1f14699415d80ca 0x20840b2882500c6 0x205c27b84d502ba 0x8b427882f8845b))) (q (q (w 0x203c40b87a5103a 0x8b64d4882300ca 0x1f141168a4709e9 0x205c0b2882500c6) (w 0x347a116c15d1042 0x1e143f5819115a6 0x19043d2881702ea 0x253a0c8c165104a)) (q (w 0x8c1818ae5160a 0x8b40c881350262 0x1e9408c815d1042 0x7c4032880f1022) (w 0x20540b2882500c6 0x179c120806e80c7 0x4643f140658bc2 0x54c0a18b9c80df)))) (q (q (q (w 0x5960e18a4282bb 0x16ec28185470ccd 0x264c64e41918c5e 0x18a116c2810566) (w 0x10644b2423d8692 0x94e3e989d28483 0xc0603087ef144d 0x23221a4c6c71071)) (q (w 0xd2e08587ef1306 0xd5c3dd8be110d9 0xade1a4834b056e 0x25541b082bf05e9) (w 0x127c1f584dd0392 0x2e21a5c07b0232 0x259c3cd40b98a92 0xe4c5a38a4b1142))) (q (q (w 0xb1c0c687bb0fde 0xd1c08582e305d2 0x21b215bc80b056e 0x258c3dd83658232) (w 0xefe3cd887b0f76 0x2b921b2c3650269 0x224446d81c9164a 0xd9403d80b910da)) (q (w 0xd964058859132a 0x125c34d87130695 0x31a40bf8b2504da 0x22440e48d0912aa) (w 0x1ec09680b910da 0xd2e405885900ea 0x2c941f7cb2915c9 0x2242200c1c911fa))))) (q (q (q (q (w 0x216455384010172 0x202c16783650696 0x21b43dd834910f6 0x34a42d08c368173) (w 0x24da1a5c4110f7e 0x32444f74425805e 0x234c52744b9800e 0x12e407f80010332)) (q (w 0xd2c63d86bd084a 0x137426b88a50c82 0x216444c84d509b6 0x2be457240ff9122) (w 0x127c4a781c70c22 0x2a9c20080ff02fe 0x4644438859059e 0x1eec43d880b001a))) (q (q (w 0x1c8c1fb83b281ff 0x18443518c030a22 0x127c4a784a303ea 0x1d408c817f1962) (w 0x32440c1440180f6 0x60e44c88910696 0x60c684849712a1 0x137426b88a50c82)) (q (w 0x1ec20084d509b6 0x3408c80ff00ea 0x226445080b9110e 0xefc3dd887b10b2) (w 0x2b6a05cc80b0692 0x75c572899d0afa 0x70c23f8aa7087a 0x100446c80b7038e)))) (q (q (q (w 0x32c460d849f129e 0x4644ac84dd02fe 0x22641678887001a 0x14fa07fc7bb10b2) (w 0x7242d088910a8e 0x5fc46c83c50382 0x21b40c1c11912b2 0x1eec40585d71632)) (q (w 0xd2c26e886c8697 0xacc1cc8b1901fe 0xd1c1df80b90bae 0x2e6405834910f6) (w 0x3207fc7ef1191 0x202c1678365091a 0x124c436434b8f76 0x12f40b1838708ba))) (q (q (w 0x1e6c04c815b02a6 0xdd4452834b02ea 0x21ec05c835701fe 0xadc3dd83490fde) (w 0x354205cc10b068e 0x3d207fc9d312da 0x8e43ae8485064e 0x2d405980ad159e)) (q (w 0x8e207ac7db02d2 0x2cc567897d0652 0x2643ed80b502ce 0x4943ae41638136) (w 0x7040bf41679366 0x274c19e8a4b04fe 0x190444443278fb6 0x168422a8c4b159e)))))) (q (q (q (q (q (w 0x18444383270653 0x59c41787b109aa 0x53c07a816302de 0x26c0a58099012e) (w 0x1f6c464887110c6 0x13244dc40f58132 0x278c2a2887e829f 0xab40b1c80103da)) (q (w 0x58c41741ed905e 0x7b406d808f0f62 0x31fc119886310e2 0x278c40041638f62) (w 0x36c2a282ad10fe 0x20bc0b1805d00d2 0x31fc0b481670f62 0x218c43881430c32))) (q (q (w 0x20bc0bf87b082c7 0x70402f875d1366 0x8e452580db04fe 0x113c444886302c6) (w 0x13546e884550892 0x53c56780b5012e 0x264464809b01ea 0x113406d41638fb6)) (q (w 0x5043ae805d00d2 0x19f40b781711496 0x2b3c05a88c902c6 0x26c04c87db029e) (w 0x221a0b1c0f5012e 0x17bc3e388a90652 0x2b3c25b886310e2 0xa2434941ed8892)))) (q (q (q (w 0xc42144c7db0f8e 0x9fc14485fb0422 0x36c1cc839303da 0x2640df815101ea) (w 0x37440b3806900ba 0x2b40b781690216 0x52404b81030eba 0x2002034c09b02c6)) (q (w 0x292c156831307c2 0x2224431882f00d2 0x5bc0b48dd102ce 0x26c42287db1102) (w 0x42c031814901ee 0x58c081875d015a 0x2643ed88c9012e 0x3d6068836680d3))) (q (q (w 0x5260a58b8113a5 0x22242678641159d 0xd0c25e8887123e 0x40c0a981550662) (w 0x1a43ed80b50166 0x112456741518282 0x92c25880d90846 0x40c3ed815302aa)) (q (w 0x504034815102d6 0x3bc1b889d282a3 0x54603487db02a2 0x5542588423159d) (w 0x5a406c80e90892 0x274c059829d02de 0x5440a080690fb6 0x544081815282a3))))) (q (q (q (q (w 0x19f20a8c0690282 0x55652582a91192 0x276a0b1c9e71399 0x9ea0b3c4dd111a) (w 0x2b620b5c1090206 0x11942c041ed8376 0x1a7c3b486d302ee 0x4ac0ff41778df2)) (q (w 0x44408a88b711c6 0x7244998ca706b2 0x22b43818c0e8497 0x67a144c6371416) (w 0x21e4435819f89ba 0x9ba14ec8a3111e 0x99c2d781cd12e6 0x18443542a986b6))) (q (q (w 0xca61398a4c864f 0xd821a1ca8d04dd 0x370438b80fb1906 0x11fc1e387030e5e) (w 0x127c25584a30c1a 0x46417a81cd1902 0xccc56343498572 0x1ccc1b084c10697)) (q (w 0x3ec205869b0e22 0x135c26d875301f2 0xbd40e681cf0692 0x21ac08c88791902) (w 0xa7433683271142 0xae442a8895111e 0x19746138abc853b 0x2cbc38f813509de)))) (q (q (q (w 0x3e407d860d187a 0xbd4132838914d2 0xd9664082b90232 0x6340cb8cfb1109) (w 0x225408c8365096a 0xd96450852310aa 0x21aa1c3c1970969 0x21aa1b2c66d06ca)) (q (w 0xa74167836507b6 0x9946e9436590f2 0xefe17a82f3062e 0x21aa1edc11910d5) (w 0xe5c18885511212 0xbcc1ab82cf05d6 0x2cba1f0c2b907b6 0x1a843288731185a))) (q (q (w 0x19840d084bf0982 0x197466380f901f6 0xf84198891d128a 0xd6437b86f30dba) (w 0xf6c17a82f304ca 0x228434986371416 0xd944518879064e 0xae442a8895053a)) (q (w 0xbd41328dc2853b 0x23aa193c2b91186 0x1ee21b2c2a919ce 0x2146a5429d853a) (w 0x9ec5258b4f015a 0x27d44d381430136 0xd1c0a7815702b6 0x288a1edc015097a))))))) (q (q (q (q (q (q (w 0x9ec11c8b4f0b9a 0x269c0a1809b0132 0x540ab815b13ea 0x35c0934099829e) (w 0x5c40aa814d0282 0x308423780b502de 0x137445183750132 0x5417c834709aa)) (q (w 0x1ee443582eb112a 0xa743cc806307b6 0x21e443580611142 0x31bc21688088133) (w 0xa7403180150132 0x42c43c886b0f72 0x18a04cc29d00c6 0xc943cc40d7944e))) (q (q (w 0xdd44ab832e853b 0xb3413d42f98472 0x1a4c50e89a0865f 0x9ea1edc061002a) (w 0x3dc0848a75053a 0x30845a783b5092a 0x233a14ec4e709d2 0x36842e389d30f02)) (q (w 0xa746068a1b02e2 0x2354312862b059a 0x5443583db0c62 0xdb417e88790f72) (w 0x274c55c429d9012 0x541b980050546 0xf6c43540058c3e 0x20dc1b6829d000a)))) (q (q (q (w 0xe3c3438d50800b 0x284c51e82e506a2 0x1e643f6808b021a 0xb1442f880912c6) (w 0x3542086c7b9002a 0x25c0ae89d3071e 0x381a0aecb950116 0x1a8c34d83fd18f6)) (q (w 0x4c409a80f900e6 0x1e640ba83e71742 0x434031810902ba 0xdb442a8895002a) (w 0x18445080210f72 0x494091886b04f6 0x21e441b8005021e 0x4361dd88fa800b))) (q (q (w 0xc940b48145169d 0x195c409415d815a 0x31ec44284f7136a 0x2bf407b869b0fc2) (w 0xf9c53a80e11336 0x1e640ba896300fa 0x215444a804702ba 0x1844508c211012)) (q (w 0xa74086827a853b 0x30844d9830d06da 0xc2443587b900c6 0x21e404c8837000a) (w 0x22c04b80fe821b 0x258c13d879913ea 0x26cc00a810f024a 0x5c43408402853b))))) (q (q (q (q (w 0xe344e9827704f2 0x9ec0ae879884ef 0x57607b810914ea 0x27c050828d04f5) (w 0x9dc4ff815d02b6 0x18ac2428307169e 0xa74086861d0c46 0x20241b680151842)) (q (w 0x143dc89b3061a 0x43643c8099106e 0x1a4c1cc824d1be1 0x9ec05d817109d2) (w 0x12ba0aec3ff002a 0x135425f863908fe 0x2f4651817107fa 0x8e40ba896307ce))) (q (q (w 0x844fa809d0f32 0x5409c814302ba 0x1844508855112a 0x5a204ec43310f2) (w 0x28b20aec16d08ae 0xf540428cf112da 0x42453a827b0f32 0x5404e815b01ee)) (q (w 0x367a04ec15d10f2 0x9ec4b184bf0042 0x7943cc87030cba 0x228c13f80d90c6e) (w 0x135427484550892 0x274c1c580bd02e2 0x225400a814b0662 0x2284186880910aa)))) (q (q (q (w 0x57421987b900c2 0x3846c5414b86da 0xf9c53a848f09ee 0x1e62070c17512c6) (w 0x5401080e113d6 0x315a0f2c855112a 0xf0c0b8879909aa 0x267c0f2827b0176)) (q (w 0x52c04e84bd029a 0x20241b6815d0286 0x18445089b3061a 0x1e6204ec8790f72) (w 0x4944b1827b13ee 0x26cc086809d021e 0xc3440487b910d6 0x26441b8879000a))) (q (q (w 0x2661848062800b 0x6f204ec2bd07c5 0x156442540bb8556 0xc3448d410d861a) (w 0x57636380628297 0x27a20dec71106b9 0xb6a0f2c4df0b66 0xcd4663824d848a)) (q (w 0x2d1c4e98a0484ef 0x1a3c5304279853e 0x11ac3a1858084ff 0xc0415b428d882e) (w 0x12f43f0429d90da 0xb9661d8a82856f 0x2182180c06110c9 0x106c657430980c2)))))) (q (q (q (q (q (w 0x27045788a7506e7 0x314c3d6878d06aa 0x24521c6c7fd10c6 0x216a1edc00509a2) (w 0x141b683db0466 0xf6e03088628467 0x8ce3ec834f0465 0x2bc435f841b139d)) (q (w 0xf8e20d8ae087c3 0x6f2200c4c11999 0x2c9c45681bd8dde 0x3ec670440389ba) (w 0xb5c07c8c5c882f 0x27d44d380088847 0x11264db88ea885b 0x22ca226c0750405))) (q (q (w 0xdbc19f44578d46 0x360068062867f 0x412232c36d1a41 0x2143b041058592) (w 0x135c34544958116 0x42e0858062896f 0x5ba25cca8509f1 0x1f320b7c0b30706)) (q (w 0x5040b7837b06a2 0x4c68a416f8202 0xe0e00c865286a3 0xe0a2a1c9a510c1) (w 0x135c66e4383803a 0xd4600c83508a8b 0xe0a2a3c5a91941 0x230a265c4cb09a6)))) (q (q (q (w 0x15f660784d3949a 0x196a2c0c3311531 0x1bca2d9c3351ae6 0x209c48b891d0cc2) (w 0x34f22e6c2b905d6 0xd1c03145ef8136 0x187e26a85168bf7 0x17842f485a70521)) (q (w 0x194e6c380da8c4b 0x18a333cc271b59 0xd1c18842998532 0x1a3c3f98b4715aa) (w 0xc7440046878f82 0x202447a89ed00c6 0x265c32e84bd0d0e 0xbac3fc8313062e))) (q (q (w 0x1ba41e384ea863b 0xd8438887150dea 0x183423e8703063a 0x230424f805904ca) (w 0x1fe425b84a31712 0x202c3fe894f100a 0x1e8a18ec80d172e 0xc74179468b8232)) (q (w 0xbce3fe868b1182 0x1e0c53b87c31011 0x1e8c246817509de 0x135c26d88050ff2) (w 0x230c0318347117e 0x202218ecb971016 0x213469e85e30fd6 0x1bbc20884c10afe))))) (q (q (q (q (w 0xd8429587110dea 0xfcc17a82650656 0x190418e860f0c76 0x202c17984db09ae) (w 0x1ff43fc8805172e 0x2b5c404432b901a 0x31a415c880314ee 0x2af4132826d05ea)) (q (w 0x1fe432e8659048e 0xd1e4068375100a 0x2bda246c9350ab5 0xa44000830300a6) (w 0xafc2f382f509d6 0x12341b085b9043a 0xdd44018ad71012 0x14a455f4303901a))) (q (q (w 0x8c34d848113de 0xd8415f82f50f46 0x12362b487f9091a 0x1a1c28b833d0c31) (w 0x1ac4181848d1012 0x1b9c37e87110eda 0x13bc63d86f50de2 0x1f041a384c109da)) (q (w 0xc7426a837505d6 0x1ff417984db09ae 0x20144068b971016 0x1ff4345832b0ff2) (w 0x1e0c01487a285e7 0x2e3c0b880a5015a 0x196a014c0210eb6 0x1814340856d0c6a)))) (q (q (q (w 0x298419889d30b86 0xc0e159868f0f82 0x25b218ec0610ff9 0x10b454c812501ea) (w 0xcc5c7814881eb 0x274c1c780b301b2 0x13a42f740b38f82 0x2b40b8836701b2)) (q (w 0x1f04059842d024a 0x19aa059c64106de 0x34f4507809b12da 0x12f43e086411366) (w 0x2f9c3d141498fee 0x135440481490f06 0x2f9c3c1414989d2 0x5c43ad87a3015a))) (q (q (w 0x2e3c404836f1366 0x39a195c7f70292 0x328c24082bd01f2 0x1e8c09c80470d46) (w 0x26cc0b6875b0052 0xcac27684ef1166 0xdbc40287f9171e 0x1ff440486c700c6)) (q (w 0x1fdc18e880b0292 0x52604b80dc8053 0x1a8c0398783141e 0x4d4098807101f2) (w 0x13bc4598ca30c82 0x843e088050ff2 0x522195c4bd0f46 0x1e0c3208a0f0116))))))))) (q (q (q (q (q (q (q (q (w 0xa43d1832b17ce 0x18c3e088090ffa 0x12f418e880b0d8e 0x2bcc63140298fee) (w 0x126427f81750896 0x200c25587831002 0xed446b830303ce 0x34f43f984730fa2)) (q (w 0x20143fc87eb0c82 0x12fc1b786310f82 0x1a3c36380630982 0x12f418e880b0052) (w 0x18c43e0861f0fee 0xa63fe80290fee 0x18a0a4c4e91c11 0x2d1c56a4303947a))) (q (q (w 0xcae2748cee863b 0x1e0c530809b1545 0x13dc27a817508ba 0x145c3f584d51a7a) (w 0x3d219ec7c10d1e 0x25b405980d90e92 0x11d426787c10136 0x55454e8b8e8167)) (q (w 0x34f427480b50656 0x20245c287830166 0xa43d18641067a 0xbcc3fb863106de) (w 0x1752014c80d0f82 0xa43ff40b38b16 0x36623f8ba88053 0x23ac20184ff1636)))) (q (q (q (w 0x2834381857b133a 0x33d45938c4b0c6e 0x2c9c67a8177123e 0x2834123849309ee) (w 0x67467240f5923e 0xd74351815d14de 0x1d8c0cf84990fee 0x1bc41fe89310e22)) (q (w 0x12ac40287f90dea 0x137431b8703115a 0xa45408b271896 0x46418c840282ef) (w 0x12dc45d8c23123e 0x18dc0bb8b1b097e 0x1ff401488051502 0x1ffc21981778f46))) (q (q (w 0x2374031419f8bae 0x1c0c67a88ea85e7 0x1fe43fe89ad164e 0x1974123866d100a) (w 0xc6601486370cb2 0xcf64568c0f1361 0x1e8a18cc3190ffd 0x1cf4583834782ea)) (q (w 0x13d467a826d0dde 0x136448689e909ee 0x197412385d7100a 0xa431b87ff0cb2) (w 0x10e426f84f4871f 0xa43ff838f0632 0x1e0c159866a8633 0x1ffc23987a302ea))))) (q (q (q (q (w 0x5d445c8782871f 0x53c08487a30eb6 0x1ffc4d3838f1a7a 0xd1c3c1419f833e) (w 0xa7c2b6860308f2 0x67c19889d30cb6 0x27a440185a10a9a 0x1f0426f8ce70e96)) (q (w 0xc6425e80290c6e 0x1ffc2eb81770ffe 0x67e54087fc82ef 0x164718417782ee) (w 0x312c5038703096e 0x26b408c817f12b2 0x202433688050ffa 0x1fdc014863702ee))) (q (q (w 0x2d44c643198f46 0x2a4450780dd01aa 0x1d6c0458109012e 0x1e0c40189b31c86) (w 0xc644d68be7140e 0x202433687c10f46 0xa63ff802902ee 0x1054271835b0e9d)) (q (w 0x2fb44f48a3514f2 0xa40cf40d58c6e 0x5de16480628053 0x179a0cfc41507f9) (w 0x108a164c5ab14c6 0xcb419982bb1562 0x18444c43198c6e 0x37ec0cc8bd0868f)))) (q (q (q (w 0xe3e2c186a88333 0x18a1dac2451431 0xb8403141a5834a 0xb8e171806285c3) (w 0x18a173c2e700c5 0x41c03142e985d2 0x4060808062820f 0x18a16fc2df00c5)) (q (w 0x6ac031430f861e 0xc2e18580628357 0x18a162c2c500c5 0xd0403142c7858e) (w 0x6b60d680628683 0x18a0d9c1b300c5 0xb3c18841b7836e 0x6e616781b88623))) (q (q (w 0x18a0dfc2cf037d 0x2c0c0314403920e 0x13ae1678bc0891b 0x18a2adcb1500c5) (w 0xcec03140438086 0x15fe50480628677 0x18a1bdc37b00c5 0x2b34031458391de)) (q (w 0xa6e14d80628b73 0x18a2f7cbdd00c5 0xb3c15a42dd85ba 0x18161678c0a856b) (w 0x18a182c30500c5 0xb3c0f3400b8016 0x3ce079806283cf 0xe230ccd5d00c5)))))) (q (q (q (q (q (w 0xa740314039859e 0x4160828062853b 0x18a05cc0b900c5 0x150c031416f82de) (w 0xb3e08a88f680c7 0x1daa2a1ca4d0265 0x356a30fc1250246 0x331a335c9d30716)) (q (w 0xe2e198838b142a 0x1a1e26484cf0705 0x335a345cc390a3d 0x1aa615c82f5054e) (w 0x1aa2357c0fb1c39 0x6540c7893306b2 0xc5453187968d53 0x331c63b85e3094e))) (q (q (w 0x18dc20a89e9146a 0x1ec45bc87b8894f 0xb1c1a082e68d63 0x1af60cd8b2a8683) (w 0xb640e6802518b1 0x128a361c2b905ea 0x31a2363cb891136 0x1b1a374c1c900de)) (q (w 0x1c5608c822f0ce6 0x2cfa06acc4b01a9 0x196c67384c1097e 0x1b023a1c6370cba) (w 0x7244ca82f1079e 0x1a6c61d87328d83 0x21ea3a4c0fb0252 0x1d4e430874b80c2)))) (q (q (q (w 0x327a19fc68d067d 0x2c221dbc3b70b12 0x1a5a3adc2af0d1e 0x9540dc46978662) (w 0x1da64e086a08ec7 0x1e062ab81ad0a41 0x24ca3c1ccc30469 0x31623c2c26904da)) (q (w 0x309c32f863b0ade 0x1e142f347998cba 0x94c1cc47a5850a 0xabc3d5c68f06ea) (w 0xdcc35f47c190d6 0xdce27f850f11c6 0x1f0643585c30f81 0x1f0e2e187ab10d5))) (q (q (w 0x181c3c6845d185d 0x2d123e2c55913f6 0x11dc5f887c789ce 0x1a1426a87c488ef) (w 0xabc3e0886106ea 0x1f063d6886b0d1e 0x18a3e6c3110735 0x1eb434787cd0aa6)) (q (w 0x18e347860706ea 0x1a145f884730f8d 0x21923e3c68f06ea 0x20ac3e98537045a) (w 0x1f1c031422d8ffa 0x8b43e187ad045a 0x18e3d6886b0f82 0xb2c324825313fd))))) (q (q (q (q (w 0xdbc3e987ab168e 0x3dc15b838c845b 0x1e340ba8a7509ee 0x19aa1c6c7ad0ffa) (w 0x11dc4f28331127a 0xdbc34787d314c2 0x11dc1c6815c88ef 0x2ebc26a829f10c2)) (q (w 0x170c34086350c46 0xdbc435868f045a 0x93c432429f8c62 0x170c4cc886d053e) (w 0x21ac34787d3045a 0x28cc2ce422d80c6 0x8b43ad82530b86 0x1a3c031836f0c62))) (q (q (w 0x964022406390d6 0x196a116c1b50a3e 0xabc0dc424f8c1e 0x366440380bb0082) (w 0xf6205dc68f0aa6 0x296a129c3ff112e 0xd4427583ad08da 0x154c1dc80ed090e)) (q (w 0x1904249879c84b3 0xa7e0ba878d1662 0x306432084930f79 0x2c2a14fc29f0f5a) (w 0x3064242838d8216 0xa7e14f84fa88ef 0x2cc431ac10b170d 0x11de1dc847702ea)))) (q (q (q (w 0x2c9c13b89b11085 0x1e7407b863719ce 0x121426086410fc2 0x1e6c24c8ca9094a) (w 0x1e543c687931662 0x11dc29a84ef02ea 0xcf43a1466b897a 0x1ef431b8ce704ee)) (q (w 0x12143f080f70c82 0x30643d984c1097e 0x11dc33587bb0f6a 0x141401484ef0a6a) (w 0x11b414f84bd0bae 0x19ae22e847908e6 0x13e426e86410f79 0x1e723a1c7ad1832))) (q (q (w 0x26b453a878d09ba 0x1f8407b84f90c82 0x19ac3a184bd090a 0x11cc2368479053e) (w 0x1d8c28c466b88ba 0x19ac1a28e2d124e 0x11b423985530772 0x741d682988cd7)) (q (w 0x11b423983450032 0xa7c25e866b0c6a 0x11e422e83b901da 0x1f8214cc46d08e6) (w 0x1f426381751596 0x1ff45a2878d0c4e 0x161c03085190f5a 0x11e42a983b90532))))))) (q (q (q (q (q (q (w 0x42a14cc46d08e6 0x12f43f080410372 0x1040dc429f89f6 0x283425e87e108ee) (w 0x23c429d861d053e 0x3c42b685870bda 0x33ec5f48d1903d6 0x154c1dc82990a06)) (q (w 0x11b4239847908ba 0x604663429987be 0x1eec48488388303 0x14fc102818110da) (w 0x161c2fc85ed0bee 0x346460a80f10ada 0x154c1dc8cfb17d2 0xe720c0c29907be))) (q (q (w 0x331c19885f70bf2 0x223419e42058ada 0xd1633687c50e12 0xd1426e830d1055) (w 0x81446b82d90c2a 0xcd43f080f711c6 0x331c25e84c1097e 0x63429a81f1141a)) (q (w 0x17e42b68299035a 0x1002102c5f70bda 0x5d407b879304ee 0x312c25e84f91872) (w 0x25f21a2c49309ba 0xd143c681751626 0x9da1a2c62119ca 0x13242008c3901ee)))) (q (q (q (w 0x1eb43d984931896 0x14647168ce5068a 0x11e422e8553040a 0x6041dc846d08e6) (w 0xa640d6818d0a6a 0xdd44a98944840b 0x345a1a2c8d70d1e 0x1a3c34283370bda)) (q (w 0x1e4c1a48786866f 0x135427c81750f2a 0x11741ba830d066e 0xcde2eb80631a6e) (w 0xade6a280f7056d 0x3b410383370689 0xee40f884790aa6 0x6b40c685350302))) (q (q (w 0x81e10280f10532 0x110a15bc2b705b5 0xadc198868f06ea 0x3c414c81ad031a) (w 0x1a02102c207040a 0x42c3f0420786ea 0x12f45068a66866f 0x5d43de4345866e)) (q (w 0xe7650684fb0f3a 0x1f140bf81750f0d 0x9dc15c836487bf 0x1ecc3de87a70c6e) (w 0x1304277870907be 0x110e26a897c87bf 0x110c27c830d07bd 0x13243f080f7073a))))) (q (q (q (q (w 0x70410383450bbe 0x17dc2528211042e 0x38b42b685f90bda 0x369449385210c42) (w 0x11742a98535040a 0xfc4236847308f2 0x6060c083b90532 0x1e32102cabb0f75)) (q (w 0x81403087ad02ea 0x1e0410f8518840f 0x154c1dc858719fa 0x137432088a4843f) (w 0x12f410f886d1a52 0x11cc22e84fb09f2 0x604103829908da 0x12141a8418188f2))) (q (q (w 0x77c416421f890e 0x34c0c6877b11c6 0x154c157891b042e 0xd1607b8b0a8533) (w 0x2a9c12183330d85 0x4641c4891d11c6 0xd1414c830d105a 0x1ebc43a83f10a0a)) (q (w 0xc2443d81f118c2 0x11b410f818110c2 0xfc4076833b08e6 0x6041c68c608677) (w 0xf7e239846d043e 0x193442183330379 0x21f426a88ad04ee 0xdb4320814502da)))) (q (q (q (w 0x2a9c099882d021e 0x1f41ef83450e36 0x1ebc43a88410ffe 0x218423c878f18c2) (w 0x87c0c0830910f6 0x1f821efc47308da 0xcec221c4c90206 0x87c0c08c6107be)) (q (w 0x20b20c0c47308da 0x1b418682111256 0x1dec04383f50532 0x132422187e10212) (w 0x154c1a282af0302 0x15fa036c38d0772 0xa661dc810b061e 0x101a19dc0871691))) (q (q (w 0xcec07681090206 0xe361dc85530302 0xabc1efc68f0c0d 0x283443e845d8b82) (w 0x15b41c687e1097a 0xee46cc852118c2 0xc2443d81810aa6 0x154c22e438d80da)) (q (w 0x297c11c445d8302 0x18a42d085c5146a 0x15b428c86030c42 0x40c3f084bd141a) (w 0x21f415b8331055e 0xa6469b830910f6 0x60419d8407031a 0x6bc07683b90aa6)))))) (q (q (q (q (q (w 0x201a15bc45d071a 0x236219dc2af0d1e 0xd6408c8a0b185a 0x96c2ce8a35105a) (w 0x180c2ea887d0b42 0x186c31482af0676 0x10441db88970b12 0x1b414c82b718c2)) (q (w 0x21d442081810aa6 0xc2443d88610f5e 0x159c12c81ac80db 0x189c2428927076e) (w 0x331a036c55300da 0x20b463e887d1b92 0x113c22888731952 0xf41fa856d1766))) (q (q (w 0x14641db8351045a 0x12242758039124e 0x189c24384850916 0xee4076861d0c46) (w 0x21ec43081810aa6 0x1ebc03687ff0612 0x1a3c51b882c8073 0x2834439887d1952)) (q (w 0xfd425e844f07a6 0x6e402080370fc2 0xee4076856d0b16 0x1b43ff81810aa6) (w 0xc2443d80390f5e 0xe4417f422d90c2 0x180c2ff81c10533 0xfd41e284510a62)))) (q (q (q (w 0x3b463a803706ee 0x146427e86290c36 0x28d215bc5530772 0x14bc43e81c5037a) (w 0x8ec62a85a10b82 0x20b467282b70372 0x346427e88731952 0x154c1dc822d0a32)) (q (w 0x6343ff88750302 0xc2443d87af00da 0x133c0f3422d90c2 0xade03681810772) (w 0x6e411482ab0165 0x154c26487e10212 0x318401c806d0302 0x21f2059c22d056e))) (q (q (w 0x12c42598a0d0cfe 0x6e402087e1097a 0x2cc68c81eb0ada 0xee411682b718c2) (w 0xe4036830910f6 0x51445c8d0c8167 0x110c3f081090ef6 0x366416d83310992)) (q (w 0x154c1dc85210b16 0x8b601c83450166 0xade34185eb1321 0x32ac297435186f2) (w 0x177c04e8a450d36 0x6541a8887d0c6e 0xd1438d822d031e 0xe443a884101da))))) (q (q (q (q (w 0x249c27e86211b4a 0xee4290858b0ada 0x2184654882d0aa6 0x1ffc0598cfb10e6) (w 0xc2443d87af00da 0x17c02e8306845b 0x1dec1ea805f87ea 0x1f841bb81090206)) (q (w 0x6040768a0d097a 0x249c3148da50072 0xee4290858b0ada 0x2184654882d0aa6) (w 0x1b43ff8cfb10e6 0x3184184887b0f5e 0xe60598d99045a 0x21f42e0837903a1))) (q (q (w 0x20b41168c610072 0x21cc310858b1952 0x33ec6cc89270a42 0xee407680b31b4a) (w 0x1b43ff88610aa6 0x2f411c40398f5e 0x1704274845b0eae 0x191c1db8c608167)) (q (w 0x378430140bd8c42 0x35846cc8589031a 0xdea0e8c5530d12 0x2cc05e81d10b86) (w 0xde43ff807107ca 0x1ac3e441d181da 0x156c310897080d7 0x170432181fb0d12)))) (q (q (q (w 0xf1403583d916e2 0xde443981d107ea 0xee4076800b058a 0x21ec43081810aa6) (w 0x2e01c806d0612 0xf141e988b510e5 0x1ffc0c080ed0166 0x2c416811900da)) (q (w 0xbda0e8c7af10c2 0x5fc2d084d512ea 0x1ffc43981c918d2 0x5dc316422d8232) (w 0x2fa42f7821f0756 0x8b428188971216 0x2c41681d1017a 0x21843d7855301da))) (q (q (w 0x1482005c03900da 0x7fa05ec58b0366 0x4640e488b51b6a 0x18bc0c6882d10e6) (w 0x6040058da50c62 0x1ebc03687ff10c2 0xee42a98039017a 0x283425e83368017)) (q (w 0x186c30e85190ada 0x21f401c85530772 0x5de184887b0016 0x21ca0d9c03902b9) (w 0x74608c87ff0dd2 0x8e43bd81e91155 0xb743f0864b0202 0x318410f8a0d097a)))))))) (q (q (q (q (q (w 0x34645d985ef0ada 0x7442818cfb112e 0x21f40bb81b3105a 0x1b401c80bd0016) (w 0x1ebc430830910f6 0x2e2a983b901da 0x2364441852b1261 0x12fc0bf8959162e)) (q (w 0x3224506835b0982 0x46426e82eb104e 0xe40c1880a8073 0x13742c3856d0bae) (w 0x276411f811e80db 0x47e17588270392 0x7f4061823f15b1 0x23cc0c682ef03fe))) (q (q (w 0x1ecc4988cfb0d8e 0x209c2a985d7023e 0x137405b87b505d6 0x331c59388ad1896) (w 0x1e8c50684c1097e 0x2c26e806d0f76 0x42a036c5870ada 0x87c3f080f711c6)) (q (w 0x2f54498818d0866 0x209c2a985d70a0a 0x47c061c86705d6 0x2dc4f488ad06b6) (w 0x277c33986c0823f 0x87a0bbc995079e 0x140c14f861d1766 0x154c282886517aa)))) (q (q (q (w 0x5dc2c585890016 0x137c58784ef0e52 0x12fc663811f09da 0x1ff450684bd0982) (w 0x1b443387ad10da 0x15b400582eb104e 0xd92036c5870b12 0x209c15c8a0b0bbe)) (q (w 0x12fc260863705d6 0x42c201411f941a 0x13bc139857c82ef 0xbac41384df161e) (w 0x27a40f280c28307 0x282c08f8183067a 0x12fc663833102ee 0x21b450684bd0982))) (q (q (w 0xbac41388670f5a 0x161c2c4856d0016 0xf5c1fa40c380da 0x2fbc104877902ef) (w 0x1ecc1c989a719f6 0x2324663811f0662 0x12f43da82af01ae 0xee40768a0d0072)) (q (w 0x15b40c085530bae 0x2c061806d0b16 0x236429588908073 0x464484817f12b2) (w 0x30c26e80390f76 0xe600585530b0e 0x5fc4ac8ae706f9 0x21b2036c4dd0232))))) (q (q (q (w 0x3ec03640c38b9e 0x30c03087bb01af 0x31ac5b240c383e2 0x209c07d806d10ca) (w 0xcf208fc2b905d6 0x137423f8ce70e06 0x38c08f87ad0f66 0x282c6728ac10c2e)) (q (w 0xb5425e80c30c6e 0xae447180f70fc2 0x209c0c081f10f02 0x189c68c800b05d6) (w 0x14840c6851909fa 0x30e2a983b90072 0x124c21a80f50f75 0x1ed43d9806109ba))) (q (q (w 0x38e17588270f5a 0x2cbc46c81c91c45 0x4640bf895900da 0x92c43240f589ba) (w 0x3e407a88670ffa 0x1f8425e80e301f6 0x175c15c88e301ee 0x189c68c800b104e)) (w 0xe4290818d0a32 0xbac06185530772 0x1c7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1966192),(4,80273342496881),(5,16175112288),(6,8412152194057900466201),(9,119860593524869),(10,1966243),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,17593863946245),(20,1376296),(25,936845489248256133),(28,1085497817693151287),(29,8117486230121823289488),(33,17181941812),(47,4990047229547987754162475928797319),(48,2072663),(49,17113677910),(50,279807698249605407915045617680),(52,125354057506916),(53,9076694405056833142919),(54,38386973832958182785490948),(55,4685972942113311342617),(63,885524789128048197636),(76,12416639028),(78,549493036447866899),(87,9408947493957323702462),(89,631423777865717745956037165218),(91,69825297080375),(92,138549740404788),(93,9408924971009907531829),(94,8892375604548789968948),(95,4990069518815260242032003168616598),(97,1085493415620108343),(98,9408924972660920082594),(105,8560320675682782093445),(106,314474553079809161883411824695),(107,314466089639593440526574231573),(108,4501446956782230888501),(110,8117504230224869556360),(111,8375677594009993519254),(112,20771337609745473716432562469499707396),(113,1085493412800946229),(117,122055791108238),(118,1876131),(119,103364227653772),(120,17047003262),(121,594281345004146868788713799732),(126,3468379712220525805572),(127,8117418661831949516936),(128,10000425012),(130,103365100068916),(131,10000310324),(133,1220660),(134,132503433453731),(141,14647106643980540108804),(164,1148540514217558056),(165,1085468126852989064),(167,14698381460),(168,125354191757412),(170,999896434928132238),(172,572019281593229374),(174,1499188),(175,108099036849946628),(176,314467903397433403022699077654),(177,572019281996005446),(178,247725470450524196),(179,2576175536713881281387383289954380),(181,16107348102),(183,9408839365779455615028),(185,8191210135129613820046),(187,8560329696077518274695),(189,76171182117838041390915780),(190,1126004373065261239),(191,423386197419933721),(192,16175112401),(194,15503483006),(197,12349366324),(200,77077913371533558110601384),(204,95043005558947129734690417950801303751046268369125382),(207,8275532640176109835900290660417602),(208,10773348923201055662084),(209,10773348927599370608644),(210,95119098552372),(213,92919806599220),(214,125905424130100),(216,38085074302354262623354902),(219,125905155432500),(220,774711505958502453),(221,29140346839060),(222,3910993502292410744876),(223,1026915284114505781),(229,463926292795170823),(233,10847144912193109426215),(234,10847144907794660253702),(235,11601918239148144860724725025710832044857794871337),(243,596756318056230483889422139445),(245,132506655170733),(246,277330607474205999522214215696),(247,436899747228942415),(253,77078097870489597529219142),(258,1134986279256858657),(259,79173159493665),(261,125351506649129),(269,218259904036963),(271,14161658060),(273,224307217989731),(275,1806001728584532012),(277,1824010631885045836),(279,70126220505415531538866201),(280,67294743390343628106073905321132367893),(281,16980041840),(282,67627347927078),(283,8275532637455916043283586448203842),(284,102266259734690),(286,16980090932),(288,68727664648261),(293,314468810313032924497208221721),(294,490925348289355796),(295,68726724984883),(297,1085493418036617350),(299,4686035995257410584622),(300,72846230222467897685475381),(307,30239925592079),(313,247727118711201797),(314,727939572700690847966047551493),(315,572025875709927444),(316,1085488468354941076),(317,131951194325124),(318,131957436235919),(319,1148550408882847889),(324,21104029996758604189170456233704349749),(326,33853944789822183766851600),(330,631419243840500862888850063522),(332,77682560564108736035430566),(333,16980049972),(334,138550814146612),(336,1085481871150817416),(338,1022417730861678724),(339,571987392802971689),(340,572013781216280623),(346,139103723774005),(347,77078245480487480054210750),(353,262462330902642123870004674578),(354,12282388532),(355,12550823988),(356,572024230469304367),(359,247720521171632135),(367,101715899752500),(368,846777896962129972),(369,846777896961998900),(370,2515281263461055165612601259868192),(371,846774597487591476),(372,846777896022474804),(374,4685981960860659458085),(377,101708315557912),(380,77075957777940727406543002),(382,855785096552431766),(384,16980426854),(385,846777896961876020),(386,140200014569524),(388,2072672),(389,101717107875892),(391,12416524340),(392,101717040758837),(395,33539064520726),(396,2576175538828173128982547298197510),(397,71335072983970152234524722),(398,1148550408748613794),(402,13758505095),(403,17614360195764928077464281604348329988),(404,119988322814696793961603095),(405,1148531717184864401),(406,563017031214342189),(407,1080964527896445060),(413,1148550411500232873),(414,21104029996757697347177748377106882604),(415,1148557005549920429),(416,102815344263220),(417,38387453335714109019439118),(419,8322375767),(420,171523084265777587851144282796035953565721),(421,68725651234869),(422,123615875086324776118198292),(425,7181492262),(426,463926291520200745),(431,174830805049398),(433,12818825270),(435,797226204553945230),(436,140200551743650),(441,31133566345106709557747718),(443,105015642783906),(444,1148522920622260386),(445,1148513574035144756),(446,314467601055266492132563820548),(447,9445881510650212442287),(449,131956026753228),(450,1085493417566609553),(451,2535563674272599466825920662413334),(452,30830818381368988665061396),(453,633898146676333513880632287357),(455,145691330953243),(462,76772102770831514504233040),(463,80273342496835),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(473,178125984538628),(474,4685981958108189401125),(475,132506520928461),(479,37480611392546948035944470),(481,114358941220999),(484,4685981958111478079526),(486,1468229559387799623),(487,1468220762757849094),(488,1468229558850871302),(492,126457663250566),(493,16980410468),(494,4575269945379467411500),(495,9408924975959522279600),(496,1459222910895161353),(497,490930293943975942),(499,563003284902903825),(500,3911173669917072728105),(501,252569087675446006927650267140),(502,32040076413534073967386690),(503,19949194669693524028571654),(505,67625804152854),(510,15053020595190753755202),(512,2576175538225075449395465035399212),(514,14647264289761727758386),(516,2150098843603716459575852614696964),(517,14499438108649850052614),(518,26296424220595049344319492),(519,119860593524899),(521,486444291670548557),(522,563017031214809165),(523,2150158270771006118239077379776518),(529,2028404386586195586886435954958342),(530,32039854985043497856811029),(531,574467049602587974962543591449),(532,140203907276969),(534,990895281846403185),(536,110621361578704934185582662),(538,56630687965263),(540,69827377635407),(543,38387453479846891496267846),(546,563012082741321796),(547,17613609736706072651375553358132822020),(548,172883715414947216320500868356935667630124),(549,3726683684792017559557),(550,216195324518277127),(555,20771479608897131142536888386639151108),(562,101167352037511),(564,126457663250575),(573,563012082606710829),(577,1751949738842415122),(582,139100503179316),(583,391835709717291015),(585,572010485164728400),(586,1143994579432841342),(588,463922444504342535),(595,38388006967750141965844546),(597,51682885181459),(598,262472003489930288054682533909),(602,2535563663694092707814497113546774),(603,53332421566486),(604,2515281263461018213571061480964128),(613,139104328851662),(614,1260136400556353030129405377748824362762518532),(617,119988322846223092274110468),(626,311992929939422362203222278210),(640,213861857525859),(650,572019281995980887),(651,1148553161084747938),(658,21104030011616605038841566175724806188),(666,67),(667,1148550411634221218),(668,591805464962388550286618984615),(671,1071984270166769830),(673,119988322814681399993368580),(674,563003285842878544),(675,2576175538829833561149505236582446),(690,8275485590898055752009130818682912),(691,125909249368197),(692,56630687752199),(693,56631426015279),(704,140754602557501),(705,103366442246196),(706,37480722248663321169739820),(710,62127776047141),(712,6632662411320140293001569326694466),(716,391843407506776071),(717,495452587550908438),(719,138554371768461),(729,563017027187785773),(730,110621398517234025747955790),(731,631416522429119541329473060934),(732,81370303348788),(740,9408884439714383716527),(742,2535563661880814667870792604524569),(743,9335137998565172445353),(744,76171182140351086490263674),(745,1144046262788145326),(751,68726724976693),(754,32989308690452),(759,1044961022799028276),(765,1548340),(766,1031414484353220741),(770,92370050850869),(780,81922609283096),(783,100615448461398),(786,752701700024875955079153516560),(800,2089179),(802,1031445272959819812),(806,69827377741871),(808,37782953708079925550268453),(809,62870858027520104705695886),(810,4612140932571314167849),(816,65965089389670053909351535265074847765),(817,495452590235639891),(818,3210048751038498021398),(819,2555893127109860522943629316472871),(820,131949919002691),(830,122058542899342),(835,16107937998),(837,8707894648065009942676),(842,1751936540138848260),(843,101167352119357),(844,1769950938648330244),(845,1787965337157812228),(846,77077913376036608451936418),(847,1751958533056086060),(848,1823994134176776196),(849,1842008532686258180),(850,127558852305022),(852,2576128482901396048662391750434841),(853,3252489),(854,3318025),(855,238718270792998917),(856,8855464044819665879064),(857,3219725),(858,3285261),(859,3186959),(861,508950742452011053),(862,4612194981816908029997),(863,56631627382820),(865,144296839413308217334744189326923936202761),(866,3252503),(867,70126220505419381507285014),(868,3219739),(871,3318043),(872,3350811),(874,163424709834335950130238341124),(876,3350817),(878,3252517),(880,3350821),(881,3186983),(883,3252519),(884,38387195193887067367219222),(886,3350823),(887,1769972931565568044),(888,14352044320389790793794),(889,1783483730447679532),(890,14499618272979467206722),(891,1819512527466643500),(892,1842030525603495980),(895,3285297),(897,563017030140936269),(898,14794766178158820032578),(902,1842040421409570860),(903,216060880781411),(906,70126220505428727356121113),(908,3350847),(909,391835709247488007),(911,391843405828792327),(912,563017031214661709),(914,3187015),(916,3252551),(917,3318087),(919,14942340130748496445506),(920,1824007332880343058),(921,14610298737421724516418),(922,1787978535861379090),(923,1801489334743490578),(924,27204004155144888637243396),(927,508929300431577105),(928,1144014920800567422),(930,138554573168781),(931,1639378441399312433),(932,1182071540700742911100902374766373612128714758),(933,8322285655),(934,17614360255194815450199050153248342034),(935,172884213875445636268416117091897860112430),(937,1015904),(940,80273342496875),(942,1026900988382969956),(943,1134987379439861884),(944,1143994578694602878),(946,140204712779959),(948,1002762564096167984476809478148),(949,80273342496854),(952,819735405523927094),(953,125908846542995),(954,8275537588913694137928542201675842),(955,1035908187637710950),(956,80273342496792),(957,80273342496864),(959,9445881516150992003248),(961,2495016186831194569407467534778406),(962,61026586763311),(965,12282306695),(971,2150158270771006118243477641109550),(972,170159960956072910758540519196124294455300),(975,631423775873361286408464285858),(978,4169324478868675223593),(987,319781964573900807),(991,508967237811183693),(997,15053034108739421585474),(1000,1148550411634450594),(1002,307042076661112988414421516332),(1003,508966138030661649),(1004,2072739),(1006,138003474841748),(1008,125908847050900),(1010,4612194980714175078420),(1011,262474118076930293647676858374),(1012,68726255394893),(1013,17114734799),(1016,454893802491289620),(1017,140753663099042),(1021,486444288650321940),(1033,486444289657053225),(1043,1491011),(1044,454900949786730537),(1050,123615875104352918053109764),(1055,2150098844208105591415719610859524),(1057,2150098844208105591415721020260358),(1059,463926293466570784),(1063,1012666085185398941849200246788),(1064,138849662721518068680408353185193921757188),(1065,68726255132717),(1067,77075810226508334890238102),(1076,563012081197621296),(1083,441403896880578610),(1089,69827377619015),(1094,572025877991931983),(1103,69825095983126),(1107,463924093772251215),(1110,69827377741886),(1111,8560329696077518348423),(1112,110621398472192531379150926),(1113,1010196855158174857030407831584),(1116,16174424199),(1117,572007736318550042),(1118,572025879736934462),(1120,51682885394454),(1121,34088551882774),(1122,436862909092601864),(1124,12819202210),(1125,60480052568134),(1126,140204712886460),(1132,572017632124526614),(1133,391843406298685460),(1135,15089733919008555704326),(1137,30240126828564),(1138,626473224678613065226743316512),(1139,436862909226819592),(1140,1153060608666992819),(1141,262470492037476332793191841836),(1142,631424986791600399434116333730),(1145,572010484829118496),(1148,9408924972111030050985),(1150,463918594066161671),(1151,70126220757660545743331415),(1152,8275532635339816171544027934752785),(1153,15369732243),(1156,70126220505421030774726681),(1158,69825498669118),(1159,572019281996005438),(1160,216195324518277137),(1161,1144045712428294318),(1163,562979093835259945),(1164,9408924967160140628130),(1165,1085468676608802952),(1166,32989040254996),(1167,69827377725500),(1169,76773800101006713975611528),(1170,1144023719510982798),(1171,127558718603428),(1172,218258158952452),(1174,572010484829143110),(1175,13540387581146570522690),(1176,2271904730338006202848682145497134),(1177,34088551882790),(1179,32039854985043497856811012),(1180,76171182117838041390874820),(1181,454892702644117542),(1183,391858250309730311),(1185,563012082606932016),(1186,32989040255012),(1187,1765480327390117934),(1188,563012082606768164),(1189,1139538264443338957),(1191,51682885427219),(1195,1148555905367113890),(1196,4685909891719534927897),(1197,30240126844950),(1198,140749837828258),(1199,1010196854899879905402200621122),(1201,436871705521209361),(1203,508929300297359377),(1204,113811265822856),(1205,144296839433610434885571216589253932892164),(1206,990889235673391244),(1209,56628540219439),(1211,563009333827764284),(1212,9408947493954839863391),(1216,8154253593838028390533),(1218,123615100264526885496700934),(1219,1040360653732487192),(1220,69825297104947),(1221,391858252256043033),(1222,14832746629),(1223,2292179711394285029385142635282476),(1229,238708374114467845),(1230,33854018585804027250196524),(1233,1044961022799282309),(1235,14765490323),(1237,563000534983155732),(1239,29139474259987),(1240,2576175533086661015109635825705014),(1241,1499283),(1242,3726584609449915523078),(1245,2555860940669245102572236379209772),(1246,454892702778163205),(1247,2213857015963320467462),(1248,463893304023654407),(1249,60480052420678),(1250,495452589698629654),(1251,463924641380319239),(1252,103912372674668),(1254,572024230469492830),(1257,12685000866),(1258,60480052568102),(1259,1144046262788087982),(1260,314470321470415540720478142508),(1262,454892702778335252),(1263,495452588557656105),(1264,563017030879158349),(1265,38387195238940656766623769),(1268,69827377872990),(1270,563017031214735420),(1271,47833453633555),(1272,16980517026),(1273,32947139726638968994381890),(1274,120958896709765),(1276,2150170653798176453410861072367660),(1278,8523251547150365376687),(1280,1148519072331612326),(1281,633898146455017629238124593176),(1283,572025879736934494),(1285,572025875844210733),(1286,69827377856604),(1291,9335178533160573436052),(1295,990895283188695173),(1296,56631627399206),(1298,1080943078694789144),(1300,454896551404675113),(1301,9298239956233342033961),(1303,21103563479053892540940681052321808409),(1304,4612194980714644938793),(1306,69827377872958),(1308,1130533264211607716),(1311,508963389318750249),(1312,563009333827960868),(1314,2150190453584585897409895756611588),(1316,9076870067985374904361),(1317,102266460979345),(1318,14647012062339038109700),(1319,2150187984959132326649424527958022),(1320,123314603042287727034376258),(1321,8560329707622524969126),(1322,69826371133531),(1323,8275537589216073184804686313168962),(1324,4686036002956072681524),(1326,495452590638030889),(1328,1153054008510218385),(1329,69827176046639),(1330,7584178224),(1333,33539064520742),(1336,486444289657118765),(1337,34088551653395),(1338,436871705521192977),(1340,69826370822199),(1341,4686022494356817854511),(1342,563012082607079492),(1343,68726725288027),(1345,37480611536681379444654146),(1347,463924642386993193),(1349,56629546967087),(1350,69822679752751),(1351,1182079708640177267210661022146486275846348806),(1352,14698053772),(1354,114361021636741),(1355,950363987329343654),(1358,981896880765149317),(1359,495452590436704303),(1360,10773132750418941878293),(1362,7584178256),(1363,391843405828882440),(1364,4501496501875354517541),(1365,572019282331623504),(1366,138553766846531),(1367,16912310332),(1368,572025879736918076),(1369,3910984495093021786156),(1370,70126220757662195010773079),(1374,4649056922774018572332),(1375,563003834994483255),(1376,8389484636),(1378,802217790180640615974389973017),(1380,1085481319381696648),(1384,936845489248239751),(1386,140203907317936),(1389,486444287844851717),(1390,262472305868950137102397882384),(1391,277330608654923736974124138512),(1392,342311506240749574),(1394,2435204416456364179460),(1396,72846303599548447181955097),(1397,122408425186410819356295234),(1398,88859848194340626935234600),(1399,8322211907),(1400,59380540940324),(1402,1044962122311065735),(1406,2804215865172004241414),(1407,9408924972660920287408),(1408,59380540940356),(1414,55531578957860),(1415,119688342092277903713206338),(1416,572025878931587117),(1419,8523702366),(1420,141295700902000),(1422,3468379737510098706453),(1423,56631627014151),(1424,8892375587506359509128),(1425,108312969494662),(1426,47832447107091),(1427,572025878663061551),(1431,423386197420032007),(1435,1144011620587798544),(1436,69826370846779),(1438,262474118076966323544475885574),(1439,2271899778577775274351287710793772),(1453,990904630581035153),(1455,633902378359595188227398795426),(1458,144296838723706290810476723457673614475268),(1459,56631426162767),(1461,88255311515560969450618884),(1462,563012082607030308),(1463,53332421533776),(1464,126458804101254),(1465,563012083211083824),(1470,130299040931908),(1471,120960037584979),(1473,508966138030718993),(1474,508960090381033489),(1475,120960977502356),(1476,423386197419933718),(1478,572025879736918108),(1480,62127776063527),(1483,2089213),(1486,7010609527006506008721),(1487,1035925232349929606),(1489,5839020087),(1493,67074706038837),(1494,508963389520404559),(1497,1108018014988288207),(1498,1148545463832297679),(1499,69825498636355),(1500,441397847553171511),(1501,5839020054),(1503,55529833930793),(1506,56629345574953),(1507,1801492083522560018),(1508,8523251547150365376678),(1511,140203907317929),(1513,14647165178680061501444),(1514,1044925280349356118),(1515,129757943210148),(1516,8523538499),(1519,6308945987),(1521,129757943210210),(1523,508960090515251217),(1526,69826371084375),(1529,69826572509251),(1530,936861434247258248),(1531,1085480221950484616),(1540,2324537473808440926213),(1545,88859848212345678522023942),(1547,508967237542346769),(1548,119860593524760),(1549,423386197889835030),(1553,563017029805056045),(1555,563000534513369133),(1556,391858251249369095),(1558,2576128491667288936085707345477676),(1560,454917442997755909),(1564,124809335308436),(1565,53332622811168),(1566,252559716987521837668862312452),(1567,262470492332655769768214151186),(1572,4686036006804967399511),(1573,572025879535558743),(1578,8892402627796626940069),(1581,19948751844240868136501252),(1583,262460819745340580137078677510),(1587,60480052158502),(1589,572013781216305199),(1591,3579060193706555678737),(1594,8707908163811694452869),(1595,572024230469533775),(1597,119687567288493311217205314),(1598,77078245444448234050519202),(1600,391847256133115929),(1602,26391030702085),(1603,120958896783493),(1604,572025878663061566),(1605,1148550411634647206),(1607,2150190453584401461496005454520324),(1608,32040297760945562395926534),(1610,463904850171043881),(1613,2576128492272046993798198600974340),(1614,463901001410486280),(1616,309519165997544756919495245870),(1617,15089828501747556081668),(1618,129757741858853),(1619,463901001746030614),(1620,3800421122591875735577),(1624,3800452665381587591193),(1633,279808000370424893023302664236),(1634,4612194981816908029993),(1635,69827377856572),(1637,1010193228196248572405989523504),(1640,279807395833728110513388732462),(1641,144296838723706290810587421937615168020501),(1642,283753167957860360),(1650,68723436593188),(1651,572024229798355023),(1652,16980590828),(1658,69825297096763),(1660,14610330271413866733609),(1661,15504023716),(1662,1139543212245418148),(1664,16912310364),(1665,68726725247027),(1668,3800421130838347161625),(1671,9445881521099398504638),(1672,495452588557590569),(1676,1085497268072390852),(1678,98530332310453589293457414),(1681,69827377356839),(1683,981897982156128310),(1684,1135026966690889852),(1685,1148544363783618662),(1686,141304357847136),(1687,391858251249393671),(1691,1085493417432424617),(1695,1153061708514443439),(1698,563000534983155748),(1699,122106193731488467680346156),(1702,4612194985664661921840),(1703,563012082606833700),(1705,144128933447737351),(1706,95669055668379),(1707,9335043388883439091857),(1713,9335043388884110295188),(1719,100615448461408),(1720,572024230469156911),(1724,722987208043732522256977526788),(1726,628947897750361596845895303334),(1727,5111761501465224958596606862622853),(1734,572024230469533743),(1736,508963389318815791),(1738,62129655373872),(1739,7231902889799566033029),(1740,132506520756388),(1741,3726683693039764267029),(1742,1153061699789250623),(1746,1112516666678870180),(1747,463924642386616327),(1748,1135007721545826428),(1750,4649056922774018555943),(1752,20937491084450417059085756914458632214),(1754,1044949475913162761),(1757,137451705688242),(1760,262474421489161483201370275844),(1762,936862533758886024),(1766,123615875086315979421130761),(1769,4575269945379467411493),(1770,4575269946479180365861),(1771,70126183976778884971831441),(1772,495452589698260999),(1773,1148540514217672758),(1774,1044961022799544357),(1775,1002757728983297929059017834500),(1779,132506654990502),(1785,1071984270166843558),(1787,572019281996046430),(1791,508967235126427693),(1793,113809185407112),(1799,144296839149656700434263349706304727998468),(1802,418872699906048006),(1804,2150187984958800258231751212867623),(1805,311994441502579288907440308268),(1809,4095636590559383044100),(1814,124809201172684),(1816,33551602663466231138934790),(1825,127005875118215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2741017 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7240ff8db50a61 0x47e3fe886501eb 0x38c20c1c1190dd1 0x256425b88d9038e) (w 0x224431b8b890e06 0x46426e81831116 0x30e20d9c0610052 0x1ed452c84bd0216)) (q (w 0x18426e81b30f76 0x63406180e3023e 0x146468c852109fa 0x6042a983b90072) (w 0x3d43d940398016 0x17ec13f40c38f46 0x1e4c25a80bd06d2 0x3d444588911126))) (q (q (w 0x154c1dc80ed18de 0xbac413800b0302 0xa408c80610072 0xee42a981810186) (w 0x293c4f088908187 0x262c17a84b70a52 0x184430586130232 0x29ac3cb40e38ac2)) (q (w 0x196c0fe84c1097e 0x72445381650cb2 0x38c3d187b30f76 0x13f461485190ada) (w 0x184c30586110ac2 0x2c2a983b90186 0x30e03082eb104e 0x1c4100828107bd)))) (q (q (q (w 0x14bc1e285a107ea 0x1ef43d981c9150e 0x13bc21340e38f46 0xbd430a8d031316) (w 0x1a2207ac11902fe 0x5241b48b5f0bd6 0x34ac28b411f901a 0x3d408f81c91126)) (q (w 0x329c05c40f58ada 0x46407a880b1122 0x188427e858b01c6 0x36946cc89270a42) (w 0xee407680c3031a 0xe400581810aa6 0x9c457f40b980c2 0x33ec07881911916))) (q (q (w 0xe40c085530172 0x186c05740b985d6 0x30e031886e815f 0x2e4071c5d70072) (w 0x3d627480ae8173 0x3b41b4411f8b82 0x47c1dc80b91a6e 0x52625e8c38823f)) (q (w 0x148408f82b71c59 0x188430d85531b32 0xee405c8d3706d2 0x199c16a411f81da) (w 0x6460d682b9031a 0x63416a8331179d 0x2e408f81ad0572 0x13c41c2839c823f))))) (q (q (q (q (w 0xfcc24f83c5084e 0x2c0c086590c1a 0x14842b687bd0232 0x22942a983b901e2) (w 0x2e407180610072 0x177c19a86c28367 0x3dc0858133123a 0x15b40d984bd1872)) (q (w 0x224c3de85210232 0x47c07888a5113a 0x154c1dc85050a06 0x18405c81f10072) (w 0x121412c411f81c6 0x73c20589468367 0x12f468081911122 0xc540e08c8b0fc2))) (q (q (w 0x32044ad82d504ca 0xbac41388e301ee 0xe4078818d00c2 0x249c0d681b30572) (w 0xedc05c85670aa6 0x38e0718119023e 0x1a3c3f084c91405 0x38c47180f7055e)) (q (w 0x63407881ad0366 0x47c49383b70ace 0x2e62a980390172 0x312c415830d0d2d) (w 0x19742b686030b42 0x38e1578637141a 0x2ad427b8dd70409 0x38c436883909ba)))) (q (q (q (w 0x1d0405f40e3855e 0xddc1868da501a6 0x3b4071883b01e2 0x2e400581810aa6) (w 0x2fe15783b91a6e 0x1a3c15785810cbd 0x34c2648d2881a7 0xcec304877f0ada)) (q (w 0x6042a980bf0d1e 0x173a05fc2af097a 0x6042a980bf0b0e 0x349c2e08688817f) (w 0x20ec2648ddb06d2 0x34e25e8839141a 0x38b42e084e918f9 0x47e31080e38992))) (q (q (w 0x2cdc4d984951b89 0x13240708e2d0f3a 0x47c406886f0d5e 0x34042eb8a0d1a06) (w 0x2a741d740e1897a 0xacc45c84c91366 0x12f426e84f7040a 0x47c07188a4823f)) (q (w 0x188429a80e110da 0x1a042e08c1881c3 0x1ef41ba868f0992 0x34c07087bb141a) (w 0x1484310856d0b16 0x36946cc8cfd124e 0x6042a983b901da 0x2fc25e80b90016)))))) (q (q (q (q (q (w 0x2e7c1bb829881a7 0x180c2ff861b0c52 0x81c27b40e18a32 0x283443684dd1592) (w 0xf4c22880e10ada 0xfd4007860501da 0x154c1dc81b9006e 0x3c425e80bf0302)) (q (w 0x6e44c6800b01a6 0x2462070c0bf01a6 0x3842648013089e 0x3c01b83f504a6) (w 0x154c1dc80ed0372 0x38605f80d30302 0xc1c02e80ef075d 0x1a3c48983f506da))) (q (q (w 0x1464304861b0c52 0x92462a82510a72 0x8a40f5858b18ea 0x6042a983b901c2) (w 0x134405f80d30c0a 0x38638189b080bb 0x3c445d84dd0c6e 0x54c34784330272)) (q (w 0x35143f98d270662 0x18441c84cf0992 0x174413882b0622 0x2fc069818d0c0a) (w 0x12f405c800b01da 0x296441c405d8922 0x20cc41d806109ba 0x12f405c800b1056)))) (q (q (q (w 0x2fe02e815d00ba 0xdea069c05d02b9 0x154c05e80ed1a7e 0x376a071c68f0772) (w 0x2e406980e3099e 0x24b202ec0bf00ba 0x20ec0ff8c4b0a56 0x20c41fa80b300e2)) (q (w 0x6b45d983d50fee 0x121c10f83ad031a 0xedc2f7861d08fa 0x42c61c87e1124e) (w 0x154c1dc80ed017a 0x18441c805d0302 0x2fe00580b91056 0x24b441d836903f5))) (q (q (w 0xdc1fa83c508a2 0x11f410f81b30b16 0x249c28c83b70c3a 0xee40768c390fc2) (w 0x20ac02e81810aa6 0x34e05f800b0172 0x24940b880bb1bb5 0x34dc1fa88c900ce)) (q (w 0x4dc014810f00e2 0x1e1c0ba8a750262 0x42408187711172 0x1e9c05f80d301ee) (w 0x6042a983b901da 0x5ca033c0b90016 0xeac5b884530246 0xe0447c878b07b2))))) (q (q (q (q (w 0x2dc422980ea8173 0xadc0358e2d0756 0x249c29086210c52 0x3b405c81b919f6) (w 0xe0431885530772 0x38b449340b980ce 0x246421484e70372 0x18c405c80b30aa6)) (q (w 0x2ce0c080ed00ce 0x139c25d814711d9 0x3a415240b98c8e 0xedc6cc81e701be) (w 0x1740c083b90166 0x2ba059c0670702 0xfd40098b710b82 0xd467d8d99124e))) (q (q (w 0x2e4059800f0082 0x6042a983b901da 0x19c1c0848b00ba 0x9243478608806b) (w 0x154c1dc858b0a42 0x17a01ac0350302 0x231400f405f80d6 0xe14038806b8ef2)) (q (w 0x3b408183ab07ea 0x6e400580f70302 0x1041dc85190b16 0x52a059c553124e) (w 0x6e405981df010e 0x249c28c80410b16 0x2ce03385530772 0x40c3b5836d00bd)))) (q (q (q (w 0x186c03381810aa6 0x2cc1dc80410c52 0x315406f81b88173 0x23042d08357021e) (w 0x2e426e86750cf2 0x6042a982d90c1e 0x63405980f700ce 0x2c01a80f10082)) (q (w 0x1061bb805e806b 0x18a430d8103075e 0xd4290858b0212 0x154c1dc80ed0166) (w 0x1be201ac0670302 0xcd41fe84011a22 0x283466384bf0982 0x21b443287fd0bbe))) (q (q (w 0x3c429a892d10ce 0xf145b8845118fa 0x2ecc007803707ea 0x15b42c3858b0866) (w 0x11f410f81b3035e 0x14641db861d0c46 0xd461c87e1124e 0x6042a983b901da)) (q (w 0x2e033805d0016 0x187424380410759 0x3b461c87e10bde 0x154c05e805d0302) (w 0x19c00582c50772 0x31ea005c00b0216 0x2362007c4f907ce 0x15b434540358b46))))))) (q (q (q (q (q (q (w 0xd3424788de806f 0x127202ec8b30083 0x136c2d283c71386 0x8e011845680bf) (w 0xd2033c4dd11b1 0xe2c1cc403589ba 0x4641ae40b38736 0x1dd423f8719093e)) (q (w 0x1e1433b40b99262 0x2f63098d9a8177 0x178205fc4cf16b5 0x16441e740d394a2) (w 0x38e02c8c5e81bf 0x168c1648b910469 0x298c12e823481d3 0x24cc02a88c281d7))) (q (q (w 0x40e3078c2681df 0x30f208fc24714e1 0xd6c05d412381de 0x16b4271843e8177) (w 0x289460b41398872 0x1a520a3c7b90efa 0x351a0a5c111022a 0x305a0a9c35b1416)) (q (w 0xe5a0b9c78d051e 0x132c3b2831106ea 0x175c34681f1119a 0xa2031c34f00c6) (w 0x17ec1744181842e 0x6b60d680288323 0xe643e80391059 0xa20d9c2130051)))) (q (q (q (w 0x70433241d19236 0x46429d853d078a 0x79e18a8b3883cb 0x2aaa0f4c4411339) (w 0xb40af41eb8aea 0x15e41208b0082bf 0x82622f83ce83f7 0xea2109c0611055)) (q (w 0x223429240ed81da 0x1e841d4416782ce 0x18440b38184842f 0x14443ef82470af2) (w 0x65c1aa88291026 0x42c2fd82e682cf 0x24030875f02ce 0x62459183b10eb2))) (q (q (w 0x1dac3bd875d0752 0x464473801e82cf 0x8443b88071011e 0x9ec1578559021a) (w 0x85c1d481871646 0x1dec3b581670052 0x1f643af40ed81da 0x4363af827b13e2)) (q (w 0x386a0b3c5590051 0x5407941858abe 0x3ce1d284ac802b 0x2cfa0c3c55f1261) (w 0xe8449b41898aba 0x87e1d08424842f 0x5ba114c0971301 0x98c075416f8036))))) (q (q (q (q (w 0x8b62d5854681d7 0x174209cc3c70271 0xa8c01442478c9e 0x69e0d380288493) (w 0xa20d2c1a50051 0xab40144251852e 0x966157802884a7 0xa2131c5550051)) (q (w 0x155c01442718a96 0xa5e2a7802884ff 0xa214cc5510051 0xc3c014429f861a) (w 0xa9615880288547 0xa2047c08f0051 0x20c01440898112 0x21e04380288107))) (q (q (w 0xa20d5c1ab0051 0x76401442ad8616 0x76e0ed802883b3 0xa20eec1dd0051) (w 0x78401441e383c6 0x6a60d4802883c3 0xa20d7c1af0051 0x77c014408d811a)) (q (w 0x83e107802883bf 0xa2106c20d0051 0x8440144215842a 0x6e60f881b88053) (w 0xcf20f8c1f10621 0x2c13d4211962e 0x147412a81b8855f 0x96410a42558a32)))) (q (q (q (w 0xade0f085408563 0xb760b3808f1641 0x2bfc3048b7d0eed 0x29ea177c27b0d1e) (w 0x98c28e43078b5e 0xc2e3c28a9e84c7 0xada186c00b0eb9 0xeac29d42b78c66)) (q (w 0xebc13d85bb0d4a 0xa7c17e430f8ec2 0x195c287431183c2 0xcde16c82db0c26) (w 0xc3e13d8297061d 0xcee12c829f0735 0xb6c3b8819706da 0x1dc219ec27b123a))) (q (q (w 0x1de41ab836d1902 0x17d428f43458ed6 0x96415582550372 0x7c03e806a8373) (w 0xcc41cc8a6104b2 0x1de41a2827b1356 0x244400f406b821a 0xe64530828104b2)) (q (w 0xd1413d833105a6 0xaae3bd806b0ef2 0x3204193885112b5 0xa7c3b883278232) (w 0x1d7432a82590736 0x18ec2b682450a3e 0x197432f818d0c1a 0x3ec07c82ab1a8a)))))) (q (q (q (q (q (w 0x1d641cf834500d6 0x1de41d780ed04f6 0x1ae3bd876b021a 0x190456a840f13a5) (w 0xbbc30084730b86 0x96434781670efe 0x65c2b6850b04f6 0x183407c83268557)) (q (w 0xa7c32d833d0ee2 0x177c56a839b0662 0x65c0ce82590556 0x9ec34783450336) (w 0x4341cf87590ef2 0xaae13d830d0ed6 0x1dc2177c3370219 0xe6c198829f128a))) (q (q (w 0x9ec347825915aa 0x26d430a893e861b 0x1134570432785aa 0x195c56a85130502) (w 0x3e418683270662 0xaac157875d05de 0x1a3c03584c1068a 0x1dac086877904f6)) (q (w 0x1984471406b8ef6 0x1bcc377871106ba 0x18546ef87168557 0x9dc2d9835d01f6) (w 0x12ac59382ab1416 0x1d8431b84dd115a 0xe7c3ac877900d6 0x1dec3b5810d19ca)))) (q (q (q (w 0x45c46085b28557 0xd74388840b0dde 0x2c9c31b80fb00da 0x6f2157c4dd115a) (w 0xabc47182ef84ee 0x22b45938ce50556 0x1dec035876109ba 0x1d6408687790ed6)) (q (w 0xfc40c042ab873e 0x331c2b681670c06 0x1dc414f83930662 0x98c3ae819d00da) (w 0xebc076827b04b2 0x22b41ab8c4b0b42 0x1dac035876109ba 0x6343bc877b021a))) (q (q (w 0x17cc2f880b284c7 0x1d7412a851f0372 0xaac0c68263032e 0x312c45685a106ae) (w 0x9ec035876109ba 0x1dec08683af01da 0x18bc187406b8ed6 0x24243bd40b38ec2)) (q (w 0xeaa0dcc7790ed6 0x1dc415682b70316 0xa5c03583af0372 0x2daa0c5c0b304f6) (w 0x5743b841b9842e 0x94155caa704c7 0x1dac3bc806b1542 0xf8410f82aa855b))))) (q (q (q (q (w 0x1c740dc82ad0d7e 0xe7c39786f10dbe 0x13fc588806b0eb2 0x1ddc09c863703f6) (w 0x1de43b5810d0316 0x12ac08c82c28373 0x185c2d7849f115a 0x6e423f8bed09c2)) (q (w 0x1ac3ac86371622 0x1de40c5877709fe 0x5720dcc76b021a 0x12dc3bd42ab80d6) (w 0x1dac15587710232 0x7ec3a642ad8ef2 0xb7400f877b02ea 0x1854160898b078a))) (q (q (w 0x9ec07687590c1e 0x4340c58777055a 0xabe3bc876b0232 0x236c1f3821f151d) (w 0xb7400f877b02ea 0x1d641cf83c5078e 0xab413d806b01da 0xabc17a81cd0ad2)) (q (w 0x1de40c587770232 0x10c200fc76b021a 0x128c22081fb125e 0x46400f89c507e6) (w 0xab40048759073e 0x1de40c587770372 0x1ac131876b021a 0x7e15587708013)))) (q (q (q (w 0x29746588d9d05ed 0x792076c1190392 0x1ddc2dd862f0a9a 0x241d7827b01da) (w 0x9ec34787790ed6 0x2dc21e80b881db 0x2c9c62589590e06 0x62e31b84dd1912)) (q (w 0x60c3bb8ae904f5 0x243b580ed0ec2 0x153438a41b98ef2 0x1ddc3bc876b04f6) (w 0x331c08f8ab283cb 0x7ee31b85790482 0x214c0c9871d1589 0x7ec61686f10af6))) (q (q (w 0x7945f689e909c6 0x60c0dc835b06b2 0x2400f80ed0ec2 0x4340358759073e) (w 0x2c3ae87790ed6 0x1b54100400984f6 0x7e1758827190a 0xa72035c1510f21)) (q (w 0x275444340ed8546 0x4cc01282d8821b 0xa7c158415181f6 0x2f240d383768373) (w 0x8320d3c29f0366 0xa8c1ca41e583c2 0x13b416488ea83f7 0x83631b84c109be)))))))) (q (q (q (q (q (q (q (w 0x98e0d783bd1afd 0xaae0f0829f1401 0x147a156c29f05fd 0x64201ec42f007a) (w 0x14a44ad41918216 0xabe30881191316 0x682158c0610f75 0x8c437b42b7805a)) (q (w 0xccc3f28d8d161a 0x15bc23d8b8d1562 0x2184184887b0c6e 0x21e40cb88751082) (w 0x13c02b81328463 0x149c29585b68583 0xf5c0f1853e8587 0x140c0d789a283c7))) (q (q (w 0xb2c0d342dd84e2 0x92412881bf0472 0xa640f082150366 0xbf40ec8238834f) (w 0xbf642b83790596 0x24ea186c197064d 0x9a61428b7304d2 0xc6018802f11c5)) (q (w 0x177c187c6ef128d 0x1792193c56f08f6 0x10ec24f433d8666 0x26141fe43458942) (w 0xd36650857519ca 0x1e7a1a8c2990a79 0x9c452943658c62 0x3e441f436983c2)))) (q (q (q (w 0x15ac4fc4379800e 0x276433b88cb13d2 0x12621bdc63709fe 0x77c0dc438589ba) (w 0x28e21c5c08702ce 0xe362cb81b50782 0x7400c80130011 0x16540d4851a8027)) (q (w 0x7611f86ba8033 0xe0a1cdc4a910ed 0x2b4406d809b0162 0x2c605a80128137) (w 0x12fc2608657131d 0x209c19481308707 0xcac009432985d6 0x98e13f8262873b))) (q (q (w 0x178a013c0270d7d 0x195c5b28cc312e6 0x339416a80fb066a 0xe7e15c88e3135e) (w 0xe860988dcd026d 0xc9c2ef8a7316c9 0xa521d2c2b90ade 0xdfc54b8629067e)) (q (w 0xdbc14f81e10556 0x234059433f8d1a 0x167c30140b3810e 0x2af414281fc86ff) (w 0x7d447143a99b5a 0xeb600e8abc8757 0xebe28185491295 0x41e0838a1f05cd))))) (q (q (q (q (w 0x1c8203fc19500fd 0x8c6e0860f09de 0x5fc59282f500f6 0x7242b48c9d1a12) (w 0x20d2011c119096e 0x117c2318a511922 0xbd415f830e85cf 0x321455343b185ee)) (q (w 0xe0441c43b780f6 0xf062a186f2877b 0x20e041808904f5 0x6c00880170011) (w 0x9fc0d781808023 0x12e427d4017811a 0x606526895a8037 0x62610e81890bbd))) (q (q (w 0x9ee4718dd31239 0x2c65fb80b101b5 0x2fdc05884710025 0x1e1433d40b1854a) (w 0x79c1ee40db86b6 0xb5c6ea82d883cf 0xf1614385e6854b 0x3fa1e9c01113e1)) (q (w 0x444fa80970112 0x99c5c883428113 0x132400940ff86b6 0x355401d4343899e) (w 0xcd4379403b8022 0xf5e52683d58666 0x34405a868712d9 0x35fa068c01106ce)))) (q (q (q (w 0x23413141af835e 0x8e6008823884c7 0x25721b3c0111191 0x444ab43d98022) (w 0xf8600889d287bf 0x1f421f2c0111495 0x4429b43f18022 0x101e0088b9c8807)) (q (w 0xdda207c0110a2d 0x4434e43778022 0x109e0088d62884b 0x312214c0111aad) (w 0x4406e40c58022 0xa56008829481bb 0x9e2217c0110fe5 0x440aa42798022))) (q (q (w 0xbe600882f882ab 0x69a18ec0110639 0x4419f41a78022 0xbf600882fc867f) (w 0xe5a008c01106c9 0xd961ec824906ce 0x3ae0e280eb0401 0xf3a20dc41b11d5)) (q (w 0x29440f54431822a 0x1e0a0f5c4d915d6 0x1304224443b948a 0x10f631b84dd097e) (w 0x10fe2d484e313d1 0x9444fe8017065d 0x140c57a8d7d06d6 0x5e31981e10532)))))) (q (q (q (q (q (w 0x210a197c1430471 0x19340de436b8e36 0x36c2220c4e1115a 0x4d2221c1190572) (w 0x2cc0d3404f809e 0x390c21640b3853e 0xaac16680b28893 0xe3412a40b38cda)) (q (w 0x106458042ab87be 0x9c429e438d883a 0xa52138c50303c2 0x2745b241a98352) (w 0xf7e1f08392852b 0xf82226c1751aa5 0xa8623c814f0542 0x240ec808d0371))) (q (q (w 0x59c1b689b307be 0x6e61c5829f04b2 0x10221c5c1e111fd 0x113e5c4894f016e) (w 0xf641b2825107c1 0x1146124823887b3 0x28a229c68f085d 0xf72051c5930b2a)) (q (w 0x1f7450b4457803a 0xfe0ad82dd007e 0x2b543f5834304f1 0x10a6268842888b7) (w 0x4a22ec5c71be5 0xb9427b446f88de 0x240ef846485cb 0x12fc1a541df9366)))) (q (q (q (w 0x224041822888cb 0x12dc6e0408384a6 0xae408c895902a2 0x77a114c4dd0956) (w 0x20c0ef40898112 0x21c00440839366 0x19f411c4471811a 0x1abc08b869a88ef)) (q (w 0x328432c8d0307e6 0x174277834b0de6 0x12ac6e043f389ae 0x197a23ec4c109de) (w 0x582242ca4105a6 0x2c438416189ba 0x43c26a82c28913 0x122e00587b08587))) (q (q (w 0x184c27e8ddd05a9 0x35e06b83888923 0x1b9411081d514d5 0x44438386990672) (w 0xbac41383bf0296 0x1f9c0c0414b8486 0x60617588270de6 0x3fe15c878501fd)) (q (w 0x130425f8c770e5d 0xccc5c6856f0dee 0x293436544a18c6e 0xc8c26c88c3027a) (w 0x209c31f80b706b2 0x3e44a2802d05d6 0xbb2252c2b905ae 0xb407c8b65048a))))) (q (q (q (q (w 0x209c15c894505ae 0x8fc6ff424585d6 0x7ae0f58a06847f 0x140430b8b6f0905) (w 0x19d2176c1a10db6 0x143a241c5a909be 0x12942e644ad8ae6 0xa1466a8d708963)) (q (w 0x20e14f80828967 0xc0444844b58f26 0x18e03080628603 0x134a25ccb9710d9) (w 0xd2c61386f3061e 0x163416d44bb8572 0xcf41e0401d803a 0x6ec1da82da8783))) (q (q (w 0x14b4071852e876b 0xb5c30982bb098f 0x8fc1da44c983ce 0x132e0f38842876b) (w 0x1a6a1dac5a30769 0x114213ac6e704ea 0xbfc1c982cb04a2 0x6f217fc29f06da)) (q (w 0xcf445e82771516 0x110408b831888a3 0x134e31b832d113e 0x28d2127c24f05ad) (w 0x7a60de88ad03d2 0x20e2273c3e50ef9 0x13ae18080d70716 0x3ec07c84f305d9)))) (q (q (q (w 0x18dc48e8945123e 0x22c2276ca0b0572 0x142e39a8bc707f6 0x331a288cc3f0ca1) (w 0x16d228bc3350af6 0x80228dc76f161e 0x147631b8a631a46 0x147e13b833d03d1)) (q (w 0xdb414f825b07bd 0x157c62588748a43 0x177c4f9834a8a4b 0x2af43f382f08a4f) (w 0x10962128ad485e3 0x2ee2229c1f108a5 0x14a6539890d0e72 0x129229bc3d310d9))) (q (q (w 0xae466945398666 0x12fc28881888a77 0xaec67285df0696 0x84e10988388313) (w 0x46447183bf1239 0x93412743bf8572 0xd4c125424d866a 0x25cc187424b8392)) (q (w 0x238a288cc95193a 0x24ea121c91d0486 0x14f631b8a631a46 0xade4a282b71239) (w 0x294448681bd07ba 0x2bac5f382910bd2 0x1bf437c86f70b0a 0x14fe37986dd0dde))))))) (q (q (q (q (q (q (w 0x19ec2f087cb1709 0x9c4431454180ca 0x1684138c82b0c66 0x6f443285410a87) (w 0xfdc23183dd056e 0x1be437986dd0a7e 0x1c3c3988bb88a7f 0x3bc0ea86e50dd6)) (q (w 0x129426c8a731266 0x16a0eac0b706b2 0x13dc2a0c12f0252 0x2bac0e983cd0736) (w 0x1c942808a510152 0x119c23186b70dc6 0xbb436d86df0dc2 0x108c01680f90342))) (q (q (w 0x120c15d82d505ae 0x150c43242ed8c7e 0x14fc0ea82ed03ce 0x118c3ea41d590c2) (w 0x3fc31e84df0bc6 0x16ac05d80db151a 0x641b3847681b7 0x20e441782990a06)) (q (w 0x641b488628033 0x174c4eb845508b2 0x175c06d886504e2 0x1d4c0ea825b0cda) (w 0xa94077814a8033 0xae4471891d137a 0x3fe091893281b7 0x17a2091ccd11995)))) (q (q (q (w 0x12ba0a5cb6f1552 0x1764279850d0c22 0x48c1fc83b30296 0x19cc3378be70522) (w 0x1bf437c87230b52 0x2bac52b414b8dde 0x52c22687bf00ca 0x4ec4ad804d026a)) (q (w 0xf743678a4d128a 0x1be437b86f30302 0x3ec07c80ff06b2 0x2e1206dc2b901b6) (w 0x48c28682910832 0x1bf437c88eb19a2 0xd7448640ff8dde 0xb5c30980ff0297))) (q (q (w 0x3fe37783dd0e22 0x12c04084670035 0x7564de8131026e 0x1c07280810265) (w 0x141c003c6170e6e 0x5d427882910bd2 0x1c1435586fb03aa 0xb644de87330de2)) (q (w 0x20ac14f81e481cb 0x1a038c13700e2 0x1ab404984210a12 0x1bf438086ff0d66) (w 0x1c40ba84ef0522 0x118c2b885e90502 0x33d40c6890d01ca 0xb5c16c82a510ca))))) (q (q (q (q (w 0x3fc15d863f137a 0x1e2d4801901b6 0x113420f8051018d 0xa440ba8b8500e6) (w 0x1be44758a510246 0x1c440a586ef0dfa 0x1c637b86ef0d42 0x4f428982d30645)) (q (w 0x85c00d86cd0bb2 0x83a039c2bb0e0a 0x20ac14f81e10532 0x17a45868281031a) (w 0x1cc231857109f6 0xf34054805a80e7 0x1a6c35c809383a6 0x1ccc37a86e70e52))) (q (q (w 0x1b8c39280928153 0x1bec20580938d6e 0x15c42f482910dfa 0x5d427880a9018f) (w 0x19e4039812f0252 0x3e403888650c7e 0x36c2d4800701f6 0x118c06340738032)) (q (w 0xb9409781290152 0x3e4039867317ce 0x36c2d4800701f6 0x18cc1a840738032) (w 0xe6c27e882b03c2 0x2b84049871c8153 0x1764308850d0766 0x13d4257812f0252)))) (q (q (q (w 0x2f9c18f80a909ee 0x1cc1fc84d9121a 0x1c415d863f10ca 0x16a400380fb01f2) (w 0x1e00c80db0b42 0x183c15d848301fd 0x141c2f1407385ae 0x1c0430b8b850522)) (q (w 0x136457580f31506 0xaec31f82d50cea 0x3e407d87bf00e2 0x192038c1e700e6) (w 0x5642418be70642 0x1c03884df08be 0x4da003c01901b6 0xb52025c1310096))) (q (q (w 0x1c43040659552 0x1c623383c4800f 0xb5a039c0030241 0x1cbc307870b0672) (w 0x8840ac8d71121a 0x19d4278844a8127 0x2a64de860f0c26 0x1aac09b804b0101)) (q (w 0x2942063cb0f09e2 0x183c31e82d70e1a 0x179c05480c70cea 0x1efc110809304be) (w 0x9ba054c5ab00e2 0x9ba028c05500a2 0x14409a804d0092 0x16a024c01b0e8e)))))) (q (q (q (q (q (w 0x13c45c885e704c2 0xf34024812f0252 0x14343b388df0e52 0x182c39783fd0e66) (w 0x35c4486867b043e 0x1262d587bf02b2 0x194338854105c9 0x1cd405e8339079a)) (q (w 0x87c38588df0e52 0x3e439783fd0e66 0x178c2f3845f14aa 0x124132826b04be) (w 0x16ac11087bf0152 0x15c420985e08093 0x1c024875280a3 0xcfc43740078032))) (q (q (w 0x12625c886e8033 0x15609b827318b5 0x22003c0070091 0xa202dc2dd1206) (w 0x8cc4154065811e 0x1c29b80048153 0x2c604780b0800f 0x16a003c867000d)) (q (w 0x1a05ec50315ea 0x13ac3a540078a6a 0x19206dc3010532 0x1d2c0c6820504a6) (w 0x1c7c09a8443128a 0x256c0e08265187a 0x46464080fb01f2 0xa6457783470712)))) (q (q (q (w 0x1c030830101b6 0x17240d48cfa80cb 0xa7c0598a970a06 0x19410983bd03c2) (w 0xc0406d88a50532 0x1a1a003c00700c2 0x2c28180bd176a 0x171c07a40658532)) (q (w 0xddc15640bd976a 0x172c1d7801281cb 0x2401481e3037e 0x269c12881dd08e2) (w 0xd3c213814f007e 0x134414c823b07a6 0xfe0c68bd48053 0x3dc01440f3928a))) (q (q (w 0xa618080070486 0x5c1668471034d 0x2a414f80e50bae 0x19b4415863303c2) (w 0x20ac00c82b50476 0xc0400382b50052 0x66c25680048033 0x16c26a8887081e)) (q (w 0x1641a186110946 0x30f422e80471852 0x3ec07c895b0382 0x86415c83890232) (w 0x229431788590532 0xa6436830101b6 0x2cc00885c90471 0x84c0f08299053e))))) (q (q (q (q (w 0x21b406d88a50052 0x1c11d83010032 0x4623a846e800f 0x218c00cc18d19f5) (w 0x33a014c7f111c6 0x1f40ba828f08ce 0x10a41b88406819f 0x2440a180cf0f1a)) (q (w 0xf4c0ad8157000a 0xa407b834f09a2 0x218415a82eb03e2 0xa618082b5000e) (w 0x1e341a784d10891 0x33a06dc82b14ea 0x11243c6815b0122 0x3dc1a784d101cb))) (q (q (w 0x2a4430882b01b6 0x1c0148301056a 0x1abc71180668053 0xae42cc811912b2) (w 0x37206dc4dd0956 0x2a4470180110686 0x5ac00480970116 0x175c04bce431366)) (q (w 0x7b206eca750f36 0x24ec15d898904be 0x23fc44381c113ba 0x374450854d0016) (w 0x21b426e889914ea 0x2f9c04b879a81bb 0x1d5426240f58bae 0x237c44f84f71876)))) (q (q (q (w 0x7fc03a812b025e 0x23fc44381c1032e 0x3d4450854d0016 0x137406d821301ba) (w 0x21b442c8301000e 0xeac55340db8052 0x1d2a06ec11912b6 0x36e014886d01b6)) (q (w 0x28a40c68cfb110d 0xb9c22b40f5928a 0x3fc58c839681ff 0x70c07a8331062e) (w 0x1abc4ad84b706ae 0x166408c8c8103e2 0xc0400382eb0572 0x36c436889910b2))) (q (q (w 0x136c3e540f58052 0x2f9c5c28b830082 0x21643cd82051456 0x1c2eb802910da) (w 0x1e18085d7012e 0x1c450854d0189 0x229418080f50426 0x21b43a5802901b6)) (q (w 0x8fc0f340078052 0xaa42d18a79048a 0xa9429440298572 0x209c15c891d04f6) (w 0xb4c252404185d6 0x66c0ce80410a76 0x209c27f89c706e6 0x10615c82a905d6))))))))) (q (q (q (q (q (q (q (q (w 0x1322062c9690025 0xf3a06dc5a3076a 0x24c2c88a8b0582 0x36c074846308be) (w 0x12049c867076a 0x104431800b0052 0x2392020c04910ce 0xeec23382810fba)) (q (w 0x77c3c682070726 0x13441a7808906da 0x20f4054809301ee 0x1c020882b053e) (w 0x21ba020c0610092 0x1260308bc50496 0x25a40b481450025 0x49404280ad01a2))) (q (q (w 0xdb42eb842d064a 0x13441a781730113 0x21bc41580a90b46 0x1c03080630092) (w 0x3ac26540418082 0xed42d1800100f6 0x304c2d683ce8003 0x1b9437b872b098e)) (q (w 0x13451040498dde 0x12458f82c10266 0x10602083088093 0x18fc2b583b501c5) (w 0x243c0b18df70e92 0x17c28a8029139a 0x216400283c9006a 0x137425583851132)))) (q (q (q (w 0x11c40ec82148053 0xa7c1b689b307be 0x22641df883900c7 0x1b441c40938082) (w 0x59c049806301f6 0x104436802904b2 0x323c1524029800e 0x243c00083b5038a)) (q (w 0x22000c4dd0792 0x22e423c806d952a 0x445080938566 0x216444c8a750f36) (w 0x17c28a87488003 0x13742558385006a 0xd541f18af08153 0x22840058887032e))) (q (q (w 0x20e44d980010152 0xe1425580291952 0x226442c886d09ba 0x77a000c0070082) (w 0x443d4029853e 0x38545c240018082 0xadc2b88b010c4a 0x3e41b083ad043a)) (q (w 0x15ac02f8a5107fa 0x237c25b82af1902 0x1b7c20587110dfa 0xae408c81510d42) (w 0x1092054c0f90ad2 0x2a4450825902ce 0x87418a84230a0a 0x15ac205871106c2))))) (q (q (q (q (w 0x32041578569077e 0x21b444c88590572 0xe3400d40a9914a 0x1e6c1028467170a) (w 0x98c041805f110e 0xf64084868f1632 0x2a441c829f0052 0x21b4452889910b2)) (q (w 0x21ec02080070002 0x2a746d4401b8082 0x1a1c26783e50656 0xcc41ee80890626) (w 0x190444c88591086 0x31ec24e40a98bae 0x185403d852b0d36 0x80c0fe8463047e))) (q (q (w 0x744d782db05b2 0x2164054818f0376 0x1c6c65488391132 0x1b200eca750f36) (w 0x3292036c2b31172 0x43427e81fd0ada 0x169c51f82850bc6 0x1b4002801d038a)) (q (w 0x1e6c32089b30022 0x76654883914ea 0x5d414784670199 0x21404d406d80fa) (w 0xf94042ca950012 0x1b43cd809b8022 0x1ae437b80ab0626 0x226442c840b0d42)))) (q (q (q (w 0x2a62eb80f901f6 0x634443808b0bf9 0x27040e58009040a 0x17a2023c047091e) (w 0x294439984fb083a 0x80c097812b096e 0x17c054818f0516 0x3e434d88df1132)) (q (w 0xc32045c85901f6 0x221c00983310822 0x190400587eb08b6 0x9bc03880a68153) (w 0x22c0e285a7050a 0xd7c054800500be 0x11c20586b90e22 0x7407b86411366))) (q (q (w 0x22941de883910b2 0x21b4003801b1952 0x10443d80410002 0x27a42ec8a0c8003) (w 0x1cd45e384bf16de 0x68410d80030c2e 0xf5411384a10dba 0x238c15c8277067a)) (q (w 0x1e31b80bb123a 0xf04526804d12b5 0x24741ea833d0302 0x26f428584048037) (w 0x1c3b6801b0006 0xcf41ea86ef044e 0x2ec48e82b904ee 0x429a88670c6e)))))) (q (q (q (q (q (w 0x20ac14f83d88007 0x6e12c8062800f 0x193c003882b0d26 0xc43282990cda) (w 0x83450640038002 0x28d4456890d045a 0x4c43628072803b 0x13c458780c70096)) (q (w 0xb2420a89e900e2 0x18dc00e81bd0b56 0x1064338277067a 0xe641988ab109d9) (w 0x19b432785d70d26 0xd5c226878d04a6 0x256c026813501de 0xa840584047822a))) (q (q (w 0x11c002878d011e 0x219c0c08115089a 0x18dc05d85391416 0x400180f701f6) (w 0x1e34980068007 0x1c14c801b1055 0x4327800310ca 0xcf417740038cda)) (q (w 0x2ac45e98ce4800f 0x134c10881bd0e66 0x1c0c5db832d0906 0x22b400380fb0c6e) (w 0x11e2928b2709ba 0x13744418b1d11e5 0x61c23280b880c7 0x1c0c003804700c6)))) (q (q (q (w 0x13745938c4b115a 0xc5db852501ae 0x34a001c0010c6e 0x26f453f87850d46) (w 0x219c29a8bd50ade 0x415c88650532 0xbc406188e3031a 0x90c0d881150222)) (q (w 0xae4433833d123a 0x602023c0030002 0xfa039c30f01de 0xccc672863b13da) (w 0xcd423d80f2807f 0x119c14380ca8117 0x56c3c6809102ea 0x96c13383e1017e))) (q (q (w 0x219c01f808b00e6 0xdd405e80130686 0x190443282990572 0x3dc07d80c310de) (w 0xfe0018001008e 0x21bc023c0650165 0xc432803f1056 0x13bc56084ba807f)) (q (w 0x30f438f8b2f026a 0x3ec07c895b04ca 0xe245d18c810232 0x113446f40658572) (w 0x5d44598ca30742 0xf643478005096a 0x224c014829f0042 0x19444588491062))))) (q (q (q (q (w 0x23c0088bf48117 0xe84459409184a6 0x14048878702ea 0x190405e801307e2) (w 0xa64413883b06ea 0x3c414f81b2814f 0x7844d98471008e 0x29e14c80a70153)) (q (w 0x22cc651844d0d45 0x244002878702ea 0xd8c05e801307e2 0xa64413883b0c82) (w 0x29c07d80f90152 0x11c44e40a78532 0x22c03280a71066 0xe0008003007e))) (q (q (w 0xfe05e86410025 0x26f44e380810781 0xaa4175882709fe 0x1e42032ca0b0572) (w 0x2c045c06b0126 0x5d40028065014f 0x1bdc353832903d6 0x14ec34f86f30df2)) (q (w 0xae415482eb104e 0x19643385391416 0x1545b2878500e1 0xbac41382b904e6) (w 0x2441ce40558486 0x190402a81750f1a 0x30c433886f06ea 0x6c408781150222)))) (q (q (q (w 0xae448e8243067a 0x2f8a02ac06510ce 0x178c431856d04fe 0x1e144b984fd09fe) (w 0x271c35140a98616 0x16cc2c6860b14a2 0x2ae17588270572 0x218c2b6827f17ad)) (q (w 0x2ac29d83a50bbe 0x130425f839f031a 0xbac41380a90976 0x30c07c80fb10ce) (w 0x10202ac06500aa 0x122020c05517e6 0x219c41784ff060e 0x140b3800b0036))) (q (q (w 0x15413b833d0082 0x10600080030c6e 0x2a2c2788057009d 0x68467281bd01d2) (w 0x2c3c2b786df0d36 0x2fcc20a84a715d6 0x168c45e89cd065a 0x15e424240498c6e)) (q (w 0x1be4200890d07fa 0x13fc18384c7037a 0x13e31b8ce7105e 0x13c1a584c10311) (w 0x6e4413882f0a2e 0x3e402480050016 0x154433804101f6 0x4001863719ce))))))) (q (q (q (q (q (q (w 0x12fc42384e48083 0xf9c5c28be710c6 0x1e34084826302ea 0x30c347808303be) (w 0x20f432783d910de 0x219c020882b053e 0x106001800100aa 0xff41ea84bf123d)) (q (w 0x1c07d88df0d36 0x12ac45687030452 0x339c2928b2709ba 0x12631b8385176e) (w 0x2741b0869b0e25 0x236a027c563044a 0x136c27784c1082e 0x2e8c02783490976))) (q (q (w 0x54425b82af1902 0x256c0e681cf0572 0x3532027c0490232 0x126c29784f704ba) (w 0x184c37c8c130b4e 0x9416d82d9066a 0x4dc02586ed1946 0x12e19e88b30262)) (q (w 0x4ea02ac4c112bd 0x11fc31c84af0956 0x3284665405789ae 0x1bec148805500ae) (w 0x1be437b869f0d9e 0x2e4463382d680cb 0x169c19e84f30706 0x4cc0738c5a8153)))) (q (q (q (w 0x14bc24d861302a2 0x13c43318b910a66 0x2ae2d38dd902ea 0x94c04780910189) (w 0xa441d87870c82 0x12ac047c69b0042 0x1ccc366813f0156 0x37640ba805f0e0a)) (q (w 0x23c36540ab8b4e 0x2ac26b80570956 0x2a42d38dd90092 0x17c19e817500ca) (w 0x1782047c04f0096 0x169c047857508c6 0x5d419e805f00ca 0xc020804f0096))) (q (q (w 0x15dc127404b8002 0x12e000804b066a 0x4d41e586111b4d 0x22cc65188df109e) (w 0x128a047c0f901f6 0x2ae25b84ef08fa 0x271446f82371b81 0x12dc07c80fb1bb2)) (q (w 0x197a056c08f0252 0x169c0328ca1066a 0x12dc055834b015a 0x3ec04781750252) (w 0x10402f80010096 0xe04161404b8006 0x2f7c5dd852d0a62 0xe8c41383a710ba))))) (q (q (q (q (w 0xc02080490096 0x10d427c404b8002 0x184c609406589b6 0x9427c82d90936) (w 0xe84651873b08d6 0x12fc02a86f10dda 0x4c408b81370982 0x340c16c408f80ca)) (q (w 0x9603b8025051a 0x94651890118b5 0x13ec26b849b1376 0x124032808f09ee) (w 0x44c08b8137067a 0x12012c04f0262 0x67419b4077814e 0x1de02a86a300ee))) (q (q (w 0x1b9429685b10ddd 0xf1c4538aed0c22 0x13bc24c84ab00ee 0x940ba833d009e) (w 0x6740134077849a 0xaf41c780e6804f 0x4cc0138c5b0102 0xf2c26b849b092e)) (q (w 0x15c364873c804f 0x13d43f48adf08d6 0xcf402489bb004e 0x2d9c0f74027849a) (w 0x29c27f80270103 0x940ba800500ee 0x328c2264025849a 0x1592013c0fb11be)))) (q (q (q (w 0x9e1f3802700aa 0x328c3088da70269 0x1546e088df109e 0x3e407d84c1097e) (w 0x1fa4053407780ca 0x13dc27d84d715be 0x14032802700ee 0x15e46e04065804a)) (q (w 0x1405389bb090a 0x1de1a580f901f6 0x1da047c1031845 0x23c05384ff0102) (w 0x5d409484b70156 0x12401280fb00ca 0x6e44134025800a 0x40258005004a))) (q (q (w 0xcba012c0030082 0xe4c0ec8c870492 0xcc431882ff0052 0x22741b1829f097a) (w 0x945608aaf1066 0x10402780490c9e 0x2184001c0010006 0x69c0468d6e804b)) (q (w 0xdb414f8311002e 0x19b400bc873105a 0x20b2020c5d70712 0x11e439887d008e) (w 0x1482020c3890082 0xe2428f882d04b2 0xe240238041000a 0x12e38a80d48083)))))) (q (q (q (q (q (w 0x21cc42080170532 0xc012866d0bae 0x8ac36f40178002 0x251432d81a10aea) (w 0x12a4306832d0886 0x30f419384bb1852 0x320408c895b04ca 0x5c02382b91746)) (q (w 0x9402080f901f6 0x53a00bc0010006 0x21c400985791392 0x19b443980391bce) (w 0x256c61681c10822 0x282c1ac835b06fa 0xbac5d18c810232 0xe602080fb01ee))) (q (q (w 0x21cc41682970035 0x3240bc401b800a 0x1bfc36c80950526 0x130c3a887550d6a) (w 0x196c293841d086e 0x128c2d9844300e6 0x16409a84a90c1a 0x13402984bb1852)) (q (w 0xe44ad8265187a 0xae45d18c810232 0x3e400b80050036 0xc000804101f6) (w 0x54414a4017804a 0xabc6358a0b06b2 0xae45d18c810232 0x5446bc401b8c6e)))) (q (q (q (w 0x11442b5849b0c26 0xc6436e88df0df2 0x37642b7873307fa 0xcb433484a7082a) (w 0x22f428a85a3140e 0x6c09c86370bae 0x140dc882c8073 0x6e00d80390083)) (q (w 0xe612684431239 0xd8426183f70a4d 0x102c46f87110eaa 0x73425d839b0072) (w 0xabc0a8895b039e 0xae45d18c810232 0xec0a682f88073 0x27c17e81d905f6))) (q (q (w 0xcc40228d9705fe 0x15bc578824f031a 0xeec084826310e2 0xa7c0148083011a) (w 0x193c43e882d0c62 0xee00d85d70072 0x20b41b18d2d0675 0xe401d800510fa)) (q (w 0xe6c1f6403b8036 0x1114578848505a2 0x21c427f8bad0ade 0x2104416802904c6) (w 0x1042eb80f70c9e 0x5c00d80390076 0x21d40018001004a 0x237c0cf40038006))))) (q (q (q (q (w 0x127408b83d0802f 0xfec270847f113e 0x9633083d48037 0xe61e081f50d51) (w 0x29d44d980930f19 0xee00288611056 0x1d420a80df0a65 0x14742d5826510ca)) (q (w 0x743c681bd012e 0x21844158a750906 0x9344338637107a 0xee01d85d7067a) (w 0x339437b876903d1 0x218c0cb853d0a2e 0x140058867107a 0x10601d80f901f6))) (q (q (w 0xcb451882690941 0x6f400e40458c6e 0x12f40c68036803b 0xde1a58ce50bbe) (w 0x1d44f484151935 0xdc00e851d0b56 0x218402288630772 0x18dc1968867107a)) (q (w 0x3dc07d80f90082 0xf5c514403b8076 0x10615c86af070e 0x9625885390049) (w 0x104045887114ea 0x282c15386371756 0x238a020c00b0416 0xa9c31b8bab0072)))) (q (q (q (w 0xe615c86af1416 0x2eac01c802510c1 0x219c50582a70c6e 0x243420d403b8076) (w 0x6f4673835515e2 0x14f428b8ce503d2 0xa023c637032e 0xe201dc0010076)) (q (w 0x961538a0b004a 0x274350807b04e9 0x1be437988bd0446 0x1c6c19e80070dee) (w 0x2b7201cc637065a 0xb24271807d082a 0xe432684b30b56 0x18dc196833d0882))) (q (q (w 0x5e201cc0dd0fca 0x331c24782d312ce 0x1bcc65086d30d36 0x10fc31b832d0d3e) (w 0x5a026c0f901f6 0x13425985ab00ea 0xdec0f440178882 0x93429e87fb0af2)) (q (w 0x12428f404d867a 0x140268489164e 0x374126833d0882 0x72c34d404d8a4a) (w 0x145c67281e90de6 0x2c43881970a7a 0x3e407d852510f2 0x61c394801a80a7)))))))) (q (q (q (q (q (w 0x12403187030a36 0x18dc5938c4b09ba 0x21e402080528037 0x6e292804d0036) (w 0x21c41dc8037002d 0x18dc19685d70462 0x2f6429280f7087e 0x354339844e802f)) (q (w 0x3ec00b8c810232 0x6c19685250072 0x1eda00bc63717b2 0x12dc251834d0bb6) (w 0x12ac094812f0bbe 0x946448007003a 0x1745938c4b09ba 0x18dc1968525002e))) (q (q (w 0xec5ec801b087e 0x24a2003c0030002 0x121407d80178832 0x15bc3f28d4f07aa) (w 0x6e518819704d2 0xaf467d84cd10c9 0x6542ba84bf0c26 0x93c4d582d7031a)) (q (w 0x219c16d824d067a 0xf84072401d907a 0xc6a012c5490b92 0x8d429782470c26) (w 0x944328a451986 0x12f426084bf1872 0x21bc1dc883d10ce 0x10ec43240258bae)))) (q (q (q (w 0x18e42ba818d19f6 0x9432e865f1a8a 0x3e407d883d10ce 0xee400e80f7006e) (w 0x245c307832c804b 0x256c09582008073 0x20ac2e68409050a 0x3ec07c8037004a)) (q (w 0x20f4433801d01ee 0xca00ec3b90072 0x2d4274861f02aa 0x4404486870656) (w 0xd8c437878d0c82 0x277a012c5d71056 0x1cb43c287a50412 0x33ec35186f310ca))) (q (q (w 0x1abc0c68111149a 0xae447182cf0362 0x20f44338a75004a 0x111c01240338662) (w 0x3e416989670752 0xcc4199803301f6 0x219c00d8863003a 0x21840618039107a)) (q (w 0x7600380030002 0x9632a84c10619 0x123c141896b1679 0x5d44cd820303fe) (w 0x26cc049879d00fa 0x9419a84431076 0x33944d78bbf10fa 0x2c341864025832e))))) (q (q (q (q (w 0x5f2019c1970caa 0xd8c01dc31d0c92 0xcc419a844308a6 0xc00080250066) (w 0x96002801d000e 0x123c34d8461001d 0x5d44cd80f9004e 0x2114045807d14ea)) (q (w 0x14005802510e2 0x3e00e80030002 0xcc4217803b03e1 0x227444a83750d1e) (w 0x4327800f155e 0x2912007c0070006 0xb5c1bc80f7006e 0x33ec4398c8f038a))) (q (q (w 0x259c100818d032a 0x210401c807d051e 0x4404240258772 0x19241658dba804f) (w 0xdd44d9802707ca 0x6443940418c82 0x1044168ca9128a 0x662eb80250f1e)) (q (w 0x33ec0998e0f10e5 0x8040c6819505a6 0x1e3c03e828f12ce 0xccc221882d0082) (w 0x210443e88710032 0xe6200cc0390bae 0x1d04068892307c2 0x20ec4d984950bfa)))) (q (q (q (w 0x224c3ce804f06c6 0x222402e8cfb02ea 0x193c42e80f10d26 0x9600d80190bae) (w 0x351409484ef1181 0x197a024c2db05aa 0x4a405680ab0bb6 0x65401c828506d6)) (q (w 0xdaa026c05d0092 0x17401c89ab0152 0x14e5228200809f 0x9c1e1812701a1) (w 0x190402080690022 0x222031c06b0f22 0x12f412d879307c2 0xe44d5836b009e))) (q (w 0x14a032c05d02ea 0x1240ca8039009a 0x1043c9404d80ba 0x3e40978037009a) (w 0x5d42eb806501ee 0x1240c68cfb0772 0x5380ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8321933337),(1,3557097497),(2,1966192),(3,8523259929),(4,9798992004),(5,1974501),(6,8412152194057900466201),(7,7516626969),(8,14631444625),(9,14631420108),(10,72544109497576520995094580),(11,218259299803140),(12,20937876514619370559534892544608772121),(13,37783101304554909463814169),(14,5771796505),(15,16624648697280140457164808),(17,170159960956100156623223079657046567886873),(18,5152044038000525508059089288372249),(19,1080983769148702865),(20,12282003496),(24,37936842579973),(25,4612140929822535098409),(26,4685981958111478079510),(27,8449491572658188804149),(28,563012079385419817),(29,1148550408882847927),(30,8449626711987856711813),(31,1148545463832117438),(32,140203840168081),(33,17181941812),(34,2576175538829649057683819412758569),(35,21104030011616605001975088079587156009),(36,309514329482474437424846217241),(37,38552297428855556929869473601309564953),(38,93546427826571144242844277920157018106416664385044488),(39,1393950400152372483057443468573046231045185556),(40,508967237811191885),(41,23295236029393961080956785247490728406995341484057),(42,123315045764145496264917058),(43,698235964667900163703804739609),(45,1040457422769012776),(46,20771479608897131142536899933054959641),(47,508963389251969103),(48,2072663),(49,1148549861676449808),(51,572017632325853206),(54,4169401032363879833614),(55,4685972942113311342617),(56,508967237542338577),(63,131234037019068516830590083078),(67,9195020328),(70,9195003944),(72,119860525932584),(73,16174432401),(76,12416639028),(77,1080983769819791505),(81,9335119980312466137220),(87,1148548762098712766),(89,9408879934462400831528),(91,69825297080375),(95,112712559526033),(103,4169401032363879833612),(106,314474553079809161883411824695),(108,4501446956782230888501),(110,3209981195944777162772),(112,21104030036372685446302625030476374070),(118,138546787024936),(120,17047003262),(126,3468379712220525805572),(128,10000425012),(130,103365100068916),(131,990895284060987444),(133,1220660),(141,14647106643980540108804),(143,55529901105197),(156,572025879065714767),(163,8855085734206575550488),(164,124807724302429),(167,14698381460),(169,122106193817080500637327413),(170,122057670140046),(174,1499188),(175,166646381895917574),(176,38387195238940656766492694),(178,247725470450524196),(179,16175145000),(183,1148539960636350516),(187,8560329696077518274695),(189,76171182117838041390915780),(191,423386197419933721),(193,4685936913316292403225),(194,38085258954455229361668140),(195,277332120254960645426268094510),(197,21104030011616605038868587772683673625),(200,12349374516),(204,95043005558947129734690417950801303751046268369125382),(209,10773348927599370608644),(210,95118829191208),(213,90718635196456),(214,125905154768936),(215,5111761501465224958587809964269608),(216,38085074302354262623354902),(219,125905155432500),(220,16174735400),(232,1085468676407230504),(235,11601918239148144860724725025710832044857794871337),(237,96218475716648),(241,1071984270166253608),(248,101717039816745),(253,9445588753034395418664),(261,125351506649129),(265,12214829110),(267,3911115110478942609412),(275,1806001728584532012),(279,70126220505415531538866201),(284,12483674284),(286,16980090932),(288,68727664648261),(296,11879702568),(298,70126147164355527891656745),(299,4686035995257410584622),(300,16174686248),(308,4612194980714175127593),(314,8052369172366995886597801643147270),(316,132505916547220),(318,131957436235919),(319,15638241320),(324,21104029996758604189170456233704349749),(332,15638257704),(333,16980049972),(334,138550814146612),(337,12415565864),(341,42374233824928107588526312884099522601),(344,8322211864),(346,139103723774005),(354,12282388532),(355,12550823988),(367,101715899752500),(368,846777896962129972),(369,846777896961998900),(372,846777896022474804),(376,171519927268053961509573728690821390467078),(377,101708315557912),(384,15436054630),(385,846777896961876020),(386,140200014569524),(391,4649056922773817245740),(395,33539064520726),(405,1148531717184864401),(414,68723436593172),(416,102815344263220),(418,47834259382294),(425,7181492262),(434,140750106329128),(435,1564844),(447,623994626362158579514516832397),(453,70126220757639103253241896),(468,311995045965313446489771810852),(472,38085074275327716654104598),(475,3209981193195998093317),(490,14610384314609596538926),(493,16980410468),(500,3911173669917072728105),(501,252569087675446006927650267140),(503,19949194669693524028571654),(504,140203907670221),(505,766332336755203908679526040898670439923364960672009101330),(510,15053020595190753755202),(513,140203907670193),(516,2150098843603716459575852614696964),(518,26296424220595049344319492),(530,1148550411701747888),(536,98530627489892763070308375),(540,69827377635407),(542,172884213875445636570758292993493569060908),(543,572025879736803407),(545,311992929644143835590567493657),(546,563012082741321796),(557,140203907317908),(564,126457663250575),(568,9799016488),(573,563012082606710829),(577,572024230469443663),(581,16174055448),(582,139100503179316),(583,391835709717291015),(584,8560320682274683584565),(585,572010485164728400),(595,38388006967750141965844546),(597,51682885181459),(603,53332421566486),(627,102266459848720),(648,2555846084480418899152003349684232),(658,69827377848407),(674,563003285842878544),(692,56630687752199),(705,103366442246196),(716,391843407506776071),(717,495452587550908438),(719,138554371768461),(732,81370303348788),(740,9408884439714383716527),(751,68726724976693),(759,1044961022799028276),(765,1548340),(780,81922609283096),(800,2089179),(802,1031445272959819812),(809,62870858027520104705695886),(844,1769950938648330244),(845,1787965337157812228),(848,1823994134176776196),(849,1842008532686258180),(855,238718270792998917),(856,8855464044819665879064),(862,4612194981816908029997),(867,70126220505419381507285014),(872,3350811),(880,3350821),(887,1769972931565568044),(892,1842030525603495980),(897,563017030140936269),(909,391835709247488007),(916,3252551),(927,508929300431577105),(930,138554573168781),(933,8322285655),(935,172884213875445636268416117091897860112430),(953,125908846542995),(956,80273342496792),(962,61026586763311),(972,170159960956072910758540519196124294455300),(1003,508966138030661649),(1006,138003474841748),(1008,125908847050900),(1016,454893802491289620),(1021,486444288650321940),(1043,1491011),(1076,563012081197621296),(1089,69827377619015),(1094,572025877991931983),(1103,69825095983126),(1110,69827377741886),(1111,8560329696077518348423),(1118,572025879736934462),(1133,391843406298685460),(1137,30240126828564),(1140,1153060608666992819),(1141,262470492037476332793191841836),(1145,572010484829118496),(1150,463918594066161671),(1153,15369732243),(1156,70126220505421030774726681),(1166,32989040254996),(1171,127558718603428),(1180,76171182117838041390874820),(1185,563012082606932016),(1186,32989040255012),(1188,563012082606768164),(1191,51682885427219),(1196,4685909891719534927897),(1197,30240126844950),(1201,436871705521209361),(1203,508929300297359377),(1211,563009333827764284),(1212,9408947493954839863391),(1219,1040360653732487192),(1230,33854018585804027250196524),(1235,14765490323),(1239,29139474259987),(1247,2213857015963320467462),(1265,38387195238940656766623769),(1268,69827377872990),(1270,563017031214735420),(1271,47833453633555),(1281,633898146455017629238124593176),(1285,572025875844210733),(1286,69827377856604),(1298,1080943078694789144),(1303,21103563479053892540940681052321808409),(1304,4612194980714644938793),(1311,508963389318750249),(1314,2150190453584585897409895756611588),(1316,9076870067985374904361),(1320,123314603042287727034376258),(1324,4686036002956072681524),(1330,7584178224),(1338,436871705521192977),(1342,563012082607079492),(1343,68726725288027),(1362,7584178256),(1363,391843405828882440),(1366,138553766846531),(1368,572025879736918076),(1369,3910984495093021786156),(1375,563003834994483255),(1376,8389484636),(1389,486444287844851717),(1391,277330608654923736974124138512),(1394,2435204416456364179460),(1406,2804215865172004241414),(1416,572025878931587117),(1426,47832447107091),(1427,572025878663061551),(1431,423386197420032007),(1438,262474118076966323544475885574),(1462,563012082607030308),(1465,563012083211083824),(1471,120960037584979),(1473,508966138030718993),(1475,120960977502356),(1501,5839020054),(1516,8523538499),(1519,6308945987),(1540,2324537473808440926213),(1548,119860593524760),(1549,423386197889835030),(1560,454917442997755909),(1572,4686036006804967399511),(1573,572025879535558743),(1591,3579060193706555678737),(1595,572024230469533775),(1604,572025878663061566),(1610,463904850171043881),(1614,463901001410486280),(1616,309519165997544756919495245870),(1633,279808000370424893023302664236),(1634,4612194981816908029993),(1650,68723436593188),(1652,16980590828),(1660,14610330271413866733609),(1661,15504023716),(1671,9445881521099398504638),(1678,98530332310453589293457414),(1687,391858251249393671),(1703,563012082606833700),(1734,572024230469533743),(1736,508963389318815791),(1738,62129655373872),(1757,137451705688242),(1804,2150187984958800258231751212867623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2741017 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x13e06e804f1061 0x134418840912b5 0x3e4094812f006e 0x33ec029804f01ee) (w 0x6340ca80630772 0x175c02e81750092 0x6c00c80250072 0xc00e8007001e)) (q (w 0x29403640498002 0x1354087878902e2 0x2f7c5dd836f0082 0x175c024804d904e) (w 0x3c012801b0032 0x40018007003a 0x196402b8ca08093 0x1be411380550d9a))) (q (q (w 0xe43078613147e 0x33e4100404f80be 0x4cc089869b148a 0x294443440538e36) (w 0x1204073405787fa 0x15c36886a3027e 0x14c0fc812d096e 0x17c02786af05b2)) (q (w 0x128c26d83f2809f 0xa145228b3d00b2 0x4a4097820303fe 0x14e07d80f905a6) (w 0x166101827519f1 0x16403d812d07d5 0x1c6c4d782d90c2a 0x1e4c020883080b3)))) (q (q (q (w 0x175c02c818d19f6 0xe438d804f02ea 0x5d4031805300ba 0xccc01285d700ba) (w 0x6402480390886 0x74003800f0036 0x9402680010006 0x1c00d85d70032)) (q (w 0x4001800f003a 0x1e5432080268033 0x12f423382811206 0x22745528a650416) (w 0x400c88751582 0xc00785d7000e 0x1eba001c7ad0003 0xcc44d340078002))) (q (q (w 0x124c00489bf097a 0x267435084390042 0x282c59780b702a6 0xe2c3d382b9129e) (w 0x312c33c85a103c6 0x18dc00384dd164e 0x59c2eb87b50f52 0xc15a87bb0a46)) (q (w 0x191c501400f8002 0x9641ba83f11a1e 0x59c00787bd0d1e 0x364144400f8002) (w 0x18dc09c84ff0f4e 0x1374158848b0372 0x3c3d987b50f52 0x3e00180070002))))) (q (q (q (q (w 0x1ef400582590849 0x3e0008167001e 0x10ac02d808702ed 0xee428c893902f6) (w 0xa64327800f0a06 0xe2c05987bc8033 0x400c80030532 0x10fc144401b800e)) (q (w 0x43da87a909ba 0x1e14038877c803b 0xfc32082f10122 0xae414c87b90f6a) (w 0x1ef41ba800f0a46 0xd12010c001000e 0x130410b8d2f02be 0x197c358802f0c1a))) (q (q (w 0x1ed448e894513da 0x1ec43dc856f14fe 0x47401040258002 0xc15c87b50362) (w 0x1e9c00e80250002 0x11ec2ef8a7f0036 0x1ee400c87b10ade 0xc0038001001e)) (q (w 0x13d42d089788033 0x130423180510482 0x143c53f819d042e 0x1ed427f856f088a) (w 0x6e318800106da 0xa40468109035d 0x6c3d8827f0772 0x31243de805f0c9e)))) (q (q (q (w 0x1ee400380190f66 0x6e0008003001e 0xc41ea811b0361 0x1af422280251b22) (w 0x1ed43d4850509fe 0xae400087b91892 0x249c0a48798803b 0x3dc0c6802d1b22)) (q (w 0x1ed448e89450922 0x1ec41dc827f0572 0x1c00d87a7003a 0x1ee400180190f66) (w 0x11a2010c001001e 0x5ec49c83f507fe 0x9f40a080af08e2 0x9613f817102da))) (q (q (w 0xa6661807111d5 0x1df401484670a89 0x13a400984110122 0x6c4320810f004a) (w 0x31243de83750c9e 0xee401083350666 0x1e9c15c801d0f62 0x643d9805f0036)) (q (w 0xc00787b9000e 0xac400087a90f6a 0x11a007c0010006 0x3c00387b50f52) (w 0x6600080030562 0xdb400c803b0f79 0xcc19887b905d6 0x400182b1001e)))))) (q (q (q (q (q (w 0x1b1c60480fc8033 0xe5200dc4dd1912 0x1ef41ba868f0806 0x1fc43d9854d0036) (w 0x7c415c859907d2 0xcc19880190f4e 0x415887b90f6a 0x122c0078003000e)) (q (w 0x124a00cc0010f72 0x168402a8a490bba 0x2c9c62587b10df2 0x1ed43d48045087e) (w 0x261c6728039000e 0xc158800f0032 0x2b6c00b401b8002 0x9a45b683d50ff6))) (q (q (w 0x1ed4518856f1a9e 0x6400180010562 0x19146dd4017801e 0x6d421582ab0472) (w 0x172449c851904aa 0x152428183b919f6 0x6c3de80170f62 0x193c2eb8633130e)) (q (w 0xac41b6800f0032 0xda00dc0010006 0xee4158833d01ee 0x328200ec0010006) (w 0x119c5c185a70a8a 0x1ea4512877d028e 0x175c02040218bae 0x740108c490f7a)))) (q (q (q (w 0x1ecc02f8cc50f62 0x6400182b10036 0x6e000800f000e 0x954215803d02b5) (w 0x140c1dc89390a32 0x3dc19887b10a92 0x261c4718945002e 0x6c3d3864f0bae)) (q (w 0x64001800f0562 0x1c403f40178002 0x1444187878502ca 0x32543d88b25003a) (w 0x1ecc66281c91892 0x1e9c15c8599002e 0xc15880390036 0x1ed400780070032))) (q (q (w 0x2fc00940018002 0xa8c0c84003829e 0x1d2a007c1ad000f 0x60c18085491212) (w 0x3b414e80991072 0x5e00087bb10da 0xa2c38883b70d31 0x169c15f83b106c2)) (q (w 0x166c59282f505ee 0x226442c88fd0392 0xa7404c88390232 0x6600087bb01da) (w 0x1f8445784870011 0x24e44b3842b0f36 0xb7c0db851902f6 0x140c67d8549031a))))) (q (q (q (q (w 0xee400b80190602 0x3b400588a1053a 0x5e00087bb10da 0x9c31581070145) (w 0xe443f0815b19d2 0x10c4818b870fba 0xee4268829b0216 0x5c0058001047a)) (q (w 0x50c5c184e6802f 0xe640ab8ca10502 0x42c2fd84bd097e 0x1a4c05b835704ae) (w 0x13746448b270906 0x19b417588270c9e 0x6600087b90c6e 0xe00085fb0005))) (q (q (w 0x1eb400580190f5d 0x42f7401b802e 0x6b41798190803b 0x1b840d140258002) (w 0x7f410e805700f2 0xa3c0108545193a 0xbac41380c108ce 0x402f81c90f6a)) (q (w 0x5540b786528043 0x4427480b50656 0xdd408586410006 0x463be80038002) (w 0x1ef43d682eb0042 0x18643b987788043 0x10ac3eb877d115e 0x5ec28c89390ada)))) (q (q (q (w 0x1ecc2818549003a 0x122c1dc87b90042 0x1ebc012864f0a0a 0x6e00080170036) (w 0x1a007c001001d 0x5840c540078002 0x7608c82eb104e 0x3222010c00b0009)) (q (w 0x10fc26e8035145e 0xd1468e40258232 0x1a6c2408b2513de 0x46417588270e52) (w 0xbd43938430804f 0x15dc44186130dde 0xd6c25385330a5e 0x72445e85a306b2))) (q (q (w 0xbac413886710ca 0x1e32014c0170042 0x72439f886f0006 0x84175802910ca) (w 0x121c08087e08053 0x10ac3c688af002a 0x24e428c817b12ce 0xee467d8549031a)) (q (w 0x175c32780290a06 0x3c00b801b0042 0x149400e40158002 0x1bc3818e18803b) (w 0x19c4ac84dd0a4a 0x12a014c6370232 0xbac41385250a92 0x8421f802910e6))))))) (q (q (q (q (q (q (w 0x5c0c18119113e 0xb600d8015001e 0x169c011828b0761 0x209c0e4859b06a6) (w 0x1e4a011c11905d6 0x56a017c8930006 0x146449c87450856 0x5c32783b90a92)) (q (w 0x17ec000810b0a06 0xbac011802f0063 0x6c00a800f18de 0xb401085d7002e) (w 0x41f740238002 0x5e401386d6805b 0xb446d813300f6 0x7242b48b250e7e))) (q (q (w 0x9e08c82eb104e 0x21cc00085d70061 0x6c00a8023004e 0x1e9c00ac00f0042) (w 0x86000815c8037 0x54415401b8036 0x312401888308047 0x40058837002e)) (q (w 0x44c0158ae4802f 0x33c4b38a75091e 0xae000817512c6 0xb601580030f0d) (w 0x2c41b80171076 0x20b4011800f104e 0x2e01080150036 0xb8a007c00105c1)))) (q (q (q (w 0x404c40158002 0x6e00082e8802f 0xb12011c0010215 0x4163402f8002) (w 0xce000823c8063 0x17ea01ac0010919 0x400640378002 0xe60008302801b)) (q (w 0x2aca01dc0010b71 0x42c1403d8002 0x1060008304807f 0x95a021c00114b1) (w 0x414e40458002 0x1260008104808f 0xd02025c0010535 0x4151404d8002))) (q (q (w 0x14600081aa809f 0x3b2029c0010349 0x40fd40558002 0x6000801e80af) (w 0x5200fc5bf0471 0xe40044059806e 0xd9c1c94039807e 0x8e4128805b806e)) (q (w 0xdc02980150062 0x560278023000e 0x15a02ec04f03a1 0x15e01982590d22) (w 0x2600480510035 0x6e04381db00b9 0x14c349825900b5 0xdc027800706ca))))) (q (q (q (q (w 0x2601f800880a3 0x193c01fc66d00a1 0x16e027804a80a3 0x3a02cc02300b1) (w 0xd9c029858f11d2 0xcc027869100ae 0x28400f8602801f 0x5142cf801308e6)) (q (w 0x9e40ab815b0286 0x4e005854d006e 0x1eb4430800d007d 0x34027804b0016) (w 0x7e00587ad10c2 0x14c018801b0471 0x1c01b80590012 0x30c2003c04f0046))) (q (q (w 0x29d435184ff15fa 0x2b7c1fe818700fa 0x12ac24784f911e6 0x3c02a400989ba) (w 0x1840c18890801f 0x1534363401b8562 0xac426e81190036 0x6c01082128037)) (q (w 0x3e00f8005001e 0x1200dc0210f4d 0x209c0eb4007800e 0x3062018c26d05d6) (w 0xc4219888d16fe 0x1c0c0a784bd097e 0x9b401b8023008a 0x1ec43da88ad13d2)))) (q (q (q (w 0x3c31b801f09ba 0x7c00e800b000e 0x24c3c3401d801e 0xdc00489a702ea) (w 0x2c0028021105e 0x1c0c02284bd097e 0x14946258b27115a 0x1c31b84dd17b2)) (q (w 0x7c007801d0036 0x2c010882e800f 0x2c1ed88868013 0x2ac453f80e0801f) (w 0x193c26e8aad18ee 0x6e005856f0c6e 0x66200ec05b00a9 0x120403389590906))) (q (q (w 0xd64306861108fe 0x306c24f81c704ca 0xbac413800f02fe 0x3e15884dd0232) (w 0x1a018c14f0135 0x3e00f801d001e 0x84c00b8061008d 0x1e9a007c01f001e)) (q (w 0x662eb80210032 0x7c003800f004a 0x12fc2d48028803b 0x1374440804301aa) (w 0x2c4f182eb104e 0x1844588843c804b 0x127c5068c770abe 0x15bc31b84dd13d2)))))) (q (q (q (q (q (w 0x746448359004a 0x641758119104e 0x6600f8007001e 0x7c00c801b0011) (w 0x7a003c00f000e 0x144004c0070e96 0x11b42de837e801f 0x12f413c801302b6)) (q (w 0x193c01b8023008a 0x8bc1ad800b0a9a 0x21cc00488790a9a 0x1c00f87af0306) (w 0x84416400f801e 0xf2007c007001e 0xc5c3a78241023e 0x21043d78119113e))) (q (q (w 0x36345588c7710ea 0x21c4007801f0ade 0x2c0048637000e 0x1e00380230076) (w 0x29f408f86130361 0x26003856f12ee 0x116a007c0070f79 0x14009c0370046)) (q (w 0x1240494019801e 0x34637879d006e 0x3c40058015000e 0x6600380191146) (w 0x6400380211075 0x14009800710fa 0x2c0068860800b 0x1f5c008400d802a)))) (q (q (q (w 0x1843dd856f0f5e 0x1ec4002800f0f5a 0x3e010800b002a 0x1e6c00380031149) (w 0x84c030874b18de 0x4600a800f001a 0xcc07880410071 0xbc00b8047006a)) (q (w 0xc2008c0070022 0x8c01b804d0092 0x3c443e802b0f3a 0x3400288270bae) (w 0x4e00a8007001e 0x175c438802b00c5 0x3c0068005104e 0x85a005c0150016))) (q (q (w 0x250c6ca83b708c6 0x5e00a80050ade 0x25241d48adb0819 0x71c0fb81f3154e) (w 0x5c14582850762 0x46425b856f0012 0x5e0038015000a 0x258c00b80030f29)) (q (w 0x5e00a800f0232 0x40c28481157d 0x240e181930a12 0x259c5538b731b2a) (w 0x46403e828f0e7e 0x5400380050ade 0x4001878e8003 0x3400b8875004e))))) (q (q (w 0x14009800b001e 0x20b2000c0150022 0x14000883b005a 0x54007800d104e) (w 0x21000e 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h64 h78 h79 h96 h100 h106 h108 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2264 100) 106) 108)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2741017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1890 101),Z2907⟩,⟨⟨(R Z164 u36 36),Z4142,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1182,(R u57 Z2080 57),Z3259⟩,⟨(R u78 Z491 78),Z1390,Z2511,Z3550⟩,⟨(R u21 (R u1 Z847 1) 21),(R u79 Z1598 79),Z2776,Z3899⟩⟩,⟨⟨⟨Z35,Z4046,Z35,Z35⟩,(R u21 Z1050 21),(R Z1931 u166 166),(R u121 Z2939 121)⟩,⟨⟨(R u78 Z293 78),Z4163,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1218,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨(R Z538 u15 15),(R u21 Z1462 21),(R Z2593 u122 122),Z3635⟩,⟨Z906,(R u37 (R u1 Z1666 1) 37),Z2806,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4085 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u37 Z1972 37),(R u121 Z3132 121)⟩,⟨Z353,(R u57 Z1251 57),Z2343,Z3420⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1532 78),Z2644,Z3692⟩,⟨Z936,Z1757,Z2840,Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4124 u107 107) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1132 21),Z2020,Z3198⟩,⟨(R u1 Z408 1),(R Z1336 u122 122),Z2394,Z3496⟩,⟨(R u79 Z763 79),(R (R Z1577 u15 15) u32 32),(R u37 (R u21 Z2719 21) 37),Z3774⟩,⟨Z971,(R u100 Z1851 100),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4030,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1029,(R u101 Z1896 101),Z2911⟩,⟨⟨Z179,Z4147,Z179,Z179⟩,Z1194,(R u108 (R u106 Z2144 106) 108),Z3263⟩,⟨(R u106 (R u78 Z503 78) 106),(R u96 Z1421 96),Z2551,Z3601⟩,⟨(R u85 (R u65 Z873 65) 85),(R u96 Z1641 96),Z2791,Z3904⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4052,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1060 85),(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨(R (R Z324 u5 5) u15 15),(R u96 Z1222 96),(R u37 Z2281 37),Z3352⟩,⟨Z566,(R u85 Z1482 85),Z2610,Z3645⟩,⟨Z922,(R u101 (R u65 Z1692 65) 101),Z2814,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4089,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R u121 Z3144 121)⟩,⟨(R Z376 u136 136),(R u121 Z1271 121),(R u106 (R u78 Z2362 78) 106),Z3443⟩,⟨(R u78 Z702 78),(R u96 Z1539 96),(R u100 Z2676 100),Z3703⟩,⟨Z945,Z1783,Z2850,Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4128 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),(R Z2033 u36 36),(R Z3209 u122 122)⟩,⟨(R u65 Z434 65),(R Z1340 u122 122),(R u79 Z2428 79),Z3503⟩,⟨(R (R u79 Z771 79) u80 80),(R u96 Z1583 96),(R u101 (R u85 Z2745 85) 101),Z3817⟩,⟨Z981,(R u108 (R u100 Z1855 100) 108),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4036,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,Z1905,(R u57 Z2926 57)⟩,⟨⟨Z247,Z4152,Z247,Z247⟩,(R Z1203 u32 32),(R u108 (R u106 Z2156 106) 108),(R u96 Z3305 96)⟩,⟨Z515,(R (R Z1444 u76 76) u124 124),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3608⟩,⟨Z895,(R u96 Z1650 96),Z2795,Z3910⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1065 85),Z1957,(R u121 Z3038 121)⟩,⟨Z333,Z1227,(R u101 Z2304 101),Z3372⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1500,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3663⟩,⟨Z926,Z1712,Z2825,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4093,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1107 85),(R u101 Z1996 101),Z3166⟩,⟨Z382,Z1296,(R u106 (R u78 Z2374 78) 106),Z3449⟩,⟨(R u78 Z715 78),(R u78 Z1543 78),(R u100 Z2683 100),Z3746⟩,⟨Z957,(R Z1788 u36 36),Z2855,(R Z3997 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4133 u112 112),Z141,Z141⟩,(R u85 Z1156 85),Z2047,Z3227⟩,⟨(R u65 Z446 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2444,Z3519⟩,⟨(R (R u79 Z775 79) u80 80),(R u96 (R u79 Z1587 79) 96),Z2765,Z3823⟩,⟨Z989,(R u108 (R u100 Z1862 100) 108),Z2896,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1044 21),(R u37 Z1910 37),(R u121 Z2935 121)⟩,⟨⟨(R u78 Z287 78),Z4158,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1214,Z2185,Z3319⟩,⟨Z522,(R u21 Z1455 21),(R Z2588 u122 122),Z3612⟩,⟨Z899,(R u96 (R Z1656 u80 80) 96),Z2799,Z3914⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R u57 Z3111 57)⟩,⟨(R u79 Z343 79),(R u57 Z1239 57),(R u101 Z2317 101),Z3384⟩,⟨Z618,(R (R Z1524 u14 14) u32 32),Z2639,Z3670⟩,⟨Z930,(R u106 (R u100 Z1752 100) 106),Z2832,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4099,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z403 u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2385,Z3475⟩,⟨(R (R u78 Z721 78) u80 80),Z1566,(R u100 Z2692 100),Z3756⟩,⟨Z967,(R Z1817 u107 107),Z2862,Z4001⟩⟩,⟨⟨⟨Z153,(R Z4137 u112 112),Z153,Z153⟩,(R u85 Z1168 85),(R u100 Z2056 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z462,Z1375,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3525⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1592,Z2770,Z3866⟩,⟨Z1001,(R u37 Z1875 37),Z2901,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4027,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1891 101),Z2908⟩,⟨⟨Z173,Z4143,Z173,Z173⟩,Z1188,(R Z2086 u42 42),Z3260⟩,⟨(R u106 (R u78 Z492 78) 106),Z1391,(R u121 Z2516 121),Z3551⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1599 79),Z2777,Z3900⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4048,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1053 21),(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨(R Z296 u69 69),Z4164,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1219 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u79 Z550 79),(R Z1470 u157 157),Z2594,Z3641⟩,⟨Z908,(R u37 (R u1 Z1672 1) 37),Z2811,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4086 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),(R u37 Z1974 37),(R u121 Z3137 121)⟩,⟨Z370,Z1256,(R (R Z2351 u14 14) u42 42),Z3424⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1536 78),Z2645,Z3694⟩,⟨Z941,(R u106 Z1758 106),Z2841,Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4125 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1133 21),Z2025,(R Z3205 u122 122)⟩,⟨(R u1 Z415 1),(R Z1337 u122 122),Z2399,Z3498⟩,⟨(R u79 Z764 79),(R (R Z1578 u15 15) u32 32),(R u37 (R u21 Z2720 21) 37),Z3810⟩,⟨Z972,(R u108 (R u100 Z1852 100) 108),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4032,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1030,(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨(R u100 Z180 100),Z4148,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1195,(R u108 (R u106 Z2147 106) 108),Z3292⟩,⟨(R u106 (R u78 Z504 78) 106),Z1422,Z2560,Z3603⟩,⟨(R u85 (R u65 Z875 65) 85),(R u96 Z1643 96),Z2792,Z3905⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4055 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1061 85),(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u96 Z1223 96),(R u37 Z2284 37),Z3353⟩,⟨Z567,(R u85 Z1490 85),Z2613,Z3649⟩,⟨Z923,(R u101 (R u65 Z1698 65) 101),Z2815,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4090,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R u101 Z1987 101),(R u121 Z3150 121)⟩,⟨(R Z377 u136 136),(R u121 Z1274 121),(R u78 Z2365 78),Z3445⟩,⟨(R u78 Z705 78),(R u96 (R u78 Z1540 78) 96),Z2677,Z3704⟩,⟨Z946,Z1785,Z2851,Z3989⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4129 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1143 21),(R Z2034 u36 36),(R Z3210 u122 122)⟩,⟨(R u65 Z437 65),Z1341,(R (R Z2429 u107 107) u112 112),Z3505⟩,⟨(R (R u79 Z772 79) u80 80),(R u96 Z1584 96),(R u101 (R u85 Z2746 85) 101),Z3818⟩,⟨Z982,(R u108 (R u100 Z1858 100) 108),Z2887,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1039,(R u37 Z1906 37),(R u57 Z2927 57)⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4153,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R Z1204 u32 32),(R u108 (R u106 Z2158 106) 108),(R (R Z3311 u112 112) u124 124)⟩,⟨Z516,Z1447,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3609⟩,⟨Z896,(R u96 (R Z1653 u80 80) 96),Z2796,Z3911⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4059,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),Z1958,(R u121 Z3040 121)⟩,⟨(R u79 Z334 79),(R u96 Z1228 96),(R u101 Z2310 101),Z3373⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1507,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3665⟩,⟨Z927,(R (R Z1734 u36 36) u42 42),Z2826,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4094,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1108 85),(R u101 Z1997 101),Z3167⟩,⟨(R Z400 u80 80),Z1305,(R u78 Z2375 78),Z3469⟩,⟨(R (R u78 Z718 78) u80 80),(R u78 Z1545 78),(R u100 Z2685 100),Z3747⟩,⟨Z958,(R u100 Z1797 100),Z2856,(R Z3998 u107 107)⟩⟩,⟨⟨⟨Z146,(R Z4134 u112 112),Z146,Z146⟩,(R u85 Z1157 85),(R u100 Z2049 100),Z3231⟩,⟨(R u65 Z447 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2450,Z3521⟩,⟨(R u79 Z776 79),(R u96 Z1588 96),Z2766,Z3824⟩,⟨Z990,(R u108 (R u100 Z1864 100) 108),Z2897,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4043,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1045 21),(R u37 Z1911 37),(R u121 Z2936 121)⟩,⟨⟨(R u78 Z288 78),Z4159,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1215,Z2188,Z3321⟩,⟨Z528,(R u21 Z1456 21),(R Z2589 u122 122),Z3613⟩,⟨Z901,(R u96 (R Z1657 u80 80) 96),Z2802,Z3916⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,(R u37 Z1969 37),(R u57 Z3112 57)⟩,⟨(R u79 Z344 79),(R u57 Z1242 57),Z2325,Z3412⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u96 Z1527 96),Z2641,Z3689⟩,⟨Z931,(R u106 (R u100 Z1753 100) 106),Z2837,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4100,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1129,Z2009,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z404 u80 80),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2387,Z3488⟩,⟨(R (R u78 Z723 78) u80 80),Z1571,Z2700,Z3765⟩,⟨Z968,(R u108 (R u100 Z1846 100) 108),Z2863,Z4002⟩⟩,⟨⟨⟨Z155,(R Z4139 u112 112),Z155,Z155⟩,(R u85 Z1170 85),(R Z2061 u112 112),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z473,Z1381,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3545⟩,⟨Z830,(R u79 Z1595 79),Z2771,Z3868⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1879 37),Z2902,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4028,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1017,(R u101 Z1892 101),Z2909⟩,⟨⟨(R u100 Z174 100),Z4144,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1189,(R u121 (R u106 Z2096 106) 121),Z3261⟩,⟨(R u106 Z495 106),Z1392,Z2541,Z3557⟩,⟨(R u85 (R u65 Z862 65) 85),(R u96 Z1634 96),Z2778,Z3901⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4049,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1057 21),(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨Z300,Z4167,Z300,Z300⟩,Z1220,Z2276,Z3328⟩,⟨(R u79 Z555 79),(R u85 Z1475 85),Z2606,Z3642⟩,⟨Z920,(R u37 (R u1 Z1677 1) 37),Z2812,(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z87,Z4087,Z87,Z87⟩,(R u21 Z1083 21),(R Z1983 u167 167),(R u121 Z3138 121)⟩,⟨Z373,(R u121 Z1265 121),(R (R Z2354 u14 14) u42 42),Z3425⟩,⟨(R u79 (R u78 Z648 78) 79),(R u96 Z1537 96),Z2646,Z3697⟩,⟨Z943,Z1765,Z2842,Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4126 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),Z2026,(R Z3206 u122 122)⟩,⟨(R u1 Z421 1),(R Z1338 u122 122),(R Z2408 u15 15),Z3500⟩,⟨(R u79 Z765 79),(R u96 Z1580 96),(R u101 (R u85 Z2736 85) 101),Z3811⟩,⟨Z979,(R u108 (R u100 Z1853 100) 108),(R (R Z2882 u52 52) u184 184),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4033,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1036,(R u101 Z1901 101),(R u57 Z2924 57)⟩,⟨⟨(R u100 Z183 100),Z4149,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1198,(R u106 Z2152 106),(R u96 Z3294 96)⟩,⟨(R u106 Z505 106),(R u96 Z1425 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3604⟩,⟨Z883,(R u96 Z1645 96),Z2793,(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4056 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),(R u101 Z1940 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u79 Z331 79),(R u96 Z1225 96),(R u37 Z2287 37),Z3357⟩,⟨Z570,(R u85 Z1493 85),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3651⟩,⟨Z924,(R u101 (R u65 Z1703 65) 101),Z2823,(R (R Z3930 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4091,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1105 85),(R u101 Z1988 101),Z3155⟩,⟨(R Z378 u136 136),(R u121 Z1277 121),(R u106 Z2372 106),Z3446⟩,⟨(R u78 Z706 78),(R u96 Z1541 96),(R u100 Z2679 100),Z3706⟩,⟨Z954,(R Z1786 u36 36),Z2852,Z3991⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4131 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),(R u100 Z2043 100),Z3211⟩,⟨(R u65 Z441 65),Z1352,Z2437,Z3506⟩,⟨(R (R u79 Z773 79) u80 80),(R u96 (R u79 Z1585 79) 96),Z2753,Z3820⟩,⟨Z983,(R u108 (R u100 Z1859 100) 108),Z2888,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4040 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1040,(R u37 Z1907 37),(R u57 Z2928 57)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4154,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R Z1206 u32 32),(R (R u106 Z2168 106) u122 122),Z3317⟩,⟨Z520,(R u21 Z1449 21),Z2580,Z3610⟩,⟨Z897,(R u96 Z1654 96),Z2797,Z3912⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R u37 Z1959 37),Z3105⟩,⟨(R u79 Z335 79),Z1231,(R u101 Z2311 101),Z3376⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1518,(R (R Z2620 u59 59) u179 179),Z3666⟩,⟨Z928,(R u106 (R u100 Z1749 100) 106),Z2829,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4095,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u101 Z1998 101),Z3168⟩,⟨(R Z401 u80 80),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2382,Z3470⟩,⟨(R (R u78 Z719 78) u80 80),(R u78 Z1546 78),Z2686,Z3749⟩,⟨Z959,(R u100 Z1798 100),Z2858,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z149,(R Z4135 u112 112),Z149,Z149⟩,(R u85 Z1159 85),(R u100 Z2050 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z455,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3522⟩,⟨Z795,(R u96 (R u79 Z1589 79) 96),Z2767,Z3825⟩,⟨Z992,(R u100 Z1867 100),Z2898,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1046 21),(R u37 Z1913 37),(R u121 Z2937 121)⟩,⟨⟨(R u78 Z290 78),Z4160,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u96 Z1216 96),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨Z532,(R u21 Z1458 21),(R Z2591 u122 122),Z3632⟩,⟨Z903,(R u96 (R Z1658 u80 80) 96),Z2803,Z3917⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4083 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),(R u37 Z1970 37),(R u57 Z3117 57)⟩,⟨(R u79 Z346 79),(R u57 Z1245 57),Z2329,Z3415⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 (R u78 Z1529 78) 96),Z2642,Z3690⟩,⟨Z932,(R u100 Z1754 100),Z2838,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4101,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),Z2011,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z405 u80 80),Z1322,Z2388,Z3491⟩,⟨(R u79 Z761 79),(R (R Z1574 u15 15) u32 32),(R u37 (R u21 Z2710 21) 37),Z3767⟩,⟨Z969,(R u100 Z1848 100),Z2869,Z4003⟩⟩,⟨⟨⟨Z158,(R Z4140 u112 112),Z158,Z158⟩,(R u85 Z1171 85),Z2064,Z3252⟩,⟨(R (R Z481 u14 14) u42 42),Z1388,Z2488,Z3546⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1596 79),Z2772,(R Z3895 u76 76)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),Z2903,(R Z4024 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4029,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1026,(R u101 Z1894 101),Z2910⟩,⟨⟨(R u100 Z177 100),Z4146,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1192,(R u121 (R u106 Z2100 106) 121),Z3262⟩,⟨(R u78 Z502 78),Z1393,Z2548,Z3598⟩,⟨(R u85 (R u65 Z868 65) 85),(R u96 Z1637 96),Z2790,Z3902⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4051,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R u121 Z2942 121)⟩,⟨(R (R Z322 u5 5) u15 15),Z1221,(R u37 Z2278 37),Z3351⟩,⟨(R (R Z562 u76 76) u107 107),(R u85 Z1478 85),Z2607,Z3644⟩,⟨Z921,(R u37 (R u1 Z1678 1) 37),Z2813,(R Z3924 u76 76)⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,(R u21 Z1085 21),(R u101 Z1985 101),(R u121 Z3143 121)⟩,⟨(R Z375 u136 136),(R u121 Z1268 121),(R u106 Z2361 106),Z3427⟩,⟨(R u79 Z660 79),(R u96 (R u78 Z1538 78) 96),Z2674,Z3701⟩,⟨Z944,Z1782,Z2849,Z3985⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4127 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1141 21),Z2031,(R Z3207 u122 122)⟩,⟨(R Z429 u137 137),(R Z1339 u122 122),(R u79 Z2424 79),Z3501⟩,⟨(R u79 Z768 79),(R u96 (R u79 Z1582 79) 96),(R u101 (R u85 Z2742 85) 101),Z3816⟩,⟨Z980,(R u100 Z1854 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1037,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨⟨(R u100 Z186 100),Z4150,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1201,(R u108 (R u106 Z2154 106) 108),(R u96 Z3299 96)⟩,⟨Z512,(R u96 Z1431 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3606⟩,⟨Z894,(R u96 Z1647 96),Z2794,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4057,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),(R u101 Z1941 101),(R u121 Z3036 121)⟩,⟨Z332,(R u96 Z1226 96),(R Z2299 u173 173),Z3359⟩,⟨Z576,Z1496,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3661⟩,⟨Z925,(R u101 (R u65 Z1704 65) 101),Z2824,(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4092,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u101 Z1995 101),Z3158⟩,⟨(R Z379 u136 136),Z1288,(R u106 (R u78 Z2373 78) 106),Z3447⟩,⟨(R u78 Z714 78),(R u96 (R u78 Z1542 78) 96),Z2680,Z3742⟩,⟨Z956,(R Z1787 u36 36),Z2854,Z3992⟩⟩,⟨⟨⟨Z139,(R Z4132 u107 107),Z139,Z139⟩,(R Z1154 u151 151),(R u100 Z2044 100),Z3226⟩,⟨(R u65 Z443 65),Z1358,Z2439,Z3517⟩,⟨(R (R u79 Z774 79) u80 80),(R u96 Z1586 96),Z2764,Z3821⟩,⟨Z985,(R u108 (R u100 Z1861 100) 108),Z2893,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4041 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R u37 Z1908 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u78 Z284 78),Z4155,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u96 Z1213 96),Z2181,Z3318⟩,⟨Z521,(R u21 Z1452 21),Z2586,Z3611⟩,⟨Z898,(R u96 (R Z1655 u80 80) 96),Z2798,Z3913⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4061,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u37 Z1960 37),(R u57 Z3106 57)⟩,⟨Z336,Z1235,(R u101 Z2316 101),Z3382⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1521 u14 14) u32 32),Z2630,Z3668⟩,⟨Z929,(R u100 Z1750 100),Z2830,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4096,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R u101 Z1999 101),Z3178⟩,⟨Z402,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2383,Z3471⟩,⟨(R (R u78 Z720 78) u80 80),Z1553,(R u100 Z2689 100),Z3752⟩,⟨Z962,(R u100 Z1801 100),Z2859,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z152,(R Z4136 u112 112),Z152,Z152⟩,(R u85 Z1167 85),Z2053,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z459,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u79 Z1591 79),Z2768,Z3854⟩,⟨Z995,(R u37 Z1873 37),Z2899,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1049 21),(R u37 Z1914 37),(R u121 Z2938 121)⟩,⟨⟨(R u78 Z291 78),Z4161,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u96 Z1217 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨(R Z533 u15 15),(R u21 Z1461 21),(R Z2592 u122 122),Z3633⟩,⟨Z904,Z1659,Z2804,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4084 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),(R u37 Z1971 37),(R u57 Z3118 57)⟩,⟨(R Z349 u69 69),(R u57 Z1248 57),Z2332,Z3417⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 Z1530 96),Z2643,Z3691⟩,⟨Z934,(R u106 Z1755 106),Z2839,Z3981⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4102,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),Z2019,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z406,Z1328,Z2390,Z3495⟩,⟨(R u79 Z762 79),(R (R Z1576 u15 15) u32 32),(R u37 (R u21 Z2716 21) 37),Z3769⟩,⟨Z970,(R u108 (R u100 Z1849 100) 108),Z2875,Z4004⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4141,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1180,(R u57 Z2076 57),Z3258⟩,⟨(R (R Z484 u14 14) u42 42),Z1389,(R u57 Z2490 57),Z3548⟩,⟨(R u21 (R u1 Z842 1) 21),Z1597,Z2773,Z3898⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1889 101),Z2906,(R Z4025 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
