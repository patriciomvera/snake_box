import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2690536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967321215016) (lf 57349) (lf 57349)) (lf 483373) (lf 745539) (lf 110016382146554406048989228)) (node (node (lf 92918464454789) (lf 876611) (lf 92918464454789) (lf 92918464454789)) (lf 91880723694654925561987088) (lf 132506252353743) (lf 1876181)) (node (lf 5838921751) (lf 4228358203) (lf 6241869909) (lf 3227941)) (node (lf 1351717) (lf 141300197744817) (lf 141302345375905) (lf 3244399))) (node (node (node (lf 1409359877) (lf 105565196386356) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 7315529805) (lf 62129856897071)) (node (node (lf 1187857) (lf 136353669906516) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 1744981) (lf 2072701)) (node (lf 963870385950048390) (lf 4362575925) (lf 123709890928845) (lf 3178801)) (node (lf 125905424130181) (lf 1614019) (lf 59380406452260) (lf 117657408552976))) (node (node (node (lf 1543577607) (lf 116560447045686) (lf 1543577607) (lf 1543577607)) (lf 3288719399) (lf 5436465223) (lf 62129856716849)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 51682885648406) (lf 8188051518)) (node (lf 119857371898002) (lf 35738356244535) (lf 6376087639) (lf 3211591)) (node (lf 127005338443943) (lf 954875284410613892) (lf 1071984270166769830) (lf 117658348077086))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 16040845519) (lf 9445818464106941382832)) (node (node (lf 46732801122309) (lf 16912449643) (lf 46732801122309) (lf 46732801122309)) (lf 101167352037526) (lf 136354006221012) (lf 3162371)) (node (lf 8191075032088930599054) (lf 106115691372719) (lf 53332690051153) (lf 3211615)) (node (lf 101716168335525) (lf 1035945575395639430) (lf 1925227) (lf 1597603)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087604776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876591) (lf 1679555) (lf 132507057823949)) (node (node (lf 1155085) (lf 16107724912) (lf 1155085) (lf 1155085)) (lf 132503030849705) (lf 123709085556881) (lf 17249018089)) (node (lf 47832447049751) (lf 8254906427) (lf 6510321749) (lf 3162407)) (node (lf 29139809902597) (lf 141300197695665) (lf 9445746397716005126304) (lf 3252619))) (node (node (node (lf 4630683653) (lf 117659824472116) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 7315628109) (lf 7449927727)) (node (node (lf 7674566190327676371080) (lf 126458199326806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959857203) (lf 51132995510293) (lf 68727664902236)) (node (lf 180244) (lf 8389140541) (lf 1008927827197329612) (lf 3277107)) (node (lf 30239724216359) (lf 6778626117) (lf 61029808365639) (lf 15771762704))) (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 3154436111) (lf 7449731143) (lf 62129789599792)) (node (node (lf 3556941843) (lf 131956697071716) (lf 3556941843) (lf 3556941843)) (lf 34638307581975) (lf 119311441649815) (lf 141304224751841)) (node (lf 6241296397) (lf 4362592311) (lf 6376054815) (lf 3162443)) (node (lf 127005875364007) (lf 5839118407) (lf 136904835916005) (lf 10604077086))) (node (node (node (lf 73735) (lf 136352327729216) (lf 73735) (lf 73735)) (lf 62125695688745) (lf 6510223439) (lf 1007667)) (node (node (lf 116558232961156) (lf 138555109113976) (lf 116558232961156) (lf 116558232961156)) (lf 136901614297269) (lf 6241869907) (lf 3252619)) (node (lf 106113677910161) (lf 105015642808479) (lf 6510329936) (lf 3318163)) (node (lf 101716168335497) (lf 5436383241) (lf 1007723) (lf 14362632278)))) (node (node (node (node (lf 1597573) (lf 125355600674856) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 1794255) (lf 132507057627309)) (node (node (lf 112161729912964) (lf 16913031292) (lf 112161729912964) (lf 112161729912964)) (lf 106114751766697) (lf 1080978823360118928) (lf 16711884985)) (node (lf 118208171532435) (lf 1548349) (lf 68725718556749) (lf 3309863)) (node (lf 55528894275589) (lf 9445602264933595480224) (lf 106993846205060452603936802) (lf 10939924496))) (node (node (node (lf 11074084997) (lf 12080472116) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 14832771277) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 136353804124246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92484965266054652776169490) (lf 414377900465750036) (lf 68726725247036)) (node (lf 1269787) (lf 8389107757) (lf 53332690034775) (lf 3309887)) (node (lf 56628540153895) (lf 6778560517) (lf 60480052543558) (lf 10940039198))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 4058562945784431820814) (lf 4058707078566841466894) (lf 132507057856721)) (node (node (lf 434197) (lf 15772467302) (lf 434197) (lf 434197)) (lf 34088551759894) (lf 122060287959190) (lf 141304224555201)) (node (lf 1302559) (lf 4228341815) (lf 123710025195679) (lf 3293515)) (node (lf 1384489) (lf 6912794631) (lf 136904835915945) (lf 138549069316126))) (node (node (node (lf 2751537157) (lf 14362001475) (lf 2751537157) (lf 2751537157)) (lf 26941055115281) (lf 7583965261) (lf 67076786634802)) (node (lf 2080563219) (lf 106115288703145) (lf 4501428942933745877018) (lf 3350935)) (node (lf 105563922088080) (lf 35738289143856) (lf 141302345490641) (lf 3342691)) (node (lf 128105521160329) (lf 5369282568) (lf 68727060930661) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 131952670539816) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 1053962173398220994) (lf 9298226494919463764140)) (node (node (lf 113810124972175) (lf 126458065109076) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607917) (lf 6107619411) (lf 8389615675)) (node (lf 118209782210711) (lf 4094124085) (lf 105181121531399715726983244) (lf 3244331)) (node (lf 99517413531813) (lf 565315) (lf 59930162274341) (lf 105562780467216))) (node (node (node (lf 11074183301) (lf 138550545711156) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 13758931085) (lf 1076488969238724782)) (node (node (lf 5570207763) (lf 15033262176) (lf 5570207763) (lf 5570207763)) (lf 32988906012692) (lf 52232641470535) (lf 8255168575)) (node (lf 120407194820755) (lf 139101174472885) (lf 6510338135) (lf 3227973)) (node (lf 88858040197222780681601030) (lf 97926681115943859833552900) (lf 128108608413863) (lf 105563719991326))) (node (node (node (lf 13355835527) (lf 116561118134336) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 14027448463) (lf 9445818464107210014928)) (node (node (lf 5704687637) (lf 16107044971) (lf 5704687637) (lf 5704687637)) (lf 105015642742935) (lf 136903762043093) (lf 141303419248833)) (node (lf 88521357615255) (lf 4228243487) (lf 122610245099679) (lf 3162451)) (node (lf 26391030841380) (lf 127008023109831) (lf 1117024664621465828) (lf 12215148598))) (node (node (node (lf 139273) (lf 15301640259) (lf 139273) (lf 139273)) (lf 35737416572945) (lf 6510223377) (lf 2039989)) (node (lf 3691241495) (lf 1116998273120780468) (lf 53332555817045) (lf 3277079)) (node (lf 417827) (lf 106115691421873) (lf 141302345474257) (lf 3309933)) (node (lf 8560118005452542083208) (lf 745549) (lf 68727060930605) (lf 16107462768))))) (node (node (node (node (node (lf 155655) (lf 100066832859176) (lf 155655) (lf 155655)) (lf 876589) (lf 876635) (lf 110016824881924623630434348)) (node (node (lf 79174032212100) (lf 1925187) (lf 79174032212100) (lf 79174032212100)) (lf 91882494582086001678942224) (lf 123709085573265) (lf 1876149)) (node (lf 47830836371475) (lf 4094124083) (lf 8389369947) (lf 3260709)) (node (lf 29140078370853) (lf 106115557171377) (lf 9445746397716005191888) (lf 3285391))) (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 6241755205) (lf 7584211023)) (node (node (lf 360297316978098184) (lf 138552693194836) (lf 360297316978098184) (lf 360297316978098184)) (lf 132504104607889) (lf 51132995625029) (lf 68727732019293)) (node (lf 1543675913) (lf 68723839311925) (lf 139103322218709) (lf 3211569)) (node (lf 8412526040113757855906) (lf 1630403) (lf 15638241445) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 117659958689846) (lf 2617319431) (lf 2617319431)) (lf 4228259887) (lf 6376005711) (lf 62129722499121)) (node (node (lf 84672462880915) (lf 126459138850916) (lf 84672462880915) (lf 84672462880915)) (lf 34638307680295) (lf 47834259308566) (lf 7382745150)) (node (lf 119859250970779) (lf 35738356244511) (lf 52232909938719) (lf 3227975)) (node (lf 100616656707719) (lf 1026932878448541828) (lf 127558852591782) (lf 123155906297886))) (node (node (node (lf 1140924423) (lf 12885778496) (lf 1140924423) (lf 1140924423)) (lf 8781505959783715618958) (lf 16040714383) (lf 9445818463007429755056)) (node (node (lf 117110136283283) (lf 16913358972) (lf 117110136283283) (lf 117110136283283)) (lf 104465886920854) (lf 136354476007636) (lf 3187075)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 53332622934096) (lf 3244383)) (node (lf 128104447402149) (lf 5436399685) (lf 893035) (lf 14227767331)))) (node (node (node (node (lf 1106053) (lf 116559507521576) (lf 1106053) (lf 1106053)) (lf 876603) (lf 1794253) (lf 132507057823917)) (node (node (lf 5167521805) (lf 16643981379) (lf 5167521805) (lf 5167521805)) (lf 106114751783057) (lf 132506252353681) (lf 17249018073)) (node (lf 47832446984199) (lf 12685107355) (lf 68725987057741) (lf 3211559)) (node (lf 55528894308389) (lf 7121298999747529801888) (lf 9445746397715736690848) (lf 3187075))) (node (node (node (lf 4630814725) (lf 123157382692916) (lf 4630814725) (lf 4630814725)) (lf 3020201997) (lf 7315496973) (lf 7449731119)) (node (node (lf 7674638247921714299016) (lf 14362173526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 50583239802948) (lf 68727664902204)) (node (lf 1476558856) (lf 4094074925) (lf 1135030266232520908) (lf 3309875)) (node (lf 25841275035655) (lf 5167947781) (lf 61029808365607) (lf 131951059927056))) (node (node (node (lf 4764917767) (lf 12214689846) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 5302181903) (lf 62129655382064)) (node (node (lf 5704425491) (lf 136354743648356) (lf 5704425491) (lf 5704425491)) (lf 34088551858214) (lf 122609976533143) (lf 141304224751809)) (node (lf 6241624085) (lf 35738356146207) (lf 6375989279) (lf 3195211)) (node (lf 127005875298439) (lf 6912860231) (lf 128108608659625) (lf 15771877406))) (node (node (node (lf 2751537159) (lf 138551351017536) (lf 2751537159) (lf 2751537159)) (lf 62126769446959) (lf 7583965263) (lf 811091)) (node (lf 116560313360530) (lf 106115288719529) (lf 8255152219) (lf 3260675)) (node (lf 123705863954577) (lf 864796144299327662) (lf 6510313552) (lf 3342687)) (node (lf 128105521160359) (lf 5369282628) (lf 1941739) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 126455112319016) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 1925327) (lf 139104127590605)) (node (node (lf 9961593105864873598982) (lf 117661971955796) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 97318390276241) (lf 5839167571) (lf 1153058409375531192)) (node (lf 118209782145171) (lf 35738222026805) (lf 6241820749) (lf 3326247)) (node (lf 88253503491431971867082756) (lf 9445602264933327044768) (lf 1876069) (lf 92368640737296))) (node (node (node (lf 13221568645) (lf 15772057652) (lf 13221568645) (lf 13221568645)) (lf 15906250925) (lf 15906513101) (lf 131407143362735)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 50583239688212) (lf 1153060608667254972)) (node (lf 6107160603) (lf 106115557187765) (lf 6510338139) (lf 3326271)) (node (lf 56627600613383) (lf 55531042086981) (lf 60480052543526) (lf 92369580261406))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 14027448519) (lf 132507057660081)) (node (node (lf 696341) (lf 131956831289446) (lf 696341) (lf 696341)) (lf 105015777091751) (lf 118761685827734) (lf 141303956250849)) (node (lf 34636696870935) (lf 4228341791) (lf 123710025162959) (lf 3342667)) (node (lf 26940786663461) (lf 56630687948871) (lf 132506789388457) (lf 11275624488))) (node (node (node (lf 73733) (lf 14362894422) (lf 73733) (lf 73733)) (lf 62125695672361) (lf 5436448785) (lf 2072825)) (node (lf 3691175955) (lf 136902151184565) (lf 14967087323) (lf 3211535)) (node (lf 123156108132496) (lf 4362584124) (lf 123710025113761) (lf 3178861)) (node (lf 6789194545579406164104) (lf 5369266184) (lf 62129722662989) (lf 1335403)))) (node (node (node (node (lf 1597587) (lf 136350717116456) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 1679437) (lf 1957999)) (node (node (lf 113811198828687) (lf 14227955796) (lf 113811198828687) (lf 113811198828687)) (lf 132503030833297) (lf 5839151123) (lf 1007707)) (node (lf 118209782145159) (lf 68723570860085) (lf 123709890978005) (lf 3260715)) (node (lf 95119098552453) (lf 581699) (lf 59380406698052) (lf 9664225296))) (node (node (node (lf 13221798021) (lf 105565330604086) (lf 13221798021) (lf 13221798021)) (lf 15906218125) (lf 14832738445) (lf 1974385)) (node (node (lf 1812127763) (lf 15772418144) (lf 1812127763) (lf 1812127763)) (lf 29140413874196) (lf 52232641470487) (lf 7449862207)) (node (lf 120409073901723) (lf 139101174472877) (lf 6510338127) (lf 3293509)) (node (lf 88859811084653856798556166) (lf 125908377247941) (lf 131407143297191) (lf 10603749406))) (node (node (node (lf 11208417415) (lf 117660629778496) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 14966972615) (lf 9445818464107210014896)) (node (node (lf 3556941829) (lf 16108052592) (lf 3556941829) (lf 3556941829)) (lf 855785096552431766) (lf 136904298930391) (lf 1157563659344281824)) (node (lf 122606352326799) (lf 96111964126363120197550110) (lf 122609976598687) (lf 3227987)) (node (lf 22542538801160) (lf 127008023044231) (lf 1117020816129425576) (lf 12886237248))) (node (node (node (lf 2751602697) (lf 15302418532) (lf 2751602697) (lf 2751602697)) (lf 62126769446953) (lf 7583965201) (lf 2072805)) (node (lf 5838725143) (lf 1116994424628740264) (lf 68725987057755) (lf 3326231)) (node (lf 811043) (lf 106115691421857) (lf 123709890896033) (lf 3342701)) (node (lf 8560118009301034123400) (lf 647235) (lf 68726792429645) (lf 16644333688))))) (node (node (node (node (node (lf 548871) (lf 105564391079976) (lf 548871) (lf 548871)) (lf 385059) (lf 12175328519692063703106) (lf 110016824868412175078228012)) (node (node (lf 92368641532038) (lf 1597547) (lf 92368641532038) (lf 92368641532038)) (lf 91882494649641645491191824) (lf 132505178595473) (lf 1745077)) (node (lf 47832446984211) (lf 8254890043) (lf 53332555767885) (lf 3309861)) (node (lf 24741763391493) (lf 106115557105825) (lf 8302034753247350751392) (lf 3309935))) (node (node (node (lf 4630585349) (lf 13087703092) (lf 4630585349) (lf 4630585349)) (lf 4094042157) (lf 7315497029) (lf 7584210991)) (node (node (lf 360314359609671692) (lf 123159664394326) (lf 360314359609671692) (lf 360314359609671692)) (lf 8855234388183685070992) (lf 51132995624981) (lf 68727731888189)) (node (lf 1476558856) (lf 4362575917) (lf 139103322218701) (lf 3326257)) (node (lf 8412526040113556504708) (lf 1613893) (lf 1062977070777794724) (lf 125353990062096))) (node (node (node (lf 4764803079) (lf 123157516910646) (lf 4764803079) (lf 4764803079)) (lf 7449485359) (lf 7449747535) (lf 62129789829200)) (node (node (lf 1220629) (lf 15301697636) (lf 1220629) (lf 1220629)) (lf 34638307680279) (lf 51682885550102) (lf 67077592039486)) (node (lf 119859250946194) (lf 4362592315) (lf 6376087583) (lf 3293511)) (node (lf 127005875314855) (lf 1026937276495052932) (lf 130857387475110) (lf 125354929586206))) (node (node (node (lf 1140924423) (lf 15772155968) (lf 1140924423) (lf 1140924423)) (lf 1450033) (lf 8781650092566125265038) (lf 1007715)) (node (node (lf 117110136283269) (lf 136355548954736) (lf 117110136283269) (lf 117110136283269)) (lf 106115288719541) (lf 1794139) (lf 3195139)) (node (lf 8191210140627843104910) (lf 106115691307167) (lf 6510329948) (lf 3277151)) (node (lf 101716705222823) (lf 4765294601) (lf 909419) (lf 14228414548)))) (node (node (node (node (lf 1204357) (lf 117659019165736) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 1925325) (lf 139104396091597)) (node (node (lf 112709673787525) (lf 16644595832) (lf 112709673787525) (lf 112709673787525)) (lf 132504104607919) (lf 1080987069898670284) (lf 16712016089)) (node (lf 84023517546408279781031942) (lf 12819325083) (lf 6510321741) (lf 3227943)) (node (lf 55528088969221) (lf 9445602264933595545776) (lf 9445746396616225063072) (lf 3219847))) (node (node (node (lf 9463472261) (lf 125356405981236) (lf 9463472261) (lf 9463472261)) (lf 7315234853) (lf 3984911095072614285324) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252850316) (lf 15772336214) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959873587) (lf 50583239802900) (lf 68727664771132)) (node (lf 180232) (lf 68723570810925) (lf 1135028616763703500) (lf 3211583)) (node (lf 56628003282983) (lf 6778691653) (lf 56631493189671) (lf 136349106503696))) (node (node (node (lf 4765048839) (lf 15772074038) (lf 4765048839) (lf 4765048839)) (lf 4228243471) (lf 7449862223) (lf 132507192107217)) (node (node (lf 46732801122323) (lf 138553766936676) (lf 46732801122323) (lf 46732801122323)) (lf 34088551858198) (lf 122060287959238) (lf 141304224686305)) (node (lf 32987093827596) (lf 4362592303) (lf 105784551419033653416149022) (lf 3244363)) (node (lf 6715398561535624495238) (lf 6912925767) (lf 136905372803303) (lf 131951999451166))) (node (node (node (lf 1140924421) (lf 14227767363) (lf 1140924421) (lf 1140924421)) (lf 62125695688721) (lf 62128917192783) (lf 811059)) (node (lf 116560313360516) (lf 136902151184567) (lf 6376087635) (lf 3293443)) (node (lf 123708011454623) (lf 1581121) (lf 123710025212065) (lf 3162467)) (node (lf 101716168319113) (lf 43985163288584) (lf 1958123) (lf 15301640227)))) (node (node (node (node (lf 1335431) (lf 11275165736) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 1794243) (lf 139104127590573)) (node (node (lf 87420906365063) (lf 123159530176596) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833321) (lf 6107603027) (lf 1024123)) (node (lf 100615985488007) (lf 4362575931) (lf 8389369941) (lf 3162411)) (node (lf 88255274378863047984037892) (lf 9445602263833815416992) (lf 59930162520133) (lf 98965710602256))) (node (node (node (lf 11074117765) (lf 131953475846196) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 14832738501) (lf 1080995317913796782)) (node (node (lf 1543675923) (lf 125359358771296) (lf 1543675923) (lf 1543675923)) (lf 33538661720085) (lf 990910679573102740) (lf 8255299679)) (node (lf 10404369013426501148690) (lf 139101174472891) (lf 53332690034719) (lf 3350935)) (node (lf 56628540203047) (lf 46734412128261) (lf 56631426072614) (lf 98966650126366))) (node (node (node (lf 10134610055) (lf 12885450816) (lf 10134610055) (lf 10134610055)) (lf 11879702671) (lf 14966989007) (lf 141303419314353)) (node (node (lf 3556941829) (lf 136354877866086) (lf 3556941829) (lf 3556941829)) (lf 105015777091735) (lf 122060220711062) (lf 141303956250817)) (node (lf 52228882882575) (lf 4228309039) (lf 123710025162911) (lf 3178833)) (node (lf 26940786663433) (lf 56630687883271) (lf 136904835899561) (lf 12080021539))) (node (node (node (lf 2751537157) (lf 15033172035) (lf 2751537157) (lf 2751537157)) (lf 35737416605713) (lf 62128917192781) (lf 2040037)) (node (lf 5838659603) (lf 136902151184553) (lf 122060556427418) (lf 3162391)) (node (lf 303139) (lf 4362584112) (lf 123709890961617) (lf 3195245)) (node (lf 8560118009301034123428) (lf 647245) (lf 62129722662957) (lf 1925283)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925307) (lf 5436448837) (lf 7584211047)) (node (node (lf 927837190414786694) (lf 15772319828) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751733905) (lf 6107586579) (lf 1007675)) (node (lf 819742003734659206) (lf 8389107771) (lf 139103322218715) (lf 3309867)) (node (lf 125905692598437) (lf 680003) (lf 59380406698020) (lf 13087408144))) (node (node (node (lf 7231862348606289805445) (lf 12214362166) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488437388) (lf 15906480269) (lf 62129856946257)) (node (node (lf 3422740499) (lf 131956428636256) (lf 3422740499) (lf 3422740499)) (lf 32988905898004) (lf 52232641372183) (lf 8188182622)) (node (lf 120409073868947) (lf 1135011022429913260) (lf 53332689936415) (lf 3342661)) (node (lf 88859811120685952352403462) (lf 117111747289221) (lf 130857454854342) (lf 13087522846))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 16040714439) (lf 8892402629997261095088)) (node (node (lf 5704425477) (lf 16643981419) (lf 5704425477) (lf 5704425477)) (lf 104465954168998) (lf 136904298930389) (lf 1157563659344150720)) (node (lf 105014032031895) (lf 106115691405495) (lf 1008928926708908190) (lf 3277139)) (node (lf 26391030841352) (lf 963883583311200390) (lf 1117024664621465768) (lf 548899))) (node (node (node (lf 335881) (lf 15435874371) (lf 335881) (lf 335881)) (lf 62125695639569) (lf 62128917192721) (lf 2072789)) (node (lf 3691175943) (lf 1116998273120764072) (lf 6510321755) (lf 3244315)) (node (lf 1351843) (lf 106115691389105) (lf 141302345441489) (lf 3162479)) (node (lf 8560118009301034107016) (lf 745551) (lf 68726792429613) (lf 16912449571))))) (node (node (node (node (node (lf 548883) (lf 11274838056) (lf 548883) (lf 548883)) (lf 483375) (lf 1695949) (lf 139104396091621)) (node (node (lf 92368641532036) (lf 16107044931) (lf 92368641532036) (lf 92368641532036)) (lf 106114751783081) (lf 132506252353741) (lf 2039929)) (node (lf 47830836371463) (lf 4228341811) (lf 68725987057749) (lf 3326245)) (node (lf 55528357437477) (lf 106115288670369) (lf 9445746397716005191840) (lf 3342703))) (node (node (node (lf 2483200005) (lf 116560312827956) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 5167947789) (lf 7449927759)) (node (node (lf 6493974569610265067656) (lf 125358687682646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691421747) (lf 46734814781461) (lf 68726792364093)) (node (lf 1476558856) (lf 68723839311917) (lf 139103053717709) (lf 3227955)) (node (lf 1368103) (lf 5704884293) (lf 1892455) (lf 126453501706256))) (node (node (node (lf 1543626759) (lf 125356540198966) (lf 1543626759) (lf 1543626759)) (lf 4228243495) (lf 6375989319) (lf 62129789829168)) (node (node (lf 172051) (lf 15772450916) (lf 172051) (lf 172051)) (lf 30239992635415) (lf 122610110881991) (lf 141304224751857)) (node (lf 4093861909) (lf 35738356211759) (lf 6376054863) (lf 3342663)) (node (lf 127004935774343) (lf 1630279) (lf 132506789404901) (lf 126454441230366))) (node (node (node (lf 2751537159) (lf 131954281152576) (lf 2751537159) (lf 2751537159)) (lf 35737416622121) (lf 1712209) (lf 1007699)) (node (node (lf 98966046916740) (lf 138554572243056) (lf 98966046916740) (lf 98966046916740)) (lf 101717107974313) (lf 6376104027) (lf 3227907)) (node (lf 8191210140627843072142) (lf 105015911309471) (lf 53332622934096) (lf 3293535)) (node (lf 128104984289447) (lf 5436399625) (lf 876643) (lf 14362001443)))) (node (node (node (node (lf 1335429) (lf 123156577386536) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 1695939) (lf 139104396091565)) (node (node (lf 112161729937549) (lf 16912449603) (lf 112161729937549) (lf 112161729937549)) (lf 132503030849681) (lf 1008921229322190992) (lf 16712016057)) (node (lf 100615985488019) (lf 104466222637210) (lf 8389402717) (lf 3260711)) (node (lf 55528894341157) (lf 9445602264933595545760) (lf 6913040483) (lf 86871082516496))) (node (node (node (lf 10000343173) (lf 126455917625396) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 14027432133) (lf 132507192058063)) (node (node (lf 7674638256168252850312) (lf 131955757547606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691405331) (lf 46734747664404) (lf 563017030879117372)) (node (lf 163848) (lf 8389107765) (lf 1826911) (lf 3277119)) (node (lf 30239321546759) (lf 5704818693) (lf 61029808136231) (lf 138548129792016))) (node (node (node (lf 9597689991) (lf 131953610063926) (lf 9597689991) (lf 9597689991)) (lf 7449600047) (lf 7449731087) (lf 141303419363505)) (node (node (lf 172037) (lf 15435915366) (lf 172037) (lf 172037)) (lf 30239925518358) (lf 999917878962077846) (lf 141304224686273)) (node (lf 50579279872012) (lf 4362592287) (lf 123710025195735) (lf 3260747)) (node (lf 8486285992611741450374) (lf 5839052807) (lf 132506789404841) (lf 136350046027806))) (node (node (node (lf 1140924421) (lf 14228676692) (lf 1140924421) (lf 1140924421)) (lf 35737416605737) (lf 6510223437) (lf 679987)) (node (lf 1237015) (lf 136901614297257) (lf 8255168603) (lf 3326211)) (node (lf 123708011454609) (lf 35738356260913) (lf 123710025179297) (lf 3309923)) (node (lf 128105521225897) (lf 4698177544) (lf 1941613) (lf 15302156388)))) (node (node (node (node (lf 1597575) (lf 15771959336) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 1925339) (lf 8855504637150434525356)) (node (node (lf 96217938927759) (lf 125358553464916) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766673) (lf 5704933395) (lf 8389615707)) (node (lf 118208171532423) (lf 68723839311931) (lf 8389369933) (lf 3195179)) (node (lf 88255274414894044026257412) (lf 1597507) (lf 55531981545509) (lf 100065222246416))) (node (node (node (lf 13221601413) (lf 136351522422836) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 15906480325) (lf 1080995317913600174)) (node (node (lf 3422724115) (lf 126458870415456) (lf 3422724115) (lf 3422724115)) (lf 32988906012708) (lf 1761367) (lf 8255299647)) (node (lf 102815008776339) (lf 106115557138605) (lf 53332690001999) (lf 3178821)) (node (lf 56628540137479) (lf 55531042021381) (lf 60480052314150) (lf 100066161770526))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 16040730831) (lf 132506789224625)) (node (node (lf 5704425477) (lf 138553901154406) (lf 5704425477) (lf 5704425477)) (lf 101717107859607) (lf 123709622509781) (lf 141303956119745)) (node (lf 52231030431767) (lf 4228309023) (lf 123710025097375) (lf 3293521)) (node (lf 26940786647049) (lf 98531217821735768159698950) (lf 136905372803241) (lf 12080930868))) (node (node (node (lf 2751602697) (lf 15033983072) (lf 2751602697) (lf 2751602697)) (lf 62126769446957) (lf 7584096337) (lf 2040021)) (node (lf 2080563207) (lf 864792845495992488) (lf 1810525) (lf 3227927)) (node (lf 319523) (lf 4362567728) (lf 123709890961569) (lf 3244397)) (node (lf 8560081976655523119240) (lf 630851) (lf 68727060930637) (lf 16107044899)))) (node (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 6241787981) (lf 62129856897103)) (node (node (lf 927837191354310790) (lf 131955623329876) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607913) (lf 102157552558725185994768402) (lf 8255135803)) (node (lf 963857191810515078) (lf 35738221977645) (lf 139103053766869) (lf 3326251)) (node (lf 99517145063557) (lf 811075) (lf 55531914428452) (lf 116557896908816))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 1695823) (lf 62129856946225)) (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 846777897163456660) (lf 51682885648454) (lf 8188182590)) (node (lf 102265185853586) (lf 1564735) (lf 6510338079) (lf 3162439)) (node (lf 100617059377319) (lf 1026937276964839618) (lf 130857454854310) (lf 116558836432926))) (node (node (node (lf 13356032135) (lf 125357211287616) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 13893165199) (lf 9445818464107209818288)) (node (node (lf 5704687637) (lf 16644923512) (lf 5704687637) (lf 5704687637)) (lf 104465954168982) (lf 123159866687700) (lf 1157561459784024256)) (node (lf 105014032031887) (lf 106115691405471) (lf 1843297) (lf 3277149)) (node (lf 26391030824968) (lf 1035941177349128326) (lf 1117024664621449384) (lf 1335363))) (node (node (node (lf 92918464454791) (lf 15436636262) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446929) (lf 101553901350691461298487312) (lf 2072757)) (node (lf 5838659591) (lf 1531963) (lf 68725718605909) (lf 3178789)) (node (lf 1368227) (lf 106115691323553) (lf 141302345441441) (lf 3211631)) (node (lf 385069) (lf 876623) (lf 110016824881924623630630988) (lf 16912769148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b02475c3cd097d 0x23be1ab88ed8d2a 0x12aa478c4930981 0x23d635488f38cce) (w 0xae247bc6670d81 0x23ee15388f981b2 0x23ba47ec0d90251 0x142c2b248ff8a7e)) (q (w 0xd540d482ca9203 0x1bfc38c8195041a 0x1b8437386e30dd2 0x40409449038012) (w 0x241e30e86be920b 0x1b04484c6690599 0x155c2a884189217 0x243e33784c0921b))) (q (q (w 0x12b2488c2a70599 0x34c09249138926 0x245e06882b8922b 0x1e0c38749198642) (w 0x20e4303882c8e1f 0x19fc474491b906a 0x1b2442e491d8cf2 0x1b5c43546cb8d96)) (q (w 0x1f42365c6cb1182 0x247e460886b02da 0xd7e1af8365043d 0x21a2490c58f0b61) (w 0x248e45f87cf02da 0x167a492c78d0e95 0x1a5435e49278cd6 0x24ae2aa84d09253)))) (q (q (q (w 0x12fc496c6670d79 0x24c624984ae925f 0x1b02499c6950d7d 0x24de34a89358692) (w 0x87a2b3c5390acd 0xa9c15d49398522 0x24f601180211277 0x92612682490595)) (q (w 0x20e2126c34906e9 0x1afa49fc6790ce6 0x181c35949418cd2 0x19cc33e88a09287) (w 0x251e33e8826928b 0x1da43a849498cfe 0x252e10684050e3a 0x24ba4a6c1c305c1))) (q (q (w 0xb7a225c44b089e 0x1bc438f444f867e 0x19b42cf471f841a 0x1bde3c486f6925f) (w 0x1bea4a7c61d0d85 0x223400e46fb8de2 0x1834359488d8ff6 0x254e0df82da92a3)) (q (w 0x1b024aac5ef0d65 0x19a436049578d36 0x256e292858292b3 0x8324aec66f095d) (w 0x117431c471d8e3a 0x183c14a866292bf 0x258e47b84c092c3 0x1ef63d887bd0039))))) (q (q (q (q (w 0x25960bf82e10fb1 0x143c4b3c32f0d59 0x62c15e49698d2a 0x25b61a4837292d7) (w 0x1ab24b7c2a70571 0x1a5435549718d2a 0x25d61a482ca92e7 0x14e425f4977854e)) (q (w 0x25ee33782b892f3 0x25f620289250efd 0xd3c1ba497f8c5a 0x260e3c486e69303) (w 0x1d324c2c0090e32 0x260e20280091306 0xada4c3c02b03b5 0x19942ce4989854e))) (q (q (w 0x263618886aa9317 0xb2a4c7c5090ad5 0xa9c16549918cda 0x26560c5859e9327) (w 0x59c0b0830d06d5 0xdae37886ee82c3 0x12ac377c66b0b35 0x265e29c85648de3)) (q (w 0x1aa24ccc18b03b1 0x60415d499b8d2a 0x267e0c585a0933b 0x217a4d0c4770ad1) (w 0x17c442749a3875a 0x11dc2b549a5908e 0x19841198658934f 0x26ae13d83749353)))) (q (q (q (w 0x26b632c89a90c31 0x26be12981e50399 0x1aaa4d8c32306ed 0x143c2b249b38bf2) (w 0x26de13d89b0936b 0x19e433b8969104d 0x26ee03e83f09373 0x4b24dec5ef0d55)) (q (w 0xcf41c649bf81de 0x270e03e81da9383 0x271e40589c58316 0x12aa4e4c3ad0965) (w 0x99412649cb875a 0x273e06989c8939b 0x20b24e8c4670ad5 0x272442349d38cea))) (q (q (w 0x1ba4373800893ab 0x1a5428389668dcf 0x275e18888fa8dd3 0x94e12c82530719) (w 0x276615d866f0959 0x26e24b3c69512cd 0x272441646e98dd2 0x10cc30c49db8cf2)) (q (w 0x276a4eec65b0cc2 0x1ba44dc85070cea 0x276e1d683ee8dd3 0x1ba64dc80d30dd1) (w 0x26aa4dcc59903b5 0x1dc09649df8692 0x14e429f87c093c3 0x279603e83ee93c7)))))) (q (q (q (q (q (w 0x1ab24f3c3ad1059 0x1c7c3c349e98646 0x27b61d6884693d7 0xdca4f7c4250d51) (w 0x36440f49f18652 0x27d60e0821e93e7 0x1afa4fbc0d90965 0x18fc1c589f9867e)) (q (w 0x11dc1f849fb84ca 0x24ea4ffc07d13fb 0x269c41a4a0181b2 0x26164c2820c9407) (w 0x1f4502c0d3025d 0x36433482b8940f 0xfaa4f4c9e90646 0x1c641064a0988ee))) (q (q (w 0x282e332859a8e33 0x87a3a6c74d0809 0x199c3564a0d8666 0xfaa508c4ab141f) (w 0x285623b8a13875a 0xaea50bc061025d 0x36415d4a1992ba 0x287607c88fc9437)) (q (w 0x287e03e80790f25 0x1592510c0f905a1 0x14142554a238a12 0x69c4c9893e944b) (w 0x22513c8530692 0x4ba370c6e30dc2 0x1f449f86e381b2 0x28ae0e2881d1453)))) (q (q (q (w 0x5a42474a27944e 0x277411c8611072a 0xbd414f865b0cc2 0x28a450e881d0fa2) (w 0x238c2af8675127e 0x16e451588530daa 0x289c43583d90b76 0xd5c51045b991ce)) (q (w 0x19d450988cc93bb 0x16e62dc8477078e 0x16e2510c07d0dc5 0x244a2dcc6e90ce6) (w 0x14242564a278a12 0x28ae06981289453 0x16e445980d3144d 0x289e188838a8b73))) (q (q (w 0x1312516c0d91225 0x17c43544a2f81de 0x130a519c6951463 0x1ba42dc4a358202) (w 0x28de07e812c8b73 0x4a251cc1690715 0x5fc4d74a3b818a 0x16e633985b8935f)) (q (w 0x28f642d82ed1085 0xf7251fc0fb0f6d 0xd144f543dd8746 0x1af4360824f0c5a) (w 0x2906068812e93d7 0xb3a521c073025d 0x62c0ed4a45854e 0x29263208568948f))))) (q (q (q (q (w 0x292e261866f059d 0x1aa2526c07d0259 0x3540974a4f8a1e 0x1f41e389fc94a3) (w 0x26f619189bc93fb 0x16e433986e91145 0xae433486ac8b73 0x295603e812e94a7)) (q (w 0x14e44064a5781a2 0x296e24c897894b3 0x297641d81c51009 0x25b22dcc6770b71) (w 0x1a543574a5f8652 0x298629f89b48d5f 0x1aaa531c4f70d51 0x1d82532c5f9065a))) (q (q (w 0x272492c405124a 0xcdc5064a6784b6 0x29a62878562941b 0x2792535c6250d79) (w 0x199c2574a6d875a 0x29c6069890494df 0x1b02539c32906ed 0x1ab253ac549069e)) (q (w 0x167253bc32f0a2a 0x29ee15d8a798cda 0x37c53ec5151225 0x2a0603e81dc94ff) (w 0xf34541c5490989 0x130c33585b0950b 0x29f60698a7c950f 0x12b2544c47b07e1)))) (q (q (q (w 0x25c0574a8b8a2a 0x2a3e30e86bc951b 0x47e006800b023d 0x1332548c5530999) (w 0x44c2694a938a9e 0x2a5e089888c952b 0x134a54cc0ef024d 0x1aa22b7c4d50ade)) (q (w 0x2a762cd8a9b8cca 0x283254fc0d31515 0x12ba550c33911c6 0x163c2d94aa39346) (w 0x17402f82e0954b 0x2aa60c082be954f 0x252a555c45d0c6d 0x25c2556c6270c52))) (q (q (w 0x19ac2da4aaf8a2a 0x2ace27b85829563 0x23ba55ac61d1549 0x18742d84ab78a92) (w 0x2aee30e86469573 0x1ed255ec6650b61 0x24364128833121a 0xe3c1ca829906bd)) (q (w 0x2b06240858a957f 0x162a561c5550b15 0x1aaa562c4810aa6 0xf1c2e24ac78be2) (w 0x1f42565c61b1593 0xb82566c8b30a92 0x17343494acf81de 0xfca569c6d315a3))))))) (q (q (q (q (q (q (w 0xa5c1af4ad588f6 0xb7a56bc38f072a 0xa6410f4ad981de 0xe3c1ca835d06c2) (w 0x2b761e385c295b7 0xf342624adf834e 0x2b8e1ae821e95c3 0xafa572c4d709a1)) (q (w 0x2aa2017c02f0062 0x16c0e64aa9818a 0x226212cc25905b2 0x170a573c89f0c3a) (w 0x17142ee4ae980a6 0x2bb62a488f095d7 0x22577c43d0121 0x171c2e1436b86d6))) (q (q (w 0x2bce1468a0c95e3 0x283257ac1cb05c1 0x2bde1ca839306c2 0x192257cc3cd0b6d) (w 0x197a57dc47b0c3a 0xcfc16d4afd8bde 0xcfc16e4aff834e 0x2c0e2c785b49603)) (q (w 0xc445574b05879a 0x5b41af8392960f 0xcec19a821e9613 0x83c10b833c9617) (w 0x29d634a8a74867b 0x235a586c32910a5 0x2bcc56d4b0f8652 0xa641ca4af395ee)))) (q (q (q (w 0xeb44664af7866e 0x2c4e2a488ec9623 0x962533c05714cd 0x17b431c425982fe) (w 0x18d62f686348c73 0xefa1efc3a307bd 0xe841e043bf8742 0xf0e1d083c28783)) (q (w 0x7321e2c3a10789 0x5fc0e741cd82fe 0xf861d183e0839f 0x185a31bc5ed0c6d) (w 0x17ac30c46178bd6 0x6960be81a48c33 0x257a0d1c17d0345 0x17b4555495f8bda))) (q (q (w 0x17fe2f185fe9557 0x180a302c5e30c09 0x178c30046038bc6 0x6e60bb81b88c03) (w 0x6ea0dec1770379 0x5e415841bb82ee 0x127e1ce849e8563 0xf5a1dcc3990771)) (q (w 0x5d40c943d78736 0x18b62f2862c8327 0x6522c8c5e70b21 0x5d40cb419582ea) (w 0x2a1607d8a84832f 0x112a56bc16915ad 0x1794556444b8a8e 0x240e0ba8902955b))))) (q (q (q (q (w 0x22376c6ed0011 0x1bac00446e58dca 0x1bae38a820c8013 0x83238ac7170419) (w 0x1c9c158420d8e36 0x1c6e39482b08e2f 0x1012158c72b0561 0x1d2c20247278e92)) (q (w 0x1cae3a784048e53 0x10123a4c7510809 0x1d6c24f44058ea6 0x1d3e3ae849e8e97) (w 0x164224fc759093d 0x1dbc2c847518ee2 0x16463b685908ea7 0x1c2237ac78b0de9))) (q (q (w 0x1e2c39f47098f16 0x1d663c5877c8e7f 0x1c9a375c78b0dd5 0x1e2c24f47278f16) (w 0x16463c58590893f 0x1b923adc78d0ee9 0x1e3438a46e58f1a 0x1ca63c687288e2b)) (q (w 0x1c32380c7890e01 0x1e2439c470d8f12 0x1d0e3c487428e73 0x1d2a38bc7890e2d) (w 0x1e0c381474b8f12 0x263c180088e07 0x1caa106c7830419 0x1da439d472b8f06)))) (q (q (q (w 0x1d163b487448e77 0x1d9a3abc7690ead 0x1da4376475d8ed2 0x1d263b487488ddb) (w 0x1c1a399c7350e65 0x1cd438947078e6a 0x1c9639a87248e27 0x72207c40f0039)) (q (w 0x221400e43a18742 0xe5e1cb801c8e6b 0x721d1c3a30039 0x105400e44098812) (w 0x1d9e404801c882b 0x723b4c87b0039 0x215c00e476d90de 0x1dc6448801c8edf))) (q (q (w 0x723bac8890039 0x20fc00e477d90e6 0x1e2643f801c8f07 0x723c5c8770039) (w 0x1e7400e478d904a 0x6e00d8418803b 0x10623cec7e10831 0x5c20c40118022)) (q (w 0x10663fa879c802f 0xe5a39ac7f30e69 0x5ec3a843978fbe 0x1d4e0bd87528ea3) (w 0x1d9a2c8c17b0b21 0x1fbc3b447678fa6 0x1db63f2876c8ed3 0x1dc23b7c7db0edd)))))) (q (q (q (q (q (w 0x1fe43ba47718ffe 0x1df63f4877c8eeb 0x1e223c1c7d90f05 0x1fac3c547898fe2) (w 0x1e363eb878c8f17 0x29ea00ec7910039 0xaa44c247918316 0xae40c4879d8556)) (q (w 0x6c44647df857a 0x1f8646f8011002e 0xdca3fac1c50b85 0xc841bb4809869e) (w 0x20fe1908808904b 0x178c11384251295 0x20ba42bc59d0b3e 0xf3c373486f879a))) (q (q (w 0x21ce26084c50936 0xea404584730859 0x20ba045c5fb0a2e 0xdd2239c8350c3a) (w 0x12042c1487784fe 0x21fe23d864a90f7 0xada442c1c50b7d 0xa5c57148898316)) (q (w 0x22361ca838f0516 0xa2c448c3610725 0x222253dc88d1616 0x1afa444cac70cd2) (w 0x2a6c2ce4ae38c36 0x125c24a89829537 0x2c5e23b83f2962b 0x2c6628480d30965)))) (q (q (q (w 0x167a58dc4750ad5 0x31433582bf0302 0x2c5258ec4b30956 0x257415c4b1f80ce) (w 0x6b40d989849643 0x2c9608c82de9647 0xa2e14b828b043d 0x1c7a593c0f30dcd)) (q (w 0x190420286c306a6 0x15a428684fd08da 0x2ca63df853f0aca 0x163c30e81b10b65) (w 0x2cb629989569657 0x2cbe23684750809 0x1912598c69b0d79 0x14cc5984b338be6))) (q (q (w 0x1012598c641165e 0x14ec29986bb1666 0xd4438f8b310ad2 0x1afc34e871e9663) (w 0x2cd65968641165e 0x159259bc0cf025d 0x3cc4c14b398a6a 0xd5c07c890a9677)) (q (w 0x69c2ef85be9217 0xab44c24b3d83a2 0x26160ed82cb031a 0x226431d861b1679) (w 0x75c2ce4b3d8362 0x3f4079866d130a 0x18fc59e82d10596 0x226c43687e3112e))))) (q (q (q (q (w 0xdda4c2c27304d2 0x17943234b3d84f6 0x5d40ec4b3f8bc6 0x4440614b4182ee) (w 0x21343ec828a9687 0x34c2574b458f2e 0x1f140b487a4968f 0x1be600486f89693)) (q (w 0x2d360248b4b821a 0x4b40ee80d70196 0x2c7a5a7cb41025e 0x4bc2568b1f80e2) (w 0x18125a8c50901a6 0xdaa5a9c7490ef2 0x35c0658b5581fa 0x4a25abc12f025a))) (q (q (w 0x2d6e0798b598196 0x2d5c038806706d5 0x14ec2024b5796b6 0x2cbc2b585690a0a) (w 0xb325afcb5716bb 0x2d8e0798b61855e 0x4645b2c36305bd 0xdaa5b4c2e516cf)) (q (w 0x2d3c06b80cb01ee 0x19c25a7c12f025a 0x13e425545958b2a 0x2db6299856496d7) (w 0x13e459c4b6f89f2 0x32c07881289673 0x2dce33782cc96e3 0x167a5bac0f90251)))) (q (q (q (w 0xe7c43c84af1552 0x1b9a5bbc39d0732 0x2d3c038806716e2 0x11b459c874d165e) (w 0x2dbc5ae4b4f88ea 0x2c6e2828b1a96bb 0x4b25b6c4fd16d9 0x33c5a64b7981f2)) (q (w 0x4bc09681dd018e 0x2dee0638128969b 0x1f40ef4b7d81e6 0x2e0606386ec96ff) (w 0x15aa5c1c58f1571 0x2c6c2848b5108da 0x5c00d876e970b 0x16643254b878022))) (q (q (w 0x1f423b83f303be 0x2e2e33482ca9713 0x1f45c6c3ad07e5 0x2e46172838a971f) (w 0x211a5c9c2e505bd 0x2e425cac85f16d2 0x11d458f4b9186c6 0x15ac09784ad08da)) (q (w 0xd4c3604b1f81a6 0x2e6607b812c972f 0x2da43cb4b9b80ce 0x128c3384b9d82d2) (w 0x1fb4165859f0d72 0x5dc0bc817502f6 0x178c2f286448947 0x15a42518b5f173f)))))))) (q (q (q (q (q (q (q (w 0x1fb2251cb6f0ad6 0x5ee0ba817b0b3a 0x4bc16284a70ce1 0x16742cd81d7025a) (w 0x17a42f388c50d7e 0x1904321817b16be 0x2c9a162cb6f0946 0x3bc52644a381fa)) (q (w 0x2c9e08c87b8894f 0x2d525afc0f90599 0x4bc5be812d019e 0x2e86283899a96ab) (w 0x26964208853134a 0x223c5d1c5f10b35 0x5ec2f48b34974b 0x263c32086430d7e))) (q (q (w 0x226c5944b7796ee 0xcfc5bb87e310da 0xb941ca838d173a 0x2696132863b134a) (w 0xe641cf8ba510f1 0x2cd44c286449653 0x1f8c44d85f11662 0x269416288a3112e)) (q (w 0x9cc134827d1652 0xb162af863b0db6 0x178c2f486ab11c1 0x190c0bd8b50930b) (w 0x2ca44c7846d08ea 0x263e34a8ac688db 0x11b44d2c8a3112e 0xb161628311130a)))) (q (q (q (w 0x2164236c5f11741 0x9ec162886b10be 0xc1438f8b2e858b 0x1ac4354856b0d2e) (w 0xb1633f82c49663 0x2d3c59ac53f0ad1 0x2d044298b690fa2 0x11342b44b4f967e)) (q (w 0x2cfc59784050c92 0x2d3c5ab8b5c96a3 0x2d3e59f8b411652 0x2ca45a78507163d) (w 0xb1459f8b410cfe 0x2c7c5c48896963f 0x2cfc5c24b1f858a 0x2d425a7cb291682))) (q (q (w 0x93c38f8b3109f6 0x191c18b832708ea 0x17c41bb83750c96 0x2d3c451889710b2) (w 0xb145a08b3f163e 0xe42162c67f1652 0x17a43544b1f867e 0x15aa598cb31169f)) (q (w 0x2cc62878b310c86 0x1ab2162c6850589 0x2d7618e8b518d32 0x2cc25bbc5f91335) (w 0x2e243f3826904e6 0x2ca416288a71166 0x46c54b42c58cfe 0x2cc628789a6952f))))) (q (q (q (q (w 0x2e1612182450d7d 0x2e261ce83990955 0x2e7612182450d85 0x76a5d0c0c5025d) (w 0x2e96033812d0092 0xa14301875b0e45 0x180a5d3c2270842 0x10845d4c7270ee6)) (q (w 0x2ea25d5c5e3044e 0x2eb61138ba98bc6 0x90c1208b8b1709 0x163c02683d69717) (w 0x804111885703b6 0x1c8c3a08b8b050a 0x215e22385330e52 0x2ebe14286eb0e41))) (q (q (w 0x1d525d8c0290b41 0xd4416547558e4e 0x19b40e982ca9767 0x180a5dac59b0b42) (w 0xab45d94bb7844e 0x1dcc2cf86eb03a6 0x180c3ee8399073e 0xb3a5d9c5e31752)) (q (w 0x4ba5dcc12d03aa 0x1c841424bbb8052 0xe641d882230dc2 0x27925dec59b0b3a) (w 0x101442b836b0762 0x3f45de85e7073e 0x1f4097812d016a 0x2e2c5d385330886)))) (q (q (q (w 0xe644f2485788de 0x1bec2024bbd8736 0x2e942ce810d0bce 0x2efe2f3859c8df7) (w 0x168408683b10df1 0x4bc05a8bbd174a 0x1c6237cc07d025a 0x2f0e1838bc18e2e)) (q (w 0x2da4429847910ad 0x14fc3e887fd06da 0x2f1631686be90af 0x16d43bf83450d3a) (w 0x165c394894b03a6 0xf1c4f2846f0df2 0x2384429811909aa 0x223c5d587d10ffa))) (q (q (w 0x2d5237cc26f04ce 0x2ed420e840500fa 0x215c43586f90692 0x14bc29f85331756) (w 0x223c3fe88e10886 0xb142b585650cfe 0x215e39284048df3 0x8942f185fb050a)) (q (w 0x14cc29d86a9170a 0xb425d5c69512e2 0x19c25dac2430482 0xe7c5d78bc78606) (w 0x8941ce87dd1102 0x1a544b88bab170a 0x2f2612182ca9757 0x252a5a7c5e3169d)))))) (q (q (q (q (q (w 0x186c32f88870fee 0xdbc18b86dd0d7e 0x2e14350826506da 0x76a3fbc2250d2a) (w 0x2eaa0bbc17702ea 0x17bc2fd87f708f2 0x1a544b885330d52 0x119c5a782c50abe)) (q (w 0x1ac23fbc56b0886 0xecc3784bab844a 0xc5c5a84bcb8bf6 0x17ec20e8a9c96a3) (w 0x15943fb86f8953b 0x1fde02585b48df3 0x2f3612282411549 0x2f3e03880d7025d))) (q (q (w 0x2c525e8c58f0b39 0x2e2425684b30766 0x259455082be9713 0x11342d84aa185ca) (w 0x1c45dd4bd3888e 0x1fde02487f69777 0x16725eac66d0599 0x2ed40eb866d174e)) (q (w 0x5ea5ebc12d1772 0x166a102c205174e 0x6f44e14bd98b1e 0x2ec60c68bb09387) (w 0x2a86550867f10d5 0x23825edc4690e99 0x3145504bdd8cfe 0x2a86096812f01de)))) (q (q (q (w 0x214c41d86cf109d 0x1c8c286872897bf 0x2f74550823f050a 0x2a860c0822303ae) (w 0x16825f0c4291751 0x1b9a5f1c4230852 0x1afa5f2c74d018e 0xa14316820106b6)) (q (w 0x1cbc3928785170a 0x1cac20287490cca 0x2eb45e8859d0bce 0x14ec2738aa117c6) (w 0x221c36788548e4b 0x5240514aa1911e 0x6345a580470293 0x2eb437d4047816a))) (q (q (w 0x5dc05a804717c6 0x1c9403b812d025e 0x1584273853f0a76 0x13a405c849e808f) (w 0x163c31640b9894a 0x1af45e184450ce2 0x2d43ac80b90d82 0x4b409787210d3a)) (q (w 0x75c5ee8285175e 0x2e65ce82b30446 0x18b43c387131385 0x167433286bd088a) (w 0x81405c8ba517a2 0x2e62b48b9d174e 0x2f7c023856908f2 0x5de1628aa10df2))))) (q (q (q (q (w 0x1c8c07e80f30dc9 0x75c0c68285025a 0x2ee237dc1750446 0x19b42f38bbb1676) (w 0x2eb40bd859d0b42 0x5220bdcba517c6 0x3cc37286f30126 0x1bec096812f01fa)) (q (w 0x5ec0ba81d7031a 0x1584273853f0a76 0x52616481da8127 0x1af43c084450c59) (w 0x3cc3328bbb0dce 0x2f442ce85a1174a 0x2e9c10286fb17ae 0x15a423c817b9716))) (q (q (w 0x2a840bb8b8b0126 0x24a0bbc6f9058a 0x19fc42940939716 0x2e2023c093008e) (w 0x15a423c856902f6 0x11e37c82c5008e 0x21542cd833912a9 0x11c1cc839f111e)) (q (w 0x11e37c84f702ee 0xfc2049c4291759 0x1dfc5e240b98096 0x179c4a58729068a) (w 0x2f8c2ce8bd10cca 0x2edc38f877a82ef 0x179435e417b8bc6 0x199435e42058bd2)))) (q (q (q (w 0x24c1a28b2c8de7 0x19944f546fb82f6 0x81437d859d17a2 0x19940bd859c8df7) (w 0x111436186bd068a 0x2f9237dc41f0df6 0x108c1f940b98172 0x634096812f0172)) (q (w 0x14ec049817703ae 0x9bc133856109ce 0x1b02049c7fd11c2 0x5de1a280b98d3a) (w 0x252c2cd84450de5 0x2dbc254817702f6 0x75c09786851146 0x24c2b4841f0df6))) (q (q (w 0xb1433f88e10ffa 0x11c13782670df2 0x1bd429f810c8127 0x2ecc096877302ee) (w 0x166c0eb8bb702f6 0xe7c1fb84010b3e 0x1f7400280070732 0x99c137809307f6)) (q (w 0x166a023c2c5008e 0x143420240938852 0x3cc07e836b09fa 0x1a14451417b825a) (w 0x10062c787f687f7 0x14ec2b484450d79 0x1bce2f18bbe89fb 0x17f437ac2250d55))))))) (q (q (q (q (q (q (w 0x1c961a283728df7 0xfc23acca0b0d55 0xd0c1b949c388d2 0x11e41f94aa1862e) (w 0x17f44c586fa9677 0x1be42878046974f 0x1be60e482e2808f 0x28da5aac07116a9)) (q (w 0x19fc4664bad80ce 0x2ede023850f1767 0x11bc1f78bbb0771 0x2ee626a83c700fa) (w 0x2d40cb8ba506d5 0x1c1c096812f1776 0xf1c39e807d07de 0xacc25384d51772))) (q (q (w 0x76a253c8790fda 0x9bc2534bb9804e 0x32c05f84ac894f 0x1c040cb8ba49777) (w 0x2e9638e87190dda 0x14fc5a580671409 0x2f3c43c87ed1776 0x6c45e24bbb9456)) (q (w 0xab41b982cb060a 0x2d5c5d287870682 0x129c5e78bbb16b6 0x15942b5852f0886) (w 0x2314159826704de 0x1592182c8790fda 0x2d5e3e284a78a7e 0x2d541b54b5b972a)))) (q (q (q (w 0x3cc5d688790fda 0x2e56237840496ab 0x21e44628b550a66 0x15942b58a4d0886) (w 0x1da2182c30516b6 0x2d56008801b002e 0x11c1628bb70609 0xc161138baa808f)) (q (w 0x2d6e0c6807103bd 0xfea5d2c34d06e9 0x2eae28783fb8cfe 0x2eaa5dbc52f11d9) (w 0x4641714bab8a12 0xb8c02f84d49777 0x2f1629784ce977f 0x1bc25c3c865170d))) (q (q (w 0x2f125ebc41d0842 0xfbc2b280ef078e 0x1f41d684e3025a 0x2f162508bab0abe) (w 0x166a3c0c7810c59 0x1afa5eec5e30bce 0x6a45a64bdf8d3a 0x2d74202871d0a6a)) (q (w 0xfec0ee8b41169e 0x2d40c3836b0dda 0x4bc0ef81dd0092 0x1f45de846f025a) (w 0x2d6c2b585650886 0x2f145d580471682 0x26424280ac808f 0x2d0630d89f88a6b))))) (q (q (q (q (w 0x2d3620e842111e9 0x2ce45cd8b711305 0x1de43004983979e 0x2d341178bab8e92) (w 0x141c2b589710d52 0x225a5e2c69516de 0x1a5427e8bc50d0a 0x18b25e2c879118a)) (q (w 0x2f145d94be38f0e 0x12aa023c2c5008e 0x12c5a58b1502f6 0x11a423783ef1306) (w 0x2d45e78b8f075a 0x5ee03e812d025e 0x1c72162c3170e49 0x16fa392c26704de))) (q (q (w 0x5ec44949838392 0x4400b877c82f7 0x5ea5d9c8ad0036 0x22ac43887e70d0a) (w 0x2282023c047114e 0x5dc4a5417b8a12 0x2f1624a84aa8fcf 0x76a5f3c3b107dd)) (q (w 0x5a41c84be98362 0x143c4744beb8546 0x14ae208852a97db 0x2e6c5b88bcf0dcd) (w 0x14ec29987489737 0x14ec299874c97df 0x2dae24a8b6a97e3 0x15925f9c0d316e9)))) (q (q (q (w 0xa3410f4bf58a0e 0xf1c26a428d8532 0x214a5fcc0ef17ef 0x19e40234bfb81f2) (w 0x2c741888a10808f 0x2c7607183a29423 0x191a5fec6970d51 0x2ffe2ce8aa503a6)) (q (w 0x300614780970159 0x2ffa601c0f90f81 0x2cea5ffc58f0c3a 0x1a40964b3b80f2) (w 0x301e5e68374980b 0x30261d485fb0b35 0xf0a605c7010325 0x6040fb4437886e))) (q (q (w 0xfac03483d6981b 0x2f4c2b44c0f87e6 0x1de639d877897a7 0xb3a608c1b50595) (w 0x1bb42518c13836e 0x16c260ac71d0e32 0x2f4c60bc4450882 0xe6c1cc83ea97a7)) (q (w 0x2bc01680ac9833 0x9d613a83769837 0xb7229ec53d0ad1 0x8b40c94c1d837e) (w 0x30862af86dc983f 0x308e1db80d70965 0xf72612c3230d55 0x309e02e845b0996)))))) (q (q (q (q (q (w 0xb6a614c4790ad1 0x18743224c2b81de 0x30be2f88646985b 0xcd4585828d1121) (w 0xeb45084adb95b6 0x12c633584b09863 0x14c1ef4c338b36 0x30d626884d30aa6)) (q (w 0x2b6a028c05115d1 0xf2c2d84adb8d9e 0x2ac44754ae98c3e 0x3bc16d81a71563) (w 0x16fa61bcae1067e 0x2c4a61cc5bd0b72 0x38c3b34c3b867e 0x16c0e740e381ca))) (q (q (w 0x30f631186bc839f 0xdaa61fc22d1751 0x101443980f501fe 0x112c2284c418e9a) (w 0x114631183c90897 0x310e349867709bd 0x64c622c7010e99 0x14fc5b487b2988f)) (q (w 0x1e456a4c4994b2 0x2bb607d8aec9897 0x2a22626c5230d65 0x5bc53d4c4f80f2) (w 0x314628a89ce94f7 0x12ba629c11b09a5 0x142c4d34c558dde 0xc9c182837698af)))) (q (q (q (w 0x139c27684ac860b 0xe741cd8a3498b3 0xe7406c84ae98b7 0xe745a34c5d8732) (w 0xd241664c5f8732 0x318e34a867098c3 0x1e40fd829d0f35 0x3440944c6580c2)) (q (w 0xfb623383ec98cf 0x31a61cc839b07dd 0x318e1cf839d18c5 0x21b2635c0df1261) (w 0x223a636cc5f0d0a 0x2822637c67d18c6 0x21b2504c3990736 0x20f41538c5d18de))) (q (q (w 0x31c6190896c98df 0x17bc303859b10f1 0x166a639c39f0732 0x162263ac39f0732) (w 0x59a63bc6cd0916 0xe6c2614c798136 0x119c1f54c7b873a 0x21e263fc58918fb)) (q (w 0xe644ca4c818b3e 0x1b642c44995873e 0xe7c1cc859e9907 0x31e62ab8c78990b) (w 0x3202643cbbd100d 0xe7c1cc81810d06 0x69c581887c9903 0xbc40fe81f30b9e))))) (q (q (q (q (w 0x221c4038061053e 0xe6c5948bbd07de 0x320434188790732 0x31bc4114c818cfe) (w 0x1a044364c6f9902 0x297c42a4c8198ba 0x3226447883d18de 0x32225a3cb4710d9)) (q (w 0x135c4384c898cfe 0x322463888229917 0x20f66378855107a 0x21b2637cc5f10d9) (w 0x23c01e4c898cfa 0x323e241858a991b 0x3246268845b09a5 0x2d7a495c4db1255))) (q (q (w 0x9e41ba4c93854e 0x325e1ab8c92992b 0x3266266805d09a1 0x2ae61cf839b1571) (w 0x163264dc0790259 0xa843304c7d98fa 0x11dc30d879b110e 0xfac2d8846708f2)) (q (w 0x32761cf83990736 0x21f264fc539126d 0xca44b74ca18b6a 0x329630e89329947) (w 0x326a653c29f0cc5 0x153c27a4ca981f2 0x32b61a483709957 0x31824d9c3271365)))) (q (q (q (w 0x32be0808c61854e 0x9fc658c47b0c91 0x32d634a8a769967 0x321a65bc27b0c91) (w 0xa9c48b4cb98ba6 0x32f618883729977 0xb8a65fc3df0999 0x119c2c44cc1867e)) (q (w 0x250a662c52f1987 0x330441e4cc78d9a 0x332e279855c9993 0xb82666c329158d) (w 0x102c2ae4ccf838a 0x334638681bc8abb 0xe6c0d381c51941 0x1c42650c83d073e))) (q (q (w 0x173c4434cd38eae 0x714132864303ee 0x1840c08825107a 0x30641f7859f0b36) (w 0x201c1cf83990736 0xc241b94cd5932a 0x1c5418982a90ce2 0x92c0c781b90e16)) (q (w 0x21f458185b10b3e 0x320443c899519aa 0x22043ee839d0736 0xb041cf8399000a) (w 0xc0c5e04309907a 0x22043ee8bc306e6 0x1f7641e82c1000e 0x6e41378cc906e9))))))))) (q (q (q (q (q (q (q (q (w 0x1f74100871b0e1e 0x20f41608007000a 0x1ad4338824b034e 0xe741cd85b10b6a) (w 0x130c25f80ef073e 0xc24438839d0736 0xb841738c868fbb 0x3bc41e83091046)) (q (w 0xc240e28c868613 0x130c3ee887d107a 0xc26438839d0736 0x1e6c2cf82a11819) (w 0x21e4634806100f2 0xe642e781c50d02 0x2ef4403883d073e 0x180c35086dc8fbb))) (q (q (w 0x167c2f7822d0cbe 0xfdc1cf839918ea 0x1b721fbc8870d0e 0x32e464e865d18e6) (w 0x1c2c3ad83f710f2 0x186c12584670372 0x16c42da8c190542 0x21f463480790f36)) (q (w 0x2ef444388070fba 0xe6c26b88751412 0x20f4160839f000a 0xc26184836d0d0e) (w 0x2d1a1fbcab9110d 0xc261cc839d0612 0x3ec16d83630f75 0xe6c2618ca101de)))) (q (q (q (w 0x1b7641e82eb073a 0x221c2e98c6518d1 0x21c426b88751412 0x201c17586dd1942) (w 0xc2442a883d177a 0x184634475b98de 0x20f4175829f03e6 0x1b7464588748f37)) (q (w 0x201c62f886d1412 0x21546368823132a 0x1b763ad88790612 0x328464281810f35) (w 0x265440386dd110e 0x1d6c43c8c6d1046 0xdca184c30910aa 0x243c16746dd8646))) (q (q (w 0x4400d876c8eb7 0x18da3cdc89d002e 0xa1c49c47dd84ae 0x10a427384049273) (w 0xd441aa894a9573 0x2f060808c9a968f 0x16c42da824b0371 0x1aa421183ea981b)) (q (w 0xdaa632c5f708e2 0x32aa066c0cd01c2 0x243c1664c6d8a3a 0xdac55c490f8202) (w 0x1ab415c86ab004e 0xb40f94c6f856e 0x1e7415c402d806a 0x31ce07d84c08f3b))))) (q (q (q (q (w 0xa4c0fb4c818926 0x1fd2149c0810336 0x1342614c858b96 0x258a643c10b059e) (w 0x1672645c549069e 0x13dc4b84c9d8be2 0x32ae1d6859e9943 0x1ff24a6c11b1299)) (q (w 0x1a0c33f87ed18a2 0x4a23f6c6850fc6 0x1840fe4cb981de 0x322e07d8c8a9993) (w 0x4ba496c92d0981 0x4042624cd580ee 0x336621283ea99af 0x1af266dc52f151d))) (q (q (w 0x244a66ec6950a72 0xcbc3ea4cdf8a0e 0x5d40bc82b70fda 0xf72670c7ed0faa) (w 0xaea671c5bf08ba 0x338c3fa4ce581a2 0x33a6188895499cf 0x1f540bc81751435)) (q (w 0x8ec30b41758fda 0x19f43f14179887a 0x5d667087fd02ea 0x19c23eac4550b19) (w 0x115c31c47e38d36 0x198a22bc65b0cc6 0x162a3f6c60d090e 0xc441c747fd8916)))) (q (q (q (w 0x1d4e1cf875299c3 0x16423a8c39f0ea1 0x178c55c4591873e 0x2f2e2888bca9573) (w 0x2d4a579c2e515e5 0x1b4453d4b538bc6 0x2e9e1118ba694f7 0x1142295c4070a55)) (q (w 0x2c04344518a8e 0x340764085810a 0x107c5eb400d81d6 0x3ae20f8a9c810f) (w 0x1142076c5111699 0x62c49d445188d6 0x13e42828404953b 0x5d40678b8089f3))) (q (q (w 0x2c9e593883a969b 0x13e25c0c1910575 0x5d44e584af019a 0x126c07a84c2819b) (w 0x161a675c3cd17af 0x29ac3ce4ced89c2 0xaf415c818f0cd2 0xc0c1654cef82ea)) (q (w 0x26442d94cf18602 0x1ac24c8c2450486 0xf342d84cf38be2 0x4aa67bc58f19eb) (w 0x231c5aa4cf98202 0x33ee33584ac96ab 0x166a67ec0f50981 0x33fe33583a90be6)))))) (q (q (q (q (q (w 0xb3a072c0e51639 0x12aa157c105055e 0x65a58ec51113de 0x11e42b54d018446) (w 0x11e43d54d038a1e 0x17c443f4d0588ee 0xd5c4b14d0791b6 0x2b1a084c1090a92)) (q (w 0x8b430149639316 0x262e335859f0b36 0x5c008801b0039 0x1f542c34d098f52) (w 0x12cc1d78b148fab 0x5d435385f7095a 0xd8c17582da9a17 0x13a427685629a1b))) (q (q (w 0x90412586489a1f 0x30f63338c3c9a23 0x2a6c3c884a9133d 0x6524cfc18b0be2) (w 0x5d438086e700ce 0x1d3e276874e9a27 0x345602d805f099d 0x167421285f51295)) (q (w 0x1af268bc1750b3e 0x24b268cc69b0a82 0x130268dc0fb0a92 0x1afa2a1c0fb0a86) (w 0xed42574d1d9212 0x15042a3894a9a3f 0xaa447c4d2182ea 0x349607d812c9a47)))) (q (q (q (w 0x349e2b4841f0ac9 0x2ab24f5c17513d5 0x5d43ef4aad82ea 0x2c8e0ba8b228fbf) (w 0x22370c1750dc1 0x5d4372400982ea 0x2c560ba8b148dcb 0x1b9a1b5c17506d5)) (q (w 0x5d437646e782ea 0x1c760ba871c8ddb 0x1c6238fc1750e3d 0x5d4375471982ea) (w 0x1c560ba87148dd7 0x21ca106c1750419 0x5d45c4487382ea 0x2d2e0ba8b4a9713))) (q (q (w 0x252a3f3c1750fcd 0x5d45e1494b82ea 0x1c960ba87249787 0x2e6a5d7c175175d) (w 0x5d45f24b9b82ea 0x128e0ba84a297cb 0x310260ac1751829 0x5d45a34c4182ea)) (q (w 0x1e760ba879c968f 0x166a0bac17518dd 0x34a64a58c6f8752 0x34ae37687110375) (w 0x1c723afc72b0ebd 0x172c2df4d2d8dda 0x62c4064d2f838a 0x1bb43824d31914e))))) (q (q (q (q (w 0x6e269ac1951a67 0x192269bc7190e1a 0x5c3c54d3988ee 0x34ee45d801b0022) (w 0x1c9269ec36b0809 0x34fe1b983770682 0x3506167866d0b65 0x350e0da83551325)) (q (w 0x198a6a2c11309a1 0x62c15d4d478c0e 0x7ec01881f49a93 0x27d60bf89f49a97) (w 0xadc15c80271a69 0x8e411983909a6b 0x24cc12589929a9b 0x144427f8b471296))) (q (q (w 0x19126a7c32d0636 0x354631186bd0886 0x354e2a383c9097d 0x170a6aac18f056d) (w 0x18b20e3c1c707b6 0xbbc16f4d57848a 0x23e619088f89ab3 0xb326adc3a71a79)) (q (w 0x31ca6aec2a70202 0x19d44634c738a92 0x36425783ad1abf 0x1a3461c4d618926) (w 0x35844564d638bda 0x35866b188bb09b6 0x20cc6b086771139 0x267c40b4d618cf2)))) (q (q (q (w 0x1744471889d11b6 0x19cc33b8b550b9a 0x20cc6b086750d26 0x105c209840d0cf2) (w 0x27da6b0c38106fa 0xeb42f586b309ee 0xa8c4cf88da9ac7 0x9940ef807b0f52)) (q (w 0x7142e2499f8316 0x16fc0d381dc9acb 0x17126b3c07b0bda 0xc6c4a54d69834e) (w 0x178431289710a66 0x17e42b1844d1106 0x16fa6b5c5070bee 0x177c4cc8d6d834e))) (q (q (w 0x35ac471867b16aa 0x236c23b8d390c96 0x104c20685ed04ca 0x35be6b08817082e) (w 0x19642e38b8d16a9 0x3424247847900f6 0x17b440b8d6f0546 0x104c69d83810bd6)) (q (w 0x3326b7c417081a 0x1bc22485f3162a 0x284c69c864b00ca 0x11e444185e107e6) (w 0x35ac4714065875a 0x231c69c864b0cf6 0x342446d847900ca 0x9946b7829d053e))))))) (q (q (q (q (q (q (w 0x105c20684131a76 0x141c35988e280cb 0x236a037c5eb09ee 0x11dc066c7a90546) (w 0x3bc6334d6b88f2 0x69c4c9884c9adf 0x231c2e585bf1a5e 0xcfc2f6864b0be2)) (q (w 0x35ce34088c69ae3 0x9946b84d758be2 0x104c14e8d0908f6 0xa7c46d840d082e) (w 0x27de1d689f69ae3 0x19ec27b889d16aa 0x35c447186b30cfa 0x17ac20b8413081a))) (q (q (w 0x2d526b8c38106f2 0x19f433d889d1ac6 0xe0420b8413081a 0x359c6844d6386f2) (w 0x103413282a30b8e 0x16226b3c4170826 0x24cc297863d14c6 0xfc4233869511da)) (q (w 0xcfc2f685c5078e 0x236c03e81dd034e 0x1944cf88c71ace 0x205c1c0837f04ca) (w 0x1966b188e31ae2 0x1f40ef818b1ae5 0x298e0c581de933f 0x205c032899f1139)))) (q (q (q (w 0x20ca032c2651ae2 0x358e032899f8d0a 0x17b42df805f0b79 0x72c55385c49acf) (w 0x124c51a4d718bda 0x22741e383db115a 0x4042698bb29aef 0x69c0f3825905a2)) (q (w 0x10342f68d770b8a 0x359c19f84170826 0x238a12ccd71109a 0xafc33f80c51516) (w 0xb2c0ec866f0302 0x9940d381e7102e 0x13826bbc84d1066 0x9646bb85c507b6))) (q (q (w 0xcfc2f68d671ae2 0x31fc45d4259913a 0xeb461884f70a0e 0x1a0c33f8b5511c6) (w 0x104c20683dd098e 0x22ea263c3c7082e 0x30c427b850718fa 0x2d541d6867f11c6)) (q (w 0x104c20684170d06 0x79c0e64c7d878e 0x17b463e85c518ff 0x16f26b8c2c10432) (w 0xdf42f68d7118fa 0x358c44e838106fe 0x34226b8c0651066 0x99414e829f1a0e))))) (q (q (q (q (w 0x341e20b8413081a 0x131e2f684c70b89 0x35c42638d070399 0x238c44e82190582) (w 0x9643418b550cfe 0xde41bf83811ac6 0x105c032883306fa 0x341e6b08413081a)) (q (w 0x7146b8ca81102d 0x1332263c4c7034e 0x14bc2a48bb318fa 0xd8c3e584c711da) (w 0x19fc4718d07109a 0x104c206826504b2 0xdfc1be833f082e 0x20cc6b083790702))) (q (q (w 0x1966b1889d00ca 0x34e212cc1b11325 0x1e409744c78c3a 0x1762683c0d918fb) (w 0x3424683889d0d02 0x194343829d053e 0x35862068413082e 0x14fc5d984d71175)) (q (w 0x19f447188ed1626 0x358e20b8413081a 0x13dc5aa818b13b1 0x104c20686b30cf6) (w 0x22726bbc5eb082e 0xd8c3e58d631442 0x358440b8259109a 0x358603288d1067e)))) (q (q (q (w 0x77430e80770199 0xd8c42681b11266 0x194468833f04ca 0xafc2d185da819b) (w 0xdf440b8a55018a 0x358441980650d0e 0x329446d45a386f2 0x19fc47185a3053e)) (q (w 0x234419f8d611066 0x3343e545a380ca 0x205c2c58d3b0a7e 0x236c297829f0cae) (w 0xdfc19f8ca511da 0x103420984170702 0x3362d1806511a2 0x12cc46d85991575))) (q (q (w 0x35dc4ec8817053e 0x22745aa883301b2 0x19f433d867f09ee 0x33447185a38d66) (w 0xde41c085eb04ca 0x23442068413082e 0x9942d140cd80ca 0x105c1bc83810bd6)) (q (w 0x194468840d0826 0x7742d783f086f3 0x342440b846700ee 0x236c151829f0cb2) (w 0x99434a8ca50d7e 0xe0419f85eb0bda 0x23442068413082e 0xde447180cd00ca)))))) (q (q (q (q (q (w 0xde630e8c2e819b 0x19603288d104ca 0x1dc33c8a631065 0xa8c14f8d09102e) (w 0x105c132806511b6 0x19cc471840d0826 0x237c6af80cd11be 0x3640954065819a)) (q (w 0xb8c1c0c0ef019b 0x7740d381b1109a 0xb7442645a380f6 0x227232bc1a70362) (w 0x1a0c34088330b46 0x103413282a31a12 0x205c03284170826 0x237e1f385b68b47))) (q (q (w 0x77446d861d0c92 0x205c03282650cae 0x298e1c488c70b46 0x34ea617c07d102d) (w 0x5a43e544c7898e 0x1af4188853f071e 0x141c30e869512e2 0x19ec4714d5f913a)) (q (w 0xc446504d5f9abe 0x1af26b0c8e3071e 0x187434a8649198a 0x5bc33d88e31ac2) (w 0x342a662cd5f1176 0x77c0d98833056a 0x1ab403e8a810d06 0x14bc221858909ee)))) (q (q (q (w 0x2aec32486bd08ce 0x220c2f0861d0d2a 0x227440b88db118e 0xe1c33d88e3098e) (w 0x104c2068265198a 0x84c1528065082e 0x231c2d188db0432 0xa96463868114c6)) (q (w 0x772263c5f91295 0x62c5bf45a38362 0x30bc32b81dc94c7 0x195e40b806504ca) (w 0x227441980d91aed 0x31362f58c4d0cfe 0x33160c582e51065 0x30bc2d181df109a))) (q (q (w 0x195c152881704ca 0xb740e782de854b 0x195e35d82d0839f 0xa7468482651961) (w 0x187420684170826 0xa96152829f11b6 0x26be34982ed135d 0x20cc44e818b1401)) (q (w 0x17245aa86790cee 0x205c209840d082e 0x172615288d10ba2 0x30be0ee81a705b9) (w 0x30ba6afc16f0b19 0x9942e4884d05da 0x174440b807d00ca 0xaf22e4c2a511a2))))) (q (q (q (q (w 0xc445634d6381a2 0x35e6080812c9aef 0x136c4d74d7b915a 0x30e41ee88bb0dae) (w 0x17242df85bd1ace 0xa9446884130bda 0x26be1e385c08b93 0x16f26b3c1010eb5)) (q (w 0xa743d44d7d8bda 0x26ec1f8881700f2 0x35fc1e385bc9aff 0x205c6b68a809b03) (w 0x11ec3d4829d1b07 0x35fc233865911b6 0xa9446885eb04ca 0x23442de83c70bda))) (q (q (w 0x59a6c2c5ed054a 0x16c02b8d8782da 0x1d6c0e687cb0a5e 0x8640d381e713ba) (w 0x16e426810100ca 0x17126c4cc9b1a11 0x17b415288d100b6 0x69c0f38d7080b7)) (q (w 0x234413285c51ae3 0x362e6c285ed054a 0x35ea6c6c2651ae1 0x27941d6889d09ae) (w 0x342440b8b5500f2 0x1034151829f0b8e 0xa9446884170826 0x227467088fa9af7)))) (q (q (q (w 0x1a0c340883305f6 0x1ea414e816f0bbe 0x22ec6bd88db08f6 0x362c1e38d7f1ad6) (w 0x17246c28065109a 0x1a0c17d8d6099c3 0x5bc2ef858d0cf6 0x236c23d87a9053a)) (q (w 0x1946bf846719c2 0x22726b0c5c91b0a 0x77c1d6818b133e 0x205c5aa807913ca) (w 0xa8c14f85c71a12 0xa9446882651ac2 0x103420984171b0a 0x69c4ee4d61878e))) (q (q (w 0x17b42aa85c50f96 0x1c7c2fb8be29af7 0x10340b78d889b17 0x31fa6c4c4170826) (w 0x2ecc6bd85c51a2a 0x213410c8d6100b6 0x36142f682a511a2 0x33842068413082e)) (q (w 0xf1c6b58d7e80b7 0xa9446885ed0b8a 0x105c02d8d3b1b1a 0x16e6c2840d0826) (w 0x28be17183c7145d 0xb8c41983811139 0x177c03e86830d02 0x205c2e480651b1a)))))))) (q (q (q (q (q (q (q (w 0x77c6628c2e98ff 0x31fc2e38b5500fa 0x23440328265102e 0x10342098417054a) (w 0x35fa02dc05b1b0a 0x342446d8c2f88f6 0xf1c02d829d053e 0x105c6c28d8d0b8a)) (q (w 0x23442f6840d0826 0x30bc684405b854a 0x105c209840d053a 0x1941c482dc985f) (w 0x1961328d7100b6 0x1c621c4c0d11539 0x36409584a30632 0x20cc47d81830312))) (q (q (w 0x220c2f0889d0d06 0x195454081a90bbe 0x1f40ef8065109a 0x205c13285c900b6) (w 0x16c32a85df0d02 0x2b2461740658b92 0x195446d806503ce 0xa94468805b0bda)) (q (w 0x236c23d8d8080b7 0x17b414e829f1a12 0x105c15288d100b6 0x9946c1840d0826) (w 0x16c15288d10bda 0x19633f88e280b7 0x22720f3c1050981 0x172624982a58d0a)))) (q (q (q (w 0x209419480651065 0x16c432826506ee 0x19560d38a8080b7 0x1d32412c4431a79) (w 0x30be37385010a26 0x77263fc66f12e9 0x19f444e4cc59ad2 0x34262f6888499c3)) (q (w 0x28d268ac9590595 0x35860808b7396e6 0xf726b5c3211065 0x284c6704d7189b6) (w 0xeb41908b209af7 0x17b46b24d7f81b2 0x360e15a84b29b03 0x231a6c2c2e705b9))) (q (q (w 0x126425f4d8d8d06 0x8a4117859c9b1f 0x364e08c82da9b23 0x2c8a6cac8f711d5) (w 0x27a26cbc2a90556 0x1b9c5f849e98a0e 0x22745c788c69b33 0x367619f88ec9b37)) (q (w 0x27c265fcc99197d 0x3bc1714d9f867e 0x2ac26d1c33f1b43 0x1c0438c4ab1879a) (w 0x1aa26d3c1931b4b 0x21326d4c69709fe 0xd3c1a487cb1b26 0x46426a4d93867e))))) (q (q (q (q (w 0x30ae19f8c2a9b57 0xf7a6d6c71f0f0d 0x3645904daf80be 0x36ce310894a9b63) (w 0x20ca6dac2b506ed 0x19cc4718679196a 0x20ca6dbc677113a 0x14e44d04db992d2)) (q (w 0x36f61d68b189b77 0x1c426dfc3491949 0x22226e0cc0d0dda 0x11dc6164dc3865e) (w 0xf345c14dc58be2 0x87410989c09b8f 0x29dc419421380b6 0x23ac3358cf4843b))) (q (q (w 0x372623b85669383 0x372e2fa85f31295 0x59c6e6c05907bd 0x163c0c58c9c9b9f) (w 0x37461888916993b 0x1034359867d0a51 0x12ba20bc5eb082e 0x27dc44e4dd3875a)) (q (w 0x3744359867d09ee 0x375e287856a9bab 0x376603284671176 0x1f2c2aa84d7099d) (w 0x3bc08080f9115a 0x69c523899e9bb7 0x26ec44e83c70b8a 0x231c40b807d171e)))) (q (q (q (w 0x119c32d85c70b9e 0x17ac46d85ed0cbe 0x374420b499f80b6 0x37562f58dd49bbb) (w 0x2fc41f880730945 0x24cc47b82cd0b5e 0xa9c44185e11326 0x3540648c149bbf)) (q (w 0xe4418882b91aaa 0x5a46ef833f06a2 0x23fc6a186710f96 0x375447186951812) (w 0x163c6ec8833054e 0x220c2f085d3118e 0x234445d848f08ce 0x17b432f84130cb6))) (q (q (w 0x23fe206805b0bd6 0x1c8c1a88b630dc9 0x2644142802b175e 0x76c1f983d10446) (w 0x6c403e89bb03ba 0x123c05088ff102e 0x220c2f08413081a 0x16c468865f08ce)) (q (w 0x236c43285eb0bda 0x23fe26788ac850b 0x14fc20081911695 0x15a409482bd0a72) (w 0x377418882ab01a2 0x105e45d8883082e 0x105c5d7c96911c5 0x174c6ec88c71066)))))) (q (q (q (q (q (w 0x197c45d865b08ce 0x105e02d85eb0bda 0x3764419867b175d 0x22ec14284170bb6) (w 0x17b432f865b1b6e 0x234402d85eb11b6 0xeb46ed889c850b 0xfcc2e988c7025a)) (q (w 0x1e423383f1078e 0x196c32f848b0f52 0x105e2f585ed00b6 0x105c5d7c6830bb5) (w 0x17ac2f6865b1b6e 0x1d3c35e441780b6 0x3242d786710012 0x238c09582cf0d2a))) (q (q (w 0xec444e867d1bb6 0xf1c441858f075a 0x1d3e15383cd07a2 0xd440c484a30e31) (w 0x76c167899104e2 0x205c0d885a304b2 0xa9c3a788c70ba6 0xfc41f984171066)) (q (w 0x119c32d88830bc2 0x122c3d4807911a2 0x16c2f585ed0cbe 0x22741d68d8c84b3) (w 0x1e423383f30d0a 0x17b432f848b0f52 0x105e46d805b0bd6 0x84c266833f176d)))) (q (q (q (w 0x227433e84d711c6 0x174c17588c7075a 0x16c2f585ed0cb6 0x1a04371889c8427) (w 0xf3445682130bb6 0x20cc1f883f3078e 0x1e412c884d082e 0x2344142848b0f52)) (q (w 0x196c32f8467133e 0x219402d85eb0bda 0x335a109cdb711b6 0x8a438c42598a72) (w 0x48c251893b0572 0xa9c44185e100e6 0x19742338dd6850b 0x105e2f585ed00b6))) (q (q (w 0xfc23a7c0f30251 0x141c6184991878e 0x1b3c6dc88e2933f 0x236c43286d91176) (w 0x1b6420b88ba99af 0x236c43286cf11c6 0x4ac05f8670882f 0xec437380c90556)) (q (w 0x307c2cd40bf87e6 0x267c1524c1f8b3e 0x231c4b4883305e2 0x22ec36788e30ba6) (w 0xaa415b4d438db2 0x36e63a183d69b1b 0x2ebe6db85a7175d 0xb7c2e480ef0981))))) (q (q (q (q (w 0x30244be45c985ca 0xf2433584990c5a 0x213408082590982 0x23b419f824f0b92) (w 0x231c023853919ba 0x335c5d788d10b8e 0x220c2f08d43102e 0x22ec36788e3082e)) (q (w 0x105e46d88650db2 0x172629d86270d79 0x15925d7c07114a1 0x105c1094cd789f6) (w 0xdac39e83b88427 0x1a841b68c20882f 0x23fa610cdb70426 0x23fe1f883c7079a))) (q (q (w 0x1f2c0e3809d02c1 0x213408080f9115a 0x3bc47f88d11a12 0x122c3d48079025a) (w 0x119c2b885810afa 0x104c10c85ed0cba 0x5861b6805b0bd6 0x1e40968401017d)) (q (w 0x1c6438a87230506 0x17841628377170a 0x1aac2fe858f1106 0x2c8205fc6950646) (w 0x161210cc0d9075a 0x1bb22b8c55509ae 0x1e40968a510802 0x1d5c338847f0556)))) (q (q (q (w 0x2e144a5871d09d2 0x220c2f082c506ee 0xc8c35585fd0b1e 0x25c405f8c170d2a) (w 0x13a62c78c090646 0xfcc152c3ad0549 0x18a45d38d2c8b03 0xd24499837516c6)) (q (w 0x1d5e16288830bc2 0x167c1e585fd188d 0x284427f83eb0b36 0xb9c342889d075a) (w 0x1cc0348757109a 0x74444185e10b02 0x1606419858f1812 0x64a47fc5411a79))) (q (q (w 0x167c37685fd0e0a 0x22741d680d70b36 0x4bc05a84010d0a 0x231c2c78883025a) (w 0x334c6064a119066 0x1a41f3875708fe 0x305c604807300f2 0x1d5e4638a110b1e)) (q (w 0x28461d684ff1789 0x2e9e24c8541097d 0x1d5c2c04c47879a 0x174c46888c709d2) (w 0x22ec0e881610b9e 0x2d4696416191b6 0xc9c026834d004e 0x77c162812d025e))))))) (q (q (q (q (q (q (w 0x9e41bb8a8106ea 0x119c24589bb0f52 0x13a603e88830bc2 0x2e143abc6eb0ee5) (w 0xddc21482270c02 0x1a542f089710d56 0x1a0c4194cd3858a 0x164c1098cd30646)) (q (w 0x350e1558b4a99a7 0x36dc2d38cd30bb5 0x22ec40b84e90cba 0x17b446d805b0426) (w 0x1bb43924cd38bd6 0x291c52883770092 0x2d444185e10646 0x375603e812f025a))) (q (q (w 0x1bb4194872506ed 0x26ec1f9804b0762 0x2d403e88830bc2 0x69c3928a809baf) (w 0x12dc1eb85c50e8a 0xf1c46885e10bda 0x61c13781de9bb3 0x27ac25e88ac9bb7)) (q (w 0x178402584411bb2 0x376415289e49bb3 0x4bc6ea88331bae 0x376c34a82c5025a) (w 0x197446885c7118e 0x17b446d805b09d2 0x11fa152c07d0bd6 0x334c152447f8eaa)))) (q (q (q (w 0x308445d8161102e 0xedc2cf41618426 0xf5458142a5831a 0x151c3a647558366) (w 0x334e2a384049843 0x17ac2f684e90cbd 0x111c3a644e980b6 0x15ac2b484fb0a16)) (q (w 0xa437384e91176 0x4b4097804b016a 0x17844dd807d07e6 0x17b432f84671106) (w 0x1602274c05b0bd6 0x173c4688467017e 0x13a440b85d3118e 0x17b402d865b0cbe))) (q (q (w 0x84c0b088db0bd6 0x5865038816817f 0x11bc1f984230ad5 0x169c33d85da89d3) (w 0x160605f88e31b6e 0x20cc3738049148d 0x2fc45d480471762 0x1784299853b0a72)) (q (w 0x231c05a807d1106 0x1f9c3928ba49763 0x11a44f5869b0e92 0x376c5d881770ad2) (w 0x160446885c7118e 0x4bc09688830bc2 0x84c40b807d09d2 0x2fc47186cd1176))))) (q (q (q (q (w 0xa46cc458191b6 0x26ec1f985690096 0x13a42c0865d08ce 0x1f4096812f016a) (w 0x17842f686cd1176 0x236c02d88830bd6 0x160640b80bf11c6 0x119c33d867d1b35)) (q (w 0x17b440b85810cbe 0x238c46d805b0bd6 0x9c2cf4581817e 0x100405a86e70762) (w 0x163c441812d025e 0x128c5fb8c0c8fcf 0x2dec386888301de 0x1f9c03980690dce))) (q (q (w 0x163c44185e117e2 0x2dee29c88ad0a5e 0x11bc1d480930ad5 0x2ec65b78ce0974b) (w 0x2f9460684a30251 0x1f9c039806907ce 0x2ec43a4874d0e22 0x2f4c5d28b7b0ad2)) (q (w 0x238c44185e10b1e 0x1f9e33d88c68e23 0x1cc03486e50e45 0x2e2c11283f10506) (w 0xdd41b98b63078e 0x123c1a48d7d0142 0x342432e884d08ce 0x1f9c38888d10b9e)))) (q (q (q (w 0x17ac209840d0bda 0x22ec0e8805b1106 0x103646d88e30d9a 0x1e41f983ad19c1) (w 0x123e233848b0f52 0x231c24787111175 0x197c2e785d311a2 0x16040e8840d0cb6)) (q (w 0x236c10980bf11c6 0x2fe02d85eb0bda 0x12fa109c34517bd 0x35aa206c441187a) (w 0x9ec1bb848f8cfe 0x238a2c0c0bf102e 0x205c13d858114e6 0x62c3f34581817e))) (q (q (w 0x313418880d1057a 0x1a8436880651066 0x252c18089328e23 0x252c1148b7e8fcf) (w 0x107c44185e109fe 0x1c4455788e291b7 0x2ec60698c5896f7 0x111c4dd4c4d9296)) (q (w 0x17dc28886a89a13 0x36661e689ba9afb 0x13c40a3c1470959 0x1a9c180894b092a) (w 0x220c2f085f916f6 0x1af4311862511da 0x2fc38888e30d2a 0x192c18088da9b37)))))) (q (q (q (q (q (w 0x236e05f86a90d56 0x188c46d85f71b35 0x1a5447686bd0c4a 0x236e05f871111c6) (w 0x31325bdcb7b1175 0x18945bd86a716ba 0x178432586490bf2 0x2fc38888e31106)) (q (w 0x366e45d886511b6 0x313644185e11899 0xc0462682471501 0x17e431e893316f6) (w 0x22ec432871111c6 0x14543544b7b817e 0x1a546cd8b7b189b 0x219446d871111c6))) (q (q (w 0x188c3244b7b9176 0x35f45bd4d9b8886 0x238c34a88db1b36 0x2fc45d88650e22) (w 0x2dee6ba80be91b7 0x220c2f085031295 0x192c180841f0662 0x188c5bd86a90d56)) (q (w 0x1a5447686bd0c4a 0x2fc432871111c6 0x238a6bac89d102e 0x2274432871116f6) (w 0x205c45d858111b6 0xc74198894a9afb 0x192c2738625083e 0x35f435486ab0c8e)))) (q (q (q (w 0x178446d8d751b36 0x1c4447186951106 0x2fc45d858110ca 0x12e44dd48db902e) (w 0x15346cc87530ce2 0x252c3b0830706a6 0x25c427387490e52 0x9cc13488830bc2)) (q (w 0x24cc2f885f70c86 0x1a5446d863f0d7a 0x1604432871111c6 0x35d605f88171176) (w 0x2df409780710dd9 0x1cb41ad8bad169a 0x252c38e87150a8a 0x220c2f08d750602))) (q (q (w 0x1af42fb827304d2 0x236c31f89330d2a 0x1604432871111c6 0x342440b80bf1176) (w 0x1a5431f86430d7a 0x22ec432871111c6 0x205c2c088db017e 0x1a5428186a896fb)) (q (w 0x205c432871111c6 0x35d603e83f29a13 0x1c7468485170e91 0x220c2f088ed0602) (w 0x1aa46a8827304d2 0x1c4447186950d56 0x342640b80bf10ca 0x17846bec31d1295))))) (q (q (q (q (w 0x107c6ba4d999106 0x34242738d990846 0x2df46a886a90d56 0x1a5446d826904e6) (w 0x1604432871111c6 0x160645d80bf102e 0xd342b5871f165d 0xc44117806f068a)) (q (w 0xddc36f837516de 0x18ec44185e106da 0x1c466db80bf0abe 0x236e05f84770ac5) (w 0x2df638c81af0dcd 0x586471816119c1 0x1ea44998169163d 0x21942b5847d0c7a))) (q (q (w 0x1a8436d805b0e22 0x25c4188863b0abe 0x141c46d853f0f96 0x1f9a36dcdb7017e) (w 0x14ec36d82690c7e 0x141c4b888db0a66 0x17dc2fc88830bc2 0x2dec44e46db817e)) (q (w 0x58434a8a4f0db6 0x1aa20b0c8170b02 0x2cba2c0c69709ce 0x1b6e2b2856909f6) (w 0x1c4607a80ff06d5 0x1aaa3d4c3010d55 0x252c3f3c6990636 0x23441e38d80902f)))) (w 0x126454788db897e 0x293e0b080bf0d36 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(6,14228553877),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(22,6789194545579405975685),(23,846777897163235461),(35,1026920227353051177),(40,127558852092039),(45,1925297),(50,15772065916),(55,9445791415012325826645),(66,11275468937),(67,55531042119757),(69,68726255362065),(73,454917444675936324),(92,6308741179),(95,1925232),(102,46732801130504),(113,7859128219301800099880),(114,7859209291242790887558),(117,68726255394893),(118,68725181653069),(132,5838921759),(143,117658348609669),(163,414377900465692699),(164,2324537473809313357832),(176,1925288),(186,170161456337575601869779096912309474443270),(187,6308765755),(188,131957302001805),(189,1117009263874285661),(201,10773132750418941878276),(202,10773348923201055662084),(203,10773348927599370608644),(209,1026919682631073957),(210,1026919682631049348),(220,10846928735012546469894),(221,10847144907794660253702),(222,10847144912193109417990),(227,1044962121572753543),(230,819750800968704134),(231,8486358059002946240680),(243,423386199232012307),(258,876638),(262,1806001728584532012),(265,7382507579),(268,55531041947701),(270,1058444876868173909),(292,30239925592079),(294,4362526768),(297,9445602263833815408807),(300,53332152991799),(314,35738154803217),(322,71026531972399133972684809),(325,8633945523490613641361),(326,8892384591956164354210),(329,8560068465856640852101),(338,454917444138770437),(343,47832447107091),(344,14905230450026009223186),(354,8389140539),(386,68725651284013),(388,14563614787),(414,138551150149807),(431,8633945526239057166495),(437,1842008532686258180),(444,563012082741321776),(448,83018832584712),(452,55529028624425),(459,80273342496835),(464,887298196832829572),(465,896305396087570564),(476,11953940565911115702276),(479,125358554316997),(480,116561924366468),(481,125358017388676),(482,125358554259588),(491,12027736550504854511622),(494,117661570228358),(495,126457663250566),(496,126458200121478),(502,114903663280136),(507,16106971203),(509,12147720276),(512,56631627014151),(514,15053020595190753755202),(516,923326993851793540),(518,508958440778506319),(519,932334193106534532),(522,986377388634980484),(523,247613398103503846055725809668),(524,119860593524899),(539,130307430326404),(549,4058707082415199346758),(551,101167351906367),(552,7584014415),(555,77380144848956866029813934),(566,563012082607071317),(569,1080990366486618164),(575,2271892347914856037619194541916176),(583,139103992029245),(591,14351972260597132320786),(593,1787965339640979460),(595,6510313503),(600,445906946349367316),(611,20771479616327491572077834781940203566),(628,6510190600),(636,123314344747336099095494722),(638,8188076111),(661,138553499295951),(666,72845418376549429549342860),(670,53331683303455),(673,50033618206751),(686,1008928925903593630),(691,53332488675408),(695,1013428126947221654),(696,68010194889106355112902815),(704,68726725271643),(712,213861857525859),(714,4501496501875354673202),(721,463901001410486280),(732,1121523314164293729),(740,67077122302031),(767,13429788193594314358860),(768,13429734148748914294828),(769,13429788193594314162220),(770,13429788191944442740780),(779,1080994217999302828),(780,1135037413527748780),(790,13503521126143398363182),(794,131957436235950),(795,131957436039342),(796,131407076245678),(810,11207573545),(811,499951789131743254),(855,68726725247036),(869,1157562001754161216),(877,123315045795675641727402050),(878,68723839320117),(880,1751936540138848260),(881,5704687624),(882,1769950938648330244),(883,1787965337157812228),(884,16711131233),(885,1751958533056086060),(886,1823994134176776196),(887,59380406575172),(888,486444291267928132),(889,7181475876),(890,563017030878765101),(891,3252503),(892,1040435979809579158),(893,563017030409003053),(896,3252517),(897,3285285),(899,3350821),(900,3186983),(902,3252519),(903,3285287),(904,1842020080779714564),(905,3350823),(906,1769972931565568044),(907,14646976032994075500562),(908,1783483730447679532),(909,14757656497436332810258),(910,1819512527466643500),(911,1842030525603495980),(914,14905446628855839596585),(915,14352044320389790793794),(916,14499618272979467206722),(917,14794766178158820032578),(921,3350847),(922,80273342496875),(924,3252549),(925,3318085),(927,3187015),(929,3252551),(930,3318087),(932,14942340130748496445506),(933,14647120165776485146642),(934,14610298737421724516418),(935,3691151379),(936,224307217989731),(937,222108194734179),(938,463926292795170823),(939,1643872141999194156),(940,563009333827764284),(941,423386197419933718),(942,3318111),(943,12876304794493026664514),(947,756685010740740136),(948,1026900988382969956),(950,954843394345042004),(951,864771401797632064),(952,1134987379439861884),(954,1080944183911415920),(956,2990405),(958,963850593599782998),(960,14610325770565971460142),(961,819735405523927094),(964,1035908187637710950),(965,1008886589873487968),(966,810728206269186100),(968,486444288650321940),(973,981901280825409620),(974,2150098844208105591415719610859524),(980,563017030878879803),(990,711649014467035166),(1002,9445746396616225054880),(1006,131957436039345),(1007,2150098844208105591415721020260358),(1008,1117012568181407864),(1009,53882177339442),(1011,68726724976693),(1014,77380587593332632860598448),(1018,1044962120432017577),(1019,56631425687559),(1022,77380144799411771630944401),(1028,4362567711),(1035,20771378196846996932004104412875571244),(1042,2150170653798360943369593620054020),(1054,1491011),(1055,4362510367),(1067,11252991316006586122306),(1079,1035926876180766772),(1081,14647138180723541983236),(1083,62126769553425),(1085,77380144799411771899838671),(1087,62129655119889),(1090,1071984270166646953),(1092,4612194980714644938793),(1094,5192876272810820787439669213397137),(1096,77378373727311667630825632),(1133,71031144171854860137455698),(1135,495452589295714313),(1141,56631157776466),(1142,8389378110),(1143,68725785419807),(1144,51682885672982),(1145,67626139820100),(1146,563009333223923780),(1147,6308913214),(1148,46733606690866),(1149,46733271162933),(1150,5704687638),(1151,2150170652891555898194179481714692),(1152,68725987065933),(1153,144296340263207871467024375518977994047492),(1154,5838921748),(1155,67077793439806),(1156,67624126308374),(1157,6308683807),(1158,8302039248048467902494),(1159,51682885484599),(1160,34088551882774),(1161,50583374045204),(1162,5704433672),(1163,4026966066),(1164,4362510386),(1165,8744567407048492089396),(1166,12147720312),(1167,9297884160865784561694),(1168,60480052568134),(1169,9150310206077084893214),(1170,12950091770787864870978),(1171,55530907795492),(1172,8389509214),(1173,1121520016703086742),(1174,60479448473622),(1175,55529901023268),(1176,47834460618772),(1177,8389509182),(1178,67076518060087),(1179,68725785501751),(1180,8633945523490613698722),(1181,30240126828564),(1182,30240126607365),(1183,16711122996),(1184,7382482995),(1185,9445872508951536042172),(1186,16979525716),(1187,139100301197364),(1188,16979230772),(1189,262470492037476332793191841836),(1190,968375087236718727),(1191,62129319952446),(1192,9445872508950931939516),(1193,7010591510958125162646),(1194,1153060607593250925),(1195,6308978750),(1196,6308741171),(1197,77380587521269540660576461),(1198,46733808001044),(1199,131407076188334),(1200,77380587593332631719485609),(1201,4612194984565687156772),(1202,101166009729078),(1203,8389361717),(1204,8389402677),(1205,454896551270359060),(1206,4362567735),(1207,32989040254996),(1208,8389361724),(1209,8389492796),(1210,35737819299878),(1211,35737819324454),(1212,53332153090118),(1213,45633759518740),(1214,13540387581146570522690),(1215,2271904730338006202848682145497134),(1216,4362469407),(1217,1071984270166646959),(1218,16912310332),(1219,310770916827136005),(1220,32989040255012),(1221,110016824881920224040419396),(1222,103912238432364),(1223,68727060865084),(1224,13355319304),(1225,34088551882790),(1226,55529833930793),(1227,6510313559),(1228,454892702644117542),(1229,8389492828),(1230,90713266470932),(1231,6789217039383924580437),(1232,7584096350),(1233,1026926273861558336),(1234,9298185950420471021628),(1235,7584096348),(1236,9445818464106941382829),(1237,62126769553449),(1238,5192920853161189796119410466488524),(1239,1071984270166507591),(1240,68723839246384),(1241,563017031214440493),(1242,8389402718),(1243,563012080190791721),(1244,4021845109566949605384),(1245,5369282601),(1246,1067421839351357493),(1247,1237000),(1248,60480052510807),(1249,53331616120840),(1250,55528894308390),(1251,7822176147521222909990),(1252,55531511914516),(1253,55531511914578),(1254,11878801463),(1255,6778749013),(1256,14026547292),(1257,136901278072884),(1258,8412535003326976540692),(1259,103909553528885),(1260,414377898519330836),(1261,55531042029576),(1262,3691298847),(1263,62126769496105),(1264,2751643665),(1265,117658348167263),(1266,4698177577),(1267,1026919676791791668),(1268,563003285440045109),(1269,302091223419751159162976346156),(1270,1026920776303419446),(1271,563017029805252677),(1272,8389140542),(1273,819754093932625941),(1274,8634116660276118233255),(1275,55531511914549),(1276,12818792558),(1277,477901681466801135825560903729),(1278,109408991060009),(1279,62128917102633),(1280,46732935602212),(1281,1080962873125732404),(1282,696328),(1283,696361),(1284,7584096323),(1285,67627213692996),(1286,8633945525140149616802),(1287,68725651431484),(1288,68726255476821),(1289,55531042111558),(1290,508962289740324934),(1291,1122324),(1292,382843355278901268),(1293,46732801359908),(1294,46732935602207),(1295,11275468809),(1296,5704687657),(1297,6510329941),(1298,436895898602676292),(1299,7121298997547969544253),(1300,53332018872340),(1301,696342),(1302,50583374045237),(1303,7342659925882056720471),(1304,563017031214735452),(1305,68727060865116),(1306,47834259308599),(1307,3691053063),(1308,58337681405931764137058449),(1309,1220630),(1310,9187442420738211446838),(1311,819741999438938135),(1312,434184),(1313,163845),(1314,30240126844950),(1315,454892702174330888),(1316,508967787298537521),(1317,391851654179504150),(1318,335894),(1319,1058446524054986839),(1320,3556835333),(1321,563000534983155732),(1322,335892),(1323,434217),(1324,963862685744357416),(1325,53332421566534),(1326,8523260544995784310824),(1327,8389140535),(1328,8389402655),(1329,55528894365737),(1330,563017031214342189),(1331,113260906021007),(1332,68725987065936),(1333,67077793366063),(1334,55531042029609),(1335,67625669918740),(1336,5839167543),(1337,8389140528),(1338,68725315739679),(1339,68727664713781),(1340,59380406312996),(1341,626468390340754003970409906321),(1342,8389320789),(1343,68725315903541),(1344,3221561382),(1345,47833453682710),(1346,6912925727),(1347,495452589698629654),(1348,62127104729096),(1349,68725181661204),(1350,62870636662092569238446216),(1351,67077793439838),(1352,1013428677844263110),(1353,1013430327178879174),(1354,972895730301067411),(1355,9150553435095270719608),(1356,10133602312),(1357,563009333827960868),(1358,454893802491289620),(1359,8389304402),(1360,68723839295519),(1361,8412580035474758303764),(1362,60480052568102),(1363,109413756493959),(1364,846777897162416149),(1365,131957435981998),(1366,33551491928950896100589612),(1367,8389304380),(1368,56631157776422),(1369,9445746397715736690781),(1370,62129320009766),(1371,68725315657759),(1372,15053034108739421585474),(1373,62129655570480),(1374,67627347927110),(1375,5192893616363044919269152202686623),(1376,77380144799411771631329440),(1377,77379554463065167451390111),(1378,77380144799408473029337248),(1379,563017031214735420),(1380,130857387212871),(1381,127004733988935),(1382,1135024764445753439),(1383,101167352037399),(1384,9445854494553160745144),(1385,9187564043226247266488),(1386,62126970511368),(1387,633896029395852146902847185041),(1388,104465954168855),(1389,626470506292979722898237571232),(1390,127558852329543),(1391,127558851551271),(1392,56631157776406),(1393,16040017982),(1394,1013431976379195542),(1395,1080990368634101844),(1396,62129319985231),(1397,74962256325247207124304038),(1398,5839167519),(1399,130303671771268),(1400,1085494519158849702),(1401,633898146528692003997742284960),(1402,1040432681274491015),(1403,77380144655275690485457056),(1404,60480052453414),(1405,62129319575569),(1406,9445818464105330507885),(1407,828762946816958503),(1408,101167352037439),(1409,56631627399206),(1410,56631627538470),(1411,12684599381),(1412,5192876282482411811793592086970527),(1413,9335106449725394895010),(1414,1135007166018068534),(1415,1135033556780195901),(1416,1135032458745126981),(1417,68725315715103),(1418,262468981064678267941168398340),(1419,62128917086216),(1420,6510256196),(1421,62128917225549),(1422,563017029335531597),(1424,382843355748802580),(1425,2150190453584585897409895756611588),(1426,968378385838825631),(1427,7932964725840985636894),(1428,138553766846531),(1429,508963389520142377),(1430,6510305342),(1431,123314603042287727034376258),(1432,8389533793),(1433,508967237811044429),(1434,6510215199),(1435,65541),(1436,53332421550111),(1437,6510116881),(1438,62126769537065),(1439,7584178224),(1440,16040583290),(1441,968361341395042451),(1442,7121280982050014674960),(1443,262470492037476332793527459884),(1444,8412584580857035210768),(1445,212945636025492529259076435972),(1446,222655533981702),(1447,8389484636),(1448,68725651284027),(1449,307042076661112988414421516332),(1450,1026940575633997924),(1451,1026907583170748508),(1452,5704433683),(1453,55528558764037),(1454,8389361723),(1455,34088551858207),(1456,34088551628819),(1457,4161200147),(1458,869295895434485910),(1459,968380035106267295),(1460,968380035039142047),(1461,53332421550148),(1462,794715),(1463,6510305365),(1464,5704507411),(1465,391851654649405462),(1466,3691241492),(1467,68727060791341),(1468,3691241480),(1470,17613609726801645310645872814238875652),(1471,3221561380),(1472,454892702778163205),(1473,62129320009798),(1474,8187682863),(1475,981897982156210240),(1476,262473817100029646078455365636),(1477,3691388975),(1478,55531042111496),(1479,55531042111529),(1480,58337607596435821894566047),(1481,869299193969549462),(1482,123314344747334449559617602),(1483,67076518010911),(1484,2080440327),(1485,1787975785739788319),(1486,6308634671),(1487,7584178256),(1488,1220616),(1489,563012082607079492),(1490,55531914666061),(1491,6107619398),(1492,307042983687519092713074475052),(1493,2271899778577775274351287710793772),(1494,3691323399),(1495,3557105669),(1496,6376087637),(1497,981902380337037398),(1498,30239858483222),(1499,14966300734),(1500,184668476852469765),(1501,968378385771577503),(1502,548905),(1503,8191322747112812363911),(1504,5838921745),(1505,262462330902642123870004674578),(1506,50583642480708),(1507,549493036112388155),(1508,247725470584791078),(1509,68726255427661),(1510,56631627227183),(1511,5704589317),(1512,59380540940324),(1513,56631426293839),(1514,54429986775062),(1515,5839044627),(1516,59380540940356),(1517,119687567288490562035482690),(1518,7181475908),(1519,7382483003),(1520,307042983687532610109160570924),(1521,15053047628335000698926),(1522,262470492037476332790708486148),(1523,55530034888709),(1524,463901000940683272),(1525,77380144655278989489987729),(1526,1135043453593067613),(1527,14942340134597927993410),(1528,14610298741271156064322),(1529,5704704031),(1530,68725987065941),(1531,122060220317767),(1532,122060219670551),(1533,1135007169977245719),(1534,68726725247067),(1535,508966138433806377),(1536,72845455265533977341075596),(1537,963857187447693335),(1538,180231),(1539,463926291318947887),(1540,68726255534157),(1541,14646949005897947717636),(1542,88859848212345678522023942),(1543,12027736550504988786756),(1544,463904850171019311),(1545,463901001544548359),(1546,17614360195764928077450771906454241284),(1547,56631426162767),(1548,655427),(1549,7674638256168252850309),(1550,855785096552505513),(1551,88255311515560969450618884),(1552,119687567279483363183394882),(1553,55531511914501),(1554,563017030878896181),(1555,14966907031),(1556,6510329873),(1557,828762947890700311),(1558,62129655570512),(1559,262471398990104467993576652804),(1560,6789217039383924539477),(1561,3984951634066867257364),(1562,8486515702584237539465),(1563,55617339674526364237086783),(1564,1121527164670107745),(1565,105011749773343),(1566,62128715882575),(1567,307042983687519092713074475045),(1568,262471701406067351385574752260),(1569,9445854489604888641720),(1570,10810269458237556883522),(1571,6912958551),(1572,58337423119980733416595496),(1573,7583858705),(1574,68727664902229),(1575,7583875089),(1576,8389435477),(1577,972895730301067399),(1578,486444290798026772),(1579,68727060832333),(1580,52232909922324),(1581,5839020087),(1582,5704802357),(1583,696387),(1584,35737819324438),(1585,8389156914),(1586,563017031214538822),(1587,434198),(1588,548872),(1589,47834460618805),(1590,1139534415481462938),(1591,59380406698061),(1592,4362526773),(1593,5839142943),(1594,7248584771),(1595,76473450434700800018350225),(1596,68009715161149554038136982),(1597,5839020054),(1598,163857),(1599,45634095079462),(1600,51682885672991),(1601,72846082666534654589804704),(1602,1040457421293019305),(1603,391858251249369095),(1604,16979230787),(1605,5839003679),(1606,505138779740014902056903049349),(1607,77379554490087314904318097),(1608,118761685901462),(1609,34088551882783),(1610,35738288988177),(1611,3691421727),(1612,122060287959175),(1613,180241),(1614,4612194981816908029993),(1615,563003285574262839),(1616,14832083004),(1617,562985691240636436),(1618,68727060881470),(1619,77380144848956864553558185),(1620,3691241489),(1621,55531914567716),(1622,35738154885168),(1623,47833118335029),(1624,62129789337617),(1625,62129789476881),(1626,8389304373),(1627,508967236401635369),(1628,1237012),(1629,4026982453),(1630,12684107838),(1631,1035949974583173326),(1632,100616455241791),(1633,9445746397716004733009),(1634,8781690619454541864968),(1635,9335137994716412084412),(1636,8560118009301034106889),(1637,1008928926910234782),(1638,563017031214735425),(1639,1040432681274646678),(1640,14647174191377277050886),(1641,123314344738327250707513410),(1642,2751627281),(1643,68725987065947),(1644,59928753053766),(1645,122603734704231),(1646,68726859505751),(1647,563003285574426644),(1648,16980467796),(1649,8560329699376254730374),(1650,3557179428),(1651,70126220897281482859790470),(1652,1153060607592603709),(1653,6912925715),(1654,633900261816965561004399952032),(1655,18777495625972223909479435296028278788),(1656,33539064520742),(1657,563012082607030332),(1658,60480052543575),(1659,60480052568151),(1660,47832446959624),(1661,54432000286740),(1662,51682885648403),(1663,62129185644621),(1664,10773348927599706152964),(1665,8389402641),(1666,131951059804241),(1667,5704687633),(1669,20771479616327491387610388546950692870),(1670,7121267464103569645718),(1671,53332421533776),(1672,62127776063527),(1673,982954616773250700454710550532),(1674,51681207705638),(1675,18777495625973433720823837405930176548),(1676,7382720599),(1677,7382687775),(1678,60477300727830),(1679,382851053470777349),(1680,262472003526792244406432153644),(1681,46733271195701),(1682,5838725128),(1683,6510329933),(1684,17946728128607861300258957993254961196),(1685,252559716987521837668862312452),(1686,262463237744553761983627837444),(1687,1071983720276615337),(1688,8412679160296561352741),(1689,1319590975911280644),(1690,2028404386586195586886435954900998),(1691,262460819745340580137078677510),(1692,62129789739056),(1693,1008926177124515936),(1694,262470492037476332790507159556),(1695,14905446628855973863465),(1696,495452587550883862),(1697,1744450650321683476025132579864580),(1698,999917878961954963),(1699,77380587593332633129058480),(1700,454892702778335252),(1701,8560118009301034123397),(1702,9445800424966601416864),(1703,2535563671855448907461402873487413),(1704,67077793480783),(1705,5839142991),(1706,454896551270432813),(1707,13503521126143398363185),(1708,1121500773102198934),(1709,2150158272886700103058918511525892),(1710,47832917008437),(1711,77379554481080115716956305),(1712,47833453936695),(1713,4026966052),(1714,1071983718196240553),(1715,51682885427238),(1716,130857387474983),(1717,129204696391741),(1718,130857454854183),(1719,1237045),(1720,9187491977934352736390),(1721,15772328036),(1722,5369266217),(1723,851249057237966949),(1724,5838921736),(1725,1139539905119649862),(1726,2535563670948496279326199803920428),(1727,55531041988661),(1728,1058472919314129065),(1729,3394583752918373408805),(1730,855784546662424742),(1731,68010268576990810476822670),(1732,1058469620443521046),(1733,20771439051508284711458845205685714988),(1734,32989308690468),(1735,51683154124870),(1736,55531914371117),(1737,8670938089729584275519),(1738,56631157776446),(1739,2150190453584401461496005454520324),(1741,62128782958640),(1742,12818817118),(1743,12818817089),(1744,104465886920727),(1745,100616454529047),(1746,1319612968828518444),(1747,262460819671553603842240454660),(1748,68726725238869),(1749,999917328065290399),(1750,1652879341253935148),(1751,126457663250599),(1752,46733808074805),(1753,18777597050402363529304283675741339692),(1754,292763116058746901),(1755,2040043),(1756,14647174208971610841094),(1757,7584096343),(1758,6778789973),(1759,563012082741026871),(1760,2089330846582459044890558647549956),(1761,563012082606710825),(1762,563012082741321825),(1763,62129320009815),(1764,62128917282903),(1765,2292182188181463838263381710028846),(1766,126457663250575),(1767,569519521055218417531318689942),(1768,12684009522),(1769,55531042127892),(1773,454899299512557576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690536,get4 s2690536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23442f98d2f118d 0x8bc30e86231296 0x17842f6864b0c92 0x2c7e0b080bf1106) (w 0x103419284711295 0x17845278377163e 0xd141a680bf1106 0x236a206c349109a)) (q (w 0x1b0c47b884d0c3a 0x10340b080bf121e 0x1f2c1758b64881b 0x3bc08080fb109a) (w 0x219433e889d11e2 0x238c0b0840d16f7 0x36041e38d7a881b 0x18741fc88d10c0a))) (q (q (w 0x2fc3258649163e 0x1c7c3bd88e302c2 0xb9c6b54b1f8bc2 0x34261a4884d1b26) (w 0x2aec55284210c09 0x69c0e288d10c3a 0x1c7c3bd8b1f1a12 0x2fc2f08377064a)) (q (w 0x21341a2834d02c2 0x2b640944b1f8692 0xe4256cc16105d6 0x23ec3e5831102da) (w 0x2b6656c884d06ae 0x19f4419889d01b2 0x2c7c43286d100ca 0x2c7e471805b067e)))) (q (q (q (w 0xae427b83110d65 0x36447b8959095a 0x19433e8833113a 0x2c7c1ba88650da2) (w 0x22ec2f5840d115a 0x34dc2d9440d91c6 0x2a3c496866501fe 0x33fc4a54d098c3a)) (q (w 0xf1c46384bf08a2 0x34244688d811a5e 0x17842f68345149e 0x5840e880bf1106) (w 0xd244268a4f8582 0x23dc68488da9ad7 0x74405f85e102ee 0x35ac0b0890f109a))) (q (q (w 0x2dec05f827704d6 0xb7a46dc8e302c2 0x33bc6894b7b85ce 0xaf401280410556) (w 0x36c4094812f0572 0x2fc44185e101b2 0x2dec4198ae5113a 0x1f2c38c81190aaa)) (q (w 0xd24426834f068a 0x5842f0833f06de 0x33be05f826b04ee 0x252c6978c6f118d) (w 0x1874311863f11a2 0x1b0c0bb86650d36 0x220c2f085ed0d82 0x2fc135827702c2))))) (q (q (q (q (w 0x242402481ba98df 0x1c2c637884d1a2a 0x1b0c0bb861d0e2a 0x5840e885e10d82) (w 0x33bc05f826b04ee 0x16c19f8ad898df 0x1b4433e889d01b2 0x33be112894a95b3)) (q (w 0x1a7415c86230846 0x1b0c25784ad0d36 0x2b6447b86c112b2 0x20cc44e80d9173a) (w 0x31bc43280650cfa 0x178420688db115a 0x238c45d80bf1106 0x21344d98a4e881b))) (q (q (w 0x2fc49b8695069a 0x236e20688ed081a 0x360416d805d07b9 0x2a3a527c413038a) (w 0x293c4688ad98d2a 0x2fc206816105d6 0x236e46d8865096e 0x172c3948cff118d)) (q (w 0x23440dd85c10e16 0x17842f68a8f187a 0x5840e880bf1106 0xf1c24c8667034e) (w 0x13142608247009a 0x236c42681010eb6 0x23b420648db867e 0x20ca46dc8db149f)))) (q (q (q (w 0x31be6c9832305ce 0xb6c1c580ef1b11 0xc44637886505d6 0x71469788c7158e) (w 0x16c2f68a8f11a2 0xcfc34a80bf02c2 0x103446d88ad1176 0x31be66783de91b7)) (q (w 0x236e20688db11d9 0x144427f85f9168d 0x220c2f089710d56 0x17dc2024cff8d2a) (w 0x12b4354871f092a 0x20cc06c8d4f065a 0x33fc188838b05e2 0x58402d88830bc2))) (q (q (w 0xd5434a80bf067e 0x2b1c6b94cff86a2 0x20ca689c6951a13 0xc441c582f1065e) (w 0x16c67f889d1a26 0x5b405f833f02c2 0x1f2c311834910ca 0x22ec34a88ef0d7a)) (q (w 0x236c426840d017e 0x163c1d68ba280b7 0x236e13b8370881b 0x2fc4d0805b149d) (w 0x1924113864480b7 0xc7c33f8832949f 0x252a67fc27706ee 0x28544634d138a0a)))))) (q (q (q (q (q (w 0x17b46c08d2f078e 0xe4a2f6c0bf02c2 0x941b54a1585d6 0x4a409780f501fe) (w 0x151c2a08d4f880a 0x108c02d88830bc2 0x34c498891301a6 0x1e72498c8e319c2)) (q (w 0x20cc59082bd0056 0xd345bd836f04ee 0x220c2f0833f163e 0xdbe0698161017e) (w 0x3bc1b7848f06e5 0x34c094812f0082 0xf7c26a436f91c6 0x104c4a6848f999e))) (q (q (w 0x584175805b0a5e 0x4a4077836f10ca 0x22ec49888ad01a6 0x13dc4e488c686df) (w 0xa9c6e886b30cf6 0xa12209c0651066 0x2e2c33f88330626 0x4bc1a4837306ea)) (q (w 0x24c642680d30252 0x24c443286d10825 0x17ac069836f109a 0x238c67088bb11c6) (w 0x9ac691871c86df 0x33fc3248bef0622 0x17842b0850500de 0x36dc36f805b1106)))) (q (q (q (w 0x157c1b680bf0c76 0x11d40158b1480df 0x15ac25684b313b2 0x178429d861d00de) (w 0x16c2f688d11106 0x364094812f0082 0x1be05f867f1066 0x4ba209c5050ad5)) (q (w 0x36447e8313050a 0xdd4135867f1066 0x1bc426834906e6 0x2d9c3e5406f817e) (w 0x14e417588ad0a7e 0x1bc432805b02c2 0x58625182cc80df 0x220c2f08bf1168e))) (q (q (w 0x8a4011805b0a76 0x24ec1538c59025e 0x19441980d911f6 0x16c037884d1636) (w 0x16e05f836f11c6 0x40402280431495 0x238c02d8ce080cb 0x943738c2080b7)) (q (w 0x1c2a037c0f501fe 0x107c32242858e2a 0xfaa1b7c5f70d52 0x17c462645e1888e) (w 0x1a1444e8683118e 0x17ae02d8695017e 0x6ea2f0c4430bc1 0x342402d4285850a))))) (q (q (q (q (w 0x17ac10e40bf817e 0x2fa10ec05b0d2a 0x1a5410e889d065e 0x16e2f5883300b6) (w 0x2fe1a683450e39 0x241a10ec3631429 0x17f44a545eb957a 0x1b7e0d382d08bdb)) (q (w 0x16ca3e5c48b0cbd 0x187454788338cca 0x21960d88ab0909b 0x220e123824f0b65) (w 0x249a44ec22f0c95 0x3fc09548ad875a 0x24c25548bb80ce 0x1c6c33843b38766))) (q (q (w 0x24a238dc5e90416 0x374a463c4470892 0x179c38d48d18926 0x238e06988d08e37) (w 0x2e4a493c5fd0d55 0x214c43587d106c6 0x77c12081bc9263 0x19c09541bd83b6)) (q (w 0x2c6e19f8932942b 0x19c40cb82010561 0x1c2c38284eb037a 0x1d4403e83c91882) (w 0x40438886e50dda 0x12fc1cd80ff01ea 0x404004871b0846 0x12fc1cd80ff01ea)))) (q (q (q (w 0x1a6634c86aa89d7 0x12bc1e68bcf09d5 0x124c25f82b3095a 0x13ae47180d311e2) (w 0x1c6c4dd84430809 0x4041cc87110012 0xacc5e784bd01ea 0x108c45d84eb18b2)) (q (w 0x2624984ad095e 0x4a2275c64511b1 0x9941c840098012 0x26069800891c7) (w 0x192a58fc3490d7d 0x34040ee4c21844a 0xf940974ce183b6 0x124c25784bf19ff))) (q (q (w 0x130c1f2812a9a03 0x3424037812e9a13 0x20544038d0118b2 0x124c25684af0846) (w 0x342425740098012 0x34c004406f8926 0x34062d782d08013 0x178c2f48c2510c5)) (q (w 0x35ae37682b09a13 0x35ce18f818f0579 0x200406c8cff095d 0x281c0048493097e) (w 0x360606c8dd29af7 0x201c388802514a1 0x35ec62c806f19a6 0x12bc2118815100e))))))) (q (q (q (q (q (q (w 0x281c40080d9095a 0x249a004c0090926 0x1c1c3a8406f864e 0x334e18b8698924f) (w 0x35ee1d783c91a79 0x253a668ccd10e31 0x170a57fc84d15fe 0x5fc10f4d898396)) (q (w 0xb7c170835d06c2 0x3746174d9380b6 0x2ee60108bb881bb 0x30be010802703bd) (w 0x36662f485e70ce1 0x23826dbc70b0379 0xaf26eac5e31336 0x2e5a6ebc183063e))) (q (q (w 0x1a6c2024b978d3a 0xaf411786029bb3 0x2e26eec18b0f22 0xc0436040b986a2) (w 0x5c04e4ddf8d3a 0x59c240848b090e 0x1d4a6f0c05b0b12 0x1d4c3384de38e92)) (q (w 0x9cc13487189bcb 0x144427f874c9bcf 0x363618d8d8c9bd3 0x37ae1a1834b0e31) (w 0x35ee1d383cf1af5 0x37b636686cf10b9 0x2d4a6f7c6e70eed 0x5fc16e4df1884a)))) (q (q (q (w 0x60c19582bc9be7 0xf3c03583ee9beb 0x37de0d885b680d7 0x37e641586cd1069) (w 0x1ad635a861d1bc9 0x213a6f2c22d03bd 0x2d826fdc8450d9a 0x841f94b61820a)) (q (w 0x37f633d882c8043 0xd7a10fc05b043d 0x16c506435f80b6 0x26b602d89ac941b) (w 0x2bca55fc05b157d 0x16c56b4af380b6 0x2c2602d8b0895af 0x42585c05b1615))) (q (q (w 0x16c446401180b6 0xa2e02d828a911b 0x6a00bc05b002d 0x16c146401b80b6) (w 0x2b6e02d8ada851b 0x24e253dc05b14f5 0x16c4fa493980b6 0x27d620e856a80b7)) (q (w 0x65a6ffc2c30ce1 0x8bc3004e01845a 0x381636c8af29c07 0x1e32703c2650715) (w 0x45416d4e098022 0x383613d864a9c17 0x24ca707c3470e39 0x1652708c24b048e))))) (q (q (q (q (w 0x6c3b846a38d46 0x385614f821c9c27 0x321a3fec16f0ff9 0x2bdc5844c87854e) (w 0x382270bc6d9053e 0x1692704c01b002e 0x38662e9819d0c16 0x24e270dc04107e1)) (q (w 0x6c3b34e1d866a 0xd7449c4e1f8022 0x2242710c395071e 0x388419a8b0b1272) (w 0x388e3fb8c0c9123 0x22712c669056d 0x5c7094e2785ce 0xc7c38e4e138022))) (q (q (w 0x3644154e298626 0x181e30385a49c57 0x1682716c0d91059 0x18c0964e2f8be2) (w 0xf1c642886e80c7 0x38ce07d8c669c63 0x218271ac16d0f6d 0xd9c10f4e37990a)) (q (w 0x163c606436786d2 0x87670e821c9c73 0x387671382f11075 0x387440f82eb1041) (w 0x38ee08088f09c3b 0x13c271ec33f1325 0xc7c6aa4e3f8d2e 0x384e2448e129aab)))) (q (q (q (w 0x5c70f4e418906 0x390e1ae821e9c3f 0x39161a3826b06e9 0x2d84723c2470375) (w 0x110420242af855e 0x15a45b78d270e22 0x23c41cd853901ae 0x28a424989790a72)) (q (w 0x71416e4b618926 0x38d671a884496df 0x124c33f8dd31199 0x19fc3ff4e498d06) (w 0x29f40698e489c97 0x382e0e18e0a9c93 0x207c10ec21d1c41 0x1b440b680d3120a))) (q (q (w 0x20ac41088390f6a 0x2d840048e490fae 0x3872724ca7d0a92 0x29c60048e4914e2) (w 0x1a8c33885a90ea5 0x1af46ef8699060e 0x40c6bd45a98d2a 0x1d24398824f06b6)) (q (w 0x12fc35e84490732 0x4146bd46a38926 0x11243a485a90d46 0x12bc25f86bd0732) (w 0x244c478851109fe 0x16a6249869511da 0x19fc47880ef1261 0x320453880d30b52)))))) (q (q (q (q (q (w 0x1a8e5388e3b14e2 0x876368816d0439 0x20e410e8aed0f69 0x387440f80d30b52) (w 0x1f5c41588211c76 0x245b08a710d46 0x16a6148835e8013 0xcec19a89391611)) (q (w 0xd861b08e428d47 0x20b448d85d30cb5 0xebc6ad4753906a 0x12bc23880209263) (w 0x1b943c383b50c5a 0x6ec38587130e52 0x1a6c22485af0496 0x24d408286c31a2a))) (q (q (w 0x12fc0258a070692 0xdaa010c8f10926 0x353a082c0cb01ae 0x244c25783990846) (w 0x151c2a0849301a6 0x244e31286be876b 0x12bc25580b501b9 0x12fc1cd88f10096)) (q (w 0x1f8a06ec4931aa6 0x35ec3888d6b0ea2 0x37407a83af075a 0x12c1cd8177079a) (w 0xed44788493097e 0x12fc1cd80210012 0x260048493076a 0x866428aab1a5d)))) (q (q (q (w 0x3762a885571c11 0xdc23a8cc6b0011 0x299405f86bf0c7e 0x1f8e34a83230d56) (w 0x23c635f8d5706e1 0x24d636684810b11 0x29c636c86cd10d5 0x191a576cb8506e1)) (q (w 0x12a467f4b618c4a 0xed61da8493097e 0x1f4448f8a711c29 0xd6a635c55f11ce) (w 0xed43a84c8181f6 0x1d4655686c2876b 0x2600483b51459 0xfaa1dac2290329))) (q (q (w 0x381c59f441f883e 0x385c4c288d90622 0x218c178816d0cfe 0x14e419f83491172) (w 0x42435e86bf0f92 0x20542f285e90fe6 0x233a3f9ca070012 0x1cd42d9810f199e)) (q (w 0x35ac387801f0372 0x1794104820b0e36 0x212c40a88810bce 0x1c3e07a8b588373) (w 0xf544628c85119d 0x64c26186f3078e 0x6e4381800101fe 0x212c40a82030e36))))) (q (q (q (q (w 0xcfc3e48e0b0e1e 0x19c435e86bf0a92 0x179c2f285e90926 0x212c7138a07102a) (w 0x64e00488310fe6 0x69c0e285b3119d 0x4a20dcc5e70bca 0x179435f833f1b42)) (q (w 0xa9c42580d90372 0x20542f384930ce2 0x242f48193140e 0x174467185c28013) (w 0x80e55585be8327 0xb72381c25f1555 0x2a2c49f470f9876 0x1c6e41b80d30926))) (q (q (w 0x1fce1c68b410cb5 0x1f82516c6310b7d 0x1f8259fc4830912 0x10cc2c44b418aae) (w 0x30ee06984ac96b3 0x2af2642c42107d5 0x1b4c3494abd8c3a 0x282c5184ce38bae)) (q (w 0x34565c28b6099ff 0x188631081b50b65 0x692263c5f7098d 0x7ec11881930016) (w 0x18dc2de41f983f2 0x199468b42318382 0x353e12586be9a2f 0x2ba6adcd111a55)))) (q (q (q (w 0xfc20f8c1f103de 0x1e43ca4d6b80f2 0x14742928e089af7 0x2bb61a68aec9b43) (w 0x3fc703c0690255 0x387630d85c09c17 0x64a69ec3cf1a79 0xd9c6ac4193838a)) (q (w 0x144427f894a9ab3 0x38ee2cb84ae9c4f 0x1d5a721c7570c01 0x15aa3abc6050d3a) (w 0x1b9c6f5447d88fa 0x1eb413f83769c93 0x39361b482e284ff 0x1f3a727c1c50042))) (q (q (w 0x121c2c64e5194c2 0x39562e886929ca7 0x7140c9805103f1 0x14633a85d105de) (w 0x252a0c9c4b11745 0x120431c41f9831e 0x2e8e0db8d2c8963 0x65270ec3c71c39)) (q (w 0x3644684da59b4a 0x147429287e09caf 0x383e1a08e0e9cb3 0x30ea72dc34f129d) (w 0xd9c1714c3b89ee 0x397e33d88ca9cbb 0x319a730c0230579 0xd841c64e638202)))))))) (q (q (q (q (q (q (q (w 0x3996175829f0c1e 0x333a733c47907e1 0x16a41c74e6985de 0x16a60b686a3072a) (w 0x6f40ef870d1bcd 0xe4c19a828a8d47 0x39ae1b18169111a 0x73a1ccc3991261)) (q (w 0x207a0e7c2dd04a6 0x1e42129c2f305da 0x2562498c2bd19d2 0x5b43d94b019602) (w 0x18943118d1699d3 0x345e5cb86c30d82 0x170a736cb0b0721 0xbac10e42038406))) (q (q (w 0x40407d8e34843b 0x28041da88fa9cdf 0x14742928b869ce3 0xa3e1478a8c9ce7) (w 0x2ab2546c1a71c39 0x387636086bd068a 0x4b273ac42116a5 0x39d465b406780ce)) (q (w 0x39360e48e4c9ceb 0x38a247cc2a711f1 0x187c6d94e7784d6 0x1fb636687ec8c3f) (w 0x150a58ac39d1629 0xbac71045438932 0x224617588909b67 0x385a635c36d18d5)))) (q (q (q (w 0x178c2634e1785e2 0x372e2f18dca898f 0x187a710c6cf1cc9 0xc157461f8bca) (w 0xabe10289ea8007 0x16a24f5c16d1c2d 0x178c68545a98da2 0x385e2378ba89a17)) (q (w 0x191a5a0c5511681 0x62415d4e65845e 0x39ee24185889cf3 0x1c7a73ecdcb0b35) (w 0x13d273fc27704d6 0x2b744bc4e818276 0x2ace2978ab29d07 0x82742c01b0f79))) (q (q (w 0x1f44004e8784be 0x3a2e00489449d13 0x1db2498c18b1261 0x3d40944e8d8cee) (w 0xaf40c8879c9d1f 0xe425a4d739ae6 0xddc0eb82bc8073 0x1a8c15482ba83af)) (q (w 0xdcc73b83748d47 0x6f2748c0bf1cef 0x2640b34e938312 0x14943cd4e958aae) (w 0x29544054e978a3a 0x11540574e998012 0x192a74dc09902ce 0x3a6274ec22d0446))))) (q (q (q (q (w 0x19f44204e998cfa 0x339e0e28ce69d3f 0x1592750c4710c89 0x368c1b94ea389ee) (w 0x2fa6d1c3210252 0x28bc2e04ea584ee 0x23dc35e833f0c36 0x28be29c8e830cce)) (q (w 0x34ba741c3a30fe9 0x368c42c4e879d0e 0x714004867d1292 0xc9438e4ea79d32) (w 0x3a941bb4ea9862a 0x17cc7504ea586e6 0x1c72750cd19080a 0x24ba755c3190656))) (q (q (w 0x24be0c88b810762 0x333a756c42f0785 0x3a9c175812901de 0x7fc7144e999d32) (w 0x3a7a748ce911d4a 0xae274cce990012 0x2b2c4964ea78552 0x26bc6b04acb898a)) (q (w 0x1b7c0808d1d0c36 0x126c69546df8202 0x3a664828e98935f 0x1c2c24d8d990e29) (w 0x8a418081bb1a56 0x25bc123802300ca 0x24ec6ae82cf19f2 0x404160883d054e)))) (q (q (q (w 0x1d6c546892c99f3 0xd544d74eaf84b2 0x20f4487875b0982 0xdda4d7c1010582) (w 0x3ac618f82bd0446 0x3abe29c81011d5d 0x1312759c677104d 0x5ac63b4eb5809a)) (q (w 0xfc41d48d3c9d6f 0x48c63d4d3d87e6 0xe7425f4c6998d2 0x11243c04eb98736) (w 0x1e06262892d10e6 0x36da75dc18b0379 0x34474c4ebd8dca 0x19a74cc0091292))) (q (q (w 0x3fc602406781fe 0x130412788f69d7f 0x26ba3c0c781125a 0x26be080875b1d6a) (w 0x293275aca4d1001 0x36d40ef4ec18202 0x3b0e1a287249b6b 0x2a251fc101147d)) (q (w 0x3b161e180370066 0x1504763c4990981 0x1b9c08388729d93 0x79e24d81e6820f) (w 0x349c2b48b6d17b5 0x3b2e3768eaa97b7 0x2f8a766c6ed0d69 0x36c5c04be38e3e)))))) (q (q (q (q (q (w 0x3b4624c84049d9f 0xb74769c1a71609 0x3b5e03d83f09dab 0x167a76cc4610cbd) (w 0x34ea76dc18d0762 0x32ea28fc51f0a4e 0x40452545278622 0x252a525c1b1079a)) (q (w 0x33c0944edd8496 0x34fe7548d3e9dbf 0x11bc286c50d0ad5 0x3b8e13383749dc3) (w 0x3b8a1a3cd3f068e 0xf344f24d3f869a 0x35366a686169dc7 0x3b96547866711d5))) (q (q (w 0x3b9e30e81b11a81 0xddc1b982771c1d 0x3ba65ce83749c1f 0x41a286c4750a19) (w 0x1c42081c8730206 0x1c459b410780e2 0x1af4127862c9dd7 0x3bbe37087369ddb)) (q (w 0x346206dc0db125d 0xd643614ef18c3a 0x383c7228ea89de7 0x329a77ac7491c1f) (w 0x38dc41d4ca78d9e 0x178c2f284ea9c6f 0xfac01283b889d7 0x143477a4ef787e2)))) (q (q (q (w 0x3bd619083728a1b 0x3be606a80c906d5 0x98a5f2c0d517c9 0x942d042638136) (w 0x3446d14efb8046 0x1b8444086ea9b47 0xaac07f81950dfe 0x3ac415e82430552)) (q (w 0xddc1b982b90252 0x4ba440c32101a2 0x3444408e619cc2 0x2d3476148818642) (w 0x3b0e097837306ee 0x1c945a68e8f0dd9 0x1c961b98377068a 0x1622674cce91009))) (q (q (w 0x17bc55d4efd82d6 0x6cc01584169dff 0x26ec54081df08e2 0xf34675807d1dc6) (w 0x3c065a68ea8882f 0x37fa781c11505c5 0x2aea35ccd1d0d72 0x1cc5f34dff8446)) (q (w 0x3fc1ea84c497cf 0x33f624d8cfc9e0b 0x37061e68ceb1b81 0xf5607f83d5150d) (w 0x3c1e54382c90b6d 0x1312784c1a71a19 0x4046b08a870d76 0x3c360688cf89e17))))) (q (q (q (q (w 0x319c1a680ff1ae5 0x3c3e77a80d10642 0x1b7a51cc29d1471 0x3fc0964f118692) (w 0x1bb2761c07d1d86 0x3c0a521cb4d1486 0x7146c241cb8396 0x95e12b81f69b0b)) (q (w 0x3c0e36386cf10d1 0xa0c789c6eb0e41 0x3c5e1a2894a9e2b 0xdca661c16b1985) (w 0x16640ef4f199d52 0x11dc13d8b171c1a 0x255e4ab8d169c1b 0x13aa68bc67d1135))) (q (q (w 0x32aa275c8d908ee 0x135c2664f1b8316 0x3c7e1978ac69e3b 0x31f2790ca571029) (w 0x19cc46e4f2381a6 0x3c9e1d68bdc9e4b 0x20c2794c3c71b55 0x226a795c685065e)) (q (w 0x1aac6ea8f2b0a2a 0x375647085e90bc6 0x15341ad87330ed5 0x100c104820b07fe) (w 0xffe0ab81288417 0x1a1c0e882fd05bd 0x6e4171440386da 0x82c20188150373)))) (q (q (q (w 0x1afc102833f07fe 0x19fc41880d11972 0x212c2af85e50bd2 0x82e6ea8f251baa) (w 0xb8446781a71549 0x226a201c5e5199e 0x1f24342853f17ea 0x205417384030232)) (q (w 0x1a0c45588c5008e 0x100e45c867f11c2 0x37562f385e50b61 0x17a435f833f0371) (w 0x14fc3e481190bca 0x20c479088b9040a 0x212c455820b0806 0x100e1768b648373))) (q (q (w 0x12b25b2c9f905bd 0x354373497b92f6 0x3c9629c89b49e43 0x239a5bec1a916f9) (w 0x1612795c8c10da6 0x1802796c5510a36 0x1b6470a4f2f884a 0x134c2ad83de9c2b)) (q (w 0x2a9c1ee4f3189a2 0x170c170862f0992 0x128c1674f338b7e 0xa9c06480d516fa) (w 0x2a960da8aa49e6b 0x16fc2de805f0399 0x2c24199828c80bf 0x4fa199caf7157e))))))) (q (q (q (q (q (q (w 0x2bde0ac80c10616 0x33c1f883c91a79 0x1e444b812f018e 0x226c3cf886d0cf6) (w 0x119c27280090cfa 0x5644c884ce9e6f 0x1e7c449807918da 0x5ac79b84670cfa)) (q (w 0x264628e85830b0e 0x5642688f230f41 0x5ac79b899109ea 0x56628e85870b06) (w 0x1e7210dc21b027d 0x5c42c349919d56 0x14742c1848b02b2 0xe3416b85be9e6f))) (q (q (w 0xd7432986510c9a 0x2bdc08e813f0d66 0x32fc2688c990182 0x5642c1841118da) (w 0x2e32326c51d0b0e 0x19343d088a700f2 0x119c33d848b1e6e 0x2e36004851d0b06)) (q (w 0x3bd677a8eb11bd5 0x1b9c77a867f1051 0x4bc5b8807300d2 0x1f0443888ab01a6) (w 0x185a77ac00910b6 0x1acc1088f378cf6 0x13440608af7027e 0x12440b78ef518da)))) (q (q (q (w 0x160c2058411171a 0x2e360ac851d0b0e 0x185c245864d02e1 0x4fc35982110cf6) (w 0x102c26880c115ee 0x56428e85830b0e 0x19cc458464d98da 0x3ce633e88589deb)) (q (w 0x224a79dcb8d1291 0x3cec33e87bf1c66 0x5663268b8d02b2 0x19360968bf907e1) (w 0x10403982a71a85 0x2e36094812f0572 0x33b25fcc67d1125 0x33b633e851d0d0e))) (q (q (w 0x3c3c19081d71101 0x4bc676816d10b2 0x209c0688e330f7e 0x2fe433e889b10da) (w 0x2e320ebc6a107f6 0x39346d74bf981a2 0xd3c5fc894899db 0x350e1b9886d096e)) (q (w 0x25266a183211291 0x3cc3128d2b1c79 0x227c42086451706 0x31dc1c8889108ce) (w 0xf1c14e816f0b12 0x1cc26a880b0f3e 0x3bc020807d00f2 0x17bc44b8c67025e))))) (q (q (q (q (w 0x21b43f286b30cf6 0x2e0e33f882701a2 0x1e7415e822b0299 0x319c097804100e6) (w 0xc44585823f01a2 0x216433f88271706 0x21b43f2889b1292 0x75c63684d70262)) (q (w 0x5620ebc1590a3a 0x75c34384a109c2 0x1acc33d8d4c8457 0x5b41b18d4c9293) (w 0x16240b587989707 0x219c1f5846708f6 0x2e0e3078b831346 0xcec41089a31b61))) (q (q (w 0x2e0e5c186b30622 0x36c43ca8cc307d5 0x330c5fc89e69987 0xc240a8800918fa) (w 0x20b2184c3c701a6 0xc845fcc9e718aa 0xc2418886b30bde 0x56428e840b1706)) (q (w 0x34c08c84d5078e 0x19fc10f867b03ae 0xc261158c6d0276 0x1fbc3eb8d7f0fb5) (w 0xb8c33d867f06c6 0x8ac08c830902fe 0x33b4171422b83ae 0xc261b4811909aa)))) (q (q (q (w 0x6fc12d8d8705f9 0x35bc1b482e305be 0x104433f83091052 0x8ac0eb80090d0e) (w 0x96e0778a2a8457 0xc264068cd50f41 0xdec5858af712a5 0x4fc060848e9707)) (q (w 0x19ec4a686170422 0xbac5c186b31c42 0x86e00c821a891f 0xf420a811b177d) (w 0x23c33d83bf0346 0x102c09f8211061a 0x1be410f403d8436 0x287c097408f86c2))) (q (q (w 0x232c536881a8347 0x68a186c67b128a 0xf1c18681d701a6 0x21401e80c109aa) (w 0x5bc006821b091e 0x19fc205841102da 0x135c26d8c6d0a3a 0xc36368854f02b2)) (q (w 0x123e307833b0d65 0x4f426a83df011e 0x21401e80130182 0x3420584110922) (w 0x16fc1ef403d8cfe 0x19ec00982d30bbe 0xa5c31b813f0722 0x21610782110676)))))) (q (q (q (q (q (w 0x4c09e808f07bd 0xc2c4a440138822 0xd84009808f827e 0x102c20884c9010a) (w 0xf463b8a7b09b6 0x56426b85891122 0x153c28e86d118da 0x44c16a808e8027)) (q (w 0x29ec63b801309aa 0x135c636840b007a 0x153c28e858902b2 0x39b2009c6d11122) (w 0xb8a01ec0970516 0x4640b3803d14ce 0x4c208813b06c6 0x4e2a786d118da))) (q (q (w 0x4c3fd822b0435 0x153c0ac84db18da 0x20a2009c30d0da2 0x1efa01ec8270012) (w 0x2433e803d1c66 0x23e0688c7c810b 0x19fc41480978f42 0x1e7a09ec16f0026)) (q (w 0x21409e421180f2 0x4f60b680130cfe 0x19f410dc0090ed9 0x3c00a87e90457) (w 0x34c18442978032 0xb5633d88a685a7 0x19fc41480d11262 0x2244368851d101a)))) (q (q (q (w 0x4f400987e90da2 0x212184ce8b027b 0x2418481d70aa2 0x1b44009867f027a) (w 0x2d6c6cb89988027 0xd8c188839104ca 0xaf415d8df51132 0x62c0688e99010a)) (q (w 0x226c43684b70566 0x19f444b867d1016 0x1b44448867f128e 0x19f43f2413d8cf6) (w 0xc3635083fa8613 0xc340b684b70109 0x77a042c309027a 0x62c03e8a470482))) (q (q (w 0x18ec6ee87730dd6 0x124351413d81a2 0x291c1d8812b1b2e 0x109409e889f00fa) (w 0x37d433682a90b3e 0x62c43687911a92 0x202c44b882701a2 0xb0410586a10cfa)) (q (w 0x21633d8085061a 0x29ec09ec2111481 0x82e17588270fca 0x82a186c1131b25) (w 0x216042867d0cfe 0xb7c061835d0285 0x8d466440c38226 0x185471085d9025e))))) (q (q (q (q (w 0x154c26885770d66 0xbac339856f1b5e 0xdfc36880d31122 0xb7c6c982e106f6) (w 0xbac3688891199e 0xe3418789388287 0x66c016823c8417 0x49a016c4cd0746)) (q (w 0xbac11a81f300c2 0x15dc016412781a6 0xb6409386b30ada 0x2244105836106fe) (w 0x1b4417580c30282 0x46c0778013043a 0xeb45ec40138286 0xdec60e8b0a805b))) (q (q (w 0x224433f800d0026 0xbac04284a10da2 0x30e06c8cb88027 0x4c72587d712ca) (w 0xbac04282c10d42 0x49e22e865e8027 0xbac53d8c7d0f41 0x21400487e901a6)) (q (w 0x186c57540138026 0x2e140ee4141878e 0x281c4e788108287 0x66e27b8013010a) (w 0x212105c5550b11 0x17bc377421d940e 0x36c418886b3095e 0x8744008811075a)))) (q (q (q (w 0x19fc04286d101a6 0x4e33d80130336 0x1e6a042c3591225 0x1e6a0cdcbb30012) (w 0x323a10ec4890cfa 0x153c0ac42358aa6 0x14ec31186c282b3 0xc3e26483e085b3)) (q (w 0xdee08d81130741 0x34d21f0c32f1975 0xdda22ec5f90be2 0xb7a137c26f064e) (w 0xd9c08c82e303ca 0x4bc0208b888993 0x2ba2b6cc230252 0x8a44a5456f82de))) (q (q (w 0x185e28b894a8aef 0x12b402080251629 0x1a8e094812f0966 0x4b402180450b69) (w 0x2ed41ba44018802 0xab40218d2c8ddf 0xb341688edf025a 0x1332377cb630dde)) (q (w 0x2442046f98746 0x216a40dc8430f23 0x24c679c88918012 0x18124a3c55103ad) (w 0x2cca302c71f0ef6 0xc8c404447588ea 0x14633c80509293 0x291a4ccc2ed05b9))))))))) (q (q (q (q (q (q (q (q (w 0x29044134a67834e 0xaf2536c07d0cf2 0x62c53dc0d1065e 0x2cce570889895d7) (w 0x22645c1cdc7113d 0x2efe0b68e14976b 0xb746a5829506cd 0x1f945da8b05034e)) (q (w 0xdaa5dac89905de 0x2e0a602c405180a 0x12dc08f8bb50bae 0x1524599411f9132) (w 0x47c3b681150f7e 0x3bc536880b112e 0x29b440584b700a2 0x47e76982e0822b))) (q (q (w 0x454734889905de 0x456536880b112e 0x43e177810f023d 0x43c3df80fb1505) (w 0x29b44058897079a 0x12dc028410f822a 0x4540878898822b 0x338a087ca6d1016)) (q (w 0x26f42d2411589b6 0xaf415c81810cd2 0x19f444a411f8646 0x35d440049bd8012) (w 0x374a536c82713ce 0xf2541cf1b0cd6 0x89c0ec4b338cfa 0x107a5c1c18717a2)))) (q (q (q (w 0x190c77b441f8846 0x24942a64bb58be2 0x30761a48d1c924b 0x1abe25a84f70d5d) (w 0x1aba62ac2c915c1 0xfaa357c3a50b32 0x36c260bcc170796 0x111c4a54c8f8642)) (q (w 0x6dc1e885b69987 0x338e24b84ac9993 0xf7a676c3df1e39 0x30ac5434d4388a6) (w 0x1ef2615c61d194a 0x6419f83631626 0x12b26c3c015001e 0x19ec3f74a0f941e))) (q (q (w 0x1e0c5dd87b08fdf 0x3c00c8349069e 0x364e19f817f002a 0x1ef46eec53f1341) (w 0x385678982809beb 0x1da42f8850f1335 0x1ffc00a800f0032 0xd445ef4e218d02)) (q (w 0x388633e8e209c7b 0x1da2541c0d91505 0x6400787e51b7a 0x1ffa725ce21002a) (w 0x38843f285070cf6 0x388623b856b1c96 0x23d61d385f711e9 0x1e32725c07d0ecd))))) (q (q (q (q (w 0x13ec5fe4e4d92de 0x64453c8b8097fb 0x33961538ce494f3 0x161a734c16d1585) (w 0xc8c4c74e6d8862 0x1ffc58387e49d17 0x146c2c34ed38cfe 0x33b2789c54f1e1f)) (q (w 0x3b4a676c4110a9e 0x1a143b64ed38d0a 0x54007801901a6 0xafc34280e89e37) (w 0x3a60be800f0032 0x3a41788a550ecd 0x640078ed31e36 0x145450740e9802a))) (q (q (w 0xca478d86850fca 0x19fc3ff80e90ede 0x3a600a8019001e 0x3b4e2f883ad0eb1) (w 0x106278dc35716bd 0x1e3220cc5210a36 0x6400780e907c2 0x25542cd4f3b802a)) (q (w 0x12cc3358f3d89ee 0x3641d68dd30622 0x1e3433e87e511f6 0x1fbc00c8015001e) (w 0x3cec3ff86d101d2 0xb8a3f7ce210fd6 0x259279dc11906c6 0x295407787d305d6)))) (q (q (q (w 0x5400787830252 0x1e3406c87ef0032 0x5400c800f01d2 0x1da24b2c6810fca) (w 0x1ffc34a89651e3e 0x1fac3f787830026 0x3c074878d1c42 0x368a3f7c0150032)) (q (w 0x3a43c6876f02fe 0x5400c800f0fde 0x2594638878292cb 0x3c074878d0ede) (w 0x3a63f780150032 0x1e223f7c4db0999 0x186c30e81a70b8a 0x4643c18d1d05a2))) (q (q (w 0x3a41d184d501de 0x135429789a092cb 0x34ea710c0e90746 0x14bc2aa86c31492) (w 0x3bc07c87bd09aa 0xd241ba82770dde 0xe8c20a83970e6a 0x29260748409081e)) (q (w 0x1b0c3c4861b1ac9 0x1d9c07483a3129e 0x23d26b2c37504f6 0x28ac3b64f1f8a22) (w 0x1ef429f8d3b09ae 0x135437c80ef0232 0x103c1d184150a5e 0x29243c180e90812)))))) (q (q (q (q (q (w 0x15547108d3a9e7f 0xd3c3de811909aa 0xe8c20a8f3f1aca 0x1e0c0748409081e) (w 0x34c3514a499492 0x3cfe03c82809acb 0x111c39189bb07e2 0x10a41138b470e2a)) (q (w 0xd541a886450c92 0x24927a0c4e70c3a 0x139c7a0847108d6 0x35c3764f4186ae) (w 0xf942d84f438196 0x34c2598cfb0256 0x1db447e878c9e8b 0x3d1e3b8867d0cfe))) (q (q (w 0x30a423e853b1571 0x35d44c384a288fb 0xa0477381b100fa 0x1c5438f872308fa) (w 0x34e432282270e32 0x3d1a4c3c61d08ee 0x3bc7a28f4115b2 0x155478e84d50eda)) (q (w 0x1cd430e89871a76 0x292425b83a3072e 0x3a42048415081e 0xd5c3de835506a2) (w 0xe443ee85c4930f 0x23ec1678311034e 0x1b4433f878d054e 0x8c611885c29dcf)))) (q (q (q (w 0x2f2c6a885770b41 0x17c47698a11075a 0x8c434a85cb0ed2 0x1cd431d8ee70ee2) (w 0x3a420783a3072e 0x15de03e89148463 0x1db407782310ece 0x155478e816d09aa)) (q (w 0x29245c383a31a76 0x3a42048415081e 0x1ef41aa8351067e 0x3bc710423186ae) (w 0x3b9e069876c9c43 0x15543de4f418d02 0x3d0452a4f4589aa 0x18da7a0c5cb0ece))) (q (q (w 0x9762e185bd04ba 0x3d1e2aa87ef0bbd 0x7641398f351bcd 0x11c3c6818b153a) (w 0xd5c3de8f471a76 0x7043c1876706a2 0x10541cb87350392 0x3d043b484b70812)) (q (w 0x3a41d1840f04ba 0xb3a54ec1a70c76 0xafa6f3c2a71c42 0x3146f3878d141a) (w 0x10542078a49170e 0x726f3c0e90812 0x3932710ca3918fa 0x379c7108311141a))))) (q (q (q (q (w 0x78c0f587bd0462 0x2e1c3c181cd06ae 0xcfc20484151492 0x3a41d1840f04ba) (w 0x73654e81a70c76 0x103c12e8f410bbd 0x71431d80e90746 0x291c3c641e3839a)) (q (w 0x1d9c0f1807d0cf2 0x1da40d381cd038a 0xe8c207825d1e82 0x2e1a0e6c63b01d2) (w 0x102420a8a491332 0x3a420781cd067e 0x103c12e8f410bbe 0x78e31d80e90746))) (q (q (w 0x7cc07780610259 0x2e1c0f182eb12a6 0xcfc20484151492 0x3d0415981a50fba) (w 0x171431b820f04ba 0x3a420783a3039a 0x11f414041a58c76 0x89c38a871f0e46)) (q (w 0x11dc69c81e38c8a 0xe5c39a81d10462 0x18dc11f861b1492 0x103c1a881cd0b8a) (w 0x1e0c31d80e90746 0xe243b3447d834a 0x9747a0876908fa 0x18ec07483a3081e)))) (q (q (q (w 0x78a0d2c1a50f06 0x1e0c23b8d3906a2 0x1cd402387671b0a 0x8fc30d84b7072e) (w 0x6943c685c50c6e 0xe8c12e8f41039a 0x103c524833f0c76 0x8c43c141cd81d2)) (q (w 0xcfc0d2878d1b0a 0x1e3433c85df039a 0x18ec12e8f41034a 0x696074840f0746) (w 0x1db43b8840d0ed1 0x1e24342867f0d06 0x4643c141cd834a 0x14cc26a87bd168e))) (q (q (w 0xdbc2e4852f0a7e 0x1cd434a8a651252 0x187407483a3072e 0x6943c481cd0f1a) (w 0x14bc27186f883c7 0x6943c480e9151e 0x199c6e942318abe 0x1da43b680d90462)) (q (w 0x78c3b8867b0cfa 0x78e0e6878d0d0e 0x19d43b88dc50ed1 0x10540f187e10ce6) (w 0x1e240748409081e 0x3641ff41e3834a 0x3c7408c876d0f7a 0x1dc4494852f09aa))))))) (q (q (q (q (q (q (w 0x34ec4c387830026 0x29245c383a303c6 0x3a42048415081e 0x1e340d287890c3a) (w 0x1f406641a5839a 0x78e0348398839b 0xe8c476852f0999 0x8c63b881a501d2)) (q (w 0x34ec29f89650f79 0x103c20488ed0a5e 0x3a40d28771082a 0x28c43418b548713) (w 0x3a4204840f082a 0xe2426b876d0a2a 0x19fc3b886950462 0xe261148d128463))) (q (q (w 0xb340778b5f1e89 0x392c095440d854e 0x171407781c501b2 0x14bc30d878909aa) (w 0x1dc44768933194a 0xe8c20687830026 0x10542078a49170e 0x1e340d280e90812)) (q (w 0x30c26a440d8462 0x3a4118878d0746 0x286c1c482b88187 0x256434e84ad0c4a) (w 0x14bc36088f70d86 0xe5c39a80d90186 0x2cb416c82310f1a 0x1024207840d1a76)))) (q (q (q (w 0x30e0d280e9082a 0x23b4118c67d0ee1 0x694061876d0a5e 0x34ec4b28df48713) (w 0x30c3b683891e3a 0x102420783a3082a 0x64a061c1a501d2 0x38920c9c3ad0a2a)) (q (w 0x696532832d031e 0x2eca073c2b301cd 0x102420780c30012 0x1d621c4c0e9082a) (w 0xeb46e985a1056a 0xe261c48e8c881b 0x252a23ec61d19e9 0x140c18e83311a2a))) (q (q (w 0x321a4a9cac70a2e 0x6ec238846b1da2 0x177c30d81d10c8a 0x18ec3c485c30b8a) (w 0x1e341d183970e6a 0x1a043b485f10d0a 0x8ac3b880090eda 0x103c0618bb30712)) (q (w 0x69c07484150812 0x33ac5f38c1492cb 0x1c7c3868965079a 0x357416782470e32) (w 0xe5c39a8101054e 0x1da42f887e7034a 0x1db4342878d0d02 0x2ecc11587710012))))) (q (q (q (q (w 0x1054204840f0186 0x1604782496581d2 0x2f9c1d48dc10c3e 0x32745ec8cf70b1e) (w 0x261e2f887e7079a 0x17142de81c50bbd 0x7144e287669333 0x160425f4767834e)) (q (w 0x8fc31b4a498932 0x309414046378c76 0x1c544a587230d2e 0x170c2ef81d10c6e) (w 0x11ec238846b0ece 0x266430d86450c8e 0x25943c189870f12 0x1da42f881a50fce))) (q (q (w 0x18ec34286810f1a 0x1db41d183970e6a 0x2ecc11587710012 0x1054204840f0186) (w 0x3262061c38901d2 0x199c26141a58a9e 0x366c31189288457 0x131c19886aa8713)) (q (w 0x122c6af46378e3e 0x379435547678db2 0x254a138c33104e2 0x17c434a899b1aa2) (w 0x254e28a8c308fcf 0x301a4b2c0c90dc9 0x12aa4c3c58f1106 0x140c30b48ad915a)))) (q (q (q (w 0x1cc0348dc08c2f 0x2d56285856a953b 0x131201cc03b0071 0x17c45e8403b8a6e) (w 0x321e0648d2a980f 0x4b25f4c07d17d1 0x3c8264ec0690092 0xf645484d138192)) (q (w 0x148428d80109523 0x153c26840398072 0x2ac0ad80b09a77 0x357e2908e5282b7) (w 0x3706117822706ed 0x2dba51bc069146d 0x3ec4f04dc585d6 0x379e38f8ab89bcb))) (q (q (w 0x1c8c07f80630505 0x90c38e87150dda 0xee26fac37706e6 0x88c15e4e21883a) (w 0x19cc72f4e4b844a 0x394e1948cba9c9b 0x3a3628380ed0ad5 0x3b4669f8bef0e39)) (q (w 0x13cc22a84311c11 0x359c56f84c488ab 0x3c8628d8e0895bf 0xde4132898d0729) (w 0x382279ac6950be2 0x27a7a0c4890906 0x19ec4f34f4584c2 0x45c08886f89e8f)))))) (q (q (q (q (q (w 0x46417b4f4989a2 0x3d2e2f7859a85ef 0x3d3624084871c11 0x279c06985151865) (w 0x20b42f88677104e 0x3d32619c675127e 0x3d3e2c3858d0a9e 0x25c449f85151d65)) (q (w 0x3d4649f88210652 0x3d347348b790f69 0x200403e89bf1a76 0x94e7a8825305ea) (w 0x3aca72ac2f51ca9 0x1b5c72a8801140e 0x94c41a4e6989b6 0x281c4004c339866))) (q (q (w 0x11ec6164f51822a 0x17c479a816f0f2a 0x20bc3478f51106a 0x24fc33a882d0dae) (w 0x1a4a347c677104e 0x1b5c26d868f1866 0x19dc00488268d1f 0x1a3e3478829185b)) (q (w 0x2922619ced70f29 0x1b9c32c874d0bde 0x3b6c30d862708ce 0x33ac6048cf71376) (w 0x163c418882310de 0x37943da4659905e 0x33de0b7816d0f2a 0x200441687550cb1)))) (q (q (q (w 0x12dc5998839105e 0x1d562f88bfe8cb3 0x20044168659106a 0x12dc5998839105e) (w 0x122c4378c328cb3 0x1a044134c3388ce 0xe4232cc6590012 0x186c499833f131a)) (q (w 0x1a5433186610bde 0xa7c25b8b331072 0x35ac3ca498d8cb2 0x2634233848b10de) (w 0x2ccc4998838931b 0x116404e4de5896e 0x1ed40b2816300aa 0xc2c494852f0a92))) (q (q (w 0xe3c143829d1272 0x1ae202ac7d70726 0x2766a084b90b5a 0x207c0808f0b125a) (w 0x32842c4428785d6 0xc2c29789288617 0xa1c1c780550622 0x26342398de5067e)) (q (w 0x12dc5998839105e 0x2a143da40558cb2 0x20bc02a816d071f 0x16dc0d38c2a80ab) (w 0x2d1c40f886f0cb3 0x151c35f86ab0bf2 0x208c68c883115b2 0x11cc41a882f06de))))) (q (q (q (q (w 0x12dc59988390d2a 0x99457d87948d73 0x1ae4188838b1472 0xcfc2a487b502da) (w 0x20bc14386bf15b2 0x12dc59988390d2a 0x15436c8473106a 0x2ed43d4835a850f)) (q (w 0x21bc20b8a4b04d2 0x152449980090b26 0x1014399874d0e72 0x20c468c8ad90a8e) (w 0x20e434a882f06de 0x20b441184b71666 0x11cc14388010eaa 0x20e402a86d9106a))) (q (q (w 0x20bc1b684b71666 0xd641a9863680ab 0xa1e34a8405124a 0x305220bc11915c9) (w 0x3cc2fc84ad1772 0x2494167858109ce 0x16cc223866d0cd6 0x6c46fb835506a2)) (q (w 0x24cc2af88311046 0x200456c869506de 0x135422f8dcc8d73 0x1ae440f811902ce) (w 0xcfc41487b502da 0x2b6429784731266 0x2aea22fc835105e 0x152c263894b0dea)))) (q (q (q (w 0x117c1ac83530a8a 0xdbc56c8681104e 0x20c441186951266 0x20d4239882f00aa) (w 0x1ae633d883888bf 0x357c790445f88be 0x1bd626b8f4f158a 0x2ab437588831265)) (q (w 0x125479784250ee6 0x12cc5ae83310cd6 0x14545078a8b0d52 0x1a54418882301a6) (w 0x1a0441385930c76 0x117e35c882f08be 0x1e5435cc0770b45 0x4c40f82650546))) (q (q (w 0x1dc5bc47a99002 0x5bc0b687950f6a 0x24e6009881f1002 0x279c12f8f4b0cb5) (w 0xe541c988271616 0xbec3d489390dea 0x20b42c787d70026 0xcf431c47a98db2)) (q (w 0x17bc331865b0902 0x20e434a83110d56 0x24e60698cd4867b 0xb24c6c16f0f2a) (w 0x24cc30d865b0bde 0x1b644c68391067e 0x15cc64c8cec931b 0x24a22b9c4d71e9a)))))))) (q (q (q (q (q (q (q (w 0x17bc30d86a91566 0x1bd42b986630cc2 0xcf44c6882709ae 0x20e434a86d9105a) (w 0x117c02a88290f52 0xcf6347882f1002 0x1dc2d181cf103d 0x20bc1bf8385070e)) (q (w 0x2a620e7c2651002 0x61c171871d1e86 0x77c0d381ad0366 0x1f5c1b0807703ba) (w 0x20bc40088311046 0x1ae440f407785fe 0x73c37a882700ee 0xa8c14c828d0f2a))) (q (q (w 0x1f5c36c833d04ca 0x20bc40080551052 0x207a03bc45f105a 0x1d5441c8b2b0026) (w 0x117c4168077106a 0x2f4203bc82f1002 0x61e2fa8abb0446 0x37220d6c07307e5)) (q (w 0x46440f41b38a1e 0xf1c4f389e4867b 0xe16503882686ff 0x19121c3c2730c95) (w 0x1b54568445f88ee 0x1ae608c84d08ae7 0x20da3aac1190805 0x19dc41b47a98cea)))) (q (q (q (w 0x26346de8826931b 0x20b23d4c7a9105a 0x186c494498d9462 0x20dc38d8eb2941f) (w 0x20ac734868e8e37 0x3132347c8370f52 0x1c6c41447a98d2a 0x55c494468f8d1e)) (q (w 0xd7417141579266 0x2ace19488208e37 0x3d12568c8ef0f69 0x1a4373446388c6) (w 0x2cae3268afb80e6 0x209a5e8c4f713a1 0x15d429184cf04b6 0x114c22a8bd11056))) (q (q (w 0x15ac4154c2b9666 0x13dc2338c2b1b42 0x1236295848c9857 0x391a295cc2b0862) (w 0x1b9416782cd0e16 0x26ec034866f092e 0x209c069812b095a 0x3bc08c851b103e)) (q (w 0x13342688e09078e 0x169c27b88231522 0x15d43eb8f49003e 0x10c422a84670a56) (w 0xd8c43b8820989b 0x4040b3881f067e 0x11643ca8c9b01de 0x15ec28d8e091e82))))) (q (q (q (q (w 0x24413843108aa 0x116641a8c4d1052 0x20a422c8dc91055 0x116641a84f7189a) (w 0x20a243bc9bf099d 0x1e5403c88771a4a 0x1ed422a84530906 0x1166295857508b2)) (q (w 0x244148cb909a1 0x382428d882701a6 0x1154295857508b2 0xf1c6b544598862) (w 0x209c0048829099a 0x122c7a687950a36 0x116422a84670aea 0x11545e8882a88ab))) (q (q (w 0x11661d384b288ab 0x125c1e883cb0731 0x1e425684b307e2 0x1e54272882701a6) (w 0x15ec2458f4d0dea 0x20c45e8882b0af2 0x115441784f708ce 0xcfc1c888208a57)) (q (w 0x25c465283110652 0x2ddc30f864904ca 0x146c41388f516ba 0x13dc233882309ca) (w 0x1154417852b106a 0x15ec2bc8c2b1072 0xcfc471882090ef 0x32941888cb30c92)))) (q (q (q (w 0x3d043ca897108e6 0x119c2bc857b10ee 0x20bc295883509ee 0x1234615883908aa) (w 0x10c6615852b0862 0x3482246c51b1e99 0x2a3c2fb864904da 0x20d42398b5d0f2a)) (q (w 0x20ac28d848d1e82 0x25c44cd822f0ace 0x20a400488270d2a 0x20e422a882f0862) (w 0x119c41888231856 0x714799426d89ee 0x115639c8ef68863 0x16c2246c61d0bd5))) (q (q (w 0x20c46b2452b8c3e 0x15ee3fb8c128af3 0x1424511853b0ad9 0x14fc1a786c28adb) (w 0x15642ad8e088bd7 0x187e088878c8ab7 0x199c58f8dab103d 0x21de29f8a228fef)) (q (w 0x14fc26781190f69 0xf1c2d848e38a5e 0x209a5e8c66b099a 0x189438e4c139456) (w 0x31365ba87b49857 0x1b022aec4070ab9 0x9c2574a0b9416 0x1d4265cc197075e)))))) (q (q (q (q (q (w 0xe9c512475182ee 0x33b677686c0944b 0x11a435e844907d5 0x12c0964d418a76) (w 0x14ec23485629acb 0x24611b80909b9b 0x20e20e3c5cb038d 0x20a26f2cb331a06)) (q (w 0x39a65998839156e 0x3ace06b8b150955 0x20e276bc3db09a5 0x143c4138edb8cfa) (w 0x1b9c5ed4eed8a12 0x3d0608982e09e43 0x1f2a7a2c36105b9 0xfba3e5c2a30db2))) (q (q (w 0x12d41d284d3078e 0x134429785689e97 0x3d462e9865c9e9f 0x38227a9c52f1d45) (w 0x20ac2a98f558a42 0x3a22279c4f31ea6 0xb8c7a58daf038a 0xd5c40f837b09a6)) (q (w 0x1ed41de88ed067e 0x153c2a985551c12 0x20e425a852f0fae 0x187a744c4f30cfa) (w 0xa8441a4117822e 0xfac0ad880108ee 0x3d2c1e3806100fa 0x2cec3ca811709a6)))) (q (q (q (w 0x15742178439077a 0x56e41584b5074a 0x1aac217c2290b41 0x13f427d894b0bfa) (w 0x1ed41a985651202 0x24a4127815b0ab6 0x1a54744882b11da 0x1a041d28839105a)) (q (w 0x14bc27984b50cfa 0x2aca0adc8311046 0x159429f87b502d2 0xbfc768856489e7) (w 0xa8410f88211002 0x2c412a829b0546 0xcc01b84f31d8a 0x208c59d83c30f2a))) (q (q (w 0x25c41d287d71062 0x266c41a822f0bf6 0x20b434a89711462 0xf1c1f584670a1e) (w 0x19f434084cd1072 0xce0ad882b074a 0xb3416882ad1db9 0x15942998b471266)) (q (w 0x207c2b2853b09e7 0x17ec25387b50232 0x25c44cd80ef045e 0x13dc2688839105a) (w 0xcc25a867d0d02 0x56c41888231056 0x13f6340882c8067 0x2b0c36c88351462))))) (q (q (q (q (w 0x19f441c869502da 0x252c44186be8ab7 0x20b42c785fb155a 0x1a5441888230d02) (w 0x73a2aec67d1072 0x1bd43ca865f053e 0x186c23987cb0db2 0x1ed42ae85451252)) (q (w 0x20844cd85ef0ab6 0x25c4194831d0662 0x20bc21f867d1072 0x9b428d8e091522) (w 0x1ed20e7c03309ee 0x5ac41083291012 0x119c3ca858502de 0xf1c1f783eb00f2))) (q (q (w 0x73c25a84cd074a 0x56c019867d1072 0x3b7c51b836a8067 0x23b42a58545080a) (w 0x1ed440f80b306ae 0xef408b837b0df2 0x1f5c4188823096a 0x13440778c990836)) (q (w 0xcc33e883902b6 0x1ed4279833c839f 0x25c429f853b0662 0x13dc290882b1d46) (w 0x134441c80ef039e 0x56c019841b0cfa 0xd6a019c8311046 0x93c6ef894b064e)))) (q (q (q (w 0x1cc434a86c11252 0x14bc4da415b8e92 0x73e76d882b09a2 0x295416f82eb1001) (w 0xd3c1ab8821103e 0x155447687b5067e 0x19f441c84d10a5e 0x73e0e78033018a)) (q (w 0xcc0e780ef1475 0x3c40398f208067 0x153c2a98e08839f 0x13360778ae4867b) (w 0x156e2e781c503ed 0x20ac2b5850f1db5 0x156a2aec03309ae 0x2643c683df006a))) (q (q (w 0xa8405880af012a 0x173c1498e5c806b 0x1e341ef8293838a 0x156e3eb80950132) (w 0xc9475480bf1dd1 0x2240a7814d0ac2 0x5a4410855b0156 0x2ec40f8dab006a)) (q (w 0xa8437384a30166 0x3bc020806100e6 0x4bc3a687491002 0x208c5b68a550252) (w 0x11a423784671062 0x11e43ca8477106a 0xcc26b882b0aba 0x4bc02081ce806b))))))) (q (q (q (q (w 0xd43da853f0252 0x135c41588311046 0x3bb425340358066 0x31c5b68c048157) (w 0x20c4411846f08d2 0x2cac5f840bb803e 0x2ec0638ee10ad2 0x45c07788311046)) (q (w 0x20ac01a80ab0f6a 0xdd205dc03309ae 0x1bbc4b68117844a 0x2fc45ed414d8692) (w 0x31c77086e7039f 0x208c76f812d00d2 0x135c41580351062 0x4e45a1455b8066))) (q (q (w 0x16644cd8eda8abb 0x1e34149880103b6 0x20bc1ec8e090aba 0x158471088351606) (w 0xfc41f78dab08ee 0xfc64e804b103e 0x1ed439c86e70946 0x20c4411853f17e2)) (q (w 0x2ec06284a10fae 0x156c09184e9016a 0xcc26b882b006a 0x15764da8eda8177) (w 0x187e01984d71056 0x1b9c3ca804b1ccd 0x33c30f8bf10176 0x13a405a88311046)))) (q (q (w 0x20ac01a855b0246 0x165201ac03309ae 0x1a545ae899b0562 0xfbc2b083b91db6) (w 0x128c0258bef07e2 0x1b9c034812d0c3e 0x2db40e787390e96 0x20c441180c7019e)) (w 0x135c41584a1096e 0x2ee01a841b0066 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,10847144930335655264275),(4,712789),(6,14228553877),(8,119860593524869),(9,139103321989303),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,8855477612800871088297),(22,59380540940373),(23,846777897163235461),(25,972895731307675700),(26,8191322759758605615156),(28,8302007727800624390277),(29,436896997912920086),(30,117661972725812),(35,1026920227353051177),(40,1121523315171057833),(42,70126184053338429637451828),(45,1040433780048076967),(47,8781695141205104771240),(49,1476534279),(50,47832446869511),(51,5838807047),(53,47833319546887),(55,563017030409134125),(59,70126184053338429638115380),(66,67077792981023),(67,55531042119757),(69,68726255362065),(71,434193),(72,112162870763652),(73,454917444675936324),(75,117657408553013),(78,33249260496571284593238038),(85,98962556485663),(92,6308716599),(93,8191322759756993953813),(95,1819512527936544812),(97,80273342496881),(102,46732801130504),(109,6778429445),(110,8302039248048468779060),(113,7859128219301800099880),(114,7859209291242790887558),(115,81923415244853),(116,1335409),(117,68726255394893),(118,68725181653069),(129,14647138180723542056964),(130,1842018981268070406),(131,15089828501748629823497),(132,5838921759),(135,9187505485982911357012),(138,9187564039927041032361),(139,35738289152045),(143,70126147029208501911461908),(147,77380144848943670346965168),(158,116557896908853),(160,74962256302693472711598151),(161,549464995814227976),(163,414377900465692699),(164,2324537473809313357832),(166,477417848747515926),(171,68726858965015),(172,9445872500154771898583),(173,20771337602317228685814129921330954270),(176,14647012066189342294020),(186,170161456337575601869779096912309474443270),(187,6308765755),(188,131957302001805),(189,1117009263874285661),(195,62129320009773),(201,563012082606972948),(202,10773348923201055662084),(203,10773348927599370608644),(205,981902380739707084),(209,11275468820),(210,1013430327178879111),(214,5369266181),(217,68727060832343),(220,7181353014),(221,10847144907794660253702),(222,88859811120683203371794438),(227,1040457422433755271),(229,1040435979809448071),(230,46732801286166),(231,1783483733065171010),(235,77380587521269540861190228),(241,32039855016569794759639049),(243,51682885427219),(248,70427603671345663134802062),(252,17614319690372888063741565640496234533),(257,1080991469421314214),(258,876638),(261,77379554481079565960872095),(262,1806001728584532012),(264,116557896908809),(265,7382507579),(268,55531041947701),(269,954843394345042007),(270,76472860107358096155877460),(271,102266259734690),(277,67625804152854),(280,959346993972412540),(282,77379554463065167384281233),(292,30239925592079),(294,4362526768),(297,5192913425520474387417702595985460),(299,72241877799447149084442760),(300,53332152991799),(301,1237077),(302,1080991469421576390),(305,71938724074897649618436255),(310,121510062096436),(311,68723839180841),(312,4612235482323690332168),(314,35738154803217),(319,9150233644884560453692),(322,262474118076930293647676858374),(323,170159960956082824858320945074964460486719),(325,869296994543485073),(326,1085473625552068770),(327,72845455265533977341075592),(329,4888632698092794394395050402521221),(331,16980295843),(338,454917444138770437),(343,36876370028337545041420332),(354,8389140539),(361,963862688898400341),(362,139102583029846),(364,62128917176382),(379,64986847187275520993910935),(386,68725651284013),(388,16979877972),(389,77379554490082913703403580),(390,7932969247590541787283),(391,1035947224662728838),(409,5192893613642961807120188782674079),(414,8302039254097393516596),(419,1819512527936479273),(431,869299742987010207),(432,869299743725289634),(435,860288145685758111),(437,1842008532686258180),(439,563017031214809165),(444,563012082741321776),(445,7932987261437885997188),(447,8412611612899153444905),(448,83018832584712),(450,116560312565801),(451,508966136889843753),(452,68727060684848),(455,810734801258209332),(459,80273342496835),(460,32039855016569794759639046),(464,887298196832829572),(465,896305396087570564),(473,454917444139106381),(474,10773348932546904498180),(476,11953940565911115702276),(479,125358554316997),(480,116561924366468),(481,125358017388676),(482,125358554259588),(490,60480052453383),(491,12027736550504854511622),(494,117661570228358),(495,126457663250566),(496,8389058613),(502,114903663280136),(507,16106971203),(509,12147720276),(511,52231030431764),(512,56631627628551),(513,1121502422369558678),(514,15053020595190753755202),(516,923326993851793540),(518,4612172462718186045493),(519,932334193106534532),(521,53332018856013),(522,986377388634980484),(523,8302034750498370150559),(524,1013431426489106595),(527,6241755206),(535,486444289657118765),(536,72846340961482432291725481),(539,130307430326404),(549,4058707082415199346758),(551,101167351906367),(552,7584014415),(554,14647165200672978731078),(555,77380144848956866029813934),(556,50583239761940),(558,20771479616315401206964439781539463174),(559,62129789829217),(561,131402243891334),(566,563012082607071317),(569,1080990366486618164),(570,508967237811183693),(574,62129319985239),(575,2271892347914856037619194541916176),(582,62129319755838),(583,9445872508950931841197),(591,14351972260597132320786),(593,1787965339640979460),(595,6510313503),(600,8892407130297883828398),(611,309519165997544756919495245870),(612,64986515109848999223640223),(614,1013431976379195415),(628,6510190600),(629,16107004001),(633,20771337609745473384436218884910317590),(636,123314344747336099095494722),(638,117110068772916),(646,279806488991789446951831347255),(655,9335061429123894853728),(659,12684025909),(661,2292167330482734883046410131292204),(666,72845418376549429549342860),(670,53331683303455),(673,6107619359),(686,959365683186745396),(691,53332488675408),(694,477437092348731412),(695,68009752068149049088393352),(696,68010194889106355112902815),(697,9187564043225643098296),(699,5704589334),(700,6641242244435635961908),(701,463924641380319239),(704,68726725271643),(712,213861857525859),(721,463901001410486280),(724,76472859994754359093379231),(732,1121523314164293729),(740,67077122302031),(752,6375989316),(757,60479649619999),(758,20771398479259925572409339057071931438),(767,13429788193594314358860),(768,13429734148748914294828),(769,13429788193594314162220),(770,307042076882518952194490089516),(771,9335137996365947764900),(779,309517049787010571166598676524),(780,1135037413527748780),(784,508963389318815791),(790,13503521126143398363182),(794,131957436235950),(795,67959316887795806112162140191086559278),(796,131407076245678),(806,122060219744264),(810,11207573545),(811,499951789131743254),(812,455617247425462296112953745478),(839,106114952658996),(844,68726724984891),(849,3911124121526622322708),(855,534854477731978009061391564837),(858,122105677245192745599516722),(860,999917878961954975),(869,1157562001754161216),(877,123315045795675641727402050),(878,68723839320117),(879,1044962112981942327),(880,1751936540138848260),(881,5704687624),(882,1769950938648330244),(883,1787965337157812228),(884,16711131233),(885,1751958533056086060),(886,1823994134176776196),(887,32038969482773467121418262),(888,486444291267928132),(889,7181475876),(891,3252503),(893,563017030409003053),(896,3252517),(897,131957435982015),(899,3350821),(900,3186983),(902,3252519),(903,6789226069124778221599),(904,1842020080779714564),(905,3350823),(906,1769972931565568044),(907,14646976032994075500562),(908,1783483730447679532),(909,869297544701984918),(910,1819512527466643500),(911,1842030525603495980),(914,262469584900340221156704436228),(915,14352044320389790793794),(916,14499618272979467206722),(917,14794766178158820032578),(921,3350847),(922,80273342496875),(924,3252549),(925,3318085),(927,3187015),(929,3252551),(930,3318087),(932,14942340130748496445506),(933,14647120165776485146642),(934,14610298737421724516418),(935,3691151379),(936,255044061170305523542470934572),(937,5192886172401683367290121199845428),(938,1121514517668749471),(939,307046308233595102631970586668),(940,563009333827764284),(941,423386197419933718),(942,3318111),(943,12876304794493026664514),(947,8892344074404938391697),(948,1026900988382969956),(950,954843394345042004),(951,864771401797632064),(952,1134987379439861884),(954,1080944183911415920),(956,2990405),(958,963850593599782998),(960,33853686508386851798302724),(961,819735405523927094),(964,1035908187637710950),(965,1008886589873487968),(966,810728206269186100),(968,116560447070262),(973,981901280825409620),(974,2150098844208105591415719610859524),(980,8389492821),(990,711649014467035166),(997,8892402629996791210129),(1002,9445746396616225054880),(1006,131957436039345),(1007,2150098844208105591415721020260358),(1008,1117012568181407864),(1009,14905532223640260059189),(1011,563012082942648386),(1014,9335137996365679403184),(1015,1121520017173307590),(1017,5192893616968946697634414771699834),(1018,1044962120432017577),(1019,4503227306076033162557995457454132),(1022,77380144799411771631214737),(1028,4362567711),(1035,20771378196846996932004104412875571244),(1037,117661972742198),(1042,2150170653798360943369593620054020),(1049,67627347927078),(1054,1491011),(1055,4362510367),(1062,62129319952422),(1067,11252991316006586122306),(1074,463922444504588329),(1079,1035926876180766772),(1081,14647138180723541983236),(1083,6510256159),(1085,77380144799411771899838671),(1087,62129655119889),(1088,450407795855368232),(1089,56631426015279),(1090,1071984270166646953),(1092,4612194980714644938793),(1094,633883637721715641268445642897),(1096,117660629770304),(1102,508950742452011053),(1110,454914145604108324),(1117,47831507435527),(1123,8389255239),(1128,55531176370196),(1133,508942496182009901),(1135,495452589295714313),(1137,534855084039823475957910200372),(1141,56631157776466),(1142,8389378110),(1143,68725785419807),(1144,906208985126926689974234890300),(1145,67626139820100),(1146,563012082002993229),(1147,6308913214),(1148,46733606707253),(1149,46733271162933),(1150,5704687638),(1151,2150170652891555898194179481714692),(1153,144296340263207871467024375518977994047492),(1154,5838921748),(1155,67077793439806),(1156,67624126308374),(1157,6308683807),(1158,8302039248048467902494),(1159,51682885484599),(1160,34088551882774),(1161,67077793103919),(1162,5704433672),(1163,4026966066),(1164,4362510386),(1165,8744567407048492089396),(1166,12147720312),(1167,9297884160865784561694),(1168,60480052568134),(1169,9150310206077084893214),(1170,2150173131189928875084353894891550),(1171,161085299392611),(1172,8389509214),(1173,1121520016703086742),(1174,60479448473622),(1175,55528894136325),(1176,139102583783488),(1177,8389509182),(1178,76473450434700800018735264),(1179,68725785501751),(1180,5704589329),(1181,30240126828564),(1182,30240126607365),(1183,16711122996),(1184,7382482995),(1185,9445872508951536042172),(1186,16979525716),(1187,77380587521267887567216724),(1188,68723839246367),(1189,262470492037476332793191841836),(1190,968375087236718727),(1191,62129319952446),(1192,9445872508950931939516),(1193,828761845627920469),(1194,1153060607593250925),(1195,279806489139381407342678802463),(1196,6308741171),(1197,77380587521269540660576461),(1198,46733808001044),(1199,131407076188334),(1200,77380587593332631719485609),(1201,4612194984565687156772),(1202,14499438108649581494276),(1203,8389361717),(1204,8389402677),(1205,454896551270359060),(1206,4362567735),(1207,32989040254996),(1208,8389361724),(1209,8389492796),(1210,35737819299878),(1211,35737819324454),(1212,53332153090118),(1213,414377898989232148),(1214,13540387581146570522690),(1215,2271904730338006202848682145497134),(1216,4362469407),(1217,1071984270166646959),(1218,16912310332),(1219,56631627358255),(1220,32989040255012),(1221,110016824881920224040419396),(1222,68915413108917429611495476),(1223,68727060865084),(1224,8194355943112834937595936186089476),(1225,34088551882790),(1226,55529833930793),(1227,6510313559),(1228,74962256325246109626187959),(1229,8389492828),(1230,90713266470932),(1231,6789217039383924580437),(1232,7584096350),(1233,1026926273861558336),(1234,9298185950420471021628),(1235,7584096348),(1236,9445818464106941382829),(1237,62126769553449),(1238,633901471333153050184327495884),(1239,3763559177234168479748),(1240,68723839246384),(1241,563017031214440493),(1242,8389402718),(1243,563012080190791721),(1244,4021845109566949605384),(1245,5369282601),(1246,139103254085719),(1247,1237000),(1248,60480052510807),(1249,53331616120840),(1250,55528894308390),(1251,7822176147521222909990),(1252,55531511914516),(1253,55531511914578),(1254,11878801463),(1255,6778749013),(1256,14026547292),(1257,136901278072884),(1258,8412535003326976540692),(1259,103909553528885),(1260,414377898519330836),(1261,55531042029576),(1262,3691298847),(1263,62126769496105),(1264,2751643665),(1265,117658348167263),(1266,4698177577),(1267,1026919676791791668),(1268,563003285440045109),(1269,72846082535908822301819039),(1270,1026920776303419446),(1271,563017029805252677),(1272,8389140542),(1273,819754093932625941),(1274,53332488593477),(1275,55531511914549),(1276,12818792558),(1277,477901681466801135825560903729),(1278,109408991060009),(1279,62128917102633),(1280,46732935602212),(1281,1080962873125732404),(1282,696328),(1283,696361),(1284,7584096323),(1285,486444291402006590),(1286,869298644079460514),(1287,16040042590),(1288,68726255476821),(1289,55531042111558),(1290,22541464928263),(1291,1122324),(1292,382843355278901268),(1293,46732801359908),(1294,46732935602207),(1295,11275468809),(1296,5704687657),(1297,6510329941),(1298,53332018872397),(1299,7121298997547969544253),(1300,53332018872340),(1301,696342),(1302,1085495069048692902),(1303,8560329682331609342039),(1305,68727060865116),(1306,47834259308599),(1307,450567),(1308,58337681405931763667296401),(1309,1220630),(1310,9187442420738211446838),(1311,100066162040855),(1312,434184),(1313,222655533957126),(1314,30240126844950),(1315,454892702174330888),(1316,563009333156831302),(1317,56630687752233),(1318,335894),(1319,62129789599789),(1320,3556835333),(1321,563000534983155732),(1322,335892),(1323,434217),(1324,963862685744357416),(1325,53332421566534),(1326,8523260544995784310824),(1327,8389140535),(1328,8389402655),(1329,55528894365737),(1330,563017031214342189),(1331,752156666665181192),(1332,68725987065936),(1333,67077793366063),(1334,8412670159699879526452),(1335,67625669918740),(1336,1157557610485874752),(1337,8389140528),(1338,68725315739679),(1339,68727664713781),(1340,486444288650149893),(1341,8389042212),(1342,8389320789),(1343,68725315903541),(1344,3221561382),(1345,55531041890345),(1346,6912925727),(1347,495452589698629654),(1348,62127104729096),(1349,68725181661204),(1350,1044962114592628775),(1351,67077793439838),(1352,1040455223477985487),(1353,1013430327178879174),(1354,972895730301067411),(1355,9150553435095270719608),(1356,10133602312),(1357,563009333827960868),(1358,31133455808764603409956873),(1359,8389304402),(1360,68723839295519),(1361,8412580035474758303764),(1362,495452590638030895),(1363,109413756493959),(1364,846777897162416149),(1365,131957435981998),(1366,33551491928950896100589612),(1367,8389304380),(1368,56631157776422),(1369,864790092890742836),(1370,62129320009766),(1371,68725315657759),(1372,15053034108739421585474),(1373,62129655570480),(1374,67627549253702),(1375,633898145016036472503902929055),(1376,77380144799411771631329440),(1377,77379554463065167451390111),(1378,77380144799408473029337248),(1379,563017031214735420),(1380,130857387212871),(1381,1040422779696635926),(1382,1135024764445753439),(1383,101167352037399),(1384,6641539504002348539956),(1385,9187564043226247266488),(1386,62126970511368),(1387,77378373745326614956466321),(1388,68727060881502),(1389,76473450290564718738555040),(1390,127558852329543),(1391,8560329633398039961622),(1392,56631157776406),(1393,16040017982),(1394,1013431976379195542),(1395,1080990368634101844),(1396,62129319985231),(1397,68726255165481),(1398,67074571862063),(1399,130303671771268),(1400,1085494519158849702),(1401,77380144655275140729553056),(1402,1040432681274491015),(1403,103914654621847),(1404,60480052453414),(1405,218257487446025),(1406,9445818464105330507885),(1407,6789226060327880024158),(1408,828762947890954291),(1409,56631627399206),(1410,56631627538470),(1411,12684599381),(1412,633893309312739995191319216287),(1413,1139516821281816738),(1414,1135007166018068534),(1415,1135033556780195901),(1416,1135032458745126981),(1417,68725315715103),(1418,32039670540121858879045636),(1419,62128917086216),(1420,6510256196),(1421,12818817134),(1422,563017029335531597),(1423,67077591801911),(1424,382843355748802580),(1425,2150190453584585897409895756611588),(1426,968378385838825631),(1427,7932964725840985636894),(1428,138553766846531),(1430,6510305342),(1431,123314603042287727034376258),(1432,8389533793),(1433,139102583685172),(1434,6510215199),(1435,65541),(1436,53332421550111),(1438,62126769537065),(1439,9150598490336890331256),(1440,9150598493085333971064),(1442,7121280982050014674960),(1443,262470492037476332793527459884),(1444,8412584580857035210768),(1445,212945636025492529259076435972),(1446,222655533981702),(1447,8389484636),(1448,68725651284027),(1449,307042076661112988414421516332),(1450,68725986951245),(1451,1026907583170748508),(1452,77379997225459182223335584),(1453,55528558764037),(1454,8389361723),(1455,34088551858207),(1456,62129655119919),(1457,4161200147),(1458,828762946817441902),(1459,968380035106267295),(1460,968380035039142047),(1461,53332421550148),(1462,794715),(1463,1040435979876753577),(1464,5704507411),(1465,391851654649405462),(1466,3691241492),(1467,68727060791341),(1468,3691241480),(1469,855784546662424726),(1470,2150098843603716459575852614696964),(1471,3221561380),(1472,454892702778163205),(1473,463926289976598566),(1474,8187682863),(1475,981897982156210240),(1476,262473817100029646078455365636),(1477,3691388975),(1478,3173137251242355179540),(1479,55531042111529),(1480,58337607596435821894566047),(1481,869299193969549462),(1482,123314344747334449559617602),(1483,6308716575),(1484,2080440327),(1485,1787975785739788319),(1486,6308634671),(1487,7584178256),(1488,1220616),(1489,17614360195764928077432756408097587204),(1490,55531914666061),(1491,6107619398),(1492,307042983687519092713074475052),(1493,2271899778577775274351287710793772),(1494,3691323399),(1495,3557105669),(1496,6376087637),(1497,981902380337037398),(1498,802222928558244474498673328177),(1499,14966300734),(1500,22542538678277),(1501,968378385771577503),(1502,548905),(1503,8892344059559316627615),(1504,5838921745),(1505,262462330902642123870004674578),(1506,50583642480708),(1507,549493036112388155),(1508,247725470584791078),(1509,68726255427661),(1510,56631627227183),(1511,5704589317),(1512,8191327264451435749459),(1513,56631426293839),(1514,54429986775062),(1515,5839044627),(1516,59380540940356),(1517,1783483733065318466),(1518,7181475908),(1519,7382483003),(1520,307042983687532610109160570924),(1521,277332120402588641210264829996),(1522,262470492037476332792856092678),(1523,6778568709),(1524,56628540153892),(1525,77380144655278989489987729),(1526,1135043453593067613),(1527,14942340134597927993410),(1528,14610298741271156064322),(1529,5704704031),(1530,68725987065941),(1531,122060220317767),(1532,8412526004923814805524),(1533,1135007169977245719),(1534,68726725288027),(1535,508966138433806377),(1536,72845455265533977341075596),(1537,963857187447693335),(1539,563012082741321764),(1540,68726255534157),(1541,14646949005897947717636),(1542,88859848212345678522023942),(1543,12027736550504988786756),(1544,463904850171019311),(1545,116560312565782),(1546,17614360195764928077450771906454241284),(1547,56631426146372),(1548,655427),(1549,7674638256168252850309),(1550,60477502054422),(1551,88255311515560969450618884),(1552,508966136889974829),(1553,55531511914501),(1554,563017030878896181),(1555,14966907031),(1556,6510329873),(1557,14905478179345219928108),(1558,136901277966388),(1559,26391030702085),(1560,6789217039383924539477),(1561,596756620472157318132227538985),(1562,8486515702584237539465),(1563,55617339674526364237086783),(1564,1121527164670107745),(1565,14831755346),(1566,62128715882575),(1567,307042983687519092713074475045),(1568,262471701406067351385574752260),(1569,9445854489604888641720),(1570,10810269458237556883522),(1571,6912958551),(1572,58337423119980733416595496),(1573,7583858705),(1574,810734798036697108),(1575,7583875089),(1576,8389435477),(1577,972895730301067399),(1578,3800452665382124576807),(1579,68727060832333),(1580,52232909922324),(1581,5839020087),(1582,5704802357),(1583,696387),(1584,35737819324438),(1585,8389156914),(1586,563017031214538822),(1587,434198),(1588,5839020053),(1589,623989788998452445540986519582),(1590,1139534415481462938),(1591,62267022343057686991650950),(1592,4362526773),(1593,5839142943),(1594,7248584771),(1595,76473450434700800018350225),(1596,68009715161149554038136982),(1597,5839020054),(1598,163857),(1599,45634095079462),(1600,787356161483545473121201274903),(1601,72846082666534654589804704),(1602,59928551669828),(1603,2068969203677620443952951140073476),(1604,16979230787),(1605,5839003679),(1606,505138779740014902056903049349),(1607,46733808115765),(1608,118761685901462),(1609,34088551882783),(1610,35738288988177),(1611,3691421727),(1612,122060287959175),(1613,180241),(1614,319495),(1615,563003285574262839),(1616,14832083004),(1617,562985691240636436),(1618,68727060881470),(1619,76473450484245892672528553),(1620,3691241489),(1621,55531914567716),(1622,35738154885168),(1623,47833118335029),(1624,62129789337617),(1625,62129789476881),(1626,8389304373),(1627,508967236401635369),(1628,88255274563533723457126437),(1629,4026982453),(1630,12684107838),(1631,1035949974583173326),(1632,100616455241791),(1633,2150170653798176453410861072367660),(1634,8781690619454541864968),(1635,9335137994716412084412),(1636,60480052191239),(1637,1008928926910234782),(1638,563017031214735425),(1639,1040432681274646678),(1640,262474118076966323544475885574),(1641,68726725025851),(1642,2751627281),(1643,68725987065947),(1644,59928753053766),(1645,122603734704231),(1646,68726859505751),(1647,563003285574426644),(1648,88255274414892394825711620),(1649,50583239294995),(1650,3691421732),(1651,8560329699375181013126),(1652,8301791526421677801502),(1653,6912925715),(1654,13503566162689428013134),(1655,2150158270771006118243477641109550),(1656,33539064520742),(1657,563012082607030332),(1658,60480052543575),(1659,68009198607271792415768617),(1660,3763527634444456624148),(1661,54432000286740),(1662,6308945939),(1663,4612194984565687418948),(1664,4095641094161963606038),(1665,8389402641),(1666,131951059804241),(1667,5704687633),(1668,105561505751093),(1669,2535581007851702181243768159764486),(1670,7121267464103569645718),(1671,53332421533776),(1672,62127776063527),(1673,1787965339506745350),(1674,67077793480751),(1675,16979419220),(1676,7382720599),(1677,7382687775),(1678,60477300727830),(1679,382851053470777349),(1680,262472003526792244406432153644),(1681,46733271195701),(1682,5838725128),(1683,6510329933),(1684,17946728128607861300258957993254961196),(1685,252559716987521837668862312452),(1686,262463237744553761983627837444),(1687,1071983720276615337),(1688,8412679160296561352741),(1689,1319590975911280644),(1690,2028404386586195586886435954900998),(1691,262460819745340580137078677510),(1692,62129789739056),(1693,1013430327178879126),(1694,17614319690375608294463698737041571844),(1695,4362461225),(1696,67076719501380),(1697,126457864577158),(1698,999917878961954963),(1699,77380587593332633129058480),(1700,454892702778335252),(1701,8560118009301034123397),(1702,633897844408075202315341512864),(1703,67074370428967),(1704,67077793480783),(1705,5839142991),(1706,454899300049502253),(1707,13503521126143398363185),(1708,75262384554053699334561942),(1709,2292164849161604518157858751168516),(1710,47832917008437),(1711,77380144799408472895103136),(1712,47833453936695),(1713,4026966052),(1714,4764794887),(1715,51682885427238),(1716,130857387474983),(1717,5369282577),(1718,130857454854183),(1719,1237045),(1720,9187491977934352736390),(1721,2150185501824687082370019671310342),(1722,5369266217),(1723,851249057237966949),(1724,5838921736),(1725,98965710602249),(1726,2535563670948496279326199803920428),(1727,55531041988661),(1728,55531042127925),(1729,3394583752918373408805),(1730,1040435979809628329),(1731,7121303500596968398935),(1732,1044962120432017543),(1733,20771439051508284711458845205685714988),(1734,68723436593188),(1735,51683154124870),(1736,55531914371117),(1737,118208439263295),(1738,56631157776446),(1739,2150190453584401461496005454520324),(1740,7181320242),(1741,62128782958640),(1742,12818817118),(1743,12818817089),(1744,9335065932723052249140),(1745,100616454545461),(1746,262473513614020486333089488900),(1747,262460819671553603842240454660),(1748,68726725238869),(1749,999917328065290399),(1750,1652879341253935148),(1751,126457663250599),(1752,46733808074805),(1753,77378373745326065670439072),(1754,2398315446753523048456),(1755,118478493701241618152095750),(1756,14647174208971610841094),(1757,7584096343),(1758,6778789973),(1759,563012082741026871),(1760,7315398701),(1761,563012082606710825),(1762,1040437629546848425),(1763,62129320009815),(1764,62128917282903),(1765,279807395833728110513388732462),(1766,6510313551),(1767,569519521055218417531318689942),(1768,12684009522),(1769,55531042127892),(1770,7181492294),(1771,292763115857453076),(1772,15053097165180512075842),(1773,454899299512557576),(1774,7584096287),(1775,6308732987),(1776,348489191284505879875199094428347768496278),(1777,262474119626695511910847709250),(1778,963869282813771793),(1779,2211045118801780238390740591689772),(1780,119688268305299409180672066),(1781,14610298723676822274079),(1782,1157564208629153856),(1783,1643850149081956356),(1784,307042076661112988413951754284),(1785,104465954168995),(1786,152464114416257645017047235912217982550020),(1787,495452588557656105),(1788,9482765963555997745204),(1789,9482765964655509372982),(1790,139100301328436),(1791,508966138433347621),(1792,10773389486384832880644),(1793,13429734148748914294845),(1794,72846082535909922618753184),(1795,1476558855),(1796,981897982156111924),(1797,5838635015),(1798,4169419077551399444488),(1799,1819516378978721847),(1800,8388993063),(1801,76170628652454438862200956),(1802,262462633281657466569179332624),(1803,2515296122368414715968483146350636),(1804,1085493417432424617),(1805,43985162919943),(1806,302088502893881115386365616172),(1807,981897982156013608),(1808,11953940565911451246596),(1809,88859848212345678522023959),(1810,67623992074276),(1811,2535563671855448907461402672087084),(1812,14905446628856040955950),(1813,1008905279020638229),(1814,1026919677798555669),(1815,563012082606833700),(1816,69217755492009345446109236),(1817,5838905375),(1818,7121262956101197283358),(1819,69218308948374753267679286),(1820,88859848225856477404135430),(1821,3726688205987186515988),(1822,7382458423),(1823,4612109407376003186714),(1824,9298172442926566744188),(1825,277331515939669825596911108140),(1826,62126769496111),(1827,10847144917140509089798),(1828,2150098845719631791801134055735300),(1829,29140346839060),(1830,16979525732),(1831,72544072604064735619702934),(1832,1116979577396068449),(1833,68723839262773),(1834,9445854489054595784873),(1835,55531176370229),(1836,9335169517714511872120),(1837,508963389050462239),(1838,6752283041383941660822),(1839,139104864895076),(1840,32988905766917),(1841,5838921781),(1842,508967235126427693),(1844,963869279995199519),(1845,633901771793477301443161743505),(1846,77379554490087315038904480),(1847,7121262956101197553687),(1848,88255274563518880117227524),(1849,9335065932723052347456),(1850,168798831569560897371252786711065411289129),(1851,14905478176593689428021),(1852,238718270792957957),(1853,77379554490089513927573649),(1854,2292162378722577750531410277908526),(1855,15089945617330784911409),(1856,999920078253678751),(1857,574474000446768720772995268740),(1858,65894058146376852752597022),(1859,8855477612801408032937),(1861,563012082606809141),(1862,68725986992205),(1863,5838635027),(1864,1819516378978721845),(1865,727939572700690847966047551493),(1866,68009715161141307633746065),(1867,9335065932723455115348),(1868,16980435031),(1869,512564606734553706001419346056),(1870,62127776047141),(1871,139100435415094),(1872,1010193228270035550899649757250),(1874,1819516378978721852),(1875,32989308690452),(1876,1819512527936528430),(1877,1819512527668027438),(1878,125358352932996),(1879,1044962113653235767),(1880,35737685041172),(1881,262471096758649569837196681222),(1882,98967321214998),(1883,76473450434700800018342033),(1884,6308945987),(1885,727939574434689301093657149446),(1886,2068969203979667413389927084244996),(1887,712711),(1888,5838921769),(1889,3911101593082252460073),(1891,51683154124822),(1892,6107619350),(1893,262463237855265752722788368388),(1894,18777597035544664911038528446848352260),(1895,55528894382085),(1897,563012082606972988),(1898,7010591510953292767319),(1899,1040450275608019079),(1900,77380144848951916751347888),(1901,117110068969524),(1904,794701),(1905,56630687858729),(1906,62129319952471),(1907,954843394345041941),(1909,335877),(1910,98962556821556),(1911,1463706163987136516),(1912,62129319927895),(1913,60479448145951),(1914,139102583193686),(1915,11953940565911384195142),(1916,1842008535035191302),(1917,59380405968901),(1918,77379554490089513994674321),(1919,130299712036912),(1920,32038969482772916761436166),(1921,1157564208629350464),(1922,56631157776391),(1923,4058747614811174461495),(1924,7121267464103099809831),(1925,56630687875127),(1926,459414994439020584),(1927,77379554490088964776173728),(1928,1044962112981966903),(1929,77379554476576516559511712),(1930,277330607474187983474303238160),(1931,2150158270771006118245676999884844),(1932,1819512527936536622),(1933,3691397151),(1934,1013431976379195590),(1935,68727060734029),(1937,696337),(1938,8389402711),(1939,7181475925),(1940,999917327058460743),(1941,9482761497890326970464),(1942,68010158000121807321170079),(1943,13429734148748914237484),(1944,8486475169634077294726),(1945,72846340961482432291725478),(1946,633883637574033570398586331237),(1947,1139542663026540716),(1948,139101106503744),(1949,968380035039019167),(1950,77380587354569826074599492),(1951,91880723694654925561987081),(1952,968375087236694163),(1953,1824004582758588422),(1954,7121271975400181121186),(1955,1139509667476054068),(1956,8191327264454925869188),(1958,8892344073304956895284),(1959,972895727079137360),(1960,72846562344935913623519401),(1962,68010231796105301280063540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690536 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208c5f88afb025d 0xcc26b882b1062 0x73a158c0350836 0x1ed409480f115f6) (w 0xd420d88311046 0xcc26b882b025e 0x2bec5ed455b8176 0x20c441182b10ac3)) (q (w 0xcc26b882b025e 0x208c0e742b18176 0x20ac01a841b1062 0x13f201ac03309ae) (w 0x16561e3882f1c72 0xa4c41a87e71db5 0x1a041ed882d0f1a 0x3cc40f8dab0b2a))) (q (q (w 0xd4386812901de 0x1a42ad82b10166 0x208c52a8801025e 0xd605d87d71062) (w 0x1e5403c84790c99 0xcc26b882b006a 0xd4297855c806b 0xce01984d71056)) (q (w 0x1d3201ac4690a79 0x146c7aa40bb95f6 0x2f342008d2c8527 0x10e41e042b18b1e) (w 0x3544b24037806e 0x43e08788928783 0x331221cc93d14a1 0x35d41f78641078e)))) (q (q (q (w 0x1d5c35e453d80fa 0x186c6b4455b9252 0x157613d8cb703ba 0x1e522cac0d11051) (w 0x29246be461f9936 0x1de471046f592e6 0xac11685991e5e 0x1cc608c8cce8df3)) (q (w 0x131425f866b1c45 0x3c407b8e488eaf 0x3c407b86e68ef3 0x2596644888e9203) (w 0x7244c1825f05c5 0x97e00488948393 0x36223bac0c30ee9 0x3a43fc498387b6))) (q (q (w 0x401581bc81d3 0x1c9c38587370772 0x46c57a41bd8e52 0x1cde30d8b1a8e17) (w 0x1fe640580091019 0x28c645080091161 0x38fa378c3ad0de1 0x25fa524c49509fe)) (q (w 0x91431f844d09ce 0x26141b886c10d7e 0x1a5461284290d42 0x387a528c32312e2) (w 0x252a595c51b0a42 0xdcc35882430842 0xc161828b5106ee 0x1b9a11ac16f0469))))) (q (q (q (q (w 0x25f2358ceeb00ce 0x25c435588f10852 0x1a5435684e70d2a 0x23c649988ed089a) (w 0x25f61d88efb07e5 0x2cee06c86830fad 0x2d0e1668e47059d 0x1b847a184971ba5)) (q (w 0x1a403986ff0e0a 0x44c6378a94979b 0x35dc1c54c05929a 0x34bc14e816f105a) (w 0x1e4400879505d6 0x36e46f44c6f80fa 0x131c1cc86a907de 0x3c407b81531492))) (q (q (w 0xd3c4108c6f025a 0x188c3128473067e 0x23b456c881f0c36 0x20c434a88ef1252) (w 0x2e5c004863b1046 0x34bc540880082a7 0x276c1f8882d0c82 0x35c5a580490096)) (q (w 0x2084097834f0196 0x186c16080091046 0x18f40ad86aa98df 0x188c1f783f1074e) (w 0x58c0988a4917ee 0x54c3da816d0aaa 0x1adc63780131072 0x208c418833f0d76)))) (q (q (q (w 0x3bc250803d0582 0x14bc6d587b48263 0x1ca46f488f482a7 0x2e641eb87410e86) (w 0x20c41e381530a8a 0x128401e80091046 0x54e476861d0c46 0x1aa440084a914a9)) (q (w 0xfc4416863d1a5e 0x1a540a989db07de 0x54e31d84730c36 0xfcc4008d2f13cd) (w 0x20841ba864104f6 0x186c0a988390026 0x4b20a9c63b08e6 0x18ec23981530262))) (q (q (w 0xf1c20f84048263 0x26642f084e7020a 0x19ac35e84ab095e 0x20b45e68c1f0cca) (w 0x1a44008d2f13ce 0x208c418807d00e6 0x16bc2ae882e82a7 0x1f41f88cb7078e)) (q (w 0x20ba2aec27b1502 0x1ade30d853d0b5e 0x1ed45cd8deb06e9 0x20c42d1881f1b56) (w 0x6ac7a148f59046 0x13fc5a884ad0e32 0x19ec3938839092a 0x380437f87050e02)))))) (q (q (q (q (q (w 0x20b44118831045a 0x1a7c5e383708357 0x1c9c3758495068a 0x20c40cb86ff0b22) (w 0x8a459e469f9046 0x6ac323824b0d3e 0x276c13d8b7f1502 0x11ac1f783af074e)) (q (w 0x16920d5c07d07e2 0x6ac2d385dd1dfe 0x276c1f7882d074a 0x1f40e886870c76) (w 0x6ae13d8b7f0302 0x191c32583e30d6d 0x157631e855c8d3f 0x1ca40828495095d))) (q (q (w 0x1ed235bc7410e8e 0xf5c47a85551302 0x11c423583e30d6e 0x157469c86491056) (w 0xf1c026869f045a 0x9ec5408b7f0356 0xf400488231062 0x12ca0d5c07d0942)) (q (w 0xf9c097455d9d66 0x32c06b86e68d3f 0xf8c2ae869f1bd2 0xf44411883108e2) (w 0x372c505469f8796 0x1a6c33d89e7105a 0x1b0c36086250c46 0x15540bb87b5069e)))) (q (q (q (w 0xcc41388230a5e 0x9ec1358da691eb 0x374c2fa80271302 0x199c34e859b1956) (w 0x209c1d688310cca 0x71456449998066 0x9ec32088011426 0x1afc23989810c36)) (q (w 0xcc413863b1332 0x19061a788391666 0x266634a8dfd1071 0x282e6ab8b8b1b59) (w 0x1bb44cd83ab1909 0x18a4556871d083e 0xdc411386aa8757 0xec41f54371864e))) (q (q (w 0x1d2422884450c02 0xfd46c54ac98bca 0x1c7c3bd871d1592 0x25f477b43f58bca) (w 0x266c20f8749088a 0x1c7439d86ed07ea 0x12ec1d588ed06aa 0xb0441e85e50216)) (q (w 0x33621d5c49b0012 0xfd620f899b0842 0x2b242228e1b0dcd 0x12fc24c849b1296) (w 0x34843bd8929098a 0x12fe38e871f0e32 0x25f6476824f1251 0x146e28d85210fc1))))) (q (q (q (q (w 0x147a564c5231d2d 0x174187451f8a46 0x105e2aa8416861f 0x31aa5ccc16b1d29) (w 0x120c10e4bc78026 0x18162f18604843b 0xcca5f1c5e517c5 0xf2401d43338db2)) (q (w 0x22b61d688ac8077 0x40a439ceb910e5 0x1f454e41039d72 0x56e102815a953b) (w 0xc12379c6f312ad 0x95404f4305969e 0x216a04fc0b10152 0x1c72054c843195a))) (q (q (w 0x9d212ac7491226 0x443ba4275864e 0x36646f1867092af 0x10142a08cec969f) (w 0x2622635cdd90f0e 0x31be1968973045a 0x18de20286950c6d 0x1ab2642c33112e5)) (q (w 0x139c3564c898a0e 0x3f40824cab8d2e 0x104a662c12f025a 0x4143a7441388de) (w 0x3314039806906d6 0x3366111859c998b 0xd2412682770ddd 0x355e1728f449a5b)))) (q (q (q (w 0x762448c89110b1 0xcbc48b41d99792 0xc0c18082cc9793 0x1c406b812a9aef) (w 0x15547368ac29afb 0x2433e88989587 0x111422189289b13 0x207433e880a9b17)) (q (w 0x91c12785b69b33 0xfc471083ee9b5b 0x37662a88f0e9b73 0x21aa6f1c66d08f9) (w 0x312c3d7816f191e 0x16342a78e129bd7 0x13dc45985870faa 0x1ebc6e984b30926))) (q (q (w 0x1a346f580d91896 0x1a2458885d711ce 0x19d446686771146 0x100c3e84493927e) (w 0x1a2600488b28807 0x19dc45180df127d 0x396c79540df8252 0x2445146cb8d96)) (q (w 0x1f42700c6771bd7 0x40407c88b31256 0x3bc40e82ef10a6 0x333c5fd4e1381be) (w 0x14bc3e886cb11ae 0x136c268892b0d26 0x384c34480ef0abe 0x19dc451849301be))))))) (q (q (q (q (q (q (w 0x19dc45140df903a 0xab46ed8b7c8927 0xf5a344c2cd05a2 0x2a0c49f46b78d6e) (w 0x19d424988cd01be 0x3bc07d84028927 0x1b2e2d7892c8807 0x36525fdce871b89)) (q (w 0x30de1e68539186e 0x36563788e170ad5 0x12b424a84970731 0x14244514dc58966) (w 0x385e37683469c27 0x1bb43a7cb4d0e9d 0x14321a3ceeb068e 0x4bc036828305b2))) (q (q (w 0x1bac3768b4d0e42 0x9345968b8b1d52 0xc5419280fd01e6 0xd1c1a4896d029a) (w 0xb0441e814d01fa 0x374c2148b14829b 0x11fa192c3ad0966 0x4121a3c4ff0a22)) (q (w 0x11fc66a812d0096 0x28445c78441080a 0x1f41d689e51796 0x4a4083812e8a1b) (w 0x10145978b54820f 0x1b6e36d85370a62 0x1862597c033104d 0x25ca21ec23b087a)))) (q (q (q (w 0x335a30cc5fd1b22 0x14e44be4b558a72 0x335e287883899ab 0x25cc23f82711755) (w 0x56c3ab83f117ce 0x3fc3868afb0dce 0x189c570874d01f6 0x208c41883f51e16)) (q (w 0x199c25b8b331072 0xf342d8849b0932 0xf7c549415b8cd6 0x1d2475242719c12) (w 0x126e28185170652 0x11dc0198b8f104d 0x20e459980131056 0x24fc0d588368eaf))) (q (q (w 0x2ccc59787571042 0xcc59947579072 0x2fe60698bf89c37 0x6bc1924e1f8b26) (w 0x190c5ad8a8101a6 0x20c45c7846b1c3e 0x2ccc5978757103e 0x20c43f347579072)) (q (w 0x1d5e3ab8e1f9046 0x2b4a597c507165d 0x94e36984db04a6 0x33b455685af1705) (w 0x1d945cd854d1252 0x1cac3a686950f0a 0x28445c784410e92 0x20c400489db1796))))) (q (q (q (q (w 0x157c03e87571046 0x2f9c30c8b228ecb 0x21bc2c78ceb160a 0x1e164118831105e) (w 0xfd463587110259 0x34f2711c8231062 0xdac63583f901d6 0xea407583f29c7f)) (q (w 0x1c44063812a81d7 0xf3c1d88e3f9c7e 0x3ac63589bb1aea 0xec47114e4980fa) (w 0x38fc63543b187c6 0xf8e411883101d6 0x2d6c5c286fb0e3d 0x39241d8806b07c6))) (q (q (w 0x1a543c285a718d6 0x20a407588231062 0x1d5c3b288270066 0x362c1f840eb80fa) (w 0xcc41480eb0792 0x3ae03e8765104e 0x76a1d8c3c91385 0x12d20c6c18d1ad2)) (q (w 0xcc29643bd877a 0x160c49f86a10822 0x20a426d86d3067a 0x94c13843e3985a) (w 0x20a426d8e09034a 0xf8e1f181a5985a 0x15543da834f11d9 0x24fc1298cbf0a5e)))) (q (q (q (w 0x136c343868f1042 0xf8c2038c2d1052 0x121c24081a484a7 0x3d0c38e41a584a6) (w 0x145434a898c84a7 0x24fc0d288350cea 0x30b44148033104e 0x1a3c52f8820834b)) (q (w 0x24fa1f1c93f0d0e 0x14b60d2882b165e 0x1bee39881191e61 0x20ac37d84a70f69) (w 0x2c177852d034a 0x3012005c3e3103e 0x1e3454a8d4508b6 0x2e00582ef129a))) (q (q (w 0x2e00583e3103d 0x14bc0d289b51055 0x26fc26843e3927e 0x2c40083e300fa) (w 0x2c4cb88288017 0x694415893f0a1e 0x6946dd882a8017 0x30e430d8cdc87c7)) (q (w 0x20a41f188350b9a 0xf8e0d2882b127e 0x209c0d28bf51055 0x352c3c6445b927e) (w 0x7146ac8f41052a 0x17343eb811905de 0x208458f881e8df7 0x24fc34a86870d1e)))))) (q (q (q (q (q (w 0x2fbc05f86be8ecb 0x1f413783f308de 0x1d944c186fb1002 0x20d42e68c390c36) (w 0x208c41889a7075a 0x209c343868f1042 0x14fc3da893f0d2a 0x2c26c852d08b6)) (q (w 0xf8c4e981a51056 0x208c662881e84df 0x257c6a189a887c7 0x36ac346868b154e) (w 0x46416f836706d2 0x14ec299840507c6 0x1ed45e589b50a5e 0x137c4d384a7106a))) (q (q (w 0x20c43eb84a10a0e 0x694415800b1046 0xf8e137893f105a 0x207c476833f1da9) (w 0xcc4148c9f0a72 0x69441583e3104e 0x1a1c3478821127e 0x1a44416826f105e)) (q (w 0x36a2005c6750016 0x6963bd84050c02 0x335a137cdc112e5 0xf8e29c85651d32) (w 0xb8a22dc9bb1001 0x1314077845b038a 0x23b44638d8b067e 0x116e2a38e991072)))) (q (q (q (w 0x1afc19f81cb19cd 0x173c25b85bf0c36 0x27c441041cb838a 0x322c0e587b488df) (w 0x20e434a8821106a 0x1c3c3da41cb9d32 0x7140e58bbf05d6 0x72e41a8e991072)) (q (w 0x197c4bf84e51e99 0xa344b885ef0852 0xd6c17f83010d32 0x24a43c3861b0e66) (w 0x20c43eb8ced12fa 0x1b641b686951046 0x392427e42ff906a 0x169c411883108ce))) (q (q (w 0x3a6441c8009104e 0xbfc476452d9002 0x349429685890a5e 0x169c36c8cf700fa) (w 0x20e44158801106a 0xca476142ff9d32 0x20e440088231062 0x72c17f88211d32)) (q (w 0x72e160882b08b6 0x1ab418e80eb09f9 0x3a6441c86951002 0x2aca075c009104e) (w 0x34bc4d689710db2 0xa4c31780eb0b9e 0x72c27b826d0a42 0x209c74c8839106a))))) (q (q (q (q (w 0x20b2075c82b0012 0x20c45fd81cb8fce 0x333217fc63b1046 0x84c4a5445b8d2a) (w 0x186c11f83f51a32 0x20b469780211c62 0xbfc41089b308b6 0x18ec34a88231062)) (q (w 0x3ac74c883908a2 0x2dc38b421387c6 0x1d345a7812b060e 0x1afc1b784b9097a) (w 0x171430d89291a32 0x169c4118831078e 0xbfe74c88390d2a 0x27941fa8ba70379))) (q (q (w 0x34cc67041bd80fa 0x24a430d853d0056 0x76c3ab882319fa 0x116e74c883900fa) (w 0x69c22d84bd0259 0x1d5c0de83cf05fe 0x1144109880100fa 0x169c16088231062)) (q (w 0x3ac0048e991072 0x8a460540eb87c6 0x38bc06b8d511bd2 0x64c2f88a33158e) (w 0xeb441188310d2a 0x4c3208820837b 0x377441581bd1072 0xd3c4cc86be8427)))) (q (q (q (w 0x208417582dc85ff 0x34bc743861b05fe 0x7140e88213105a 0x20a40198827106a) (w 0x464727421381d6 0x20ac0b580ae85ff 0x984233847700c2 0x2aac50989db0fba)) (q (w 0xcc41383c707b2 0x238c4d040af906a 0x2c019882b09c6 0x1fdc0698dd284c3) (w 0x186c05782610aaa 0xcc4138c4b0f2a 0x2be41a80eb1052 0x276c0a9863d17f1))) (q (q (w 0x7142e283c71426 0x20d40198827105a 0x20b44f380af0016 0x464686882105fe) (w 0xcc41382130f6a 0x2be0e280eb1052 0x333a0a9c5cf1109 0x3d046a5878d0236)) (q (w 0x173c0e282eb053e 0x166c6d089548427 0xc444158df90cca 0x20242f586bf13ce) (w 0x164c1a789331072 0x209c56e89da84c3 0x374c7a180be85ff 0xf8e332866b0d7e)))))))) (q (q (q (q (q (q (q (w 0x2f341f189e7183d 0x88417f807300d2 0x9843da81191cba 0x164c0a9861b0c5e) (w 0x209c41188310fae 0x18ec0e281d10066 0x54e10988210b9e 0x9861a78bbb0f69)) (q (w 0x19ec41c8933067e 0x54c4168d2f0c36 0x71405782131042 0x2082057c0eb1052) (w 0x4b20a9c33f04c2 0x3cec3da421382ae 0x20e449981530426 0x54e400807d1bfa))) (q (q (w 0x36ac3da80d307fd 0xcc41389290a5e 0x16ec6fe88391266 0x1d320a9c61b02a6) (w 0x238c2ad42619736 0xf1c1d3826904e6 0x27fc58b8d390c8a 0x20c441584e308ee)) (q (w 0x1f40058033104e 0x3ac0a9882884d3 0x3cec4104153815e 0x200400588370356) (w 0x249217fc7b51052 0xf8e23586431b52 0x2a041f18f2907e1 0x14bc3da82ff034e)))) (q (q (q (w 0x9a449482130abe 0x200403e88231062 0x20a401988271e3e 0x84c03e81308427) (w 0xcc41388351002 0x4c605780eb1052 0x27fc2b283c711c5 0x4c441584e30a0e)) (q (w 0x20a401988271002 0x20d400580af01d6 0x338438384f88263 0x171447181a70ac6) (w 0x2c5c31183c7075e 0x138c134847713fe 0x4c441c80131056 0x20c441a81ab1042))) (q (q (w 0x54c400807d1046 0x3ac4148033104e 0x4c600580af106e 0x20e43838d8b0349) (w 0xe9c1d7867b032e 0x7744dd83ef0446 0x16f40d383c703b6 0x4c431d85c70b7e)) (q (w 0x20c4416815300fa 0x20a401988271046 0x4c6057880101d6 0x1d343a18d6507ad) (w 0x28444f2844102a7 0x2f2c1d6807d171e 0x209c2d388231062 0x54a0cbc8290066))))) (q (q (q (q (w 0x54e043844116d6 0x6ae34d84e7055d 0x1d2423f80bf1929 0x2f145d441ab8356) (w 0x20846ed81ab0de2 0x21c0a9882b0026 0x29b403e89e50882 0x1d5c0cb883913ce)) (q (w 0x2bc40081310b26 0x3ac4148033104e 0x2be2d388231062 0xfcc3a3844107ad) (w 0x3ae091810507de 0x1cc5e6866b183d 0x2f62098c12f1ba6 0xac461183b70d4e))) (q (q (w 0x34c22c857882a7 0x65e27b8da1087e 0x20b42f789e717b1 0x37e40cb8cc70d66) (w 0x9c20cbc55f0c76 0x3d0c240857d007e 0x174c259865b0cba 0x106c40085ef1e5e)) (q (w 0x2ab43bd8b9b1336 0x1c7438c8e27105a 0x189c0a985450e3e 0x2a844768b850c36) (w 0x65c41c86951266 0x20245b88311044a 0x20c41a7898104ca 0x18ec057882f1046)))) (q (q (q (w 0x4b407b8104807f 0x10143a68afb025e 0x8943a8415396e2 0x208c1a789811012) (w 0x2bc41784131672 0x20ac29f803f1056 0xfe250803d007e 0x2ce4209803502a5)) (q (w 0x266428989ca8427 0x15142a586671296 0x9ac4a7890717be 0x208c418898104ee) (w 0x11cc1a78835105e 0x1e5201fc0af007e 0x3c8c3ca42699966 0x9c2158cb9904e3))) (q (q (w 0xf7c02c816702d6 0x46405784d50562 0x1ed4250803d0aaa 0x38644004059807e) (w 0xfbc13c83a513ce 0x3d4213cc07906ea 0x2f3460f42b18c16 0x279c2c78be713b6)) (q (w 0x208c0e882b1105a 0x6945a8871e8563 0x24cc6c58629068e 0x10744f3867b1072) (w 0x1f44dd89e513b6 0x122c14d82b11002 0xf1c4af82790f2a 0x20bc411883109aa)))))) (q (q (q (q (q (w 0x20ac250803d0c76 0xda41b38221067e 0x1f5c415855500b2 0x128401e8119015e) (w 0x288a02cc03f0f6a 0x46427184d10a5e 0x1ed400584a1007a 0x1640d2c55f007e)) (q (w 0x2e6404a83de80b3 0xf1c246833f02ce 0x1e546d5827982d6 0x23d408c84731966) (w 0x20e40d288351056 0xf401f87b5105e 0x69625080af00b2 0x2fbc415827904d1))) (q (q (w 0x26cc1b780bf09aa 0x2b6434a8ca50a5e 0xf408c81a508e6 0xfc3da8059106a) (w 0x20bc41188310942 0x56c475403f815e 0x20e41b6846e80b3 0x38720adc0331666)) (q (w 0xd141a682271a42 0x208c418846f14e6 0x140c28b869506da 0x20bc194897112e6) (w 0x2ccc41c8829015e 0xfe01f88270066 0x143c19483050ad5 0x90412285b6834b)))) (q (q (q (w 0x158c21086a8848b 0x142441342698a16 0x11e46f2856b0066 0xfc41081690f2a) (w 0x133a13cc0ab0f6a 0x26404a83df09c6 0x20a4019811902ce 0x14bc23c87950a72)) (q (w 0x2bc77685650ad6 0x1ed41b1800b0abe 0x9e401f88210156 0xd4c25f86f4812b) (w 0x302458986190c4e 0x2c142c78cf50496 0x20c42e9886f105a 0x20e4057882f1046))) (q (q (w 0x20ac5df87b50026 0x15401f8821012a 0x20ac01f8821015e 0x9945bf40ab812a) (w 0xc4435483910df2 0x1a542c4830b09ee 0x9e4297805884f3 0x18ec1e68ee31376)) (q (w 0x33dc1b18c330012 0x20040098839105e 0x25441586d90156 0xe3c057803f1042) (w 0x54a02cc0af105e 0x208c418851109fe 0x36cc3e581a28157 0x1aa418885ef01a6))))) (q (q (q (q (w 0x186c31380ab0d5a 0x1a5436c87d71252 0x4c41c80af105e 0x209c01f88211056) (w 0x25402c88290066 0x3b41d38d748347 0x20042ed85931756 0x1aa4188822f1b66)) (q (w 0x152c2a280ab0d5a 0x208c41887d70346 0x2bc34a86d90c76 0x208441580131072) (w 0xcc413800b007e 0x2ae04a80591052 0xa340ee81a70e35 0x2c1c1c841a384ca))) (q (q (w 0x464400807d0346 0x2ac3da8363177e 0x4c41c86d90fae 0x209c01f88211056) (w 0x25402c88290066 0x68e0b782708157 0x20ac01f88210156 0x20a40198827012a)) (q (w 0x17bc3f940ab80b2 0x145435686a90622 0x2bc03b82eb053e 0x4c41c86950db2) (w 0xfc41080951056 0x1644148033104e 0x3c242ee40598156 0x1543da85b701de)))) (q (q (q (w 0x20a468d886f150e 0x20bc02c803308e6 0x208404a882b015e 0x131202ac00b007e) (w 0x68c41540ab81f6 0x209c01f8821012a 0x125429541a380aa 0x2a2c67d8b7716ba)) (q (w 0x3c7c41180d30a2a 0x2bc02c847284e3 0x4c138883884f3 0xfc41080951056) (w 0x1544138059106a 0x2492138c0af105e 0x25c456c84ff02a6 0x208c418838b0622))) (q (q (w 0xf2c0d18f1f0012 0x9c434f864904ca 0x25441580131072 0x154413803f1042) (w 0x16441a8279105e 0x4c41c8b1b015e 0xfc41080951056 0x177403b405584f2)) (q (w 0x254415805505d6 0x2bc02c803f1042 0xe14400403f8016 0x1d3425184f280ab) (w 0x14cc01f881f1046 0x2eac61188310aca 0x159429d85331046 0x16641385071062))))))) (q (q (q (q (q (q (w 0x3bba03bc5f9070d 0x3bdc032807503ce 0x1d61e483b10a6e 0x2e0a04ac8c712fd) (w 0x2be5a3897f0362 0x2d1a0a9c50f0acd 0x1de23b862300ee 0x13141d5861900e9)) (q (w 0x354c1e484690cd6 0x9a403b886512fe 0x33745aa88ed0172 0x1a54414853919aa) (w 0x207c41188310066 0x128401f88011056 0x15470d883900aa 0x20c47468b4680ab))) (q (q (w 0x141c4cd822f1046 0xfc40f86951912 0x1d65fa853b0a66 0xcc4cd822f00b1) (w 0x18ec74686950d5a 0x1664158033104e 0x131c2e58d6d19e1 0x20d4239898d0c4a)) (q (w 0x266c499861b00b2 0x15441186950d5a 0x207c4158b2d1b9a 0x280c4154059807e) (w 0x22b41168d9480ef 0x68e31d8823105a 0x1d4a0f3c41316a5 0x32b441086cf053e)))) (q (q (q (w 0x186c0f38227045e 0x15441186670d7e 0x68c2c9863b1072 0x207c596805900ee) (w 0xcc4138dcd007e 0x1dcc2ff41e79056 0x164c0f38a250e4e 0x20c403b863b0346)) (q (w 0x2cb46e688271046 0x1de02c882b0066 0x20e403b86f11bf9 0x166019882700b2) (w 0x246c2e989d1194d 0x20e441a882b105a 0x8b46d3407780aa 0x1dc37888ad1846))) (q (q (w 0x1540e88831134e 0xd24410835506a2 0x20ac03a803f103e 0x1424019882700b2) (w 0x1564158033104e 0x131c5a38c2112e5 0xd441aa845104d2 0x20d423b88ed16aa)) (q (w 0x1a5429c88231062 0x2ac202cc03f103e 0x54c41c407598aa 0x20ac02a88291666) (w 0x337403a897f08d2 0x23b45aa835504d2 0x1a5429c88231062 0x16431d803f103e))))) (q (q (q (q (w 0x1544148b331072 0x2fdc50940559056 0x1d611d8aee80b3 0xfc40f834902b5) (w 0x8fc02f40779042 0x113418b85c717c6 0x23b4478882d0c36 0x1a54286893306e2)) (q (w 0x18ec2af88231062 0xfc410881f0692 0x200403b8827105e 0x6ac2ae405f80aa) (w 0x63434480fd088a 0x1f41a48b630c36 0x6ac47986be82a7 0x21c6ed81530882))) (q (q (w 0x279c1bf8a6d13b6 0x17c41c867b105a 0x157c4118831105e 0x15440f83490c76) (w 0xfc4108077104e 0x32e202fc80100fa 0x1c6437f84a3054a 0x19b433782ad0dd6)) (q (w 0x25d4168822304ce 0x17c0d88be90b46 0xd24411883100fa 0x200403b8827103e) (w 0xfca02fc03f1042 0x1de233848b1af6 0x279c01685ef0cbe 0x389a0a9c055105a)))) (q (q (q (w 0x18a4313899b19a6 0x1a5449985ef06e2 0x164c2e987530cb6 0x18ec411883102a6) (w 0x209c1a4882f00be 0x54e01f8821103e 0x208401f89cd103d 0xb1451b825282b7)) (q (w 0xd2434a837118fa 0x9341628f14831b 0x24cc1b88629031a 0x54c36688390d2a) (w 0x18ec02a88231062 0xd24417805f03a2 0xcc40f882702b6 0x35820a9c03f1042))) (q (q (w 0x40441c89331a02 0xfc40f88291666 0x20e465e8196831b 0x54c413861b1266) (w 0x20bc1a4818d0066 0xfc4108055103e 0x3f40758a6e82a7 0x6361a48c1d0d7e)) (q (w 0x63430d80770cc1 0xcc4138f4702b6 0x208c74c8b330d9a 0x169c01f8055103e) (w 0x208402f81530b9e 0x1134505824c80ef 0x144427f897e82b7 0x11340ad820716a2)))))) (q (q (q (q (q (w 0x209c499837111da 0x1a5436f88290066 0x20c41a480771072 0x208431d881f1046) (w 0x54c2e785a7007e 0x5b4626405f80be 0x17c36c858901a6 0x1de01f881f00aa)) (q (w 0x183430d87cb0c3d 0x23b433488390d8a 0x1ed41ab80f916be 0x1dc2978555067a) (w 0x17c02a8033104e 0x25203bc03f103e 0x2b844be841b0932 0x37426084c51252))) (q (q (w 0x1ed40b685890a5e 0x2ccc0808839156e 0x208c41880771052 0x15402f86d90c76) (w 0x243203bc03f103e 0xfc40f854f1cd2 0x3d1c0eb409580aa 0x17c36c800b106e)) (q (w 0x128c64d40dd80aa 0x20c41d383af0e9a 0x54e01f881f1046 0x209c0198bc11051) (w 0x37441c88c702a6 0x1e404a83f307e2 0x121c7a6879509ca 0x15403b84670916)))) (q (q (q (w 0x25fa03bc03f103e 0x12ac1d38399036e 0x92c337854b0a8a 0x2d8c5af86c10d7e) (w 0x3e41ab890913ba 0x207c31d88231062 0x209c03b84f7007e 0x37607e8e06812b)) (q (w 0x56e06981539b8a 0x1544188da1087e 0x1dc27b803f103e 0x1cdc1c84197904e) (w 0xbec2f7829f0cbe 0x1ab41888abf1336 0x5b40cb88390d2a 0x1b643eb80950f6a))) (q (q (w 0x13dc01f805500be 0x256005807704da 0xa8404c81f10cc5 0x2afc3ca85ef05f6) (w 0x1ed40b68c9b1336 0x1a5435681090622 0xa4c41488390202 0x9b404a80330a46)) (q (w 0x207c3eb807709ee 0x17c36c800b007e 0x3c7c12a400b80aa 0xc74198854b0a8a) (w 0x208c418897111da 0x145434a800b106a 0x17e01f881f06ae 0x3e43da855509a9))))) (q (q (q (q (w 0xfc40f8b3300aa 0x385203bc0ef1072 0x2563228649044e 0xcc41380771455) (w 0x20b203bc8391666 0x20d40e885cb037a 0x3bc26a41978016 0xcc2bb88268347)) (q (w 0x20040cb85bc8357 0x186c03b81a30356 0x2b420cbc033104e 0x207c0cb852f0aaa) (w 0x65e03b8055007e 0x6ae0058e1f1069 0x186c2e085cb1d69 0x207c0cb88290202))) (q (q (w 0x195c6b341d7807e 0x4040eb81a703cf 0xfc40f81971052 0x75e08081e6832f) (w 0x208c41881970395 0x65e005883500ee 0x2c41a87570379 0x13540778576837b)) (q (w 0x24a429784a1007a 0x249201ec077032e 0x172c12e843f1762 0x6f4416803d1002) (w 0x157c41188310012 0x24cc1ab869506de 0x2c41a892900aa 0xfc40f819700ee)))) (q (q (q (w 0x34842fc8c84807b 0x6f641380331052 0xd441aa8929007a 0x20c40cb893306de) (w 0x20d401f881f1046 0xf603b86950016 0x65e41188310379 0xd541a8869506de)) (q (w 0x11cc41a89291266 0x6f601f881f0016 0x6dc38e8f430251 0x35442db85f90592) (w 0x245d88925118e 0xd5c1aa8929037a 0x11cc499836f06a2 0x208c418803d105e))) (q (q (w 0x1542af803f103e 0x1dc34a800b106a 0xab40d58b4e807b 0xfd45b986370976) (w 0x208c41888290a82 0x1a542d3803d078e 0xfc40f86230c4a 0x1de476800b106a)) (q (w 0x2bec0918d770e31 0x17e431e83f116c6 0x24946d48c591956 0x157c411883102a2) (w 0x207c311862500aa 0x23b40058835007e 0xcc41383f5096e 0x1ed20d5c03d078e))))))))) (q (q (q (q (q (q (q (q (w 0xcc41381ab00be 0x51c4b8405f80ee 0x131c71384951492 0x189441188310bf2) (w 0x1ea400588350c46 0xcc6c7882880ef 0xfd403b88270c6e 0xf41e388231062)) (q (w 0x2c41a86230c4a 0x207c02f86bb06a2 0x65c494405f807e 0x24a203bc00b106a) (w 0xd441aa80771762 0x207c34a836f1266 0x17c0058835007e 0x1c8c03e8f3e828f))) (q (q (w 0x366c1f885f90e2a 0x51c4928d8b1aa2 0xd5449480770012 0xdbc1a4835106ae) (w 0x20c434a805f1266 0x157c01f881f1046 0xf1c005883500aa 0x3d1c1f5405f807a)) (q (w 0x5b42aa858908ce 0x20843da86d100ef 0x36841e3834906ae 0x209c02a803d07b2) (w 0xfc40f8b330066 0x1da0a3c05f1072 0xf41ec8da1078e 0x1b445998033104e)))) (q (q (q (w 0x1de02f883900aa 0x119c1f881e307d5 0x14bc2a2816f0b12 0x326c4ac86230f2a) (w 0x1ed407c8b5f1a3a 0xf1c41886d100ee 0x15401e83d91b42 0xcc413814716c6)) (q (w 0x20e400588351666 0x1de01f881f00be 0x20e459980331825 0x3d1c413414780be) (w 0x17c41c8b330066 0x6ae58a84ae832f 0x3ac311847100e6 0x65c0c683eb07de))) (q (q (w 0x1dc410814701fa 0xf41e388231062 0xcc41384b70b4e 0x207c00588351666) (w 0x17e02f8839007e 0x19941138b1f1c29 0x38f432486451a22 0x2846fb85b70b62)) (q (w 0x20d401f881f1062 0x17c239882f078e 0x1de01e84670016 0x1dc3ca84671ad5) (w 0x94a03bc03d078e 0x25c44cd8cfb045e 0x6dc71e88231062 0xcc41385b7036a))))) (q (q (q (q (w 0x199435f8f071052 0x11cc01e83c70b62 0x207c005805f105e 0x10fc6e740a1807e) (w 0x13fc2c28925061e 0x20c41fa80a109ee 0xcfc03b855f1046 0x1ed40b68a8f0a5e)) (q (w 0x2c7c410805506ae 0x3c1c4148033104e 0xf1c2d886650d7e 0x17c4178473007a) (w 0xfc40f800b106a 0x1b4461d85888143 0xcc41380a11072 0x14bc3da882902da))) (q (q (w 0x2a3c1ab8f071042 0x199433586bf163e 0x20bc23980770b62 0x20d401e83c700be) (w 0xfc40f80550016 0xce0d481d88017 0x165201eca0d0015 0xc444b7803f8566)) (q (w 0x352202ac0131086 0x203433d88a7007e 0xfe0098843054e 0x183c1af8c970f81) (w 0x4c42187e90d66 0xfc02a829f0722 0x244407e8b8880bf 0x36445589d90322)))) (q (q (q (w 0x14940cd82d5087e 0x224c02f84f70a3a 0xe4419f80131086 0x19f401f8055053e) (w 0x14742928bb280bf 0x15419c800a80ef 0x28621189ee80ab 0x2834005859512dd)) (q (w 0x224a075c3110fd2 0xf347854147940e 0x65e27481ce831b 0x29320dac4d71e25) (w 0x65c52a80cf0946 0x143c709419780fa 0x19f40048896837b 0x766366895a8397))) (q (q (w 0x11344a589131755 0x2d1a0f1c8ed0d7e 0xb8a0f3c8f7187a 0x172c0e38e830226) (w 0x81e76b8774838f 0xef211dcabd151d 0x37ac45942538a42 0x99e0688d4884ab)) (q (w 0xd7c1b2860b08ad 0x19dc405426986fa 0x9c6258865a84db 0x9e61538bc911cd) (w 0x942146c3551821 0x2444f42519716 0x91c5d142938cfa 0xa6e1538911059e)))))) (q (q (q (q (q (w 0x9420e80fd1049 0x15ac0978497092a 0x28a458c8a230252 0xac628480d3054b) (w 0x2a17fccb5113d 0x19bc5e442e585ca 0x46c0898774860b 0xce671384ac861f)) (q (w 0x2a19ec32f12e5 0xb4c449434781a2 0xda606c89d885a7 0x2a1bfcaf30015) (w 0x19fc0054385996a 0x25cc11682bc870f 0x1a1412a438f865a 0xef6571865e8757))) (q (q (w 0x22921efcd891151 0x72c45343e3937a 0x1c54396835a8397 0x115e33c8384888b) (w 0x34d222cc9e90015 0x134a22dc2b90192 0x32d442c446f85ae 0x1b2426d815888e7)) (q (w 0x12ae3348c24891b 0x16fa258c4931181 0x174416e87f50e06 0x210225dc1c505de) (w 0x13e626c84f388da 0x211c27c81b31085 0x213c42288530cea 0x141c4e441b38976)))) (q (q (q (w 0x33ca27cc84113e6 0x35453c44fd8646 0x14ae5f78e908a1b 0x15a41d684b30a0a) (w 0x36f4420452d88ee 0x6cc74c884309b2 0x12ec33a8847108a 0x137426d881a8367)) (q (w 0x21120d9c4bb0366 0x214c36b867709e6 0x19d442386731caa 0x6ce0d984bb109e) (w 0x211c339846d10a5 0x12ec422884f0cea 0x13ce33b884088db 0x12ba236c4bb08da))) (q (q (w 0x35ca29bc9f313da 0x19ac29b453d9c16 0x3a2c005455b8b36 0x744339867901be) (w 0x21022aec675108e 0x27b42ad4567996a 0x1574236455b908e 0x12ec42781b31076)) (q (w 0x14e4535894a8367 0x19cc429446d88a2 0x157633c800a8977 0x200c42385779506) (w 0x13ce27986750366 0x225a255c4ab0571 0x15f66e18579996a 0x15f440881931015))))) (q (q (q (q (w 0x19e40058677068e 0x224a2bec1b30cea 0x168e3fc88a71506 0x16de5418b3d10bd) (w 0x16de2db896b112d 0x16ee42f8a8310b1 0x19cc24945c5900a 0x2a2bec57d0ba3)) (q (w 0x206446485db9506 0x15f433c8677113e 0x81a2bec1b30cea 0x2a0c44f4207861e) (w 0x232433c800b0cee 0x17760d988190cea 0x26dc466807d1c19 0x1f42ca812e8bd7))) (q (q (w 0x17ae00585eb1d32 0x2ff428586a508d9 0x17c418d832d1536 0x62c74c886b1112) (w 0x217c4318855147a 0x2c17685dd0bd6 0x11b633a84f305d2 0x4921d8c3b11a79)) (q (w 0x11dc1d880f50192 0x13f427d85f10a1a 0x2bec01d874c824b 0x1b6a01dc0c90246) (w 0x17c428681290e22 0x315c27d81250076 0x203474c881d09fa 0x20544038811100a)))) (q (q (q (w 0x17740d9867508da 0x13cc174800b05da 0x2044296880a8077 0x19d42e24125900e) (w 0xba400582ed0366 0xc842db43b189e6 0x19d41d88347024a 0x2c17685dd0366)) (q (w 0x12dc0dc84f305d2 0x27f426941258076 0x25ac41f87c505ee 0x6cc33a800b0642) (w 0x49426c82e90bba 0x34427982ed0076 0xd1e27982e90016 0x134c2dc8cc106e5))) (q (q (w 0xc8441f87b305ee 0xba400581b3068e 0xbb401d812509b2 0x295c402403b89e6) (w 0xba400581b30076 0x269a01dc4f305da 0x19cc40e826d0a0e 0xb82092c5dd0366)) (q (w 0x19e403e800b14ce 0x36f4174c4d9112e 0x19d4279803b024a 0x19e47168a5485ef) (w 0x49433a82e905ee 0x3d3a01dc4f30076 0x177401d812588ee 0x1f4520800a8077))))))) (q (q (q (q (q (q (w 0x11c00542e9808e 0x23f46ee87be85ef 0x177408c80ef0cee 0x13cc01d86790016) (w 0x3a6479288cc8077 0xd1e33a803b114e 0x36da1d8cdc30bb9 0x62c4ff83cf0782)) (q (w 0x169c60c812b00fa 0x4aa236c07d08ee 0x11b42ca84d980fa 0x1774159803b068e) (w 0x3a64201886a88db 0x100c33b88928807 0xec454184f308da 0xacc01d85eb068e))) (q (q (w 0x20321a3c6750bba 0x296453443b19d32 0xec1d8881d08ee 0x15740d983470bba) (w 0xd1e2f889628077 0x19e40058a831169 0x19dc44a43b1901e 0xec33a83b10807)) (q (w 0x225201dc1b30afa 0x19d445a86771506 0x19dc10c88948367 0x22d433984b10646) (w 0x10c42b943b18cea 0x203c17783b110ba 0x211401d85cd0366 0x12044d641b38aba)))) (q (q (q (w 0x19d42de8d71080e 0xec56986d30b9a 0xe161c2810e8763 0x19dc33a8ad309b6) (w 0x1ab2236c03b0cf2 0xc8c0b8858709ee 0x32842c141718b76 0x170c61381710916)) (q (w 0xc8c34a84db0232 0x19dc33c800b0b76 0x19d401d85cd0da6 0x5c453b810e82e3) (w 0x2c34a86770cea 0x11b417682d70cf2 0x211c2bb884082e3 0x174433b867502e2))) (q (q (w 0x19dc22b880a82e3 0x5c4339849305de 0x204472b880c85af 0x2b4c26d8051021e) (w 0x19d433c800b05ae 0x5c601d81710cee 0x210433c8a770015 0x19cc249869502e2)) (q (w 0x176c40141718cee 0x6ca16bc2f505e6 0x3a642d1417182e2 0x1a545b244578016) (w 0x2bd41d8861b0926 0xec60d981710ce6 0xbbc22b83850925 0x19d433b86790762))))) (q (q (q (q (w 0x2a0c3d943858366 0x115e19188090f8a 0xc8c22b88090f7d 0x19cc249892b0b8a) (w 0x19dc0b88675070a 0xbb40d986790016 0x1eda1c2c3b105de 0x19cc49580df1292)) (q (w 0x20ec0058a831036 0x211c33b884105ae 0xe1433a81b302e2 0x454468884281bf) (w 0x27cc541880301be 0x210433a88470016 0x6cc01d8677070a 0x19dc27c40df8cf2))) (q (q (w 0x37c33a88470cf2 0x10c434941158976 0xec2e6811505de 0x36466f885a82e3) (w 0x157c62141b393d2 0xb5e01d85cd01be 0x224a0d9c2ed0365 0x95416b81b319ba)) (q (w 0x19dc08a86790016 0x37c61c861b0ce6 0x225a0d9c03b0b9a 0x3ccc0d38cb5138e) (w 0x19e400586750d26 0x19dc0b885cd022a 0x16e423742d78076 0x1b721c2c11501be)))) (q (q (q (w 0x1efa1d8c2e3067e 0xec408c89e91292 0xbb434883850b8a 0x19e4005867505ae) (w 0x37c33b8171022a 0x2a0c45141b38366 0x19cc0d988cd103a 0x19e400586750cee)) (q (w 0x327475e417182e2 0x12fa0d9c07d148e 0x170216bc2af0792 0x1572176c62f07b2) (w 0x1b5433a86770b8a 0xe160e8803b02e2 0xe8a028c0510229 0x1fd44c1864f1a96))) (q (q (w 0x37c01d85cd1872 0x4541778f4102e2 0x201452e80510763 0x5c436a87db070a) (w 0x19e422c40518076 0x6ca1c2c05101be 0x4bc06480d5132a 0x225a0d9c07d0316)) (q (w 0x11c00581b30cee 0x37c1c286750b4e 0x43a023c38504da 0x4540d9c6750cee) (w 0x19dc39887be84db 0xbbc2ae894904da 0x11c1c28051022a 0x37c33a82e8808f)))))) (q (q (q (q (q (w 0x20740e283b080a3 0x11c3ff88b300a2 0xec0b886c7022a 0x5c43638e01008f) (w 0x3c94023403b8076 0x3b1a01dc03b01be 0x17c467f40478a62 0x42c1e784c480a3)) (q (w 0x42e27d856281bf 0x16fa08aca65102d 0x16e02d821f04ae 0x1440c984a50819) (w 0x364469440518be2 0x95e08487b882e3 0x17c43ac86af068d 0xd1e1d6880a84db))) (q (q (w 0x20721c2c1011805 0x103640283b18652 0x255a218c32910b5 0x249222bc01b002e) (w 0x34c09844598d36 0x38bc1888aa88263 0x64e1d68ed30326 0x131a236c6850015)) (q (w 0x2b242c6446f8c46 0x8760b78235043a 0xa9211ac16d1585 0x238401d82c1107a) (w 0x1ba445185090ce6 0xa962ae80d10ce6 0x19cc1528bc90961 0x19dc01d855d054e)))) (q (q (q (w 0x1f142aa88a68077 0x47e1d2811e854b 0x1aca252c5591d01 0x2440544bb9e6e) (w 0xbce179800a89e7 0x13e6338849d0dcd 0x4aa18ec31d1559 0x1a8a27dc07301aa)) (q (w 0x34c58c850913ea 0x27478544fd902a 0x276080861d151e 0xdbc2a383550c6d) (w 0x346449489331c7a 0x38ec50d45078d2a 0x143606c866d0cd6 0x14b63128b9d0c91))) (q (q (w 0xdcc1ba82451d51 0x14ec27e880a848b 0x9be13780be89fb 0x912298c0d90d45) (w 0x91677087490d76 0x7622acc0091b31 0x287c52041d9890e 0x8c6fa45638ece)) (q (w 0xaf4406834501ea 0xdcc09781291d62 0x201c41f87b3082e 0x18ec19080d1102a) (w 0x15cc2b188048ae7 0xc6c61545639656 0x1a545328ac71d42 0x15041b784048ae7))))) (q (q (q (q (w 0x363438e897d0c4a 0x1bb43828573032a 0x299407f80f50e22 0xac53d45738d2a) (w 0x1cc4be84bd07de 0x12f41fa8d208aef 0x834397835b11da 0x1a64154845c841b)) (q (w 0x15cc2bb820d0636 0x40434a845114ca 0x2c07f80f501f6 0x200c3d983631726) (w 0x201c077810101f6 0x23fa106c36d102a 0x11761fa84c517ae 0x15ce3128b850c91))) (q (q (w 0xc6c154898f08b5 0x2f222bbc69514ca 0x15dc38c86e70556 0x299422e83e70ae6) (w 0x114463d80690d2a 0x15f668b88e088bb 0x2aea247c6cf091d 0x3447584595845a)) (q (w 0x30941118e248b47 0x16de18f8dc106ee 0x266c28b86250c6d 0x226c4368499098e) (w 0x16e66ef862508a2 0x16ee050847107e5 0x2a0ccc1990015 0xafc0054337866e)))) (q (q (q (w 0x1706341800a857f 0x2a178c2f10015 0xb9c005419f833e 0xbf615982fc85cf) (w 0xbe217dc2b305f5 0x247400542f98566 0xbe017800a8b8b 0x2a1fdc3fb0015)) (q (w 0x2da400545cd9726 0x17765c8800a8bb7 0x2a071c0e30015 0x30c400545eb9892) (w 0x396072800a8bff 0x2a006c2b30019 0x2dec005461f933e 0x193e1598e2a8c83))) (q (q (w 0x2a32bce050015 0x3614005465b93d6 0xcce199800a8cbb 0x2a330cd570015) (w 0xacc29b467992a6 0xeae1d5800a8a6f 0x2a159c2b30ab5 0x2e2c78c400b8326)) (q (w 0x2e020c9c349049a 0x28622adc3b712ba 0x4a2011c0250046 0x2262012c843070a) (w 0x9233fc8a10076 0x9f40ef468381a6 0x224c455815a83bf 0x10fc27b80131036)))))))) (q (q (q (q (q (w 0x3f450a407780ee 0x1bcc1d981f88d0b 0x188c360866511ee 0xd5c45786c30c4a) (w 0x72c3e0805f0172 0x14bc33d84e50aa2 0x22ac3ea85871766 0x224c40d86d110e2)) (q (w 0x2e603b83870026 0x7e61d6850d0b35 0x17bc1c388930396 0xece03b86d10d66) (w 0x2e634384e10171 0x1acc05c86130765 0xe1c4eb80770da2 0x1de009881b1126))) (q (q (w 0x4c03b816d0d05 0x17fc45340779126 0x1a0c17285150b82 0x9544498cb502da) (w 0x345408a40b980ee 0x1a542f88d511b52 0x1dc65a8254822b 0x28ac44943b39126)) (q (w 0x161e2e088a68aa3 0x1a0e43888ab0fce 0x1afc476844d1249 0x1a0c45746898d2a) (w 0xbc42a883850666 0x1dc12a87e90766 0x9522a8c8430172 0x1a0e44980770a2a)))) (q (q (q (w 0x203443888ab04c1 0x1a5435f844d0aa2 0x1dc12a88ed0a8a 0x75405142619126) (w 0xb341658155014a 0x3b458e842b0cde 0x1544406884304c2 0x186c3e587a111da)) (q (w 0x17bc45786950d7e 0x95444986831336 0x35c0b040a380ee 0x1534259866f0ec6) (w 0x2961fc80a1163a 0x1a24076c495153d 0x22ac2af80a3014a 0x1134341884310e2))) (q (q (w 0x1a5444986bf11da 0xb4a051c07704aa 0x28c19f83910546 0x154405c88af0db2) (w 0x1a5434186ad0622 0x522051c07704aa 0x1bb46be80710056 0x2a7c2598685092e)) (q (w 0x1544406887101a6 0x8bc45583510e3a 0x1a5434186ad1336 0xd54449807704aa) (w 0x231c1f840719086 0x3b40f140a59b16 0x8bc34a88711156 0x2d458a8ecc81db))))) (q (q (q (q (w 0x6bc6858623185e 0x3b46bb830319e2 0x1afc476863f0c46 0x28c51985f700e2) (w 0x1a5434186ad1336 0x1dc12a88711156 0x154440688931086 0x28e62c892480e3)) (q (w 0xfc40d381410b49 0xe940c085ef0c92 0x77c43f847b03ba 0x1a1c13e807b15aa) (w 0x161a03dc1d10c76 0x224c1d982e50016 0x2d6038807704aa 0x195a076c1830579))) (q (q (w 0x1c405a88af196a 0x224c03b82550172 0x2bf44b940718fd2 0x25a03bc3110706) (w 0x283c3e540978916 0x5bc2c485ef0a5e 0x19a43d084f70d56 0x3445e4808f14a6)) (q (w 0x22cc19786d9012e 0x1c423688af0026 0x1e841c28c9a812f 0x25c421816f02da) (w 0x10a42f688a6816b 0x17042a58545055a 0x25cc4778b5f0d5a 0xd943e08695192e)))) (q (q (q (w 0x15445980eb047e 0xe4c1ca833f0622 0x1b6443888ab016a 0x22bc14f80971086) (w 0x2d65e488b280ab 0xa9c45786d900be 0x25c421805505e2 0x344012405f901a)) (q (w 0x154178805f02da 0x2d2012c097101a 0x25c42182a7007e 0x1c201fc02503a2) (w 0x16ca02ac03f08da 0x352416a405f8cd6 0xbcc1b68a3d054e 0xbcc06882f5101a))) (q (w 0x2e633a88a6812f 0xbcc15380970169 0x39e204bc36d147a 0x19d469840b581aa) (w 0x1f02075cce503a2 0x3ac40685a9143a 0x19dc44987e9012e 0x12f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,10847144930335655264275),(4,712789),(5,6788964831207721967668),(6,14228299829),(8,119860593524869),(9,139103321989303),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,8855477612800871088297),(17,382835106726879237),(18,68009973429047694818197544),(22,59380540940373),(23,846777894210412596),(25,247725470450524196),(26,6510207007),(27,14228693133),(28,8302007727800624390277),(29,2040039),(30,869298643609600052),(31,68009973429047694818197557),(35,53332421566486),(40,4612194980716322783285),(42,8301998709600548683862),(44,8191322725117076349008),(45,574474000557462699863633576072),(47,60480052420646),(49,1476534279),(50,47832446869511),(51,5838807047),(53,47833319546887),(55,563017030409134125),(56,8301998720050741059670),(58,15905955972),(59,633898146676333516079924453501),(61,1031390842704961553),(66,67077792981023),(67,55531042119757),(69,68726255362065),(71,434193),(72,112162870763652),(73,454917444675936324),(74,2292184664060767528668248936874000),(75,626472923812672139363281723445),(78,549501283859095607),(79,515045321926098099812703469702),(80,68727664648261),(81,17614218290706688381977924330357768212),(82,8389255176),(84,7896071254737473208368),(85,51682885550111),(87,1248992834102947482976666025335576338830311465),(90,29140413915141),(92,136903559774294),(93,32039854985043497655091209),(95,1819512527936544812),(97,80273342496881),(102,46732801130504),(109,6778429445),(110,3691151367),(111,51682885427207),(113,7859069662060276514856),(114,7859209280796557885492),(115,81923415244853),(116,1966243),(118,270245117720600596),(129,1787980734951317508),(130,1842018981268070406),(131,1842020080779862036),(132,5838921759),(133,563003286044237904),(135,9187505487084369928276),(138,309519165886913835922100863029),(139,35738289152045),(143,70126146709422142042578964),(146,972895727079268449),(147,77380144848943670346965168),(152,3726625146245480874024),(158,116557896908853),(161,549464995814227976),(163,117661971955753),(166,58280626364471),(169,3911124121526622150676),(171,68726858965015),(172,9445872500154771898583),(173,477432143741042743),(184,17946728128607861300258957993456386094),(186,170161456337575601869779096912309474443270),(187,6308765755),(188,131957302001805),(189,1117009263874285661),(195,62129320009773),(198,6912925751),(201,222108462882871),(202,10773348923201055662084),(203,477434891244855337),(204,95119098552372),(205,981902380739707084),(207,92919806599220),(209,122060220710935),(210,4612122917074501124161),(213,262468980880201815603684622340),(214,5369266181),(217,136903560454228),(218,9445746396066402181280),(220,7181353014),(221,10847144907794660253702),(222,138552692973661),(227,4685803659968301963383698298781828),(228,1044962119425319062),(229,139103523487844),(230,46732801286166),(231,1783483733065171010),(235,61028734263334),(236,9335137992517187469517),(243,2292174756914044807241926277783596),(248,70427603671345663134802062),(252,59380406591541),(257,1080991469421314214),(258,876638),(259,72544072545535533589348484),(261,77379554481079565960872095),(262,58336869465426705755996183),(264,116557896908809),(265,477434892520013855),(268,55531041947701),(269,954843394345042007),(270,5192923324204827137584353693016148),(271,102266259734690),(277,67625804152854),(280,959346993972412540),(282,77379554463065167250333855),(285,62129319952454),(290,18445188631978662862805993613662109761),(292,30239925592079),(294,4362526768),(296,4058562949632722518030),(297,8302007727800557142149),(298,138552828133500),(299,864777995712725047),(300,53332152991799),(301,1237077),(302,1080991469421576390),(303,123159530176599),(305,71938724074897649618436255),(307,55528894382121),(308,42540184500305487898016371450104266911),(310,65289853238766847614820412),(311,14905532219789217882172),(312,5192893616968946864287943627243694),(314,68723839180817),(316,1135039055009341493),(319,9150233644884560453692),(322,262474118076930293647676858374),(323,170159960956082824858320945074964460486719),(325,869296994543485073),(326,56628540227631),(327,72845455265533977341075592),(329,139104327958615),(331,16980295843),(333,17614360195764928077464281604348329988),(338,8412728730129971986462),(343,36876370028337545041420332),(344,477434892520013879),(345,8412535012123069562933),(351,846777896022474804),(354,8389140539),(363,93547249988152546743819540175493942302321605721047084),(364,62128917176382),(370,106115288719412),(371,101717107875892),(372,125350835830825),(374,8892375605649576943782),(376,106115288604724),(379,1026874047126208553),(380,1116998273120780341),(381,1116994424628641845),(382,1116998273120665653),(383,1080980467190988853),(386,8389287989),(388,16979877972),(389,77379554490082913703403580),(390,7932969247590541787283),(391,1080982120351064196),(398,309518561313274019620881670188),(402,269902968825057839341090422788),(409,596755108134178579246958764084),(411,106115557072948),(412,20771337580031890126993015319470374932),(414,8389492789),(419,954855486757838888),(431,869299742987010207),(432,869299743725289634),(435,860288145685758111),(436,50583239565348),(437,1842008532686258180),(439,563017031214809165),(440,563017027993190445),(444,563012082741321776),(445,7932987261437885997188),(447,77380144655275139454468148),(448,83018832584712),(450,117658347823127),(451,2072628),(452,68727060684848),(455,68723033874452),(459,80273342496835),(460,32039855016569794759639046),(464,887298196832829572),(465,896305396087570564),(469,138552827412532),(472,1134999469436674088),(474,10773348932546904498180),(476,11953940565911115702276),(478,77380144848943668265959486),(479,125358554316997),(480,1769950940997263366),(481,125358017388676),(482,125358554259588),(490,60480052453383),(491,12027736550504854511622),(494,117661570228358),(495,139103657705574),(496,8389058613),(497,139103255052384),(502,114903663280136),(506,8389238854),(507,16106971203),(509,8322187316),(511,52231030431764),(512,56631627628551),(513,136904230830164),(514,15053020595190753755202),(516,923326993851793540),(518,1135012670488420392),(519,932334193106534532),(521,6510256205),(522,986377388634980484),(523,1013428127954034847),(524,1013431426489106595),(527,6241755206),(535,486444289657118765),(536,963875881762865213),(539,130307430326404),(540,3691421701),(542,138554371768461),(546,262462633466165444101101944862),(549,4058707082415199346758),(551,101167351906367),(552,7584014415),(554,14647165200672978731078),(555,131956026753228),(556,2494998853555208902241349538431006),(557,247607957346947703477348139014),(558,2535581006945081490904804164182020),(559,62129789829217),(561,131402243891334),(566,1744948),(567,309519166071417308204323258414),(569,954868682507943989),(570,508967237811183693),(574,62129319985239),(575,2271892347914856037619194541916176),(582,1139547610023682263),(583,1139543211641413805),(585,138555177050236),(589,37783101304550513095229505),(591,14351972260597132320786),(593,1787965339640979460),(594,990912328974688415),(595,6510313503),(597,4612172442925298786324),(600,138555176222816),(605,77380587588822434754035884),(607,20771398479255693815495819495978942508),(611,309519165997544756919495245870),(612,64986515109848999223640223),(614,1013431976379195415),(620,2751643668),(628,6510190600),(629,16107004001),(633,116559507546152),(636,982961267046061886760135213060),(637,3556950021),(638,954855486489616424),(643,37783101322572059034271799),(646,55531981676597),(653,9150598491986426708088),(655,1139532216055480416),(659,12684025909),(661,279806488991811963850456571957),(662,62128715857967),(664,3911124121526622322741),(666,72845418376549429549342860),(667,8412534999478484516917),(670,2150185508171584551356817155145748),(673,6107619359),(684,92367298945064),(685,454910295165534213),(686,2039860),(688,3911146644471755718665),(689,4888617852787584493302507695939624),(691,954863184949723189),(694,477437092348731412),(695,68009752068149049088393352),(696,68010194889106355112902815),(697,67077793251375),(699,37783101124387834624802822),(700,1026937271662444597),(701,463924641380319239),(702,8322375764),(704,68726725271643),(712,213861857525859),(714,508963385963290661),(721,4362510381),(724,76472859994754359093379231),(731,68723839246381),(732,4300180355140225479629379126059069),(733,563017031214538760),(736,1876020),(738,8322482228),(740,67077122302031),(742,869299193969295412),(744,16711950460),(749,968380035038961716),(750,58337607596433072041746484),(752,6375989316),(757,58337423061394905463423016),(767,6788964824610048221236),(768,13429734148748914294828),(769,13429788193594314162220),(770,37480722248663321169739820),(771,9335137996365947764900),(779,309517049787010571166598676524),(780,68726255534125),(783,6788964824610383765556),(784,508963389318815791),(790,13503521126143398363182),(794,131957436235950),(795,2535581006945192283979031268245550),(796,131407076245678),(800,855784545856962612),(806,122060219744264),(807,1008859098793811989),(810,11207573545),(811,72846082535909921343668276),(812,455617247425462296112953745478),(813,72846082535902224762265652),(814,1040435979809529908),(816,7121267465752837111860),(828,828731057691598900),(831,116556286443604),(834,30239321391111),(836,2535563672762327775647406762737694),(849,3911124121526622322708),(856,1787976885251416082),(858,122105677245192745599516722),(859,17614339962881087095145292428554551302),(860,999917878961954975),(869,3800452665382661316630),(879,1044962112981942327),(880,1751936540138848260),(881,5704687624),(882,1769950938648330244),(883,1787965337157812228),(885,1751958533056086060),(886,1823994134176776196),(887,32038969482773467121418262),(888,59380406648917),(891,3252503),(896,3252517),(899,3350821),(900,3186983),(901,1040449723772100743),(902,3252519),(904,1842020080779714564),(905,3350823),(906,1769972931565568044),(907,14646976032994075500562),(908,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(914,262469584900340221156704436228),(916,14499618272979467206722),(917,14794766178158820032578),(921,3350847),(922,80273342496875),(924,3252549),(925,3318085),(927,3187015),(930,3318087),(932,14942340130748496445506),(933,14647120165776485146642),(934,14610298737421724516418),(935,1823994136659910662),(938,1121514517668749471),(941,423386197419933718),(942,3318111),(943,12876304794493026664514),(947,8892344074404938391697),(948,1026900988382969956),(950,954843394345042004),(951,864771401797632064),(952,1134987379439861884),(954,131951194325124),(956,262463238002884740210099412996),(958,963850593599782998),(960,33853686508386851798302724),(961,819735405523927094),(964,1035908187637710950),(965,1008886589873487968),(968,116560447070262),(973,981901280825409620),(974,2150098844208105591415719610859524),(990,711649014467035166),(997,8892402629996791210129),(1006,131957436039345),(1007,2150098844208105591415721020260358),(1008,1117012568181407864),(1009,14905532223640260059189),(1011,563012082942648386),(1014,9335137996365679403184),(1015,1121520017173307590),(1022,77380144799411771631214737),(1028,4362567711),(1037,117661972742198),(1049,67627347927078),(1054,1491011),(1055,4362510367),(1062,62129319952422),(1067,11252991316006586122306),(1081,1787980734951243780),(1083,6510256159),(1085,77380144799411771899838671),(1088,450407795855368232),(1089,56631426015279),(1094,633883637721715641268445642897),(1096,117661972824128),(1102,508950742452011053),(1110,55531511914532),(1117,47831507435527),(1123,8389255239),(1133,508942496182009901),(1135,495452589295714313),(1142,8389378110),(1143,68725785419807),(1144,309518863655463425418335862844),(1148,46733606707253),(1149,46733271162933),(1150,5704687638),(1152,1787965338030366724),(1153,144296340263207871467024375518977994047492),(1154,5838921748),(1157,6308683807),(1159,51682885484599),(1160,34088551882774),(1161,67077793103919),(1162,5704433672),(1163,4026966066),(1164,4362510386),(1167,9297884160865784561694),(1168,60480052568134),(1169,9150310206077084893214),(1170,2150173131189928875084353894891550),(1171,161085299392611),(1172,8389509214),(1174,60479448473622),(1175,55528894136325),(1176,139102583783488),(1177,8389509182),(1178,76473450434700800018735264),(1179,68725785501751),(1180,5704589329),(1181,30240126828564),(1182,30240126607365),(1184,7382482995),(1185,9445872508951536042172),(1186,16979525716),(1187,77380587521267887567216724),(1189,262470492037476332793191841836),(1191,62129319952446),(1192,9445872508950931939516),(1196,6308741171),(1200,77380587593332631719485609),(1202,8322187331),(1203,8389361717),(1204,8389402677),(1206,4362567735),(1207,32989040254996),(1208,8389361724),(1209,8389492796),(1210,35737819299878),(1211,35737819324454),(1212,53332153090118),(1213,414377898989232148),(1214,8389378095),(1215,2271904730338006202848682145497134),(1216,4362469407),(1217,1044962121572868231),(1218,16912310332),(1219,56631627358255),(1220,32989040255012),(1221,110016824881920224040419396),(1223,68727060865084),(1224,8194355943112834937595936186089476),(1225,34088551882790),(1229,8389492828),(1230,90713266470932),(1232,7584096350),(1233,1026926273861558336),(1234,9298185950420471021628),(1235,7584096348),(1237,62126769553449),(1239,3763559177234168479748),(1240,68723839246384),(1242,8389402718),(1244,4021845109566949605384),(1245,5369282601),(1246,139103254085719),(1248,60480052510807),(1250,55528894308390),(1252,55531511914516),(1255,6778749013),(1258,8412535003326976540692),(1261,55531042029576),(1262,3691298847),(1263,62126769496105),(1264,2751643665),(1265,117658348167263),(1266,4698177577),(1268,563003285440045109),(1270,1026920776303419446),(1272,8389140542),(1275,55531511914549),(1276,12818792558),(1277,477901681466801135825560903729),(1280,46732935602212),(1282,696328),(1283,696361),(1284,7584096323),(1288,68726255476821),(1291,1122324),(1293,46732801359908),(1294,46732935602207),(1295,11275468809),(1296,5704687657),(1297,6510329941),(1299,7121298997547969544253),(1301,696342),(1302,1085495069048692902),(1303,8560329682331609342039),(1304,136353804877944),(1305,68727060865116),(1306,47834259308599),(1307,450567),(1308,58337681405931763667296401),(1309,1220630),(1311,100066162040855),(1312,434184),(1313,222655533957126),(1314,30240126844950),(1317,56630687752233),(1318,335894),(1319,62129789599789),(1320,4612145421877625995317),(1321,563000534983155732),(1322,335892),(1323,434217),(1325,53332421566534),(1326,8523260544995784310824),(1327,8389140535),(1328,8389402655),(1329,55528894365737),(1330,563017031214342189),(1336,1157557610485874752),(1337,8389140528),(1338,68725315739679),(1341,8389042212),(1342,8389320789),(1343,68725315903541),(1344,3221561382),(1345,55531041890345),(1346,6912925727),(1348,62127104729096),(1350,1044962114592628775),(1351,67077793439838),(1352,1040455223477985487),(1353,1013430327178879174),(1355,9150553435095270719608),(1356,10133602312),(1358,3800470679780835377161),(1359,8389304402),(1360,68723839295519),(1361,8412580035474758303764),(1362,495452590638030895),(1366,33551491928950896100589612),(1367,8389304380),(1370,62129320009766),(1371,68725315657759),(1372,15053034108739421585474),(1373,62129655570480),(1376,77380144799411771631329440),(1377,77379554463065167250063519),(1378,77380144799408473029337248),(1379,563017031214735420),(1380,1139534415615606868),(1381,1040422779696635926),(1382,1135024764445753439),(1383,101167352037399),(1387,77378373745326614956466321),(1388,68727060881502),(1389,76473450290564718738555040),(1391,8560329633398039961622),(1394,1013431976379195542),(1395,1080990368634101844),(1396,62129319985231),(1397,68726255165481),(1398,67074571862063),(1400,1085494519158849702),(1403,103914654621847),(1404,60480052453414),(1405,218257487446025),(1407,6789226060327880024158),(1408,828762947890954291),(1409,56631627399206),(1412,633893309312739995191319216287),(1413,1139516821281816738),(1414,1135007166018068534),(1415,1135033556780195901),(1416,1135032458745126981),(1417,68725315715103),(1418,32039670540121858879045636),(1419,62128917086216),(1420,6510256196),(1423,67077591801911),(1424,382843355748802580),(1425,2150190453584585897409895756611588),(1426,968378385838825631),(1427,7932964725840985636894),(1428,138553766846531),(1430,6510305342),(1432,8389533793),(1434,6510215199),(1435,65541),(1437,125905020821525),(1438,62126769537065),(1439,9150598490336890331256),(1440,9150598493085333971064),(1441,88859811125191751070040070),(1442,7121280982050014674960),(1443,262470492037476332793527459884),(1444,8412584580857035210768),(1445,212945636025492529259076435972),(1446,222655533981702),(1447,2474706541639984282934696663859250),(1449,307042076661112988414421516332),(1451,1026907583170748508),(1452,77379997225459182223335584),(1453,55528558764037),(1454,8389361723),(1455,34088551858207),(1456,62129655119919),(1457,4161200147),(1459,968380035106267295),(1461,53332421550148),(1462,794715),(1463,1040435979876753577),(1464,5704507411),(1466,3691241492),(1468,3691241480),(1470,2150098843603716459575852614696964),(1471,3221561380),(1472,454892702778163205),(1474,8187682863),(1475,981897982156210240),(1477,3691388975),(1478,3173137251242355179540),(1479,55531042111529),(1482,123314344747334449559617602),(1483,6308716575),(1484,8301967182756440096913),(1485,1787975785739788319),(1487,7584178256),(1488,1220616),(1490,55531914666061),(1492,307042983687519092713074475052),(1493,2271899778577775274351287710793772),(1494,3691323399),(1495,3557105669),(1498,802222928558244474498673328177),(1499,14966300734),(1500,22542538678277),(1501,968378385771577503),(1502,548905),(1503,8892344059559316627615),(1504,5838921745),(1505,262462330902642123870004674578),(1506,50583642480708),(1507,68009198620786991827910686),(1508,8389042226),(1509,68726255427661),(1511,5704589317),(1512,8191327264451435749459),(1513,56631426293839),(1514,54429986775062),(1516,59380540940356),(1517,1783483733065318466),(1518,7181475908),(1519,7382483003),(1520,307042983687532610109160570924),(1521,33854018585804027250196524),(1522,262470492037476332792856092678),(1523,6778568709),(1525,77380144655278989489987729),(1526,1135043453593067613),(1527,14942340134597927993410),(1528,14610298741271156064322),(1529,5704704031),(1530,68725987065941),(1535,508966138433806377),(1536,72845455265533977341075596),(1539,563012082741321764),(1542,88859848212345678522023942),(1543,12027736550504988786756),(1546,17614360195764928077450771906454241284),(1547,56631426146372),(1548,655427),(1549,7674638256168252850309),(1550,60477502054422),(1553,55531511914501),(1554,563017030878896181),(1556,6510329873),(1562,8486515702584237539465),(1563,828762943663120471),(1566,62128715882575),(1567,307042983687519092713074475045),(1568,262471701406067351385574752260),(1570,10810269458237556883522),(1571,6912958551),(1573,7583858705),(1575,7583875089),(1576,8389435477),(1577,972895730301067399),(1581,5839020087),(1582,5704802357),(1583,696387),(1584,35737819324438),(1585,8389156914),(1586,563017031214538822),(1587,434198),(1588,5839020053),(1589,1010192925890988672556984795202),(1590,1139534415481462938),(1591,68723168157741),(1592,4362526773),(1593,5839142943),(1594,7248584771),(1595,76473450434700800018350225),(1596,68009715161149554038136982),(1597,5839020054),(1598,163857),(1599,45634095079462),(1600,787356161483545473121201274903),(1601,72846082666534654589804704),(1603,2068969203677620443952951140073476),(1605,5839003679),(1606,505138779740014902056903049349),(1607,46733808115765),(1608,118761685901462),(1609,34088551882783),(1611,3691421727),(1612,122060287959175),(1613,180241),(1617,562985691240636436),(1618,68727060881470),(1620,3691241489),(1621,68725852823612),(1623,47833118335029),(1624,62129789337617),(1626,8389304373),(1627,508967236401635369),(1629,4026982453),(1630,12684107838),(1631,1035949974583173326),(1632,100616455241791),(1633,2150170653798176453410861072367660),(1634,224855832674359),(1635,9335137994716412084412),(1636,60480052191239),(1637,1008928926910234782),(1640,262474118076966323544475885574),(1642,68725987008559),(1644,486444291670286381),(1645,122603734704231),(1646,68726859505751),(1648,88255274414892394825711620),(1649,50583239294995),(1652,8301791526421677801502),(1653,6912925715),(1654,13503566162689428013134),(1655,2150158270771006118243477641109550),(1658,60480052543575),(1660,3763527634444456624148),(1662,6308945939),(1665,8389402641),(1666,131951059804241),(1667,5704687633),(1668,105561505751093),(1669,2535581007851702181243768159764486),(1671,53332421533776),(1672,62127776063527),(1673,1787965339506745350),(1676,7382720599),(1677,7382687775),(1678,60477300727830),(1679,382851053470777349),(1680,262472003526792244406432153644),(1681,46733271195701),(1682,5838725128),(1683,6510329933),(1685,252559716987521837668862312452),(1686,4169441578507106181142),(1687,1071983720276615337),(1691,262460819745340580137078677510),(1693,1013430327178879126),(1694,17614319690375608294463698737041571844),(1695,4362461225),(1696,67076719501380),(1699,77380587593332633129058480),(1700,454892702778335252),(1702,633897844408075202315341512864),(1703,67074370428967),(1704,67077793480783),(1706,454899300049502253),(1709,2292164849161604518157858751168516),(1710,47832917008437),(1711,77380144799408472895103136),(1712,47833453936695),(1713,4026966052),(1715,51682885427238),(1719,1237045),(1721,2150185501824687082370019671310342),(1722,5369266217),(1723,33539064520726),(1724,5838921736),(1727,55531041988661),(1728,55531042127925),(1729,3394583752918373408805),(1731,7121303500596968398935),(1733,8389271631),(1734,68723436593188),(1737,118208439263295),(1739,2150190453584401461496005454520324),(1740,92367298920488),(1741,62128782958640),(1742,12818817118),(1743,12818817089),(1745,100616454545461),(1746,262473513614020486333089488900),(1750,56629546967087),(1751,126457663250599),(1752,46733808074805),(1754,2398315446753523048456),(1756,11953940565910712549380),(1757,7584096343),(1759,563012082741026871),(1760,7315398701),(1762,3911124121526621863942),(1763,62129320009815),(1764,62128917282903),(1765,279807395833728110513388732462),(1766,6510313551),(1768,12684009522),(1769,55531042127892),(1770,7181492294),(1771,292763115857453076),(1772,77379554476576516424859807),(1773,454899299512557576),(1774,7584096287),(1775,6308732987),(1776,348489191284505879875199094428347768496278),(1777,62129319895091),(1779,2211045118801780238390740591689772),(1780,119688268305299409180672066),(1782,1157564208629153856),(1783,1643850149081956356),(1784,307042076661112988413951754284),(1785,104465954168995),(1789,9482765964655509372982),(1791,508966138433347621),(1793,13429734148748914294845),(1799,1819516378978721847),(1800,8388993063),(1803,262463238002848709762940452868),(1808,11953940565911451246596),(1812,14905446628856040955950),(1817,5838905375),(1818,7121262956101197283358),(1819,69218308948374753267679286),(1820,88859848225856477404135430),(1822,7382458423),(1824,9298172442926566744188),(1825,277331515939669825596911108140),(1826,62126769496111),(1827,10847144917140509089798),(1829,29140346839060),(1830,16979525732),(1832,1116979577396068449),(1833,68723839262773),(1836,9335169517714511872120),(1839,139104864895076),(1840,32988905766917),(1841,5838921781),(1842,508967235126427693),(1845,633901771793477301443161743505),(1847,7121262956101197553687),(1848,88255274563518880117227524),(1849,9335065932723052347456),(1850,168798831569560897371252786711065411289129),(1851,14905478176593689428021),(1853,77379554490089513927573649),(1854,2292162378722577750531410277908526),(1855,15089945617330784911409),(1858,65894058146376852752597022),(1859,8855477612801408032937),(1863,5838635027),(1864,1819516378978721845),(1865,727939572700690847966047551493),(1868,16980435031),(1869,512564606734553706001419346056),(1870,62127776047141),(1871,139100435415094),(1874,1819516378978721852),(1875,32989308690452),(1876,1819512527936528430),(1877,1819512527668027438),(1878,125358352932996),(1879,1044962113653235767),(1880,35737685041172),(1883,76473450434700800018342033),(1885,727939574434689301093657149446),(1886,2068969203979667413389927084244996),(1887,712711),(1888,5838921769),(1891,51683154124822),(1892,6107619350),(1893,262463237855265752722788368388),(1895,55528894382085),(1900,77380144848951916751347888),(1904,794701),(1905,56630687858729),(1906,62129319952471),(1907,954843394345041941),(1909,335877),(1912,62129319927895),(1913,60479448145951),(1914,139102583193686),(1915,11953940565911384195142),(1916,1842008535035191302),(1918,77379554490089513994674321),(1920,32038969482772916761436166),(1921,1157564208629350464),(1922,56631157776391),(1923,4058747614811174461495),(1926,459414994439020584),(1928,1044962112981966903),(1930,277330607474187983474303238160),(1931,2150158270771006118245676999884844),(1933,3691397151),(1934,1013431976379195590),(1935,68727060734029),(1937,696337),(1938,8389402711),(1939,7181475925),(1942,68010158000121807321170079),(1946,633883637574033570398586331237),(1948,139101106503744),(1950,77380587354569826074599492),(1952,968375087236694163),(1954,7121271975400181121186),(1956,8191327264454925869188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690536 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16041808b8519dd 0x24cc4b98d510c8e 0x3ae34a836f1252 0x5062a2854b050d) (w 0x52600b80111d09 0x55633e80090f7d 0x3a3a0b0c18f180d 0x17c40754183818e)) (q (w 0x75640487ce835f 0xd243df865b10b1 0x3aba0efc7e506ae 0x224c0c688990b9e) (w 0x349c4bf41e39016 0x24b40d881a90892 0x226c3ad8047098a 0x14e4080863b10da))) (q (q (w 0x224a023c1e31126 0x1aec56f41e39d82 0x5c2130c1010dbe 0x35dc2a086bb17aa) (w 0x5c42dc84c082e3 0x172c44b89a50be2 0x226c312862304c2 0x5c608086a110da)) (q (w 0x141c0b88ec11015 0x27444c889b10da 0xfb204ec8930d2a 0x162c57d80a1079e) (w 0xb3c38c8b47050a 0x31bc06486d902da 0x150442c82a719f2 0xd541a8852f0a8e)))) (q (q (q (w 0x1b7c56f8f1103be 0x13840c688990b9e 0x11c0f188951016 0x4243df809d113e) (w 0x224c436889b0202 0x2262023c6950d0e 0x5c6449809d9d32 0x15320efc22719b1)) (q (w 0x1b04276874b0ec6 0x349c3a641e38ce2 0x3052113c0d50dce 0x25bc49d82290872) (w 0x179415382c1107a 0x986068869d0c52 0x12542a6875d1d55 0x19c40f186c111f6))) (q (q (w 0x264c6ae85ab04c2 0x189c2f282a71926 0x4c79c41e38c52 0x26f433e881b04c3) (w 0x105c4294287896e 0x228c46087d11166 0x9861308e9e85a7 0x11ec1758a390f45)) (q (w 0xb565408649101e 0x1b3c5f5808f0f45 0x4642e682d5117a 0x21743e188451616) (w 0xb4c13087eb114a 0xb565408d9884c3 0x2d4c6e38b6f11ad 0x346432386490842))))) (q (q (q (q (w 0x259416a845105d6 0x984143885310d6 0xbcc5e382d485e7 0xa1c429886b1182) (w 0xbac5b3426184c2 0xa1c540881c850f 0x95443587d110a6 0x2a0440142878942)) (q (w 0x2a0440742d58026 0x3c8c3d142d585aa 0x211458582eb1472 0x1e5a179c7eb0f86) (w 0xa7c14e884f1962 0x1f6471a8b0b0722 0xb5417980130da2 0x39ca16ac261050e))) (q (q (w 0x11ec2c487991732 0xbce433864908ce 0x3232181c2950991 0x39cc3b783bf1d36) (w 0x15c0f081e90a4a 0x19ec17182df1bc2 0x87c09d8137001a 0x4640b181670c82)) (q (w 0x1f6c44883030aaa 0x7ac1388960801b 0x20ec17182df14ba 0xc0c006860f03a2) (w 0x4642aa87db05e6 0x2132006c83b1122 0xb8c52e88610146 0x1924235842101b2)))) (q (q (q (w 0x3453888670c8e 0x74442e88550012 0xa1c44881190c82 0x363dc883b0942) (w 0x5ac0698c7d0f31 0x363dc885d001a 0xb540068a811009 0x90c123824f04c2)) (q (w 0x8241a6835906aa 0x3619f823f03fe 0x23b202bcd6f15c9 0xbf433e886b089e) (w 0x3e441d803b0a5e 0x4de07785550f72 0x19f44358cc111d9 0x20ec09b81c50a5e))) (q (q (w 0x15543dc80ef01f2 0x11b209bc46d18ce 0x4de09b805780ae 0xcfc499867b10d5) (w 0x34bc265861b05c6 0x74452e883b15e2 0x12cc353898a82c7 0x268c55182190b36)) (q (w 0x14342ad89010eee 0x15543dc88550252 0x154c2a78b870836 0x217c09b885901b2) (w 0x1ee450e863b02c6 0x58e09b88590aaa 0xcfc1ab865d1075 0x7861c3886a82cf)))))) (q (q (q (q (q (w 0x1ee40b18167176e 0x34bc42f41638aaa 0xd5c0b3883b022a 0x215449488ed0c36) (w 0x30f46e5411590c6 0x268c551859b092a 0x217c286885f10aa 0x340b3867b01b2)) (q (w 0x4544358b970abe 0x2e1c20d816310ce 0x15543dc85530a9e 0x45609b88590a5e) (w 0x34bc42f89a31cf9 0x242c41d416790aa 0x186c312862302ce 0x1b0436186650d36))) (q (q (w 0x58c4338b97022a 0x1ee4297813710b2 0x1fb443541158aaa 0x186c0ee892904ca) (w 0x58e2e185bd034e 0x7340c080f71d79 0xebc2e086090b4a 0x276c1f7885f074a)) (q (w 0x1dbc0598163078e 0x1f42d388551306 0x153c5c3890b1076 0x14bc2a985550f72) (w 0x454402813710b2 0x3dc0788ebc8167 0x18242d281cd0302 0xfbc42f83a50b82)))) (q (q (q (w 0x2cc1e3801f13b6 0x1f42d3885502c6 0x1ee42a78b871216 0x454402852f0aaa) (w 0x2ce09b88590aa6 0x110435b80f71229 0x217c4d18b8f13b6 0x215403e80b30b8e)) (q (w 0x106c2d384b710c6 0x1ee42a78b87100a 0x216408a85530aaa 0x1b8c2e040b3826e) (w 0xec03e85df02c7 0x276c0b1885e82cf 0x9720f5c07d03d3 0x2cc0b381eb078e))) (q (q (w 0x21642a98115100a 0x177c12e40b3826e 0x4dc42c81630076 0x7a208ac80500fa) (w 0x201403e8115078e 0xe0208ac13710b2 0x68402d81c900c2 0x840e3820f042e)) (q (w 0x7142e585c11d0e 0xb8c31e89f88043 0x166c333825b00b2 0x217c06c850d1546) (w 0x2c0f040599346 0x8442f805905ce 0x2cc3ed8115038a 0x2e433813710b2))))) (q (q (q (q (w 0x218c42a87e710d5 0x170442f838710ce 0x297471b80588043 0x135407781cd100a) (w 0x169c00583d90042 0xb04059813710b2 0x93c4c9400b90ce 0x2c546c040218496)) (q (w 0x16e0cb88a480b3 0x2ce4068677028d 0x16a08ac16d0665 0x22c202dc8711156) (w 0x2034059805b00aa 0x3c9447440559086 0x28fc1c2884280b7 0x96436589ae8167))) (q (q (w 0x35429c81011ace 0x58e08487ce828f 0x3be20b3c96911d1 0x2042083c10700ce) (w 0x37046f341978b82 0x20541d886ad12e6 0xd3434a86a1100e 0x151c1d88373068a)) (q (w 0xdca0e3c5590d42 0xca475f8a4304de 0x156467e8807102a 0x33a41bf88028393) (w 0x23c64d8d250202 0x1b643e98793143e 0x1dc1c841cd900a 0xa8c0b7848b0726)))) (q (q (q (w 0x23b430d833f039a 0x72440286d91252 0x1de2ac89b5101e 0x11b447785631005) (w 0x14bc26b867d103a 0x15c2a985550f66 0x134c6b780e280af 0x21438e40e398a6)) (q (w 0x4c40e8695071e 0x3c400580730dda 0x319c41f812f01ee 0x8ec40983db01ca) (w 0x242c40180e3078e 0x201c3e98815172e 0x31402b881909ae 0x14bc266812881c7))) (q (q (w 0x28ea071c0c501c6 0x1eca072c555099a 0x9b2071c0e501c6 0x11b43408811065e) (w 0x135c071867d103a 0x207202bc0571032 0x83440c40e38cfa 0x1e4c1b681cd1936)) (q (w 0x71e0e3807681cb 0x2064228849b12e1 0x20342ac8807102a 0x19f420681c700ae) (w 0x71e4028057101a 0x11b20e4c69505ad 0x15c4068559065e 0xf2431b897e839b))))))) (q (q (q (q (q (q (w 0x15241ac83530156 0x2c4c2a18a851a36 0x1304080835a8157 0x25fc63584990e66) (w 0x834763863683c3 0x2ac1b6892903c2 0xf2440a88070ab2 0x122c64141e1879a)) (q (w 0x32ac31b80e51032 0x33a427b81e10a5e 0x1a5435684290156 0x201c2ac81cd12e6) (w 0xf240e3836d102a 0xdfa0f0c057101a 0x1f4c40c86d9122e 0x15dc4c7819683d3))) (q (q (w 0xd44183880303d2 0x1ab421480ab19d2 0x15640e689730d2a 0x71c1b68815100e) (w 0x7a602b880d079e 0x65c1f380d10255 0x25f425e898f0ae6 0x20342ac81cd0d2a)) (q (w 0x122c18541eb80ae 0x3940f588190db2 0x7a40f0897d0a5e 0x1ab421480ab19d2) (w 0x15640e689730d2a 0x20544038057101a 0x3920f0c1c706da 0x13dc29785890916)))) (q (q (q (w 0x33a403b80e58db2 0x201c4b984290156 0x734356836d102a 0x20342ac81c70d2a) (w 0xc140cb407780ae 0x734106898f0986 0x15c4068559038e 0x7a403b881883d3)) (q (w 0xf3c2bb407783c2 0x18940f481970e3a 0x1d2440c898f0bf2 0x1afc655854701ca) (w 0x2ac674807711da 0x7344b986ad0852 0x15640e3836d0d2a 0x201c40a8057101a))) (q (q (w 0x1de29f8b9680af 0x39602b8969101d 0x28dc57d8b370dcd 0x8bc4018b4716c6) (w 0x1ab46e685eb17e2 0x26d45b68ee11336 0x1a5440388150a1e 0x3960728057101e)) (q (w 0x15ac0d284431369 0x65e28786ad0d2e 0x201c0728805081a 0x15e3508057101e) (w 0x396614852f0c99 0x3bf202bc05701c5 0x47c6d840e38916 0x2c9208fc32301b2))))) (q (q (q (q (w 0x32d440e41a5867e 0x15c40585c10cf6 0x64e5218192838f 0x303a0e6c4a907dd) (w 0x344441941e18e82 0xdca0f4c61d0ae6 0x152c2024117822e 0xd1438f41eb8a8a)) (q (w 0x82602b84fc83ff 0x200a106c32112dd 0x202c40a801302b6 0xe9c622415b80ae) (w 0x12cc0158195092a 0x85e06c8369095a 0x8ee4c980491221 0x1a8a104c2091445))) (q (q (w 0x2f4211fc4b3083a 0x96630e866719b6 0x78212dc3c713b5 0x8bc21741e18e52) (w 0x9866c188ac84bb 0x167c5d486651a81 0x2ea42cd426d8b42 0x12bc333866b1a82)) (q (w 0x984282826d056a 0x2dac350825d070e 0xfcc22089da84db 0x231c6c583ea84df) (w 0xa1e35384b284e3 0x37ba15ac05709e5 0x125c4c583871702 0x3746e985130cde)))) (q (q (q (w 0x4c0698803139e 0x20741a3863b100e 0x202c0e3881118a2 0x323c09842d580ae) (w 0xd1c16a880505e7 0x202c0e38811100e 0x82440542d580ae 0x82616a880f00ae)) (q (w 0x2044403834705e5 0xb5602b880b038e 0x14bc2aa890b0f65 0x13dc0b785891006) (w 0x56c3c986d10026 0x11dc235847b101e 0x207415a880d08ce 0x201c0e388110fce))) (q (q (w 0x206416a8805102a 0x178461e415b8412 0x1cc6e98513162a 0x202c40a80d3139e) (w 0xfcc022881900ae 0x71c408815b07d6 0x71c40883470412 0x10fc22b405780ae)) (q (w 0x13dc292851d1b8a 0x2b5c33d87a482b7 0x2d1458441c78da2 0xc4419a833b12de) (w 0x4c36882fb038e 0x14944a841c78d0e 0x128400480708413 0xb562ab8e7a856b)))))) (q (q (q (q (q (w 0xdc0f680750b49 0x2b42b781f11836 0x1d62418099053a 0xa744728c4b0f59) (w 0x68c48841f1853e 0x1b445858391067e 0x7c41b6855f1246 0x2a0c02b87fb07b2)) (q (w 0x28c44508553075a 0x98a0d1ce4d0cfa 0x68c31981c106ca 0x15c3e783ad03e2) (w 0x393433e88a11506 0x59408881448347 0xcd4585809b18f2 0x154c20886d10722))) (q (q (w 0x44604787ac8137 0x248c518809b053a 0x1fec3e7836d0abe 0x19f44508a8300ae) (w 0x2643d641459c9a 0x2662ba808f08ca 0x2642c4846707e5 0x176431a81f700c2)) (q (w 0xaec0c085930da2 0xdf40d183ad01b2 0x2a0c02b87fb0b52 0xa9c16581a706ca) (w 0xcfc48880ef099e 0x157c49187cf028a 0x154c72688a106da 0x371204cc67d1462)))) (q (q (q (w 0x59621f893509ee 0x7dc1e3806107dd 0x6dc0b285d90132 0xcfc1be82cb034e) (w 0x235415d8181028a 0x1f3c49185a90346 0x164c153836d0abe 0x28c42a988dd0ff6)) (q (w 0x2a0c02b83ad01b2 0x2874726867d1142 0x266339867d1142 0x34448b8b811d95) (w 0xb0441e80f31136 0x19f4146858f0af6 0x32c43cf4145854e 0xa7c14e889f15ce))) (q (q (w 0x244419f809b04ca 0x5b433e87e5028a 0x63403841458b4e 0x51604c867d028a) (w 0x227c1088a890f3d 0x15320b2c29f053a 0x8435f86c309de 0x8ec2518d2b0ec6)) (q (w 0xcfc4c9891116c6 0x20f45f381650136 0x1f9421f855f0582 0x5c404e81d102da) (w 0x59633e87bf028a 0x1d041e08b810dc9 0x20f45b1823b07ae 0x170a0d1c2a70582))))) (q (q (q (q (w 0x5b404d81ef03ca 0x59204dc3d90b52 0x27404d833f0346 0x10fc0a2889902e2) (w 0x26e33e87bf0fca 0xa9c04d826700ad 0x1d417d409b992e 0x4f40b686d115ae)) (q (w 0x1f9434382b90622 0x225c64b87bf01a2 0x19f415382c10136 0x37419240758132) (w 0x24ec28681910b36 0x3643e487c5075a 0x2f7404980588137 0xeb4286819104c2))) (q (q (w 0x74c1d78d2a8127 0x2d8c625862503c6 0x1e94322864b1326 0x119c24185ef067e) (w 0x162435988c91a9a 0x23140a984f7126a 0x24ec18880dd0126 0x157c160883d0572)) (q (w 0x36420382a70da2 0x19ec04d816d0aa6 0x26403a82b5087e 0x1d603a80d916ea) (w 0x19f40048a4b0cfd 0x18ec160805500ae 0xd7c6e8839080ab 0x1fec08487cf1246)))) (q (q (q (w 0x1b441b6855f0ce6 0x123c02a829f054e 0x3bd403a80091592 0x2662a787e080ab) (w 0x44204dca1d1141 0x3964368855501c6 0x26c3e7805500ea 0x1aca02ac6730cfa)) (q (w 0x1b44292860d0a4e 0x251c64b87be813b 0x7e43e2413d8f36 0x54e79388c4828b) (w 0x17bc0a2cb750289 0x36436886b3198e 0x5220b2c8fb0622 0x1d40b2851d16ea))) (q (q (w 0x19ec3b4414981b2 0x4400d8017075a 0x59627b851d0966 0x540bf808303ed) (w 0xe4417d835f001e 0x31dc3288653072a 0x59424786b30b12 0x6040a4816d0aaa)) (q (w 0x23ec06c8a010622 0x1a1c03a86d10582 0x27409e82b500aa 0x19f402a80750da2) (w 0x19cc04d892280ab 0x1f3a041c36d0abe 0x26e339867d0136 0x136c246823508ad)))))))) (q (q (q (q (q (q (q (w 0x20420a409d8da2 0x57c26a80a700a6 0xa2c0bc8d4d02ba 0x14e09c80e90276) (w 0x29e35983110431 0x232c541805700a6 0x115c2488c6d0cf6 0x1b440418e590b12)) (q (w 0x27433e88a10aaa 0x4e604d807500aa 0x162409c84890221 0x26c2aa809d1cb2) (w 0x15403a86d10106 0x10e448140838cfa 0x20f430988c50632 0x280411482a70582))) (q (q (w 0x1acc2f7859b092e 0xc4436884b309ee 0x364257866b11f6 0x2d2402981c68137) (w 0x2dd462587c50f4a 0x31b425d86151192 0x166c04d84570a9e 0x13dc33586b30bde)) (q (w 0x1d436884b3095e 0x23ec188805501d2 0x26e04180d901ba 0xe54248805305f5) (w 0x2dd43e2816d0b12 0x1acc25d86150466 0x115c28e854f18da 0x15403a86d10582)))) (q (q (q (w 0x23ec18880d90d0e 0x5b42c4409d8106 0x10cc64b82a50f8a 0x27429286b30c26) (w 0x23ec18884b70da2 0x14945ac86b2813b 0x1624029849081d3 0x115c28e8c6d0d66)) (q (w 0x1b440b6855501d2 0x164c06c814480a7 0x4442cc809a8223 0x164c6a4805700a6) (w 0x280447d8311013a 0x15403a82a701b2 0x155429380e880a7 0x4f464b87bf02da))) (q (q (w 0x1d4368808300a6 0x25c45840538cfa 0x1d60298009056a 0x1d4449818d02e1) (w 0x14e1c3867d00a6 0x64a012c0251161 0x1d61a48a3716c6 0x8645008c170125)) (q (w 0xa9c2c7857b075a 0x1bb471483728107 0x22ac160883d16c6 0x10c02689da8127) (w 0x14c1908930812f 0x90411d80928137 0x3544bb80a90692 0xa9c160809b0572))))) (q (q (q (q (w 0x24e1c380531262 0x3241ef83410535 0x20f474c81011aba 0x24350857d0582) (w 0x35544b789890322 0xc840298931054e 0xe1c0e589310126 0x183432f409380a6)) (q (w 0x27633d80928137 0x2a61aa8d4f1325 0x3a63a6847f08a9 0x362c31385470895) (w 0x4e630e80ea8223 0x1b8209dc34914a1 0x2d0a09ec0f301fa 0x4f452280cd0086))) (q (q (w 0xa9c73886ff0e12 0x3360258b4a8087 0x3b8403984a3039d 0x14a20a2c12f0252) (w 0xe4a0a4c4070822 0x210a0aec28b02d2 0x210a0afc0530026 0x32f44a140938126)) (q (w 0x148c42183490126 0x24e0af885b0d9a 0x2f7a0b2c1fd00ad 0xa6411e41718602) (w 0x6462268be282f3 0x64e3348959163e 0x1e720d1c00d1225 0x1041b985a30486)))) (q (q (q (w 0xc84097812906ee 0x243cf41b781a2 0xe1c3e841c78f42 0x74e36682088397) (w 0x11720f1c67d1035 0x293402b41e580e6 0x118420c41ef8202 0x1b643e587fd0ece)) (q (w 0x7be0f7877c83e3 0x1db406c832f1641 0x1dc41d286810b82 0x14c3c141f98cf6) (w 0xb946f941fd8026 0x23b452087d9067e 0x1ef4297807916f2 0x7c411a8583003a))) (q (q (w 0x148426b87750db2 0x105c4b6878283e3 0x1f6c19488090f62 0xf0c21b83a103e2) (w 0x7c60fc8ead078a 0xf140f8867d0ffd 0x37820f8c3a103f2 0xcfc29786d902da)) (q (w 0x3c4436f8adf0ede 0x63409087f10b9e 0x1e0c10a87750202 0x2adc3d881ef0efa) (w 0x1dc421a840b0f06 0xe840f8877d0cfa 0x12fc1e681c88243 0xb1469041c982ee)))))) (q (q (q (q (q (w 0x1bc4b98aed0392 0x1ec45df87db0652 0xb92055c6950156 0x31ac16e87131d76) (w 0x1f44f28ee30792 0x1ac160817f1b0e 0x23c40ff8c6a80d7 0xca403783c915da)) (q (w 0x1ac3ed89e51dc6 0x48434a80ab00ae 0xe941cb87350186 0x19f43b887690836) (w 0xe840f8877d0776 0x86c34083c30eea 0x1baa035c1f10efa 0x2ea43b9853302ee))) (q (q (w 0x19f41e240ab8c06 0x11b2090c3a10ffe 0xf14035878b12d2 0x1db2035c1f90242) (w 0x1dc402b867d140e 0xa842f783bc8243 0x19ac00e859b0916 0xeb46e98c7d0cce)) (q (w 0x1b346c9876d01a6 0x19ec3b487750cfa 0x2ae6e080aa8393 0x15a42d885330489) (w 0x2ac2cd83e907ca 0x163c4c38bd3174a 0xa840fb85cf0f12 0x31f4097801d00c2)))) (q (q (q (w 0x5fc0be80c30eea 0x48439a81c90f16 0x19ec3b483970fb6 0x34c18440ab8ee2) (w 0x1dc414b87710156 0x48618487708157 0xe1c1d6826d0431 0x1da41cb80c30242)) (q (w 0x2ac0fe878b0cf6 0x35bc26940ab8ee2 0x102420a819b0746 0x8c427180ab081e) (w 0x2e32090c6870abe 0x3640bec321107e 0x7f43b78009072e 0x8c43b681210f16))) (q (q (w 0x19cc3f041218ee2 0x10243b884150242 0x2592055c0ab081e 0x242be41218012) (w 0x66e0b582d482ff 0x2a920e4c5e31c85 0x17944bf41ef8c52 0x7e62f18baa83e3)) (q (w 0x2e020fec1590439 0x189423740e181c2 0x82619184aa83ff 0x44210ac69515d9) (w 0x17dc5da411187a6 0x8e06b80228437 0x79a06bc58f0801 0x175c02b41e7873a))))) (q (q (q (q (w 0x8c61488056843b 0x15a119c29500ad 0xa7402b41998332 0x8f614f8056846b) (w 0x15a121c5d500ad 0x172c02b42458ba6 0x98e2e7805684c3 0x15a133c2ef00ad)) (q (w 0xbac02b426d85ea 0xa4617880568517 0x15a14ac2a100ad 0x20402b42898512) (w 0x1fe03f80568103 0x15a0cfc19f00ad 0x6fc02b429785ce 0x7060e08056837f))) (q (q (w 0x15a0e2c1c500ad 0x68402b419d833a 0x7b60f680568343 0x15a0e1c1c300ad) (w 0x7cc02b41f583ea 0x7ee0fd805683e7 0x177a02bc1f700ad 0x34c2b641d183a2)) (q (w 0x1dc4055838683ef 0x2aa14cc9690157 0x8f40fd429b996a 0xa7e0788afa853b) (w 0x862150c1c50b85 0x3641d6802d050e 0x71414582da850f 0x13dc52942a586c6)))) (q (q (q (w 0x39c25a80d1065e 0xa643c584d700d6 0x1ae055829b0eda 0x722073c32314a5) (w 0x10a415482150a7a 0x82415c82bd045a 0x1cd41cb832301ce 0x1ac3be80ab0186)) (q (w 0x8f41458392856b 0x1e0c0c5836305ab 0xb9e3ba896f057a 0xcfc1b18d5d0f05) (w 0x8f2175c06b0efa 0xc441c8826514c6 0xb9e175877505ce 0x1b6417386810ed1))) (q (q (w 0xad43b7816d0eea 0xad471987bc856b 0x1ae068806b0efa 0x1ae03582990f15) (w 0x1db214cc0090ef9 0x3b9a035c06b0536 0x1554077812f15ca 0xa6e09680f90f7a)) (q (w 0xcfc1a785cd0edd 0x15543de86950d82 0xad6055806b0a5e 0xb9e14d878309aa) (w 0x1db44ed8b3b0ed1 0xb9c57283c70746 0x4bc09680ef056a 0x3c5214dc29b0f06))))))) (q (q (q (q (q (q (w 0x6943de42b5970a 0x1bc15a898106ea 0x30c39a8695058a 0xa5c2e087690156) (w 0xa6c03e807900d6 0x1bc15a41a58ede 0x1e0c34a824d058a 0x30c39a876f034a)) (q (w 0x17043b480790156 0x30e035829b00fa 0xe54058843b0121 0x1b64148816f0b12) (w 0x122c030806b0186 0x1f403c801d052a 0x195a048c7750536 0xa5c6f9876f02de))) (q (q (w 0x23b43c1833f069e 0x14bc2aa87bd11de 0x1f403c801d0122 0xa6c03587750156) (w 0xab41258192803b 0x11b2048c2cd05a2 0x1da2061c76d00d6 0x2ac03585c10c3e)) (q (w 0x2ae061801d0f16 0x2ac14b85c105ed 0x743c584b700d6 0x2ac15887828157) (w 0xe5c00e878b0186 0x30e14c80ab8e6a 0x2420c9c43d0cbd 0x1a541a48b1f00de)))) (q (q (q (w 0x30c236876c8123 0x11c451406b80d6 0x12dc74c83de808f 0x2dfc1398cec8187) (w 0xf345a38e47030a 0x131448788730cce 0x1c3426080df0eb6 0x20f4394877f0e9a)) (q (w 0x37e0808ec90582 0x6160e2826300ad 0x3d0405541a5852a 0xa72018c03103da) (w 0x39840db40ab8516 0x23840dbc0d10642 0x3644bd41ed911e 0x2fc431586c484e7))) (q (q (w 0x1b9c58c84270a62 0xa663768eab06aa 0x4d41fe83f90a61 0x1bf406c8299029e) (w 0x199c25641358632 0x3f425180d9026a 0xa9c76740f381e6 0x3e40798272826b)) (q (w 0x34c09a812901e7 0x8cc144821e826b 0x2662a98098829f 0x87e44985550f7d) (w 0xa2c1ee805d05bd 0x198a02ec2a106c2 0x182411e86d9048a 0x11ac77b4233890e))))) (q (q (q (q (w 0x2bec1b5874d0e7a 0x2b2139c07300d2 0x36e2027c0b1009e 0x2d45a78c410972) (w 0x2d63a6873900fa 0xa261c5857f0719 0x40451a85ad1489 0x4e401f42998cd6)) (q (w 0x1f4448f820a8273 0x58c428420b8abe 0x2b642fb814082c7 0x1f044578139194a) (w 0x1b442af88ab1166 0x5d209cc6d907ee 0xdbc25f866d0636 0x11f453280eb07aa))) (q (q (w 0x44430e8ad9079a 0x1f243e68ceb0d2a 0x5d61fb8a850fa2 0x2b344598ee511ad) (w 0xf346d6429b91ce 0x1b4436c81751266 0xa6c30e8139053b 0x1c6209cc6d90da2)) (q (w 0xd641a9810314ca 0x152407d88ed09f6 0x4e445487c7119e 0x1b64368829b0d2a) (w 0x5d4314829c8207 0xa6c08188af11a6 0x15da081c6d10db2 0xc6c00080d50fbe)))) (q (q (q (w 0x11141548bc88003 0x1a54532897d11da 0x12f403e81e48273 0x79634a83f50b76) (w 0x363400080b50329 0x29940ba8d210552 0x1c1c00487e70d2a 0x5543e881e5080a)) (q (w 0x1eec3e484510c76 0x71416e40b58a82 0x8d41c9810302eb 0x2a043c7828b02de) (w 0x1edc19f824708f6 0x2a45c289130ae6 0x1d243f187b9016a 0x15044f181e50f86))) (q (q (w 0x1a543dd87c9096e 0x2d622881550fa2 0x299462080011295 0x17dc19e40018d2a) (w 0x64be84510002 0xaf431e802b07e5 0x1b9c1918c2501aa 0x299438c844515f6)) (q (w 0x40c0bb81388207 0xfe476480df01fe 0x25f44768cfd0002 0x1a5422880b51252) (w 0x5543e887c90f76 0x2b3c56540019c66 0x6840fa40b5838a 0x40e1a78a5081bf)))))) (q (q (q (q (q (w 0xdbc1ab81b90281 0x1a5430e8ca515b2 0x50618f88da8273 0x3af209bc13710c1) (w 0x4ac1558d970092 0x1f40c58d49125e 0xaac15d41a1938a 0x12c09541e58192)) (q (w 0x25045af4045808a 0x964338424786ae 0x71413181fa84b3 0xac014893a8537) (w 0xa7618d8ea68053 0xb9e1a686291265 0x248449488831985 0x1a542c78aad0d7e))) (q (q (w 0x17f40c7859c85d7 0xbbe29c8f04831f 0x1352093c453024d 0x147c09384851db2) (w 0x1982093c48f0c1e 0xbc619b803d037e 0x70613181c11459 0x4400b801b0039)) (q (w 0x21ea00ec5250a3a 0x4c42042f38aa6 0x2f8217ac85900a6 0x12cc24a8c1704ba) (w 0x2a8c2c78219005a 0x36433d885f1346 0xb642a863b0d42 0xacc42385ef014d)))) (q (q (q (w 0xcac10b40a78cf6 0x388210bc97b139e 0x292c429425d8e7a 0x4403542b391ae) (w 0x1204008c01b002e 0x6e6af8010802f 0x2b0c6ec8ac50021 0x6a17bc4d702da)) (q (w 0x6e26b8ac5036a 0x6d66ec85570021 0x8f41ca81c10079 0x1bb473b41c18522) (w 0xb8217ec77905f7 0x46e14b81c30236 0x22720e1ce7f0809 0x2d8c17d4301844a))) (q (q (w 0x1de217dc2c1107a 0x4bc094827700e6 0x303213bc37306ee 0x2bec0964303873e) (w 0x32406a87190ef2 0x9dc1a1834b0b6e 0x84e275821284ef 0xc16014893d162d)) (q (w 0x356a183c329155d 0xb0441e830508ee 0x1461d680508613 0xe38680030dcd) (w 0x9de191827706e5 0x2a32005c00b1075 0x2a044dd864903a2 0x1a1c13e847b00f6))))) (q (q (q (q (w 0x48c37f8ce080f7 0x1aa2091cbb9027a 0x1c6209ec6ad045e 0x2043ba41d19736) (w 0x3c417e422f80fe 0x3dc0398eb10252 0x65a13ec129025e 0x5403541978652)) (q (w 0x214a007c019001e 0x211200ac86b18e2 0x6dc41d401992d2 0x8ec18442fd907a) (w 0xfba11dcb631326 0x1840f9430995f6 0xc7e2518a448617 0x2952192c74f1485))) (q (q (w 0xc92199c07d1b6a 0x2fbc4d04337946e 0x2bec1da81e48683 0x14ec5f880590e02) (w 0x6aa011c0690046 0x15a4234805987d2 0x4a407781248357 0x8c5c6412581a2)) (q (w 0x221c10984131446 0x3440978125113e 0x12dc34384e309d6 0x3c9c02141258abe) (w 0xf1c0118dd50372 0x14bc29f84cf171a 0x3bc2098c5d096e 0x364097807311fa)))) (q (q (q (w 0x8c10281aa8047 0x4bc03980690826 0x157c34380d109c6 0x14fc4808bda8047) (w 0x1b3c1458e6b0f7e 0x21643cf884100e6 0x319c0478145025e 0x25a445180d102fa)) (q (w 0x12dc011889b10da 0x6e2011c00f024a 0x4962f485e5163e 0x6ae1aa80210d85) (w 0x8ea102cddf1a45 0x84e71e83510c3a 0x16921a1c1bf1615 0x182c0ce8179006e))) (q (q (w 0x5e60c081e4806f 0x252a0ceccc112b1 0x181a1a3caad1de6 0x232c1d28181048a) (w 0x36410c8b21057a 0xaa40e183768697 0xd4e28489448387 0x19dc0de435b97da)) (q (w 0x421a9c35306b6 0x12c21adc4830912 0x1ae43df43658ce6 0x25bc4048841043e) (w 0x34426d8323096e 0x87e33b8365112a 0xd4c10f851506c9 0xda628a84b0843f))))))))) (q (q (q (q (q (q (q (q (w 0xdf6190855503a9 0x394c450841710a1 0x87c1a988bf0a2a 0x2a0c72f88e88703) (w 0x22fc26b88a10a2a 0x421c1c21f06a6 0x1b340ec815905e6 0xc841c081d482b3)) (q (w 0x5660ac88e9043e 0xd4c45f837d0706 0x5620ecc4f7043e 0x87c1a988bf06fa) (w 0xd2c474415989ee 0x56426b88a10a2a 0xd4c45f832103b2 0x2cfc13f4159843e))) (q (q (w 0x5ac13f41d98b0a 0x214408c8d3b03b2 0xdf4068832112de 0xd4c45f832103aa) (w 0x87c0ac88e509ee 0x23a46bf8e4c82b3 0x56426b88a10a2a 0x56610f8353117e)) (q (w 0x1b5410e826d0d25 0x6f41b4889483ab 0x3b619680ec83b3 0x766339867703b1) (w 0x8761e583d117c9 0x2d9a10fc02b0771 0x19f40bd427f8516 0x22fc5f681d9117e)))) (q (q (q (w 0x128c096417b83b2 0x63c17541d995f6 0x21420c7c58f172e 0x232a1a5c0530026) (w 0xcbc34a8681158e 0xd2c47485151142 0x23940bd815910d2 0x1ac3ee80de86a7)) (q (w 0x260c7a085bf07b2 0x30d206fc1c50542 0x6b21b4cf41038a 0x98406f41ad875e) (w 0xd74145838c81bf 0x30409f8af7023a 0x1f845728c9909ea 0x6c2c182f3090e))) (q (q (w 0x145445084d705ee 0x1b641a588e909ee 0x564434823d02f6 0x23740c740c186a6) (w 0x140c20d852f1116 0xd2c47485550f9e 0x26411988cb11aa 0x21a41a9817b0182)) (q (w 0x7147a2411d82b2 0x214209fc00f0516 0x184409f818f992e 0x1b6408e82630cc6) (w 0x1f3c0ac8869047a 0x30404c84870aaa 0x232a04cc17b06a6 0xd2c474868115d6))))) (q (q (q (q (w 0xd2c47485151142 0x5ec0ac88690132 0x160c2298cbe8133 0x30626d803b0fde) (w 0x145433f8ad9113d 0x19dc24980c10a5e 0x5ec04c86d70ce6 0x145442c40c189ee)) (q (w 0x30408ec5d10cee 0x3060bd809902b2 0x136c0688a5503a9 0x47404c817b0182) (w 0x2660ac817b0132 0xd541248d1104a1 0x47604c89a68183 0x351a09fc8bf11ca))) (q (q (w 0x15ac4658467048a 0x26446e888b026a 0x8f409ac67d1142 0x5660b3836d1e06) (w 0x5ee16d83430719 0x3c145811906c6 0x3c145817a8467 0x5246658cbe82f7)) (q (w 0x9260078361091e 0x7ec12289c91195 0x2c2c54b81bf0102 0x138c124838d02f6) (w 0x8cc0b9867d1142 0x2b6c11e836d1e06 0x3942040c00f0516 0x214404088e904fe)))) (q (q (q (w 0x4fc06888bf02b2 0x4d445f40818132 0xdb4781823310a2 0xc209ac13f047a) (w 0x2b6c0fa817300fe 0x8f414581c50536 0x1f3c0c7800f04c6 0x1fe09f8081026a)) (q (w 0xc60fa870b0061 0x1fe45f807f02cd 0x20618d832d0e31 0xd2463080fd05f5) (w 0x4fe6388868826b 0x1cc5a582ab0571 0x20fc094812f0082 0x222c25b80d10642))) (q (q (w 0x295403f8869027e 0xc8c4b8407f81a2 0x56602683f0827f 0x23a4197809912e1) (w 0xda203fc07f0696 0x44e26b822f0226 0xd7a03fc07f10d1 0x3c01e4167801e)) (q (w 0x63e007837e807b 0x22320dfc00f15ad 0x3c56d41fb801e 0x9260078360845f) (w 0x195a128c00f06cd 0x3c73542db801e 0xbee007837a85e7 0x1982196c00f1e91)))))) (q (q (q (q (q (w 0x3c1344343801e 0x456007811484d3 0x1720aec00f02b9 0x3c0e0405d801e) (w 0x53e007814e8383 0x23a2007c00f05e1 0x1f2a178c34b07c2 0x8e402780ad08c6)) (q (w 0xe4c1b18249046e 0x1b64245816f03f6 0x19f44bd88a0809f 0x1fc19080d10132) (w 0x2b452988e8815b 0x1fc19080d10132 0x2b60798a2a80ff 0x239a079c67300fd))) (q (q (w 0x476079811d12d2 0x27220fdc9c91191 0x1fa11bc8950c9e 0x28cc2bc42398cee) (w 0x14dc42043538cea 0x2641a984b086bb 0x8e403f811d01e6 0x36433a81fa81e7)) (q (w 0x1fc04c80f3113e 0x148400840f38472 0x228c07080ac823b 0xa9c46688e10cee) (w 0x19d433982c1107a 0x2b603f809912d2 0x1d5442389f71081 0x129c4fb87be81c3)))) (q (q (q (w 0x38633b80e116ae 0x217c33b89f710b1 0x1fc33a80ad01c2 0x8dc45a40ad8132) (w 0x3860ea867709b6 0x217c33b828710b1 0x19d401d80e110c2 0x26405686730962)) (q (w 0x2b652b807f01e6 0x228a070ca211145 0x272446640f3827e 0x19cc07989e901b2) (w 0x12c2079c6750cee 0x1fc0798673027e 0x1f1a03fc0ad0132 0x26645b8849082e))) (q (q (w 0x1fc4588dbb11c9 0x2b417888be815b 0x187432c40f390d2 0x87c184413f879a) (w 0x1ce45e48a7b0556 0x1720fdc5170e9a 0x80c2df820f0c66 0x235202ec261038a)) (q (w 0x1fc458805d027e 0x2b445f834b11d2 0xb72056c28b11ca 0x2d2101c28b06c6) (w 0x22c410187cf0a92 0x23540e2828b00fe 0x214405688cb1b8e 0x21a445888e501e6))))) (q (q (q (q (w 0x36ec45f40ad80fe 0x3ce03f88b10696 0x29ea107c0d109b1 0x101410787110312) (w 0x11440c4c5030a2e 0x222c46e807f1162 0x21a407988e911ca 0x1462056c0ad11ca)) (q (w 0x107c27385470ebe 0x222c6dd83cd1dca 0x2354458800911ba 0x1fc45888e91d32) (w 0xc8c0e18bc8841f 0x237444585170a06 0x2b647280ad041e 0x2b431185471251))) (q (q (w 0x1fc45888e5041e 0x23a40798868815b 0x19b448c40f391ca 0x3cc1e6861d0b62) (w 0x23944748e9911aa 0x3202079c07f1162 0x35427d896f053a 0x1cbc4be88ed1882)) (q (w 0x12f409541c38e56 0x1a5405686ac841f 0xcbc07940ad81e6 0x25f422240ad815a) (w 0x3ce2a0854311da 0x5ea10fc1c51b45 0x2b402d823d1e06 0x404428836301de)))) (q (q (q (w 0x1fc458886918ce 0x295c16a405b94ae 0x16c45f89230db2 0x21441b18151015a) (w 0x1fc4588c670202 0x714517405b90d2 0xa1e71987ce8473 0x16e03f88b100b6)) (q (w 0x14e416ac561025d 0xbc663380f501a2 0x1fc45888dd1116 0x26c5a04353917e) (w 0xa5475b828f0c72 0x1840b5848b0336 0x344047812f0f5a 0xd4c3668a310a46))) (q (q (w 0x22c44748e99015a 0x1fc458828700fe 0x7c4494409b94ae 0x1bb475880be815b) (w 0x222c068818306e6 0x1cc034832311ba 0x16c03f88b11482 0x1b4376405b8136)) (q (w 0x22cc6dd88e68137 0xec08088488337 0xa1e339805a83e3 0x344106884b05e1) (w 0x2cc4457420d907a 0x1fc0cd89b50a72 0x229400484028337 0x16c03f82870336))))))) (q (q (q (q (q (q (w 0xa3e57d8a988337 0x22cc33b8cb51125 0xbc602d807f0ce6 0xd4e02d85d10335) (w 0x211c2a48e351e69 0x137434982431dca 0x1b5c01d88490abe 0xf8441d879104da)) (q (w 0x163429081b48487 0x13746ec835b0b16 0x2cc3cb80091082 0x1b5c095808f1cde) (w 0x1fc4b7883b00fa 0x16c17880d10abe 0x2414427426d865e 0x16c1a9826d0486))) (q (q (w 0x90e0cd82f101a2 0x9b633a8009021d 0xd4e02d807f0cee 0xbc21adc67700b5) (w 0x12c2121c24306a6 0x19cc45488431b7e 0x157c02d803b00fe 0xc845218ea486a7)) (q (w 0x212c63380ff01ea 0xd4c41e80d1120a 0x213a1a9c2430336 0x1fc1a988af1cc6) (w 0x2ba41208f1686a7 0xde40b085030a2e 0x28cc2c78ab5194a 0x22a445588710172)))) (q (q (q (w 0x12c403f805b0076 0x2e62af805b0ce6 0x18747788e751575 0x174402d416184f6) (w 0x19d44c788c28483 0x2a74520435f8076 0x4fc1af43618b1e 0x16c1908b3d04ce)) (q (w 0x232205cc2410172 0x221c160867506c2 0x2e4457803b11a6 0x66c02d807f06a6) (w 0x19d408740b98486 0x296c0838b94821f 0x137c0ea41078ad2 0x2e403f835b10b2))) (q (q (w 0x16c2e8819b80b6 0x43c1f088408483 0x16c03f81d509ba 0x19dc42c410f8172) (w 0x16c120819b021e 0x66e00482f0821f 0x43e1788caf021e 0x6cc087835b1081)) (q (w 0x43e0cd805b00fe 0x43c02d81f11499 0xa1c159419b85e2 0xbc4087805b0076) (w 0x172442581068077 0x1a540cd8a4b079a 0x14e441e810f0076 0x2b04008403b85e2))))) (q (q (q (q (w 0x13746af8dd9036a 0x41c3718840820f 0x1fc5268e6f0166 0x43c525884500fa) (w 0x16c05c86d505e2 0x43c0cd8a4b1076 0x210201dc03b05e2 0x292c1b2835b14fe)) (q (w 0xbc4087820d0336 0x16a01dc03b00b6 0x1fc178803b04da 0xd546d2403b86b6) (w 0x1b9c0ac82ce80b7 0xd5438c84a315f6 0xa9c10984770476 0x16a03fc2c1107a))) (q (q (w 0x16e11d83050426 0x35423b830100fd 0x16c15d407f8192 0x16e23b807f0602) (w 0x16a03fc14719f1 0xa9c34088c9118a 0x16c34088b480b7 0xb0441e814480b7)) (q (w 0x2e6142831e8167 0x13ac083c0d10165 0x20f405c8718821f 0x17cc49240b98582) (w 0x2e2c2778d9b16c2 0xc6405c81a30356 0x8a464b82c1107a 0xc6c05480b8828b)))) (q (q (q (w 0x2e0411481450d2a 0xa9c67c80dd0576 0x22f445c80d1028b 0xd0202dc05b021e) (w 0x8406041479dc2 0x16c65d4021854e 0x22ac158889280b7 0x8c160883d00fe)) (q (w 0x79a060c05b0076 0x12bc238852f092a 0x7c01481ad065a 0x229411487c30086) (w 0x23ec50d8c97028a 0x225432788b90012 0x20f415380c1117a 0x1a1c02d84e30582))) (q (q (w 0x8b46ff401f8076 0xae401380c9182a 0xb0441e82a71312 0x163c34d84f88053) (w 0x191c302894b1702 0x254140846b08e2 0x3324160883d011e 0xa3437587210e32)) (q (w 0xf8430e8e3d054e 0xb0441e87191a26 0x38f466482a7051a 0x894732405b8c3a) (w 0x304638805a8183 0x18741468e3d0052 0xa9c08788bd1172 0x114086401f803e)))))) (q (q (q (q (q (w 0x2bec29c812b07e2 0x282415c82ab12b2 0x43637b8ddd08ee 0x4340648afb09d1) (w 0x111459682d90e92 0x377450487190e3a 0x326c140864a821b 0x11dc6078b4b0b32)) (q (w 0x43e37287410e46 0x21ac46b828b0169 0x566061853910a6 0x9c504810f08b5) (w 0x43e15c80c9056e 0x16443388d0f093d 0x215a0cdc1950dfe 0x192c33882811a1e))) (q (q (w 0x326c1d485990b2e 0x1a458b83f10096 0x66c6ee8a09021e 0xadc15c80270192) (w 0x43434e82a91a46 0x14ec35e404b88ee 0x142c0e1410f8c46 0x14e46e481590216)) (q (w 0x43434e810f0096 0x1012025c4771412 0x9c1b5845b08ea 0x9e15c80c9056e) (w 0x1a458b85991be1 0x19a434a82b7004e 0x15cc22f85330a76 0x282402586250a5a)))) (q (q (q (w 0x174453404b88ee 0x42e42d88a91086 0x11dc0258e9d1ac5 0x28240a3871c8097) (w 0x1cc0158b16821f 0xc0418c810e8057 0x51e31284770096 0x109437f873f181d)) (q (w 0x7820cdcb53032a 0xac0cd84750b32 0x14cc29d86690576 0x564087852d0ae6) (w 0x117c23b83011412 0x15cc222402b82e2 0x5c401586951266 0x12c1808ddd028e))) (q (q (w 0x1f32015c0d108ee 0x12e5808b670a7e 0x7140ac88af122e 0x219c427828b11a6) (w 0x66e08c82a4828f 0xaec0c0830b025d 0x341411a814b0357 0x66c3e68b35094e)) (q (w 0x564457804b028e 0x213c0e2828b12d2 0x7c01588d310ce 0x17414580de8057) (w 0xae275802a8097 0x14ec3a28423181d 0x36ec4d08e910a56 0x1765048477134e))))) (q (q (q (q (w 0x13ac02e8887036d 0x1a41f8402b8056 0x14cc013405d87a2 0x1a741548a8f0b92) (w 0x187452781e9021a 0x43a013c47700ba 0x7a4527802702e2 0x8a013c4770c3a)) (q (w 0x37e01d805d8cfa 0x4bc5c680f10175 0x2ee0688c6716da 0x30dc47380df115d) (w 0x219c427828b12d2 0x6dc1fb84eb004e 0x7c01584eb07ee 0x7145678c66804f))) (q (q (w 0x2404096402b8516 0x32438c810d95f6 0x504189826b01aa 0xd3c404898104fa) (w 0xac6d1885c821f 0x9c00f8845038a 0x2bfa015c027116e 0x3bc212821d0a8a)) (q (w 0x326c63e864507e2 0x187423d80791896 0x11c40f480948283 0x152c1ff874d17be) (w 0x3c457f8afb0a8a 0x344633812f01de 0x2d9c3e181410c3a 0x22f443a88b907c6)))) (q (q (q (w 0x1f0a0a0c85d0516 0x4fc4528b670272 0x504460413f90ea 0x22f442e828b027e) (w 0x21d445c81b6827f 0x9c422802b027e 0x59c0ae401f803e 0x9e0df83350676)) (q (w 0x235a00fca57003d 0x11ac4dd402b87be 0x6244b3413f8792 0x29946328b468283) (w 0x28d41158ae90932 0xf340808d5d0532 0x4a46438a44828f 0x1f442aa8ae501de))) (q (q (w 0x10e40298c970042 0xbec4294021946e 0x31425a867d04a6 0x3bc00881290a42) (w 0x2a4c78e84d30aa6 0xe40f9414b89ae 0xa2c11a8f41040e 0x214c3d78a91038a)) (q (w 0xfc4030867d11ae 0x840a583c7189e 0x3cb408e402189ae 0x2a440b787d10ae2) (w 0x14c46b87af192e 0x7f43cb403989ae 0x135c25086d10026 0x3d040468206823b)))))))) (q (q (q (q (q (q (w 0xa2c0b78113013e 0x214c3d783db038a 0x1554008811d11ae 0x3bc2688d3b1922) (w 0x11ec01c814b18ce 0x8626b802108ce 0x4d2046c10f05a5 0x23204fc1370872)) (q (w 0x12842af809f0cfa 0x8600f8021026e 0x364021814511f5 0x2362af82f50087) (w 0x10e404680431145 0x18540b340438abe 0x125c1c886b306ba 0x2e345a587b70622))) (q (q (w 0x4bc03980690252 0x3a7415e408d81b2 0x14b438c409f8602 0x27e06c809f040a) (w 0x152c2a28399181d 0x24041b58747013e 0x5bc11a808d16e2 0x4a436880130f2e)) (q (w 0x4bc039806918fa 0x2c430408d81b2 0x11ac23880588017 0x1a4039815b011a) (w 0x7c17a80d9025e 0x19bc11a81aa80b3 0x2c4463e84af0f5e 0x714145804b01b2)))) (q (q (q (w 0x16446b88531146 0x8400f80430016 0x31744b24021836e 0x6da010c0210087) (w 0x57c42d805990e2 0x8600f80211166 0x238458f805310c5 0x2362f485e50372)) (q (w 0x7c33e8a2105e9 0x43e0af885a813f 0x7c046809f0041 0x4761e384d2813f) (w 0x27c09ac27b0665 0x27e00f808d0042 0x39044dd83c71525 0x62c12e414588ce))) (q (q (w 0x3af477c89bb13ca 0x52c06480f7078e 0x2ef45d78a55025a 0xe416984a100fa) (w 0x157c25084d7028a 0x235c459807b0f5e 0x8443580e10076 0x4d404f801f011a)) (q (w 0x8600f808d0042 0xe6068832f1719 0x10e405485770171 0x1ee34a8a65146e) (w 0x2b1c26983c704e5 0xaac07785170a06 0x319c09789710cd2 0x1284068832f1792))))) (q (q (q (q (w 0x4a414f8718813f 0x27a054c29d025e 0x12c594409f89ae 0x1a8404f883d10fa) (w 0x2e613b8038813f 0x2e460c864312e5 0x27c09b832306ee 0x8d408981f2813f)) (q (w 0x24a205cc1c50516 0x18fc38f88c71572 0x8544b8873b0436 0x1f8c61289b1058a) (w 0x38634a8a650646 0x1ec07087e70215 0x27e04f88710942 0x125c0ca89270ce1))) (q (q (w 0x1cc5a582ab03ca 0x144094812f00d2 0x42e34a8a6501b2 0x12c4d2810d0101) (w 0x35406488991082 0xe404280a901b2 0x27c350807b0016 0x8434a8a65003e)) (q (w 0x20662e886c8073 0x1ec13b810b01c1 0x8404f80810072 0x98408f4039803e) (w 0x14442d88a700f7 0xe4454889300e2 0x8401d801f013e 0xe9408e89e48073)))) (q (q (q (w 0x295c01c4051896a 0x27e2f1833c8073 0xb4a010c0210072 0x6dc02d80398cfa) (w 0xe2085c4a10abe 0x42c10080c10052 0xa6250861d0abe 0x11ac2388459129d)) (q (w 0xe60f4800d0346 0x42e45181b705e9 0xc9404a8d3711bd 0x187418c8eab036e) (w 0x4bc0348b8d18fa 0x42c06c8b8d0182 0x18742af80390052 0x1cc52189908053))) (q (q (w 0x319c09780f101ee 0x165415e403981a2 0x30406880959c96 0x874097410b8c3a) (w 0x199434d85b107ce 0x18740f4808508e2 0x7c014810b0072 0x228a014c02107ee)) (q (w 0x43c459403985ea 0x25606080948217 0x11140f483e71b59 0x4bc5c6832300b6) (w 0x1a545328ca5053a 0x362c13983f08183 0xdbc56c8925043a 0x187407585f10d2a)))))) (q (q (q (w 0x4b2086c0c901b2 0x36b41e883e71696 0x32ac18d844503d2 0x324070805b021a) (w 0x329406080d901aa 0x4e434a8a6515b2 0x7c2af802907ee 0x187404a40218042)) (q (w 0x16e33e80388053 0x232010ca570041 0x7c01085e3067a 0x2560e282028043) (w 0x254060c1ed10d5 0x12dc0158cf910a6 0xec01080c30002 0x1c3474986e681ab))) (q (q (w 0x35652a80d481c3 0x5c422281611a6d 0x199415c81a30d7e 0xa457c83d50cda) (w 0x2a146e3845108fa 0x48406a818d0c3a 0x8400f855f02fe 0x7ec57d820e8053)) (q (w 0x17dc155874d0386 0x25c44b9898f0572 0x3cc19784510012 0xa7443e80d5871e) (w 0x10d99f2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,711635269162033205),(1,982955222011022847953982242820),(4,712789),(5,72543851180090399627149366),(6,68176163889199),(7,869298644212678696),(8,14631420108),(9,139103321989303),(10,1135012671428460597),(11,1085491219885859020),(12,1008906380478169141),(13,9445818456958974992544),(14,1139534415615680718),(15,16107962421),(16,131948979339317),(17,7933054781343073214504),(18,74961702814816608776273960),(19,9445872482560236576913),(20,1080932087873576980),(21,126458199507046),(22,76473450286016582312788021),(23,846777894210412596),(24,4706091021331889414403708922437672),(25,247725470450524196),(26,6510207007),(27,596757225082654595988977983528),(28,1013426472713093184),(29,983093),(30,106115557081140),(31,68009973429047694818197557),(33,8322048053),(34,4764893191),(35,9298122900026224705591),(37,8855477612801542250536),(39,72846082535910472508899473),(40,66498890040635475075694633),(41,139103321989175),(42,9335137992515239993397),(43,8560081975006121230376),(44,963828600145453109),(45,1139534409105047616),(46,9335020841743881248808),(47,60480052420646),(49,1476534279),(50,47832446869511),(51,5838807047),(53,9798992004),(55,563017030409134125),(56,8301998720050741059670),(58,58278545989687),(59,6510043167),(61,69823915254527280841924648),(63,3763572688033050697768),(64,14227628085),(65,463926292661067829),(66,67077792981023),(67,55531042119757),(69,68726255362065),(70,123703380500566),(71,434193),(72,37783064393052364340650006),(73,76473450434696401502257238),(74,1040437629076889640),(75,55531041775623),(76,69521167687115674818625566),(77,14942159947176888836102),(78,139103322161207),(79,8389484597),(80,68727664648261),(81,17614218290706688381977924330357768212),(82,8389255176),(83,77380587498729543498645557),(84,309517048790773790199542702100),(85,72846340790326953545629736),(86,2535578529856335521600737682931758),(87,1248992834102947482976666025335576338830311465),(89,58280626282516),(90,8523224524996871905320),(92,39881525667303925023389824390876241960),(93,262472607952817576270950268981),(95,1819512527936544812),(96,138551351017525),(97,16979378263),(102,212947147625596995554257289220),(106,20771479608894108053215607814713942036),(107,6913040391),(109,6778429445),(110,3691151367),(111,1139528909734715432),(112,8052369172366995886597801643147270),(113,77380144799411771899371665),(114,968327251567452168),(115,563000535318700052),(116,152464114680003253823547980636583344226320),(117,4612194985665668923458),(118,562979093499682836),(121,309517049713264126168895242284),(129,4612145421877625921567),(130,1842018981268070406),(131,58280626282549),(132,5838921759),(133,1013427572224737344),(134,38217840459823276981030815582061395988),(136,68726389661775),(138,8892344059559383654452),(139,4362584109),(141,968374534258720808),(144,8322211907),(145,247607957162475754192420134933),(146,7181353025),(147,348491185451000777630342597018013878329440),(152,3726625146245480874024),(155,8302003224200056979520),(157,4612145421877625937973),(158,68727664771117),(159,62128246087721),(160,37782842964556841098846249),(161,549464995814227976),(163,309519165886922844220196053045),(164,123160135106767),(166,58280626364471),(167,132503634845736),(169,15301697621),(170,139098824826910),(171,68726858965015),(177,1116992773750194263),(178,8560118009300698333224),(179,106115691282591),(186,1040435979876753448),(187,6308765755),(188,11073396755),(189,633901771793504323041865416744),(190,387345856200089620),(191,8322375767),(193,712723),(194,72846303851798961427906600),(195,62129320009773),(198,6912925751),(199,9445818439364641030196),(200,33854018585813373099032620),(201,633901471333153047983961800845),(202,10773348923201055662084),(203,68725986836545),(204,95118829191208),(206,824250001341005875),(207,90718635196456),(208,262473816140659328914825748500),(210,72846303851792363083071528),(215,4612194985665534664770),(219,58278545989685),(220,7181353014),(221,10847144907794660253702),(222,138552692973661),(224,77380144826417422717583400),(226,127005875298344),(227,117661972430864),(228,33853944789819433645621292),(229,86869740519454),(230,418881499287429128),(231,1783483733065171010),(232,262468980437398880948345708575),(233,1139543211977056444),(235,61028734263334),(236,1787965339640938500),(239,55531914272813),(241,139102583701558),(242,3557064723),(243,279806488881108985259024113708),(245,15053020597939398524959),(246,138546787131445),(247,56631627276335),(249,6789194543930004275240),(250,8560118009300832780328),(251,58280895062101),(252,277331515718263861816842534956),(255,37783101327077308130410554),(257,869295344537821224),(260,563009331411722260),(261,5192920848324822349292646183731230),(264,116557896908809),(266,68723839303727),(267,262471096758649564338632065044),(268,55531041947701),(271,1040432123599036456),(275,17614238570641620622588729482119626758),(279,9335137974922451017888),(280,106114751766568),(281,633901772605174573083967873064),(283,8265096163674662076469),(284,8560329682326978748456),(286,132504104607784),(287,3911124121526823665684),(290,132506789388328),(291,7382425631),(292,106115691372716),(294,4362526768),(296,105015642783903),(298,138552828133500),(299,864777995712725047),(300,65289926908642954400514098),(301,109408185655304),(303,123159530176599),(305,132506789404712),(308,5192893615759947253175826593030303),(311,454910296910757896),(312,8389255236),(314,68723839180817),(316,1135039055009341493),(319,968380035038961704),(322,262474118076930293647676858374),(324,68010084109550075327742128),(325,106115288719400),(326,56628540227631),(327,1788012069623332882),(328,106115287646248),(329,139104327958615),(330,132503030603816),(331,101717106917416),(333,72846303856306410151280680),(334,68723436593172),(336,1044962120432017448),(343,36876370028337545041420332),(344,477434892520013879),(346,302091223419552976038078513168),(351,846777896022474804),(354,8389140539),(361,76166901860644766840438814),(362,3911146644471755735058),(363,93547249988152546743819540175493942302321605721047084),(365,8892344059559316553780),(370,106115288719412),(371,68726389481519),(372,125350835830825),(373,2535563674878353806357027938058284),(374,8892375605649576943782),(375,56631359102983),(377,77380587377133459648798865),(379,77380144799407923139190943),(380,1116998273120780341),(382,864791191127244853),(383,1080980467190988853),(385,88859848086243239688208390),(387,8389304385),(388,1787967539537002514),(390,7932969247590541787283),(391,1080982120351064196),(398,309518561313274019620881670188),(402,222655534260230),(411,27179630647),(412,20771337580031890126993015319470374932),(417,869295344940531764),(419,17614360265099242532656316311209869343),(421,1139547060267655288),(437,1842008532686258180),(440,563017027993190445),(451,2072628),(452,68727060684848),(455,68723033874452),(469,138552827412532),(478,77380144848943668265959486),(496,8389058613),(497,139103255052384),(506,8389238854),(509,8322187316),(514,15053020595190753755202),(523,1013428127954034847),(536,963875881762865213),(546,262462633466165444101101944862),(566,1744948),(569,954868682507943989),(575,2271892347914856037619194541916176),(583,1139543211641413805),(593,1787965339640979460),(594,990912328974688415),(595,6510313503),(611,309519165997544756919495245870),(637,3556950021),(646,55531981676597),(653,9150598491986426708088),(666,72845418376549429549342860),(686,2039860),(688,3911146644471755718665),(691,954863184949723189),(696,68010194889106355112902815),(704,68726725271643),(733,563017031214538760),(736,1876020),(738,8322482228),(742,869299193969295412),(749,968380035038961716),(750,58337607596433072041746484),(752,6375989316),(767,6788964824610048221236),(768,13429734148748914294828),(779,309517049787010571166598676524),(780,68726255534125),(783,6788964824610383765556),(784,508963389318815791),(790,13503521126143398363182),(810,11207573545),(828,828731057691598900),(834,30239321391111),(836,2535563672762327775647406762737694),(856,1787976885251416082),(858,122105677245192745599516722),(882,1769950938648330244),(885,1751958533056086060),(886,1823994134176776196),(887,32038969482773467121418262),(888,59380406648917),(896,3252517),(902,3252519),(905,3350823),(906,1769972931565568044),(907,14646976032994075500562),(908,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(914,262469584900340221156704436228),(925,3318085),(934,14610298737421724516418),(942,3318111),(947,8892344074404938391697),(960,33853686508386851798302724),(974,2150098844208105591415719610859524),(1011,563012082942648386),(1028,4362567711),(1037,117661972742198),(1054,1491011),(1083,6510256159),(1088,450407795855368232),(1089,56631426015279),(1096,117661972824128),(1110,55531511914532),(1117,47831507435527),(1123,8389255239),(1142,8389378110),(1143,68725785419807),(1144,309518863655463425418335862844),(1148,46733606707253),(1149,46733271162933),(1157,6308683807),(1159,51682885484599),(1167,9297884160865784561694),(1168,60480052568134),(1170,2150173131189928875084353894891550),(1172,8389509214),(1175,55528894136325),(1177,8389509182),(1179,68725785501751),(1180,5704589329),(1181,30240126828564),(1189,262470492037476332793191841836),(1191,62129319952446),(1204,8389402677),(1207,32989040254996),(1208,8389361724),(1209,8389492796),(1210,35737819299878),(1212,53332153090118),(1214,8389378095),(1216,4362469407),(1218,16912310332),(1219,56631627358255),(1221,110016824881920224040419396),(1223,68727060865084),(1225,34088551882790),(1229,8389492828),(1230,90713266470932),(1233,1026926273861558336),(1237,62126769553449),(1242,8389402718),(1244,4021845109566949605384),(1246,139103254085719),(1248,60480052510807),(1255,6778749013),(1258,8412535003326976540692),(1262,3691298847),(1263,62126769496105),(1264,2751643665),(1265,117658348167263),(1270,1026920776303419446),(1272,8389140542),(1277,477901681466801135825560903729),(1280,46732935602212),(1282,696328),(1283,696361),(1288,68726255476821),(1291,1122324),(1297,6510329941),(1299,7121298997547969544253),(1301,696342),(1303,8560329682331609342039),(1305,68727060865116),(1306,47834259308599),(1307,450567),(1311,100066162040855),(1312,434184),(1317,56630687752233),(1318,335894),(1320,4612145421877625995317),(1322,335892),(1323,434217),(1326,8523260544995784310824),(1327,8389140535),(1328,8389402655),(1336,1157557610485874752),(1337,8389140528),(1338,68725315739679),(1341,8389042212),(1342,8389320789),(1344,3221561382),(1346,6912925727),(1358,3800470679780835377161),(1359,8389304402),(1360,68723839295519),(1361,8412580035474758303764),(1366,33551491928950896100589612),(1367,8389304380),(1370,62129320009766),(1372,15053034108739421585474),(1373,62129655570480),(1405,218257487446025),(1409,56631627399206),(1414,1135007166018068534),(1415,1135033556780195901),(1416,1135032458745126981),(1425,2150190453584585897409895756611588),(1427,7932964725840985636894),(1428,138553766846531),(1445,212945636025492529259076435972),(1446,222655533981702),(1453,55528558764037),(1454,8389361723),(1457,4161200147),(1462,794715),(1470,2150098843603716459575852614696964),(1472,454892702778163205),(1474,8187682863),(1477,3691388975),(1478,3173137251242355179540),(1479,55531042111529),(1485,1787975785739788319),(1487,7584178256),(1488,1220616),(1492,307042983687519092713074475052),(1494,3691323399),(1501,968378385771577503),(1502,548905),(1504,5838921745),(1505,262462330902642123870004674578),(1506,50583642480708),(1508,8389042226),(1509,68726255427661),(1511,5704589317),(1513,56631426293839),(1516,59380540940356),(1517,1783483733065318466),(1521,33854018585804027250196524),(1525,77380144655278989489987729),(1527,14942340134597927993410),(1529,5704704031),(1530,68725987065941),(1535,508966138433806377),(1536,72845455265533977341075596),(1550,60477502054422),(1553,55531511914501),(1554,563017030878896181),(1567,307042983687519092713074475045),(1571,6912958551),(1576,8389435477),(1581,5839020087),(1583,696387),(1585,8389156914),(1587,434198),(1588,5839020053),(1593,5839142943),(1594,7248584771),(1597,5839020054),(1598,163857),(1599,45634095079462),(1605,5839003679),(1611,3691421727),(1613,180241),(1617,562985691240636436),(1618,68727060881470),(1620,3691241489),(1626,8389304373),(1627,508967236401635369),(1634,224855832674359),(1636,60480052191239),(1640,262474118076966323544475885574),(1642,68725987008559),(1646,68726859505751),(1649,50583239294995),(1653,6912925715),(1658,60480052543575),(1660,3763527634444456624148),(1665,8389402641),(1667,5704687633),(1668,105561505751093),(1669,2535581007851702181243768159764486),(1678,60477300727830),(1679,382851053470777349),(1680,262472003526792244406432153644),(1682,5838725128),(1683,6510329933),(1686,4169441578507106181142),(1691,262460819745340580137078677510),(1694,17614319690375608294463698737041571844),(1695,4362461225),(1712,47833453936695),(1721,2150185501824687082370019671310342),(1722,5369266217),(1724,5838921736),(1742,12818817118),(1743,12818817089),(1745,100616454545461),(1750,56629546967087),(1751,126457663250599),(1752,46733808074805),(1756,11953940565910712549380),(1760,7315398701),(1765,279807395833728110513388732462),(1769,55531042127892),(1770,7181492294),(1771,292763115857453076),(1773,454899299512557576),(1777,62129319895091),(1780,119688268305299409180672066),(1782,1157564208629153856),(1789,9482765964655509372982),(1793,13429734148748914294845),(1799,1819516378978721847),(1800,8388993063),(1803,262463238002848709762940452868),(1820,88859848225856477404135430),(1822,7382458423),(1826,62126769496111),(1876,1819512527936528430),(1888,5838921769),(1892,6107619350),(1904,794701),(1909,335877),(1920,32038969482772916761436166),(1923,4058747614811174461495),(1926,459414994439020584),(1928,1044962112981966903),(1933,3691397151),(1935,68727060734029),(1937,696337),(1938,8389402711),(1950,77380587354569826074599492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690536 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x215206ac29d01a9 0x35441e8b290096 0x12e67c86a1021a 0x3422000c0010075) (w 0x12c467884b012a 0x2202000ccf90002 0x600082090be2 0x27c09f8bbd0281)) (q (w 0x31ec0a340018002 0x12e1e68dd50202 0x32941c78dad0889 0x12c1e68dd5053a) (w 0x378c15c404b8002 0x4542804b0646 0x606880210052 0x1e9a010c08f0f2d))) (q (q (w 0x4c4274029811e 0x105c44f404b80a6 0x25640482190f9a 0x12c06ac1b710cd) (w 0x221c46c801f11ce 0x60405c410d8002 0x29ec44f884f0f56 0x234c65a83e1011e)) (q (w 0x232403d889e8173 0x213c3e68095082e 0x219c191813b1012 0x221c00f810d0172) (w 0x1ee52b800111a6 0x2d42a482030f99 0x33e4427828b038a 0x6da04ac0d111a6)))) (q (q (q (w 0x254433888711b2 0x256000807b115e 0x151c25e83f50e99 0x38438c80f312fa) (w 0xa74076812b01ea 0x239c1f0807d1176 0xdb444388d90526 0x3843bb40b981a2)) (q (w 0x684214860101ea 0x39c6eb82090256 0x3441f0807d1176 0x239c04a80b910ce) (w 0x221c03d88af0526 0x9e203dc00111b2 0x105c17f40958096 0x55a05cc04b11ce))) (q (q (w 0xcbc633879d0c52 0x386097806900e6 0x25442780b90f9a 0x239c46c8887071e) (w 0x22bc06a80d10096 0x446c8887003e 0x36b4499401f80f6 0xfd41c78aad1296)) (q (w 0xa741e68111188e 0x239c05cc0d1012b 0x2364443801f0526 0x2302000c07b0002) (w 0x39200fc67d020e 0x5343d1407b88f2 0x285c0b240d58f32 0x60404780d5052a))))) (q (q (q (q (w 0x216a06ac2631276 0x1ee03c885d00f6 0xec45b80231151 0x2254011889281cb) (w 0x8c3d040e78076 0x123a076c03b0f46 0x22d40b3823709ee 0x1f0c6f6867b17d6)) (q (w 0x41b680b31182 0x43618880e701b2 0x3b408682f901a9 0x39c06c88fb011e) (w 0x1a1c64b801f01ca 0x214a00fc03b0002 0x7c422884301be 0x9417b87d0803f))) (q (q (w 0xec34386d900aa 0x19f400a40d58c76 0x37e04e88b2802b 0x7c64b80d50029) (w 0x23e443040158002 0x3b646b889900aa 0x15c26a806104b5 0xdc07781a7119a)) (q (w 0xcfc0b382cd1326 0x155418881810722 0x1f4448f88fb1402 0x1b6411e80550072) (w 0x98c153855f06da 0x12cc2868f3c806f 0x15e01c89a310be 0x53c14a84a50f1d)))) (q (q (q (w 0xbb40fa801d0022 0x15c4ba8c7d034e 0xa9c36681d30cf6 0xc4464b803704c6) (w 0x4649d818112de 0x1ebc0d3829503e9 0x228c4358d0712ea 0xa9c49d81810022)) (q (w 0x34464b803704c6 0x54076803705f2 0x43438c9701be 0xbf2008c01f0076) (w 0x135c29180210ece 0x13dc33d89d4802b 0x5442080d9014e 0x4442188531bf6))) (q (q (w 0x431d801f0abe 0x7e33e88d68023 0x8f414580310155 0x692018c1c504c6) (w 0x1040308b4b02f2 0x34463380db025e 0x1ec3cc868110be 0xfba01bc0310582)) (q (w 0xda066c12d019a 0x6744ce4037836e 0x4a403080ef030a 0xa5406881c5025e) (w 0x217403d853f0f32 0x7c01b81b70062 0xdc6d18854806f 0x400f8031038a)))))) (q (q (q (q (q (w 0x5f442e401f8022 0x39c011803101b2 0x400f808101ca 0x290200fc03b0022) (w 0x6dc42d80ab00c2 0x714000826310e2 0x7e008801f0056 0x4c068817d10c1)) (q (w 0x7b201bc87d11ae 0xdc01881370cfa 0xc4402b407b8002 0xe44d180d91b62) (w 0xc4366867b1b46 0x1ec0608001038a 0x7c01b80010062 0x368c08540578022))) (q (q (w 0x7c01b81c500ae 0x17445c40118022 0x4445588e1011a 0x8e442940118076) (w 0x7e25b802b00fe 0x1eba01bcf0d10a5 0x8f4145804f011e 0x230401b80c100af)) (q (w 0xac13180c3003e 0x295c0088001096e 0x7e27d87808023 0x6401bc3e10021) (w 0x2eec3e140198022 0x2174528834f067e 0x22dc45281c50062 0x400c896910ea)))) (q (q (q (w 0x38440ee405d8022 0x17203dc695170a 0xfc42d405d94ae 0xfe000863b0076) (w 0x1b6417b85670021 0x1fe3db80011076 0x1fe03f836d05f9 0x159a055c16f0041)) (q (w 0x6e36c80ab0036 0x1fc00d81031075 0x20f401b81b91086 0x6e02e80110002) (w 0xa2c018804f0051 0x4dc2394031847a 0x44000803f0062 0xb8a018c01b00ba))) (q (q (w 0xae438c82ab051e 0xc2438c4037871e 0xa843e283c700de 0x32425a8681074a) (w 0xcfc1a28037018a 0x98c0e287bb14a2 0x1a5404c841709ae 0x202410a82c10abe)) (q (w 0xde191897109ee 0x6e401b8081036d 0x1141f740378582 0xaac2cc8afb1ae6) (w 0xae415e87190392 0x30942148215071e 0x11619189710d2a 0x6e4018803700b1))))) (q (q (q (q (w 0x44000801b0582 0x7a00dca5700ba 0x23b200fc0fb0a92 0xa7422289330322) (w 0x13dc0714031871e 0x14bc197802112e2 0x1b64068803112fa 0xf84425883b0f6e)) (q (w 0x18ec41e801f0032 0x6600d80110002 0x1f0c3e385390169 0x29741318a2e8043) (w 0xde160886110ba 0xa2c66a8175116d 0x337445c405986c6 0x344018405d8bca))) (q (q (w 0x18ec010805900ff 0x17401b828b0582 0x31cc1ce801e8043 0x7c0108010803f) (w 0x64000863b0036 0x7d40c08a7a8043 0x13c0148263038a 0x34f2014c23d0516)) (q (w 0x7e423f8061125e 0x60428b8295030a 0x25c44b987990556 0xcbc0478bc914f6) (w 0xa7407988550c76 0x151c1c782c11a12 0x157c160803112fa 0x7c01488611a12)))) (q (q (q (w 0x6401080d10c76 0x66000801b0022 0x1f403d801f00fd 0x4400c809f07c2) (w 0x66000863b0036 0x6e1b68d09036d 0x6c41e821f10f9 0x7c5de801a803f)) (q (w 0x9a2008c0110032 0x128c5c088b5048a 0x2fac38c833f059a 0xc441958319004e) (w 0x34404782b90f46 0x2174160883d054e 0x408388c11bda 0x44153828d0b4e))) (q (q (w 0x6408387c28033 0x5a45138b8c8033 0x214c3d7828b06c6 0x8f463e867d111e) (w 0xbcc3d0401b81a2 0x19f43e8401f8516 0x1b3c00f401b8036 0x22cc3e0881b18fa)) (q (w 0x400d802301a2 0x2ea45ec401b8076 0x163c4908bd307ca 0x1c045f78bda803f) (w 0x79400f81950e0a 0xcac18c8b4b155a 0x4bc5c6806900e6 0x3446338ee116da))))))) (q (q (q (q (q (q (w 0x431d801b10aa 0x8ca00dc0190022 0x1f0c42e8845047a 0x6c46088a51bda) (w 0x319a00cc0010032 0x6e435f85b30592 0x642f485e50bce 0x9240bd40198022)) (q (w 0x6c41e85608037 0x4a409780ef01e2 0x325c0dc80d10a7e 0x13dc24786cf047a) (w 0xb5200fc001094e 0x14fc63380f101a2 0x325c0dc801f111e 0x2ec1958346803f))) (q (q (w 0x1dc64b81b916da 0x215429f8d27006a 0x6a00fc011003e 0x319c0b980ef024e) (w 0xa2c117823d02a2 0xb846d784d28043 0x3bc00d848f0292 0x138c07380d90252)) (q (w 0x211411e828b0042 0x23044528ded10ba 0x1a1c00c8c97003e 0xec00885a70002) (w 0xe4413483948033 0x23ec4668311048a 0x1f4448f88a30106 0x169c64b805501aa)))) (q (q (q (w 0x6e11e8a710abe 0x13dc00e843f042d 0x5401c80d9014e 0x45388013107a) (w 0x7602b8852802b 0x234000801b002a 0x5600c803f0022 0x54435802d00b5)) (q (w 0x5600880010032 0xd64499401992d2 0xe3c054401b8c52 0x1f0c068801f8036) (w 0x229443a884504fe 0x441f081b90032 0x121c00b4019802a 0x13942c085ef077a))) (q (q (w 0x23b43ae86270a9a 0x1a54222871d1266 0x2f2200bc1b90abe 0x18a449988830cda) (w 0xe3c14e86d9002e 0x7c1cd8302802f 0x4bc38c80690e1a 0xa741c780170036)) (q (w 0x3441f081b9047a 0x5400880010032 0x1ee420b8472802f 0x21741f0883b10b6) (w 0x218c1c780e112d2 0x4400b80d110aa 0x4940db4015802a 0x36e200bc043002a))))) (q (q (q (q (w 0x1bb457d83d101ae 0x6638e87190e76 0xe6c002870d1c71 0xe3c02287190392) (w 0x10a41738ca3053a 0x344191897112e6 0x4400a8125002e 0x4ba00ac0010c76)) (q (w 0x25e43358017953a 0x230200dc3cd031a 0x74435401f937a 0x7600f80390cfa) (w 0x375400480950036 0x89a00dc18d079a 0x14e417789c10c4e 0x311c1e68dd519d6))) (q (q (w 0x7c05c801c803f 0xf346ea80090036 0x78c429401b831a 0x37540db801a803b) (w 0xe3c69b401b879a 0x33d42da829d0496 0xe7c62d812118d2 0xf346ea801b000a)) (q (w 0x29540088001002a 0x348416b400181a2 0x8541a284290d2a 0x16478897312e2) (w 0x4645a80131199 0x560948041025d 0x74200dc10b1149 0x23445c401f9a7e)))) (q (q (q (w 0x6c004805a8043 0x3d404d402387c6 0x56094812f002a 0x96452802510b5) (w 0x2f62013c6d905ed 0x1702014c0a10bf6 0x4236402d8002 0xd6192871c8063)) (q (w 0xe1a01bc12500e9 0x3dc780403b8002 0x106000855c807f 0x15142d783f501d1) (w 0x91c4ee8ca90a96 0x10e160883d11de 0x20f407585f90069 0xd61aa83510582))) (q (q (w 0x1ad2022c13710b5 0x23b434484ed064a 0x48c16482c71266 0x28dc52a812d01f2) (w 0x1a542dd82c1107a 0x35d202ac00100fa 0x4f40fc84210142 0x72202bc6951336)) (q (w 0xac202cc5171b82 0x380c356405d824a 0x417240698d52 0x1ee00082be80ef) (w 0xf203fc0010b89 0x4017403d8002 0x206000818e805f 0xfea041c0010e2d)))))) (q (q (q (q (q (w 0x42e6408d8002 0x2560008bc2811f 0x17fa04cc0010bb9 0x430f409b8002) (w 0x28600082da813f 0x19e2053c0010685 0x41d540a98002 0x2d600085da8157)) (q (w 0xa4205cc0010229 0x40e540bb8002 0x30e000819e8183 0x662064c001052d) (w 0x409840d18002 0x36600081c081ab 0x3a06dc0010235 0x4091400f8002))) (q (q (w 0xc5c19381908003 0x37e47888ed1266 0x19bc15680010671 0x1d2000c2cb05a2) (w 0x20f401b40e1907a 0x6c41738000806f 0x113434a83710bca 0x3961a48933126e)) (q (w 0x39e49985e50d11 0x1ee2074c0bb0171 0x1e1a076c7d100a6 0x3c60d4862d198a) (w 0x76c5c582230001 0x29449980f103ba 0x649985e500fa 0x2b2078ca4b1161)))) (q (q (q (w 0x2b628884ff124a 0x1e413a80a51295 0xfe4288805681e7 0x101427f806880af) (w 0x31fc25740698ef6 0x3294664803481f3 0x17e02f8a9e806b 0x1dac37281051a3d)) (q (w 0x111c492854d0ec2 0x1994333869b0b62 0x1afc5b1894f01fa 0x40e30e82471a3a) (w 0x32da082c9fb0711 0x13c2083c46b0c46 0x151428084950266 0x9ec4c0410d8d36))) (q (q (w 0x44602088e4821f 0x44e1cd839f0b69 0x20e003808318c5 0x3c04141806d025d) (w 0x1bac07e84a30e42 0x89418a86ef0e32 0x9341b98b8b024a 0x7640e7406d8692)) (q (w 0x31c0598ee1019e 0x65c45140b38166 0x456018886d0076 0xb040dc803f1011) (w 0x1f40968d3f14aa 0x46e55c82ae807f 0x45408ec0311129 0x47e0188858822b))))) (q (q (q (q (w 0x2f2c3444115822a 0x7dc42341239422 0xb4092883d00ba 0x211441e806c80bb) (w 0x385a093c11500ba 0x49c098cbcf175a 0x21141a48b63107a 0x49e08a812500ba)) (q (w 0x1bb414283b701f1 0x22d40698e0f062a 0x3f4016834906e6 0xd247228d2d022e) (w 0xd245b1883d13be 0x21141a48103108a 0x454092812700ba 0xac442e405d907a))) (q (q (w 0x20f402e883b10c6 0x21dc060405d822a 0x27c3e240f997ea 0xb407c853f0182) (w 0x15ac29d823e81f3 0x1ec0de80c50aca 0xdcc068803b0622 0x46416f833f04a2)) (q (w 0x128417480c901f2 0x17408a82c10372 0xf9406a40f9805a 0x69c0e288b71606) (w 0x4a409780ef05c2 0x21d445a80c901a6 0x45c00f40fd805a 0x21c5c7401f869e)))) (q (q (q (w 0x2e6c2a585450e9a 0x3e450380fc8207 0x17a07cc11500ba 0x21ac0438aaf063a) (w 0x2184110803b0ad6 0xb7c0d38a5d04a2 0x14cc3dc8b2705c2 0x3242848a230a7e)) (q (w 0x217c42a885d05d2 0x174160811501f2 0x7dc452405d805a 0x45402e88a71156) (w 0x3440f9405d805a 0x210202fc0bb0462 0xc3403540f98166 0x36c05d80d10186))) (q (q (w 0x1efc05a80f880d7 0xc444d886d14c2 0x30e08e805d011a 0xb0441e81530561) (w 0x1f42068c02d0186 0x129c01687c5013e 0xec05d84a1037a 0x2ec04f884681b7)) (q (w 0x2d4429802d016a 0x30c06880db0076 0x2a4460409f80ba 0x2ec04f88b50076) (w 0x27e01680c300ba 0x1c72054c02d05d1 0x19bc37685990066 0x12cc1988c230d52)))))))) (q (q (q (q (q (q (q (w 0x2a7c5ae868519c6 0x1a540698aaf0a2a 0x22d445c88751182 0x27c01d802d0152) (w 0x2e6c6f440338186 0x1dc03e809b014a 0x22d445c88751182 0x2d43e1803b005a)) (q (w 0x27c0548033108a 0x2ca019c05d0186 0xcc45288ab10e2 0xc440b480988137) (w 0x26d44b887a113c6 0xba4457823d1a06 0x21c43f3802d0a1e 0x95401688ab114e))) (q (q (w 0x229404d88430062 0xce01d803300ba 0x21aa02ec03b11cd 0x20f405740998cfa) (w 0x95204dc24f0582 0xc401984b70076 0x1f9a04fc0331e4a 0x3d452640a990c6)) (q (w 0xcc018825e815f 0x5dc00f4033813e 0xb401d88cc803f 0x1f14013885e813f) (w 0x157c250804300ea 0x232446288790066 0x1b2021c02d013e 0x225c04f887901ca)))) (q (q (q (w 0x2ce01688a70086 0x2ec05c8bf30f89 0x225c059885f140e 0xcc45388c90086) (w 0x297c04f4043805a 0x2b409e871e8167 0x15c1aa835100d2 0x36403e80a50002)) (q (w 0x225c5f987c502da 0x2cc42f86d90062 0xcc2af80431186 0x1a5446488c510f2) (w 0x225a000c02d013e 0xc1c01680438062 0x10a034c09f00af 0x1e940168079140a))) (q (q (w 0x1a442f80a102de 0xcc00088471192 0x1644b94001805a 0x27c162832912e2) (w 0x16604f8329042a 0x1f1405c8ec10175 0x16442f80010212 0x1a601688c90066)) (q (w 0x1f143d280791a49 0x1dc05080b902de 0x16442f8069108e 0xb400080331192) (w 0x166014894a8003 0x2e14226854501be 0xd3c4c0893311da 0x434a806f058a))))) (q (q (q (q (w 0x8416080e080d3 0x297c03cc0330abe 0x7e081801e813f 0xc44518b1101a9) (w 0x2b60168001111e 0x2104059c9ed01a9 0x2b601d80ac8187 0x346447803f10a5)) (q (w 0x2ef400f803f1081 0x27c0dc80d10cfa 0x33200fc0ad0002 0x2f3c03e8a550196) (w 0xb444782d31622 0x2b400f855f0076 0x1c6200fc09f0066 0x2a840348b850106))) (q (q (w 0x434a806f1302 0x145c28180f2807f 0x25c410a82c5056a 0x1a8441e8b0d14e6) (w 0x1a6000869500de 0x1efc08c8d9f05bd 0xfc03480c90062 0xd34138894a80d3)) (q (w 0x7c18380688107 0x185a034c09f0372 0x2c344b88215058a 0x1a8441e807d014a) (w 0x3bc27b8050815b 0xca409680c512e2 0x1efc26b807d14aa 0x6408d40518066)))) (q (q (q (w 0x3bac063897112e6 0x1f452a80a50652 0x1c7c028841710da 0xcc05682c51a7e) (w 0xfc000869500de 0x27c03483070372 0x33143bd4019803e 0x273c55185131316)) (q (w 0xeb4160883d01a6 0x2f1461f401f805a 0x82c27b86f1115a 0x2e3c1378467010e) (w 0x7c02980e900fa 0x2341d68bf301da 0x20f400c803314e2 0x2f8a00fc0010582))) (q (q (w 0x19b4156861900b2 0x17942a585450496 0x91c47789dd1e36 0x1a5400082c1107a) (w 0x16601887be80a3 0x157c073835105d5 0xa4160883d0066 0x1a62c786190d2a)) (q (w 0x27e160883d066d 0x1a438e850316b9 0x7bc30c8863013e 0x3a442c80450b1e) (w 0x216202cc03300b2 0x24944944045808a 0x145c28180e70136 0xb0441e80330abe)))))) (q (q (q (q (q (w 0x50a034c0510002 0x27c063871d16fa 0xb0441e8eeb14aa 0x1a409e8b5d00fa) (w 0x1f4052869500d3 0x400c805100b2 0x9c3e44059803e 0xcc02c889b10c6)) (q (w 0x9e00f80510032 0x7c0138c510001 0x8445d0807a803f 0x2104035804f001e) (w 0x47c05d823d0062 0x7ac6ce40278066 0x3bc045836b011e 0x1e7c77580c701ee))) (q (q (w 0x5bc3df8a55025a 0xc442080a1016a 0x9c5de807d023e 0x6e400c8033011a) (w 0x21aa013c001003e 0xec42940518076 0x13c79187ae80b3 0x2ec11e80590026)) (q (w 0x140423f406b80a2 0x9bc0438939139e 0x317c1d6807d171e 0x64019855f00d6) (w 0x9c000801f0372 0x66013800118a2 0x4c400c887100d9 0x22cc049889316c6)))) (q (q (q (w 0x6445588710066 0xdca00fc3490582 0x7c42d83490862 0x1a200fc01910b6) (w 0x1a54012807d014a 0x157c00f836d0036 0x6445586870066 0x7e01d88b28037)) (q (w 0x99414d40258032 0x3bc096837500c2 0x71416e833f05c2 0x140c4b840278192) (w 0x22a401482eb0862 0xb144558871004e 0xa634a885b00de 0x12406689b912e5))) (q (q (w 0x33c0638329169a 0x34fc52a812d0e3a 0xb14037802900fa 0x216c0128695007e) (w 0x210c45588710002 0x1c200dc0190036 0xcc00c801b0062 0x20a012c05d0037)) (q (w 0x48c50883ad1796 0x1f3420b82c5113e 0x297c037803f109e 0xcc2af80250d2a) (w 0x6c46c8887115e 0x314444f40258002 0x12c47380010062 0xc444f40298066))))) (q (q (q (q (w 0x940148866807f 0x104458401b8036 0x44200cc0190036 0x7200cc0190036) (w 0x6e25b87b714ea 0x75c04885af1ac1 0x6c012cc1d0692 0x6e00c8a3f0002)) (q (w 0x1f42014c2571075 0xa4645801b02aa 0x98c788401b8032 0xb446b085af0056) (w 0x7408083491a3a 0x404012401d896e 0x18a012c0010032 0xad400a8b4d01fe))) (q (q (w 0x27c45398345017e 0x6434a806f107a 0xa6012884b0002 0x1260648019003a) (w 0xb3c30c8f070509 0xd44337866b0d76 0x358451a84c506aa 0x12e00c81010002)) (q (w 0x2242fd85170859 0xa540b580b10e9a 0xf9c3cc80030916 0x63464d807307ca) (w 0x184032804b118e 0x2640808ec91af2 0x124448883b10c6 0x400c84b70066)))) (q (q (q (w 0x32405d801b107a 0x2d3400a82828007 0x77c38a871d0e46 0x641b98377068a) (w 0x3c0400b40158002 0x35c2c782c1002a 0xac0008019130e 0x5fc090801d004e)) (q (w 0x44a00bc019096e 0xca44c280151a6e 0x1a842c782e701ae 0xb1434a806f004a) (w 0x21f400240158002 0x9c00a8b0f119e 0x1a5403786a10052 0x1600b80010032))) (q (q (w 0x12dc2af80230155 0x3ec64d81c6802b 0x3a411e87bf009e 0xc402388591036) (w 0xc00280150d42 0x6425b80330012 0x1653e88a08007 0x64001807f0062)) (q (w 0x3aa405786ec8007 0x4840bf8eeb0e4a 0x5e00c8d3f00ce 0x1c94003809518c5) (w 0xca44f88eeb130a 0x9469f80670d42 0xc00b869500de 0xca003c0190002))))))) (q (q (q (q (q (q (w 0x560038019002a 0x1efa00bc0770171 0x206c03e80171a4a 0x1a840188891008e) (w 0xcc0048007002a 0x1e0018019096e 0x5600381630031 0xcc04e8a5f11d1)) (q (w 0x640038851096e 0x6448788508037 0x18bc0c9401d800e 0xa8c071851b0a6a) (w 0x14bc5e087ad0916 0x3c446a834b003a 0x21a400a816d0db2 0xc42880330036))) (q (q (w 0xb40038019096e 0x18c40c98c00803b 0x122c1518beb007a 0x8e016816d0db2) (w 0xcfc0118c9b0f59 0x12dc07888d5003a 0x6442881010006 0x6c43480150696)) (q (w 0x23a40028033000e 0xcc00d88690696 0x1f3a002c0070032 0x1eb200ac8691916) (w 0x1b64040816f13c2 0xcc3e780fb002a 0x1400380030032 0x1c640c186b0802b)))) (q (q (q (w 0x1bc4f8834d068a 0x401d88e90d2a 0x222c46e80030032 0xcc00a801710d2) (w 0x60208005000e 0x400c8009007d 0x231403a88468003 0x30a001c02d107a)) (q (w 0xc03c88530cfa 0x26ac001c02d107a 0x4aa002c3490002 0x1a6c33880b7017a) (w 0x2ffc5918dcb093a 0x2102003c0010b1e 0x1c6688031012e 0x376c4d5800d068a))) (q (q (w 0x2d6c03e81071502 0x9ec00281b9108e 0x4019855f0006 0x352001c02d107a) (w 0x1f9c4234005875a 0xb441e80010372 0x228a001c003006e 0xec466888f000a)) (q (w 0x2eea002c02d0062 0xdd4060833f0caa 0x4002827b021e 0x1f9c02b40058006) (w 0xb040dc80011652 0xb400180050d42 0x25ca002c01f0007 0x142f8836d0862))))) (q (q (q (q (w 0xb400188a70002 0x4402988468007 0xb42af88cd10be 0x188404f871c800b) (w 0x1400081870b1e 0x8471e80330006 0x430e80330abe 0x1784051400780b2)) (q (w 0x19ac2cd85f503ce 0x34c28085131ba6 0x268c5f9800d939e 0xc0028001008a) (w 0xcc2af8021107a 0x2c4401c4011805a 0x15146e5859b0062 0x1894311866d055a))) (q (q (w 0x20f41238f1b1216 0xcc02980050002 0x2c440064015805a 0x14c00a80310072) (w 0x84003883d0022 0x157c00180050002 0x214a003c02d0066 0x20f400380b300b6)) (q (w 0xb40198003000a 0x29c017805e800f 0xb841878051001e 0x3606480010c76) (w 0x235a007cab50001 0x714007800b0026 0x1c160800d034e 0x42c00280010c76)))) (q (q (q (w 0xe2002c0030066 0xcc0028031140e 0x218c0d740058006 0xb4000861d10be) (w 0x18744628034800f 0x14423802d0002 0xb0c12c400b805a 0xc44132884b0512)) (q (w 0x263c0078abb01d6 0x2ec00585f10b1e 0x1874652833f000e 0x434a80030066) (w 0x217a003c005107a 0x20f400080030152 0x732005c02d000a 0x266c0dd812f009a))) (q (q (w 0x1d34263871315f6 0x152c0f58b63055a 0x277448580850a8a 0x3c7c34a83571e36) (w 0x414685400d8002 0x2abc4cd80dd0622 0x1f140b6851501a6 0x231405d8001001a)) (q (w 0x1a5401888970066 0x20f4423802d000a 0x1e016800b000e 0x20f400387e70001) (w 0xc444d400b800a 0x266c28a800b001b 0x1400380010be2 0x23142af8054800f)))))) (q (q (q (w 0xb401980050002 0x1e0168007108e 0x1441e80030151 0x20f43f3400b8002) (w 0x3e0038001000a 0x5b42b881531135 0x2e7c12384670f92 0x2c00785e51096)) (q (w 0xcc0038a3309ee 0x1e0168001000a 0x28ac4cd81ff02ad 0x225c28a810d16ba) (w 0x1f1400088790062 0xc42f802d016a 0xe0168005000e 0xc2f88c750fcd))) (q (q (w 0xb040dc8001000a 0x21c43f34003800e 0x400188a71156 0x232001c02d000a) (w 0x10a002c0030012 0x1e01680030012 0x1c3508b290fcd 0x340168001000a)) (q (w 0x30012 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h28 h36 h44 h52 h58 h59 h63 h64 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4017,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),(R u37 Z1882 37),Z2776⟩,⟨⟨Z179,Z4091,Z179,Z179⟩,Z1203,Z2045,(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u12 Z522 12),(R u21 Z1449 21),(R u14 Z2336 14),Z3491⟩,⟨Z883,Z1641,Z2481,Z3821⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4035,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R u37 Z1908 37),Z2813⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,Z1227,Z2117,Z3158⟩,⟨(R Z562 u76 76),(R u14 Z1512 14),Z2366,Z3545⟩,⟨Z925,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4054,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1130 21),(R u37 Z1959 37),Z2869⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z666 u69 69) u78 78),Z1554,(R u63 Z2394 63),Z3644⟩,⟨Z969,(R Z1760 u100 100),(R Z2643 u113 113),Z3971⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,(R u85 Z1171 85),(R u101 Z1998 101),Z2910⟩,⟨⟨Z479,Z4158,Z479,Z479⟩,(R (R Z1391 u89 89) u123 123),(R (R Z2273 u76 76) u100 100),Z3317⟩,⟨Z772,Z1584,Z2437,Z3752⟩,⟨Z1017,(R Z1815 u100 100),Z2700,Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4021,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1052 21),(R u101 Z1890 101),Z2791⟩,⟨⟨Z247,Z4096,Z247,Z247⟩,Z1215,Z2052,(R u122 Z3089 122)⟩,⟨Z531,(R u21 Z1462 21),(R u14 Z2342 14),Z3498⟩,⟨Z897,Z1650,Z2485,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4040,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R u63 Z2824 63)⟩,⟨⟨Z401,Z4126,Z401,Z401⟩,(R u57 Z1242 57),Z2135,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u14 Z1516 14),(R Z2377 u78 78),Z3559⟩,⟨Z941,(R u36 Z1724 36),Z2606,Z3913⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1141 21),(R u37 Z1970 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 Z462 12),Z4144,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1358,Z2205,Z3302⟩,⟨(R u14 Z689 14),(R u63 Z1560 63),(R u63 Z2401 63),Z3661⟩,⟨Z980,(R u36 Z1770 36),Z2675,Z3975⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4076,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1189,(R u36 Z2016 36),(R u57 Z2925 57)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4165,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1424,(R u37 Z2281 37),Z3322⟩,⟨Z811,Z1596,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3756⟩,⟨Z1023,(R u36 Z1831 36),(R u37 (R u21 Z2720 21) 37),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),(R u101 Z1895 101),Z2795⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4100,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1219,(R Z2060 u100 100),(R u122 Z3094 122)⟩,⟨Z551,Z1500,Z2346,Z3505⟩,⟨Z903,Z1656,Z2511,Z3899⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R u101 Z1933 101),Z2839⟩,⟨⟨Z405,Z4130,Z405,Z405⟩,Z1256,(R (R Z2142 u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z618,(R u14 Z1520 14),Z2383,Z3611⟩,⟨Z945,(R u36 Z1728 36),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3962⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1154 u151 151),(R Z1983 u167 167),Z2897⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4149,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2219 u105 105) u123 123),Z3306⟩,⟨Z724,(R u63 Z1566 63),Z2412,Z3668⟩,⟨Z989,(R u36 Z1775 36),Z2682,Z3979⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4083,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1194,(R u36 Z2023 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u12 Z513 12),Z1431,(R Z2299 u173 173),Z3328⟩,⟨(R (R Z824 u76 76) u78 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2469,Z3774⟩,⟨Z1035,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2764,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),Z2804⟩,⟨⟨Z335,Z4117,Z335,Z335⟩,Z1223,(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨Z557,(R u14 Z1506 14),Z2350,Z3521⟩,⟨Z920,(R u37 (R u1 Z1666 1) 37),Z2560,Z3903⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R u101 Z1938 101),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z415 1),Z4135,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2181,(R u63 Z3227 63)⟩,⟨Z657,Z1539,(R u63 Z2388 63),Z3635⟩,⟨Z957,Z1737,Z2630,Z3966⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4068,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),(R u101 Z1988 101),Z2906⟩,⟨⟨(R u12 Z475 12),Z4154,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1384,Z2252,Z3310⟩,⟨Z751,(R u63 Z1573 63),Z2421,Z3697⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1808,(R Z2694 u100 100),Z3986⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4087,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1199,(R u36 Z2029 36),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u12 Z518 12),(R Z1443 u76 76),Z2330,Z3427⟩,⟨(R u21 (R u1 Z847 1) 21),Z1634,Z2475,Z3816⟩,⟨Z1039,(R u37 Z1875 37),Z2768,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4018,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1048 21),(R u37 Z1885 37),Z2777⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4092,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1205,Z2046,(R u122 (R u121 Z2981 121) 122)⟩,⟨Z525,(R u21 Z1452 21),(R u14 Z2339 14),Z3493⟩,⟨Z894,Z1643,Z2482,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4036,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),(R u37 Z1910 37),(R u63 Z2814 63)⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z4122,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,Z1228,Z2122,Z3166⟩,⟨(R u12 Z567 12),Z1513,Z2367,Z3546⟩,⟨Z931,(R u101 (R u65 Z1698 65) 101),(R u122 Z2582 122),Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4055,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1131 21),(R u37 Z1960 37),Z2875⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4141,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1352,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z668 u69 69) u78 78),Z1556,Z2395,Z3645⟩,⟨Z970,(R Z1761 u100 100),(R (R Z2644 u113 113) u123 123),Z3972⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4073,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1180,(R u101 Z2000 101),Z2911⟩,⟨⟨Z495,Z4159,Z495,Z495⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2275 u76 76) u100 100),Z3318⟩,⟨Z773,Z1585,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3753⟩,⟨Z1019,(R u36 Z1819 36),(R u37 (R u21 Z2710 21) 37),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1057 21),(R u101 Z1891 101),Z2792⟩,⟨⟨(R u14 Z262 14),Z4097,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1216,Z2057,(R u122 Z3090 122)⟩,⟨Z532,(R u85 Z1481 85),Z2343,Z3500⟩,⟨Z898,Z1653,Z2486,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4041,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1082 21),(R u37 Z1915 37),(R u63 Z2826 63)⟩,⟨⟨Z402,Z4127,Z402,Z402⟩,(R u57 Z1245 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u14 Z1517 14),(R Z2379 u78 78),Z3560⟩,⟨Z942,(R u36 Z1725 36),Z2607,Z3914⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4059,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 Z463 12),Z4145,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2214,Z3303⟩,⟨(R u14 Z690 14),Z1561,(R u63 Z2402 63),Z3663⟩,⟨Z982,(R u36 Z1771 36),Z2677,Z3976⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4077,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1191,(R u36 Z2017 36),(R u57 Z2926 57)⟩,⟨(R (R Z508 u76 76) u78 78),Z1425,(R u37 Z2284 37),Z3323⟩,⟨Z812,(R Z1601 u127 127),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3757⟩,⟨Z1024,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),(R u101 Z1896 101),Z2796⟩,⟨⟨(R Z326 u5 5),Z4114,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1220,(R u57 Z2067 57),(R Z3103 u123 123)⟩,⟨Z554,Z1501,(R u14 Z2347 14),Z3506⟩,⟨Z904,Z1657,Z2541,Z3900⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4045,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1106 85),(R u101 Z1934 101),Z2851⟩,⟨⟨Z406,Z4131,Z406,Z406⟩,Z1288,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3208 u125 125)⟩,⟨(R u14 Z622 14),Z1527,(R u63 Z2385 63),Z3612⟩,⟨Z946,Z1729,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3963⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),(R u101 Z1985 101),Z2901⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4150,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z1372,(R (R Z2220 u105 105) u123 123),Z3307⟩,⟨Z736,(R u63 Z1569 63),Z2413,Z3670⟩,⟨Z990,Z1782,Z2686,Z3982⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4084,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1195,(R u36 Z2024 36),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u12 Z515 12),Z1433,(R u101 Z2304 101),Z3384⟩,⟨(R (R Z825 u76 76) u78 78),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2470,Z3810⟩,⟨Z1036,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2765,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),Z1905,Z2806⟩,⟨⟨Z346,Z4118,Z346,Z346⟩,Z1224,(R u57 Z2080 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z558,Z1507,Z2356,Z3522⟩,⟨Z921,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4050,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1112 85),(R u101 Z1940 101),Z2859⟩,⟨⟨(R u1 Z417 1),Z4136,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2183,(R u63 Z3231 63)⟩,⟨Z660,Z1541,(R u63 Z2390 63),Z3639⟩,⟨Z959,Z1755,Z2639,Z3967⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4069,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R u101 Z1995 101),Z2907⟩,⟨⟨(R u14 Z476 14),Z4155,(R u14 Z476 14),(R u14 Z476 14)⟩,(R Z1388 u89 89),Z2255,(R Z3311 u127 127)⟩,⟨Z759,Z1574,Z2426,Z3701⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1811,(R Z2697 u100 100),Z3988⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4088,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1200,(R u36 Z2030 36),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u12 Z519 12),(R Z1444 u76 76),Z2332,Z3430⟩,⟨(R u21 (R u1 Z849 1) 21),Z1635,Z2476,Z3817⟩,⟨Z1040,(R u37 Z1878 37),Z2770,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4019,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1049 21),(R u37 (R Z1888 u5 5) 37),Z2778⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4093,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1206,Z2047,(R u122 (R u121 Z2982 121) 122)⟩,⟨Z528,(R u21 Z1456 21),Z2340,Z3495⟩,⟨Z895,Z1646,Z2483,Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4037,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1078 21),(R u37 Z1911 37),(R u63 Z2815 63)⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4124,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,Z1231,Z2124,Z3168⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),(R u14 Z1514 14),Z2369,Z3551⟩,⟨Z934,Z1712,(R Z2590 u113 113),Z3910⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4056,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1133 21),(R u37 Z1961 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,Z1353,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨(R (R Z669 u69 69) u78 78),(R u63 Z1557 63),(R u63 Z2398 63),Z3649⟩,⟨Z971,(R Z1762 u100 100),(R (R Z2646 u113 113) u123 123),Z3973⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4074,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1182,Z2009,(R u57 Z2923 57)⟩,⟨⟨Z505,Z4162,Z505,Z505⟩,Z1421,Z2276,Z3319⟩,⟨Z774,Z1587,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3754⟩,⟨Z1020,(R u36 Z1822 36),(R u37 (R u21 Z2716 21) 37),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),Z2793⟩,⟨⟨Z286,Z4098,Z286,Z286⟩,Z1217,(R Z2058 u100 100),(R u122 Z3092 122)⟩,⟨Z538,(R u85 Z1487 85),(R u14 Z2344 14),Z3501⟩,⟨Z899,Z1654,Z2487,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4042,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1083 21),(R Z1931 u166 166),Z2829⟩,⟨⟨Z403,Z4128,Z403,Z403⟩,(R u57 Z1248 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1518,(R Z2380 u78 78),Z3608⟩,⟨Z943,(R u36 Z1726 36),Z2610,Z3915⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4060,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1143 21),(R u37 Z1972 37),Z2888⟩,⟨⟨Z469,Z4146,Z469,Z469⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2217 u105 105) u123 123),Z3304⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),(R u63 Z1562 63),Z2404,Z3665⟩,⟨Z983,(R u36 Z1773 36),Z2678,Z3977⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4081,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1192,Z2019,(R u57 Z2927 57)⟩,⟨(R (R Z511 u76 76) u78 78),Z1427,(R u37 Z2287 37),Z3325⟩,⟨Z813,Z1606,Z2465,Z3765⟩,⟨Z1029,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u101 (R u85 Z2742 85) 101),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),(R u101 Z1898 101),Z2797⟩,⟨⟨Z331,Z4115,Z331,Z331⟩,Z1221,(R u57 Z2070 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z555,(R u14 Z1503 14),(R u14 Z2348 14),Z3517⟩,⟨Z906,Z1658,Z2547,Z3901⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4046,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R u101 Z1936 101),(R Z2854 u127 127)⟩,⟨⟨(R u1 Z408 1),Z4133,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1305,(R Z2165 u105 105),(R u63 Z3225 63)⟩,⟨(R Z644 u5 5),Z1530,Z2386,Z3613⟩,⟨Z954,Z1730,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3964⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4065,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1158 85),(R u101 Z1986 101),Z2903⟩,⟨⟨(R u12 Z473 12),Z4151,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1373,(R (R Z2222 u105 105) u123 123),Z3308⟩,⟨Z742,(R u63 Z1571 63),Z2415,Z3689⟩,⟨Z995,Z1785,Z2688,Z3983⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4085,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1196,Z2025,(R u122 (R u121 Z2974 121) 122)⟩,⟨(R u12 Z516 12),Z1438,(R (R Z2325 u105 105) u125 125),Z3422⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2472,Z3811⟩,⟨Z1037,(R u37 Z1873 37),Z2766,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1073 85),(R u37 Z1906 37),(R u63 Z2811 63)⟩,⟨⟨(R Z349 u69 69),Z4119,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1225,(R u57 Z2083 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z559 u76 76),(R u14 Z1510 14),Z2358,Z3524⟩,⟨Z922,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3905⟩⟩,⟨⟨⟨Z87,Z4051,Z87,Z87⟩,Z1128,(R u101 Z1941 101),Z2862⟩,⟨⟨(R u1 Z420 1),Z4137,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2188,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z663,(R Z1551 u78 78),Z2391,Z3641⟩,⟨Z962,Z1756,(R (R Z2641 u113 113) u123 123),Z3968⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R u101 Z1996 101),Z2908⟩,⟨⟨(R u14 Z477 14),Z4156,(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R Z1389 u89 89) u123 123),Z2261,(R Z3313 u127 127)⟩,⟨Z762,Z1580,(R Z2432 u127 127),Z3703⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1813 u100 100),(R Z2698 u100 100),Z3989⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4089,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1201,Z2031,(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u12 Z520 12),(R Z1446 u76 76),(R u14 Z2333 14),Z3445⟩,⟨(R u85 (R u65 Z862 65) 85),Z1637,Z2478,Z3818⟩,⟨Z1041,(R u37 Z1879 37),Z2771,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4020,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1050 21),(R u101 Z1889 101),Z2790⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4095,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1213,Z2051,Z3052⟩,⟨Z530,(R u21 Z1458 21),Z2341,Z3496⟩,⟨Z896,Z1649,Z2484,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4039,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),(R u37 Z1912 37),(R u63 Z2823 63)⟩,⟨⟨Z400,Z4125,Z400,Z400⟩,(R u57 Z1239 57),Z2126,Z3178⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z1515,Z2372,Z3557⟩,⟨Z936,(R u36 Z1723 36),Z2594,Z3911⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4057,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4143,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,Z1355,Z2201,Z3301⟩,⟨(R u14 Z677 14),Z1558,(R u63 Z2399 63),Z3651⟩,⟨Z972,Z1765,Z2674,Z3974⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4075,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1187,Z2011,(R u57 Z2924 57)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4163,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1422,(R u37 Z2278 37),Z3321⟩,⟨Z775,Z1591,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3755⟩,⟨Z1022,(R u36 Z1825 36),(R u37 (R u21 Z2719 21) 37),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u101 Z1894 101),Z2794⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4099,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1218,(R Z2059 u100 100),(R u122 Z3093 122)⟩,⟨Z550,(R (R Z1496 u89 89) u125 125),(R u14 Z2345 14),Z3503⟩,⟨Z901,Z1655,(R u57 Z2490 57),Z3897⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4043,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R u101 Z1932 101),Z2838⟩,⟨⟨Z404,Z4129,Z404,Z404⟩,(R u57 Z1251 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3182 u64 64) u190 190)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u14 Z1519 14),Z2382,Z3610⟩,⟨Z944,(R u36 Z1727 36),Z2613,Z3916⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4061,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1144 21),(R u37 Z1974 37),Z2894⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4148,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2218 u105 105),Z3305⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),(R u63 Z1563 63),Z2409,Z3666⟩,⟨Z985,(R u36 Z1774 36),Z2680,Z3978⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4082,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1193,(R u36 Z2022 36),(R u57 Z2928 57)⟩,⟨Z512,Z1429,(R u37 Z2290 37),Z3327⟩,⟨Z823,Z1608,Z2468,Z3773⟩,⟨Z1033,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2753,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),(R u101 Z1901 101),Z2802⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,Z1222,(R u57 Z2074 57),(R u57 Z3111 57)⟩,⟨Z556,Z1504,(R u14 Z2349 14),Z3519⟩,⟨Z908,Z1659,Z2551,Z3902⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4047,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),(R u101 Z1937 101),(R Z2856 u127 127)⟩,⟨⟨(R u1 Z414 1),Z4134,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2170,(R u63 Z3226 63)⟩,⟨Z656,Z1537,Z2387,Z3632⟩,⟨Z956,Z1732,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3965⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R u101 Z1987 101),Z2904⟩,⟨⟨(R u12 Z474 12),Z4152,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1375,Z2250,Z3309⟩,⟨Z743,(R u63 Z1572 63),Z2417,Z3694⟩,⟨Z1001,Z1791,Z2691,Z3984⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4086,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1197,(R u36 Z2028 36),(R u122 (R u121 Z2975 121) 122)⟩,⟨(R u12 Z517 12),(R Z1441 u76 76),Z2329,Z3425⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2474,Z3813⟩,⟨Z1038,(R u37 Z1874 37),Z2767,Z4009⟩⟩⟩,⟨⟨⟨⟨Z35,Z4034,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1907 37),Z2812⟩,⟨⟨(R Z352 u69 69),Z4120,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1226,Z2086,(R u57 Z3124 57)⟩,⟨(R Z560 u76 76),Z1511,Z2361,Z3525⟩,⟨Z923,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3907⟩⟩,⟨⟨⟨Z88,Z4052,Z88,Z88⟩,Z1129,Z1958,Z2863⟩,⟨⟨(R u1 Z421 1),Z4138,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1335 u89 89),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z665 u69 69) u78 78),Z1553,(R u63 Z2392 63),Z3642⟩,⟨Z967,(R Z1759 u100 100),(R (R Z2642 u113 113) u123 123),Z3970⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4071,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R u101 Z1997 101),Z2909⟩,⟨⟨(R u14 Z478 14),Z4157,(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R Z1390 u89 89) u123 123),(R (R Z2271 u76 76) u100 100),(R Z3315 u127 127)⟩,⟨Z764,Z1582,Z2435,Z3746⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1814 u100 100),(R Z2699 u100 100),Z3991⟩⟩,⟨⟨⟨Z173,Z4090,Z173,Z173⟩,Z1202,Z2035,(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u12 Z521 12),Z1447,Z2335,Z3488⟩,⟨(R u85 (R u65 Z868 65) 85),Z1640,Z2480,Z3820⟩,⟨(R u21 Z1044 21),(R u37 Z1880 37),Z2774,Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
