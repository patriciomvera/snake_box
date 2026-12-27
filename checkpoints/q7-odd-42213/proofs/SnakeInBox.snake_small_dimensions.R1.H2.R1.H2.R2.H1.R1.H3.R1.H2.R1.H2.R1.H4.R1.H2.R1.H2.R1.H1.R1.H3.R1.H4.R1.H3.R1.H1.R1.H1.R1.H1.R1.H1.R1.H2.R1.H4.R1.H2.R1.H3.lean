import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 548899) (lf 57349) (lf 57349)) (lf 1925307) (lf 15906480325) (lf 132507192058063)) (node (node (lf 112710479093893) (lf 136351656640566) (lf 112710479093893) (lf 112710479093893)) (lf 92484965266054652776169490) (lf 9076798001593970114710) (lf 16712130775)) (node (node (lf 1515671) (lf 16644923512) (lf 1515671) (lf 1515671)) (lf 16845873339) (lf 1859683) (lf 9445881521099197104318)) (node (lf 56628003282983) (lf 5704818693) (lf 66528037642281) (lf 3178833))) (node (node (node (lf 2483101701) (lf 1335403) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 14027448463) (lf 508967238281003088)) (node (node (lf 1812111379) (lf 16644595832) (lf 1812111379) (lf 1812111379)) (lf 103916265447589) (lf 14967087323) (lf 8523833435)) (node (lf 990895282651873428) (lf 139100906021045) (lf 130307766132901) (lf 1157563659344281824)) (node (lf 127005875364007) (lf 6912925767) (lf 1117024664621449384) (lf 3342701))) (node (node (node (lf 1543577607) (lf 125355600674856) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 123709085556881) (lf 9445818463007429755056)) (node (node (lf 12147925139) (lf 125358687682646) (lf 12147925139) (lf 12147925139)) (lf 105015777091763) (lf 123709890928797) (lf 68727664771132)) (node (lf 811043) (lf 516151) (lf 468430992672604198) (lf 3326229)) (node (lf 92919941079177) (lf 5436383241) (lf 62129722466349) (lf 1597584))) (node (node (node (lf 7305658333200028598407) (lf 12080472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849705) (lf 50583239688212) (lf 2056371)) (node (node (lf 47832446984211) (lf 126459138850916) (lf 47832446984211) (lf 47832446984211)) (lf 12416639145) (lf 8523604047) (lf 69827243532351)) (node (lf 99517413531813) (lf 516157) (lf 66527500755045) (lf 3178801)) (node (lf 8560118009301034123400) (lf 1794255) (lf 8855504637150434525356) (lf 14362574934)))) (node (node (node (node (lf 1106053) (lf 14227767331) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 8707854109071898083468) (lf 132507191861423)) (node (node (lf 95667176464518) (lf 14228676692) (lf 95667176464518) (lf 95667176464518)) (lf 12550856883) (lf 1843415) (lf 17114783927)) (node (node (lf 101165137297544) (lf 17047576702) (lf 101165137297544) (lf 101165137297544)) (lf 16845856923) (lf 8634112179769926238370) (lf 141304359002353)) (node (lf 56628540203047) (lf 97926681115943859833552900) (lf 136904835916005) (lf 3178845))) (node (node (node (lf 4630814725) (lf 16643981347) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 16040845519) (lf 141303419363565)) (node (node (lf 14161191059) (lf 17047249022) (lf 14161191059) (lf 14161191059)) (lf 9002857885867424759972) (lf 14698569883) (lf 17114833147)) (node (lf 221207) (lf 139100905971869) (lf 9003074085041039229092) (lf 3227907)) (node (lf 8486285992611741450374) (lf 56630151012359) (lf 876643) (lf 3309935))) (node (node (node (lf 4764917767) (lf 131952670539816) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 14698586323) (lf 8188084274)) (node (node (lf 10537312389) (lf 131955757547606) (lf 10537312389) (lf 10537312389)) (lf 135802102669479) (lf 139103053717709) (lf 141304224768189)) (node (lf 1859747) (lf 1040447) (lf 131407277777063) (lf 3260709)) (node (lf 128104447402121) (lf 57179973926920) (lf 110016824881924623630434348) (lf 15302000740))) (node (node (node (lf 1188972292462395396) (lf 138550545711156) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 132503030833297) (lf 14832804037) (lf 9224480056518695862450)) (node (node (lf 47832446984199) (lf 136354743648356) (lf 47832446984199) (lf 47832446984199)) (lf 136901614280873) (lf 140202833862863) (lf 69827176415294)) (node (lf 125906229469349) (lf 565315) (lf 7584161895) (lf 3277117)) (node (lf 876591) (lf 1053962173398220994) (lf 69826572574823) (lf 1278059)))) (node (node (node (node (lf 1204359) (lf 1835043) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 7449747535) (lf 140203773255855)) (node (node (lf 792713258540826760) (lf 1835203) (lf 792713258540826760) (lf 792713258540826760)) (lf 33538661834789) (lf 2040021) (lf 9372063017957162926262)) (node (node (lf 102265051635858) (lf 138555109113976) (lf 102265051635858) (lf 102265051635858)) (lf 8389107771) (lf 55531981545509) (lf 141304358904033)) (node (lf 88859811120685952352403462) (lf 1026937276964839618) (lf 136904835915945) (lf 3318163))) (node (node (node (lf 13221568645) (lf 17046683683) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 1712209) (lf 132507057660081)) (node (node (lf 7748434236364146507923) (lf 126458065109076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002857885867424645268) (lf 68725718556749) (lf 17114816699)) (node (lf 778263) (lf 1135011022429913244) (lf 9003074085041038983332) (lf 3326211)) (node (lf 22542605918217) (lf 127007486173319) (lf 1925347) (lf 3187075))) (node (node (node (lf 11208302727) (lf 100067638165556) (lf 11208302727) (lf 11208302727)) (lf 62125695688745) (lf 14698569875) (lf 2007251)) (node (node (lf 14295408773) (lf 15302656100) (lf 14295408773) (lf 14295408773)) (lf 9076653869361651925158) (lf 9298154428528259072156) (lf 139104127525053)) (node (lf 29139809902597) (lf 69823216672815) (lf 9076870068535266394310) (lf 3309863)) (node (lf 128104447385737) (lf 745551) (lf 132507057823917) (lf 16912613500))) (node (node (node (lf 9731907717) (lf 116560447045686) (lf 9731907717) (lf 9731907717)) (lf 1080961229026328720) (lf 52232641372183) (lf 16980549861)) (node (node (lf 14429642887) (lf 15772467302) (lf 14429642887) (lf 14429642887)) (lf 1531963) (lf 1144036915530088654) (lf 141304358887647)) (node (lf 125906229436549) (lf 1630403) (lf 7047274537) (lf 3227975)) (node (lf 1433773) (lf 7315529805) (lf 69826572574767) (lf 16912711804)))) (node (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 7449862223) (lf 62129856946257)) (node (node (lf 936845489248256136) (lf 1925187) (lf 936845489248256136) (lf 936845489248256136)) (lf 32988906012708) (lf 6376104027) (lf 2056315)) (node (lf 121508719730843) (lf 8389107757) (lf 468429893160960036) (lf 141303956250849)) (node (lf 100616656707719) (lf 1630279) (lf 136905372803241) (lf 3342691))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 132506252353743) (lf 9445818464107210014896)) (node (node (lf 1243022085866012676) (lf 136353669906516) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 34088551858214) (lf 123709890977949) (lf 68727731888189)) (node (lf 1335331) (lf 4228341815) (lf 56631493189671) (lf 3178773)) (node (lf 468396903785332744) (lf 5436399685) (lf 62129722662989) (lf 1179683))) (node (node (node (lf 13355835527) (lf 117659824472116) (lf 13355835527) (lf 13355835527)) (lf 7583703085) (lf 6174711876) (lf 2023635)) (node (node (lf 117110136283269) (lf 16107962480) (lf 117110136283269) (lf 117110136283269)) (lf 9076653868811560468630) (lf 8523604059) (lf 9445872513899808129212)) (node (lf 55528894275589) (lf 140200551833775) (lf 9076870068535266164902) (lf 3244331)) (node (lf 6789194545579406164104) (lf 1679555) (lf 139104127590605) (lf 12080873524))) (node (node (node (lf 86321394720901) (lf 126456051843126) (lf 86321394720901) (lf 86321394720901)) (lf 3557187603) (lf 51682885550102) (lf 16443547829)) (node (node (lf 963870385950048390) (lf 139653412798566) (lf 963870385950048390) (lf 963870385950048390)) (lf 4501284810151336230938) (lf 15101305041) (lf 140203773386943)) (node (lf 8412526040113556504708) (lf 5704884293) (lf 8121032805) (lf 3244363)) (node (lf 1433763) (lf 14027432133) (lf 110620845065368920025317422) (lf 12080021539))))) (node (node (node (node (node (lf 155653) (lf 1597475) (lf 155653) (lf 155653)) (lf 1053944579064430754) (lf 13758931085) (lf 132507192058031)) (node (node (lf 112711552966797) (lf 138550679928886) (lf 112711552966797) (lf 112711552966797)) (lf 12282405043) (lf 15101255893) (lf 16712130743)) (node (node (lf 1220745) (lf 16912449643) (lf 1220745) (lf 1220745)) (lf 12819325083) (lf 6913040483) (lf 9445881518900173848766)) (node (lf 30239321546759) (lf 6778560517) (lf 7584161833) (lf 3211601))) (node (node (node (lf 4630585349) (lf 1925283) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 14966972615) (lf 508967238281003056)) (node (node (lf 3422724115) (lf 16912449603) (lf 3422724115) (lf 3422724115)) (lf 101716973625493) (lf 14832853203) (lf 8523833403)) (node (lf 990895282651873420) (lf 139100906021021) (lf 128108474179749) (lf 3162371)) (node (lf 127005875298439) (lf 5839052807) (lf 1925227) (lf 3211631))) (node (node (node (lf 2617319431) (lf 126455112319016) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 132505178579089) (lf 1007715)) (node (node (lf 14295408787) (lf 126458199326806) (lf 14295408787) (lf 14295408787)) (lf 101717107957927) (lf 139103322218701) (lf 563017030879117372)) (node (lf 1351843) (lf 8523341879) (lf 495453140528185382) (lf 3178789)) (node (lf 128104447402149) (lf 57179973926980) (lf 68726792429645) (lf 14228258900))) (node (node (node (lf 1122313) (lf 15772057652) (lf 1122313) (lf 1122313)) (lf 132503030849681) (lf 14832804051) (lf 1859795)) (node (node (lf 3691175943) (lf 15301697636) (lf 3691175943) (lf 3691175943)) (lf 136901614297257) (lf 123710025195735) (lf 69826438225983)) (node (lf 95119098552453) (lf 516145) (lf 7047274597) (lf 3244337)) (node (lf 8560118009301034107016) (lf 1925327) (lf 9298240007368015970476) (lf 1835164)))) (node (node (node (node (lf 1204357) (lf 14228414548) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 1695823) (lf 140203773452495)) (node (node (lf 113261375783055) (lf 14362001475) (lf 113261375783055) (lf 113261375783055)) (lf 12282388627) (lf 2040023) (lf 16577781975)) (node (node (lf 102814874558611) (lf 136355548954736) (lf 102814874558611) (lf 102814874558611)) (lf 9224227824150620029082) (lf 1876069) (lf 141304359002337)) (node (lf 56628540137479) (lf 125908377247941) (lf 128108608659625) (lf 3277149))) (node (node (node (lf 9463472261) (lf 16644333688) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 14966972559) (lf 132507192107217)) (node (node (lf 10403111059) (lf 117661971955796) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424759956) (lf 9224371956933029675162) (lf 16980599003)) (node (lf 516123) (lf 139100905906333) (lf 8707908163813707907236) (lf 3252619)) (node (lf 8486322024707295297670) (lf 56630687883271) (lf 1007723) (lf 3342703))) (node (node (node (lf 4765048839) (lf 136350717116456) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 14295916691) (lf 2023669)) (node (node (lf 12147990677) (lf 136353804124246) (lf 12147990677) (lf 12147990677)) (lf 105015642841239) (lf 139103053717661) (lf 139105067180221)) (node (lf 1351717) (lf 4228341815) (lf 128108608413863) (lf 3309861)) (node (lf 101716705222821) (lf 57179973910536) (lf 110016824868412175078228012) (lf 15436218470))) (node (node (node (lf 9731907719) (lf 139650057355316) (lf 9731907719) (lf 9731907719)) (lf 132503030800529) (lf 14832803989) (lf 16980582645)) (node (node (lf 12282159251) (lf 138553766936676) (lf 12282159251) (lf 12282159251)) (lf 16711622837) (lf 140202699612375) (lf 69826371108926)) (node (lf 125905424130181) (lf 581699) (lf 62129454243881) (lf 3350935)) (node (lf 483363) (lf 1679437) (lf 62129856897103) (lf 1925276)))) (node (node (node (node (lf 1335431) (lf 1835171) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 6375989319) (lf 8855513644349823500462)) (node (node (lf 936828446616682632) (lf 15302418532) (lf 936828446616682632) (lf 936828446616682632)) (lf 33538661834773) (lf 2040033) (lf 2039929)) (node (node (lf 119859250954395) (lf 139654620758136) (lf 119859250954395) (lf 119859250954395)) (lf 68723570860085) (lf 59930162274341) (lf 141304224751857)) (node (lf 100617059377319) (lf 954875284410613892) (lf 136905372803301) (lf 3162467))) (node (node (node (lf 11074117765) (lf 17046986878) (lf 11074117765) (lf 11074117765)) (lf 4228243471) (lf 7583965263) (lf 141303419314353)) (node (node (lf 1220629) (lf 14227955796) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 1567303803656110156) (lf 16846119099)) (node (lf 778255) (lf 1135011022429847708) (lf 1892455) (lf 3350935)) (node (lf 26940786663433) (lf 127008023044231) (lf 2056427) (lf 3219847))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (lf 7583703087) (lf 8043744303020015894674) (lf 2007219)) (node (node (lf 14295670933) (lf 15436873830) (lf 14295670933) (lf 14295670933)) (lf 9076653869361651925142) (lf 1826911) (lf 9445872513900345131228)) (node (lf 55528894308389) (lf 8523341879) (lf 9076870068535266394278) (lf 3326247)) (node (lf 101716705222793) (lf 876635) (lf 139104396091597) (lf 1277987))) (node (node (node (lf 92918464454789) (lf 117659958689846) (lf 92918464454789) (lf 92918464454789)) (lf 1466419) (lf 6308945990) (lf 16980549845)) (node (node (lf 14429905047) (lf 131956831289446) (lf 14429905047) (lf 14429905047)) (lf 4228358203) (lf 15101321437) (lf 141304358887615)) (node (lf 6641602578041397330052) (lf 1728707) (lf 66528037642341) (lf 3342663)) (node (lf 1417379) (lf 6241755205) (lf 69826438291535) (lf 17046929534)))) (node (node (node (node (lf 873787397950718084) (lf 15436374118) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 4058707078566841466894) (lf 62129856946225)) (node (node (lf 936845489248239752) (lf 1925315) (lf 936845489248239752) (lf 936845489248239752)) (lf 32988906012692) (lf 8255152219) (lf 8523849851)) (node (lf 121508719730837) (lf 68723570810925) (lf 486445941139210276) (lf 1157564759124410608)) (node (lf 127005875314855) (lf 5839118407) (lf 1117024664621465828) (lf 3178861))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 123709085573265) (lf 8892402629997261095088)) (node (node (lf 1243039678052057092) (lf 138552693194836) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 34088551858198) (lf 139103053766869) (lf 68726792364093)) (node (lf 303139) (lf 516155) (lf 61029808136231) (lf 3227925)) (node (lf 468400752277372936) (lf 7047012421) (lf 62129722662957) (lf 1335440))) (node (node (node (lf 11208417415) (lf 15033860148) (lf 11208417415) (lf 11208417415)) (lf 7583703081) (lf 6174711828) (lf 2023603)) (node (node (lf 1237015) (lf 16644833400) (lf 1237015) (lf 1237015)) (lf 101717107974313) (lf 69825364418639) (lf 9335178535360133824700)) (node (lf 88253503491431971867082756) (lf 105015844192430) (lf 9076870067985174806694) (lf 3260715)) (node (lf 8560118009301034123428) (lf 1794253) (lf 139104127590573) (lf 12215091254))) (node (node (node (lf 95117487743109) (lf 12214689846) (lf 95117487743109) (lf 95117487743109)) (lf 3959873587) (lf 14967038151) (lf 16443416757)) (node (node (lf 1237141) (lf 16107044971) (lf 1237141) (lf 1237141)) (lf 12819341499) (lf 17248821469) (lf 9445881521099734106334)) (node (lf 1368103) (lf 6778626117) (lf 66527500738601) (lf 3260747)) (node (lf 1532079) (lf 14832771277) (lf 110621361578709332567638062) (lf 12080930868))))) (node (node (node (node (node (lf 155655) (lf 1335363) (lf 155655) (lf 155655)) (lf 1417261) (lf 15906611405) (lf 140203907735759)) (node (node (lf 918828891648401540) (lf 139650191573046) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 1761493) (lf 17114783975)) (node (node (lf 1515669) (lf 16913358972) (lf 1515669) (lf 1515669)) (lf 16845889723) (lf 106993846205060452603936802) (lf 9408965512754617893054)) (node (lf 56628540153895) (lf 55531042086981) (lf 8121032745) (lf 3293521))) (node (node (node (lf 2483200005) (lf 16107044899) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 16040714439) (lf 508967238012370992)) (node (node (lf 3422740499) (lf 16913031292) (lf 3422740499) (lf 3422740499)) (lf 103915996881045) (lf 14832853147) (lf 8255135803)) (node (lf 8117414155484147122316) (lf 103915996946589) (lf 130307497435301) (lf 3187075)) (node (lf 6715398561535624495238) (lf 6912794631) (lf 893035) (lf 3244399))) (node (node (node (lf 4764803079) (lf 11275165736) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 132506252353681) (lf 1007667)) (node (node (lf 99516339626131) (lf 14362173526) (lf 99516339626131) (lf 99516339626131)) (lf 105015777091751) (lf 123709890863261) (lf 68726725247036)) (node (lf 1368227) (lf 516143) (lf 135805726957799) (lf 3195173)) (node (lf 101716705222823) (lf 43985163288584) (lf 68726792429613) (lf 14362476630))) (node (node (node (lf 2751537159) (lf 131953475846196) (lf 2751537159) (lf 2751537159)) (lf 97318390276241) (lf 14295916693) (lf 1859763)) (node (node (lf 5838659591) (lf 15772450916) (lf 5838659591) (lf 5838659591)) (lf 16711622839) (lf 140202833862875) (lf 69827176546398)) (node (lf 125905692598437) (lf 499761) (lf 57731273498665) (lf 3326257)) (node (lf 385069) (lf 1794243) (lf 9298226494919463764140) (lf 15302099044)))) (node (node (node (node (lf 1335429) (lf 14362001443) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 5436465223) (lf 140203773452463)) (node (node (lf 113261375774854) (lf 14362894422) (lf 113261375774854) (lf 113261375774854)) (lf 12550824083) (lf 16711950549) (lf 16577781943)) (node (node (lf 120407060603027) (lf 138554572243056) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 59930162520133) (lf 141304358969585)) (node (lf 88858040197222780681601030) (lf 125907840311429) (lf 136905372803303) (lf 3293533))) (node (node (node (lf 10000343173) (lf 16912449571) (lf 10000343173) (lf 10000343173)) (lf 4228243495) (lf 16040714383) (lf 132507192107185)) (node (node (lf 14161207443) (lf 15034122324) (lf 14161207443) (lf 14161207443)) (lf 9002839869819446395028) (lf 1810525) (lf 16980598971)) (node (lf 778267) (lf 851282596235411612) (lf 9003056068993060733092) (lf 3260675)) (node (lf 1384489) (lf 98531217821735768159698950) (lf 1941739) (lf 3252619))) (node (node (node (lf 9597689991) (lf 138549740404776) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 14698602707) (lf 2056437)) (node (node (lf 14295474325) (lf 138552827412566) (lf 14295474325) (lf 14295474325)) (lf 105015642742935) (lf 139103053652125) (lf 141304224719085)) (node (lf 29140078370853) (lf 69823216705591) (lf 127008828350631) (lf 3211559)) (node (lf 97318121808009) (lf 647245) (lf 139104396091621) (lf 1925264))) (node (node (node (lf 92918464454791) (lf 12214362166) (lf 92918464454791) (lf 92918464454791)) (lf 797232803100295312) (lf 9003002017000365523092) (lf 16712114405)) (node (node (lf 14429642899) (lf 139653278580836) (lf 14429642899) (lf 14429642899)) (lf 16711622825) (lf 140202699579599) (lf 141304358985967)) (node (lf 99517413499013) (lf 811075) (lf 8121032807) (lf 3178821)) (node (lf 876603) (lf 5436448837) (lf 62129856897071) (lf 16107405424)))) (node (node (node (node (lf 1597575) (lf 15301640227) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 7449731143) (lf 9372026984762365821102)) (node (node (lf 7674638247921714299016) (lf 15436636262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 29140480991253) (lf 136354475983060) (lf 17249018101)) (node (node (lf 119859250946194) (lf 139654889193596) (lf 119859250946194) (lf 119859250946194)) (lf 4094074925) (lf 486445941139456068) (lf 141304224751841)) (node (lf 96218610196615) (lf 1026932878448541828) (lf 132506789388457) (lf 3228003))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 7583965261) (lf 132506789224625)) (node (node (lf 46732801122323) (lf 15772319828) (lf 46732801122323) (lf 46732801122323)) (lf 30239992635415) (lf 1567320846287716428) (lf 2072701)) (node (lf 778303) (lf 1135011022027194524) (lf 61029942616135) (lf 3178761)) (node (lf 26940786647049) (lf 963883583311200390) (lf 1941613) (lf 3277179))) (node (node (node (lf 10134610055) (lf 13087703092) (lf 10134610055) (lf 10134610055)) (lf 3288703017) (lf 1744981) (lf 2056439)) (node (node (lf 99516339626117) (lf 1835115) (lf 99516339626117) (lf 99516339626117)) (lf 9076626847213796245654) (lf 69825364451415) (lf 9445872513900345131196)) (node (lf 55528088969221) (lf 8523341871) (lf 8781695141208057757862) (lf 3162411)) (node (lf 128105521225897) (lf 12175328519692063703106) (lf 139104396091565) (lf 1335452))) (node (node (node (lf 11342520453) (lf 15033876534) (lf 11342520453) (lf 11342520453)) (lf 3691421747) (lf 6308945942) (lf 16980549813)) (node (node (lf 118209782145171) (lf 136354877866086) (lf 118209782145171) (lf 118209782145171)) (lf 4094124083) (lf 15101321425) (lf 141304358756543)) (node (lf 8412526040113757855906) (lf 1859779) (lf 7584161893) (lf 3162443)) (node (lf 1532077) (lf 7315497029) (lf 69826438291503) (lf 11274616867)))) (node (node (node (node (lf 1089541) (lf 876579) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 14027448519) (lf 62129722695729)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (lf 29140413874196) (lf 8255168603) (lf 8389615707)) (node (lf 846763051944411276) (lf 11658900734477227950124) (lf 128108474425509) (lf 1157564759124345056)) (node (lf 127004935774343) (lf 6912860231) (lf 1117020816129425576) (lf 3244397))) (node (node (node (lf 7231862348606289805445) (lf 117659019165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 132505178595473) (lf 9445818464107209818288)) (node (node (lf 10182981059645083369476) (lf 139652204838996) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 30239925518358) (lf 139103053766813) (lf 68727664902236)) (node (lf 319523) (lf 8523341883) (lf 495453140528414790) (lf 3277077)) (node (lf 468400752277356552) (lf 4765294601) (lf 68727060930637) (lf 12080775220))) (node (node (node (lf 13355901063) (lf 125356405981236) (lf 13355901063) (lf 13355901063)) (lf 11216124826914795126824) (lf 5704810516) (lf 2056419)) (node (node (lf 3691175955) (lf 16913268860) (lf 3691175955) (lf 3691175955)) (lf 12416639157) (lf 6376054863) (lf 9445872510601273245884)) (node (lf 88255274378863047984037892) (lf 139650796044462) (lf 1908841) (lf 3309867)) (node (lf 8560081976655523119240) (lf 1925325) (lf 130307497500845) (lf 1597596))) (node (node (node (lf 95118293082253) (lf 15772074038) (lf 95118293082253) (lf 95118293082253)) (lf 3691405331) (lf 14430036119) (lf 17114800375)) (node (node (lf 12416376969) (lf 16108052592) (lf 12416376969) (lf 12416376969)) (lf 12685107379) (lf 17248821457) (lf 9445881521099734106302)) (node (lf 30239724216359) (lf 5167947781) (lf 7047258153) (lf 3293515)) (node (lf 1925295) (lf 15906513101) (lf 110621361574202983892762670) (lf 12214255651))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 15906480269) (lf 140203907735727)) (node (node (lf 113809185431687) (lf 14227767363) (lf 113809185431687) (lf 113809185431687)) (lf 12148170899) (lf 16711950551) (lf 17114783959)) (node (node (lf 1515657) (lf 17046683755) (lf 1515657) (lf 1515657)) (lf 12550824091) (lf 15504023779) (lf 141304359002361)) (node (lf 56627600613383) (lf 55531042021381) (lf 132506789404901) (lf 3342673))) (node (node (node (lf 4630683653) (lf 16107462768) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 13893165199) (lf 508966138500743216)) (node (node (lf 10134659219) (lf 17046683715) (lf 10134659219) (lf 10134659219)) (lf 6936804533563976614036) (lf 14967070875) (lf 114248139091603012690067514)) (node (lf 990895282651824268) (lf 139100905971885) (lf 9003074085041039229124) (lf 3195139)) (node (lf 8486322024707362447522) (lf 56630687948871) (lf 909419) (lf 3285391))) (node (node (node (lf 2617434119) (lf 15771959336) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 1080987069898670284) (lf 811059)) (node (node (lf 117110136283283) (lf 15772336214) (lf 117110136283283) (lf 117110136283283)) (lf 101717107859607) (lf 139103322218653) (lf 141304224768237)) (node (lf 1466531) (lf 8523341871) (lf 131407277777095) (lf 3227941)) (node (lf 128104984289447) (lf 57179302821896) (lf 110016382146554406048989228) (lf 1835152))) (node (node (node (lf 2751537157) (lf 136351522422836) (lf 2751537157) (lf 2751537157)) (lf 132503030833321) (lf 117112149942421) (lf 1728691)) (node (node (lf 5838921751) (lf 131956697071716) (lf 5838921751) (lf 5838921751)) (lf 12416622761) (lf 140202833862871) (lf 69827176546366)) (node (lf 99517145063557) (lf 4161241136) (lf 66528037642343) (lf 3309875)) (node (lf 483373) (lf 1925339) (lf 1957999) (lf 15436316774)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 6376005711) (lf 131407143362735)) (node (node (lf 114908697059469) (lf 1835075) (lf 114908697059469) (lf 114908697059469)) (lf 1482805) (lf 1843413) (lf 16577650871)) (node (node (lf 120409073885339) (lf 139654083887216) (lf 120409073885339) (lf 120409073885339)) (lf 4094124085) (lf 59930162520101) (lf 141304358969569)) (node (lf 88859811084653856798556166) (lf 125908377182341) (lf 132506789404841) (lf 3342685))) (node (node (node (lf 11074084997) (lf 16912769148) (lf 11074084997) (lf 11074084997)) (lf 3154436111) (lf 8781650092566125265038) (lf 141303419363505)) (node (node (lf 14161240211) (lf 125358553464916) (lf 14161240211) (lf 14161240211)) (lf 9002857884217955877012) (lf 68725718605909) (lf 17114816731)) (node (lf 516119) (lf 1135011022429913260) (lf 9003074083391570215076) (lf 3293443)) (node (lf 26940786663461) (lf 127008023109831) (lf 1958123) (lf 3162491))) (node (node (node (lf 10134560903) (lf 139649252048936) (lf 10134560903) (lf 10134560903)) (lf 3288719401) (lf 14430134419) (lf 2007267)) (node (node (lf 12147925125) (lf 139652339056726) (lf 12147925125) (lf 12147925125)) (lf 7010591510958326464662) (lf 9298167940976811344076) (lf 141304224653501)) (node (lf 55528357437477) (lf 8523341883) (lf 131407143297191) (lf 3227943)) (node (lf 128104984289445) (lf 876621) (lf 132507057823949) (lf 16644178040))) (node (node (node (lf 11342520455) (lf 13087719478) (lf 11342520455) (lf 11342520455)) (lf 1080961229026328744) (lf 1761367) (lf 16712114357)) (node (node (lf 12282159239) (lf 15435915366) (lf 12282159239) (lf 12282159239)) (lf 1116994424628740264) (lf 1008928926708973774) (lf 141304358985919)) (node (lf 125906229502117) (lf 1614019) (lf 66527500754985) (lf 3342661)) (node (lf 10994736881380318609442) (lf 6241787981) (lf 69826572574799) (lf 16644276344)))) (node (node (node (node (lf 1335443) (lf 15302156388) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 5302181903) (lf 1974385)) (node (node (lf 936845489248256140) (lf 876611) (lf 936845489248256140) (lf 936845489248256140)) (lf 33538661720085) (lf 1794139) (lf 9445854497302812360888)) (node (lf 103914386186381) (lf 8389107765) (lf 486445941139456036) (lf 141304224686305)) (node (lf 127005338443943) (lf 1026937276495052932) (lf 136904835899561) (lf 3309923))) (node (node (node (lf 11074183301) (lf 100066832859176) (lf 11074183301) (lf 11074183301)) (lf 4058562945784431820814) (lf 1513271052884099148) (lf 9445818464107210014928)) (node (node (lf 46732801122309) (lf 131955623329876) (lf 46732801122309) (lf 46732801122309)) (lf 34638307581975) (lf 139103322218715) (lf 68727732019293)) (node (lf 4228079639) (lf 1564735) (lf 61029808365639) (lf 3211529)) (node (lf 468400752277372964) (lf 1035945575395639430) (lf 68727060930661) (lf 3342715))) (node (node (node (lf 11208351879) (lf 116560312827956) (lf 11208351879) (lf 11208351879)) (lf 62125695672361) (lf 51132995510293) (lf 2023651)) (node (node (lf 117110136348821) (lf 1925344) (lf 117110136348821) (lf 117110136348821)) (lf 9076653869361651826838) (lf 6376087639) (lf 9445872513900345000124)) (node (lf 55528894341157) (lf 140200551866551) (lf 9076843046387410583718) (lf 3195179)) (node (lf 128104984289417) (lf 1695949) (lf 132507057627309) (lf 11275567144))) (node (node (node (lf 11342585993) (lf 125356540198966) (lf 11342585993) (lf 11342585993)) (lf 3959857203) (lf 5839044630) (lf 16443547861)) (node (node (lf 118209782145159) (lf 138553901154406) (lf 118209782145159) (lf 118209782145159)) (lf 8254890043) (lf 17248821471) (lf 140204578824383)) (node (lf 8412490009117514285188) (lf 1613893) (lf 62129454227497) (lf 3195211)) (node (lf 1925293) (lf 7315628109) (lf 110621361578709332567834702) (lf 11275624488)))) (node (node (node (node (lf 1409359877) (lf 1925155) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 16040730831) (lf 62129722499121)) (node (node (lf 1543675923) (lf 16643981379) (lf 1543675923) (lf 1543675923)) (lf 32988905898004) (lf 549490837760466970) (lf 8389615675)) (node (lf 990878240020267148) (lf 103916399665309) (lf 130307766132933) (lf 1157564758855909600)) (node (lf 100617059360903) (lf 5302181895) (lf 1117024664621465768) (lf 3309933))) (node (node (node (lf 1105927) (lf 15033761832) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 132506252353741) (lf 9445818464106941382832)) (node (node (lf 10537312403) (lf 15034138710) (lf 10537312403) (lf 10537312403)) (lf 34088551759894) (lf 139103322218709) (lf 68727664902204)) (node (lf 417827) (lf 4228309039) (lf 495453140528414758) (lf 3293461)) (node (lf 97318121824421) (lf 5436399625) (lf 68727060930605) (lf 12214992950))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 50583239688212) (lf 2056403)) (node (node (lf 5838659603) (lf 17047486590) (lf 5838659603) (lf 5838659603)) (lf 136901614297269) (lf 8523604055) (lf 2089087)) (node (lf 88255274414894044026257412) (lf 4228358193) (lf 62129454243941) (lf 3326251)) (node (lf 8560118005452542083208) (lf 1695939) (lf 139104127393965) (lf 14228357204))) (node (node (node (lf 112710479126669) (lf 131953610063926) (lf 112710479126669) (lf 112710479126669)) (lf 3959840787) (lf 122609976533143) (lf 16712130791)) (node (node (lf 1237129) (lf 16643981419) (lf 1237129) (lf 1237129)) (lf 12685107355) (lf 1153045214564942032) (lf 9445881521099733975230)) (node (lf 25841275035655) (lf 6778691653) (lf 8121098345) (lf 3342667)) (node (lf 1532067) (lf 14832738501) (lf 140203907735783) (lf 12215148598))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ca353c5ab0d4d 0x159c43f49178742 0x196c16b491990f2 0x194c15842cf859e) (w 0x5b419282a7854e 0xa0c169416d81aa 0x3540b382a68563 0x246e34d86e885af)) (q (w 0x87408e491d86a6 0x15d428d491f8436 0x452490c5b706fe 0x100c042492383f6) (w 0x1b7432686d8924b 0x1b761d084788db3 0xd6437e824505b1 0x1b64191832b0406))) (q (q (w 0x14ac3278530924f 0xd440be82b88a57 0x1d0c3ac815d03de 0x1c8c39487250e56) (w 0x19942a94531800e 0x17a437349298cb6 0x196432f86fa9257 0x49c17f8114925b)) (q (w 0x191415d492f823e 0xaea499c6e91263 0x24de073893584ea 0x24e633986a90da5) (w 0x24ee06080cf0035 0x11da49ec69b0d81 0x137c23a493f81ce 0x6aa4a1c0e71283)))) (q (q (q (w 0x22ba4a2c241058a 0x251e45b88bb0b9a 0x252633786751221 0x14f24a5c6550da5) (w 0x1ecc3bb494d8a06 0x2546247883e929f 0x1aa436b49539076 0xb9c175884a92ab)) (q (w 0x1aa419386d692af 0xbb443349598e16 0x1b524adc957106a 0x2394101495d8d52) (w 0x257e0a1816102d2 0x25524b0c3430dd1 0x34c3ef49638e16 0x196c15549658fb2))) (q (q (w 0x8cc11782b892cf 0x8ce13a829c845f 0x215a4b4c5cd0db1 0x1df24b5c6750ce6) (w 0x7bc1ea875d0f22 0x25be0cc82d492db 0x31c4b8c2870555 0x105e20b847292e7)) (q (w 0x1d7a4bac161054d 0xb4a3afc1ef0e66 0x66416749778d12 0x25ee323851892f3) (w 0x25f619486750dad 0x25fe41e82e710b1 0x259406580cd10ad 0x260632982d492cb))))) (q (q (q (q (w 0x260e41a82e110a1 0x260c17382dd106d 0x261610982029307 0x228641588a10035) (w 0x261e42282e110f5 0x262617082ed1101 0x13344c5c5d30db1 0x66c3468558931b)) (q (w 0x264619482aa931f 0x1a5a4c9c3570405 0x1a5a4cac67d0e0e 0x5140ef499785d2) (w 0x16d436c49998286 0x267635086e89337 0x267e32c866705a9 0x1b5a4d0c6ab0955))) (q (q (w 0x1a2416a49a3895a 0x1d763ae81ee934b 0x1b4a4d3c4c712f9 0x249e49389a98ca6) (w 0x26ae228810d0955 0x26424d6c68f05a9 0x6a4c8c2830cea 0x22a444280ef01d6)) (q (w 0x179431d871c935f 0x26ce1a182b89363 0x19a24dac1530531 0x253c3d149b78d66) (w 0x26e62fc894f87aa 0x25824ddc14b036d 0x1bea4dec9b30c8a 0x1eb439449bf8d52)))) (q (q (q (w 0x178a4e0c0070eb2 0x270e293852d043e 0x178c10c821f03c5 0xc841938202938b) (w 0x19a437782d2938f 0x9d414c46ef8516 0x272e32185169393 0x14a24e6c2830559)) (q (w 0xc3415549cf8bb2 0x274e32382b893a3 0x80a4eac2750571 0x2324ebc3230656) (w 0x54c28c49d98486 0x1cc6399873093b7 0x6a399c2870161 0xa2433449dd818a))) (q (q (w 0x11641bb852693bf 0x25c6062897093c3 0x15dc4f1c153036d 0x279e144820293cb) (w 0x27524f4c69b0d79 0x1aac33449eb8686 0x27be18b829a93db 0x27c643b85b710fd)) (q (w 0x18e420e85d707d1 0x18da4f9c3710c7e 0x1bea4fac63f0432 0x27de34b864d08f6) (w 0x17924fcc47b0e05 0x80a4fdc63713ea 0x96c0dd49fd8d62 0x28062df86be93ff)))))) (q (q (q (q (q (w 0x186c35f4a03862e 0x281e1bf8458940b 0x1a4cbc66f132d 0x149a394c72b0e52) (w 0xff42f2472b8cda 0x26da504c6390c7e 0xdfc42e4a0b889a 0x283e1bf8876941b)) (q (w 0xb4a508c3f50d79 0x284e0a281a113ce 0x19a250ac2830551 0x80c5098289060a) (w 0x80a50bc1a1028a 0x27040f74a19832e 0x286e0b78a149383 0x11824e6c2df1399))) (q (q (w 0x1d640f74a1d86fe 0x287e32185148eb3 0x80a3bcc77907a9 0xaba510c325063e) (w 0x7d41ad4a238cc2 0x289e01d8392944b 0xaaa514c25b13c9 0x86c1554a2b806e)) (q (w 0x28be03c8126945b 0xac2518c2df1429 0x176c2944a3385be 0x28de1bb845c946b) (w 0x26cc51cc6450dd1 0x1c9439180069477 0xaac01b89dc8e47 0xa0c16f8a211462)))) (q (q (q (w 0x277606d84788e4b 0x6c05480a70ddd 0xb7c51882ab006e 0x16cc4fe40378506) (w 0x5140d087248ddf 0x27f61bb84588e4b 0x14b251ec341057d 0x1aa437e49bb9376)) (q (w 0x290613a82bc947f 0x26c2521c38f0a59 0xa1c382801b02e2 0x1a5c15582a70cc2) (w 0xc5c35f49b18cde 0x291e03e8096948b 0xa6c524c6450d81 0x112c14586689497))) (q (q (w 0x26403f8446949b 0x1c40494a4f8122 0x294e24583b494a3 0x1ba252ac34113a9) (w 0x16dc35e4a578692 0x294e2118a5294b3 0xc1e18483070cd1 0x36c52dc0630211)) (q (w 0x90c0484a5d8166 0x297e03c8a508487 0x1c12530c2ff065d 0x7ec35881a506ae) (w 0x36c23b4a63828a 0x299e10d833294cb 0x66c4e6803714c6 0xdc433f81450e4a))))) (q (q (q (q (w 0x19bc2a7854d00be 0x1c962da86c4806f 0x29a633486990d81 0xcd2535c0ad08a5) (w 0x14a2198c33103ea 0x108c1da4335944e 0xdc44fc8703144f 0x29b624988de93f3)) (q (w 0x27dc3268a270df5 0x6924fbc3710d2e 0x9044fb82e505da 0x17c0a28a6d13f2) (w 0x19bc16f869693ef 0x152c33f89f693f3 0x100429449f78a9e 0x294c01b4a278a5a))) (q (q (w 0x17c1b881451276 0x29b438788d70e0e 0x2543e3403793ee 0x80c01d85290432) (w 0x298c1c98031006a 0x108c20e84271386 0x19b424583b507ae 0xdc42d8a2911a2)) (q (w 0x5140bd81a10922 0x152c02f83710cfe 0x1c1c46b854f0a9a 0x1c3c38688d9035a) (w 0xcd201bc9f714da 0xed41eb89c30bc6 0x19b41b8848b0922 0xcd62da8528812b)))) (q (q (q (w 0xc5c529c34106cd 0x236412d88dd10b6 0xc3434c86be94c7 0x10742db89b10e0a) (w 0xed446883d70846 0x24ec175848b012a 0x7c411c824114c6 0x51401b8875034a)) (q (w 0x152c02f83710cfe 0x237446b854f0a9a 0x1c3446c81ad0e0e 0xde4fb8a6d0e1e) (w 0x21d404ac399127d 0x22fc01b883f0336 0x122c4fb8a6d0e1e 0x152e26f8a56806f))) (q (q (w 0xa742a6c6470a2d 0x18fc1fe86389277 0x226c535866887fb 0x26c62d983e70b62) (w 0x1a5a4fbc5e90dc9 0x298e33f858d0e32 0x29ae0f881f506b9 0x19fc2c485070aad)) (q (w 0x29c6306820294df 0x28ae1418a2b1461 0x1902539c37f08b9 0x21922a4c63d0a92) (w 0x17c16a4a758bfe 0x52c1534a7780ba 0x29ee212861494f3 0x25b253ec21d024d))))))) (q (q (q (q (q (q (w 0x154a53fc5f30bea 0x137c48e4a818a0e 0x2a16321853c9507 0x1172543c3b908b1) (w 0x3bc0d44a89941a 0xb4416981450472 0x2a362db86be9517 0x146a547c3990ab5)) (q (w 0xbec5334a918b6e 0xa9a533c2ad0556 0x6841684a938196 0x2a5e2f38550952b) (w 0x69253cc0b314f1 0x2a6612082cd00b6 0x241254dc5cd0da9 0xe8423b4a9d8daa))) (q (q (w 0x261611d8984953f 0x155a550c0cb0fdd 0x137c48d4aa380a6 0x2a9e283855a954b) (w 0x1a142ad865d0df9 0x193c33282a89553 0x193c33282ac9557 0x1cc63988006955b)) (q (w 0x231a557c2190a5d 0x2ac606d80f31282 0x150a559c1a305a9 0xbec1ae4ab58742) (w 0x264e1ac8992956f 0x2ae633c81710559 0x1bf455dc24505a1 0x2af634486a906b2)))) (q (q (q (w 0xa0c158824105a9 0x2b06281853e957f 0xac254ac68d1529 0x2afc55b4ac38d1a) (w 0x28b41564ab78562 0x2b1619b82ce945b 0x17a43114ac782f6 0x2b2e18086689593)) (q (w 0x26a566c9930561 0x140c2a04acf888a 0x1b6a569c3a115a3 0x1a6c2a54ad58d32) (w 0xa0c55b82aa95af 0x2b363448acc956f 0x2b661418abd138d 0x2a5a56dc05b05a1))) (q (q (w 0x141c2a84a978732 0x2b7e34d86e695bb 0x1c0c37f86070ddd 0x2b8e073888295c3) (w 0x1b4c572c65d0a5d 0x1c0432a870295cf 0x1c0e1bf88ea8e03 0x2ba6141828701f1)) (q (w 0x2bae019821d02ed 0x2762492c0351249 0x51454c49d980ae 0x2bae0a18aea9533) (w 0x184a0d3c145034d 0xdd428446138b5e 0xed61b883b48a13 0x114a1c8c36f0721))))) (q (q (q (q (w 0xdbc1c9445386e6 0xe561b783948727 0x6921cbc36f072d 0x5140d541a5828a) (w 0x6a60a281a88357 0x18521dbc371076d 0x16b42f046158b5e 0x178e2d685e28bc3)) (q (w 0x5da2f2c5ad0bc9 0x50c0b941778286 0x5e60a1817882e7 0x25120bac14302e9) (w 0x19bc5184945828a 0x28ce3418a329463 0x27e24e6c66f1399 0x50c4c249f98d06))) (q (q (w 0x29ee2d78a7a930b 0x17222e5c5a50b95 0x16942e345c98b4a 0x63609e818c8b8f) (w 0x63a0c8c13d0321 0x4fc140418f827a 0xe261b483888503 0x56a1d6c36b0759)) (q (w 0x169c2fd415b8276 0x17f62d385fc8bf7 0x17e22fbc5a70bed 0x16a428245f98b4e) (w 0x57609d815c8a0b 0x25620afc13b02bd 0x20cc4d749598cea 0x273e33889ce935f)))) (q (q (q (w 0x28aa51ac6711469 0x19dc5214a2b85be 0x2bb62b18ad29487 0x2b9a51ec0e71479) (w 0x1a345094ae78ce2 0x27ce0fb89f29427 0x105a4e2c5ad1389 0x169c53f441789b6)) (q (w 0x285e3468a1694ff 0x14c2493c6a9124d 0x1cbc00345318276 0x1c9e39380068e5f) (w 0x7ba003c72d000d 0x1d5c0f7472d8eaa 0x7be3ad81ee8eab 0xf52140c7670501))) (q (q (w 0x1ddc1ea47578eea 0x1d9e3bd83d48eb7 0xf523bac77d07a9 0x1e5428243d58efe) (w 0x1dee3cc85048eef 0x14123bec7970a09 0x1ed435345058f26 0x1e4e3db86a68eff)) (q (w 0x1cb2353c7af0d4d 0x1ec43ab472d8f62 0x14163d885048eaf 0x1d12353c7b10d4d) (w 0x1ecc39347458f66 0x1d563d987548e4f 0x1cea3adc7b30eb5 0x1eb43a3473b8f5a)))))) (q (q (q (q (q (w 0x1d3e3d6874e8e8f 0x1dda3b8c7ad0ee1 0x1e9c3a447778f5a 0x1e3d380068e93) (w 0x1d9a0f7c7a703dd 0x1e4439f47678f4e 0x1e163c887848e7f 0x1cba3c6c7910f19)) (q (w 0x1e443ba472f8f22 0x1d4e3b587528eeb 0x1d923a0c76b0e81 0x226c00d47658ed6) (w 0xf7e1ef801a8ed7 0x6a1b9c3730035 0x200c00d436f86de 0xdc61b8801a8f23))) (q (q (w 0x6a1bac3750035 0xf9400d43d987b2 0x1e5641c801a87cb 0x6a3cbc8930035) (w 0x229400d47999112 0x1eb6454801a8f4f 0x6a3d7c89d0035 0x21bc00d47b1911a)) (q (w 0x1ed644a801a8f67 0x6a3dbc8910035 0x1f0400d480390aa 0x6e3ee801a8f83) (w 0xfa200cc01907d1 0x3c1f447dd900e 0x5600a83e8801f 0x1daa1f4c8230fb9)))) (q (q (q (w 0x524284476b9046 0x1e4609c87908a13 0x28aa1bac14906e9 0x5043bd47dd8cde) (w 0x1df60a0877c8ef7 0x1dda282c1410a09 0x1fdc3ca47778282 0x1e5e40b87968f2b)) (q (w 0x1e9a3ccc80b0f31 0x20cc3d647a7905e 0x1ebe41387ae8f5b 0x1eca3d8c80f0f61) (w 0x206c3da47b38ffe 0x1ede40987b68f6b 0x1f02401c7fb1005 0x1f5400d47bb8f76))) (q (q (w 0x1f0650982ce8037 0x249a403c0111245 0x54c49d48398d12 0x1b142da852e90ab) (w 0x22260a9851a90df 0x54c446c97b0531 0x224e18b87f09123 0x225613c82771381)) (q (w 0x226e14f829b02a2 0x28b444ec02f02ed 0x6445048a5855a 0x22a6480800f002a) (w 0x248e07780eb06dd 0x249e07780eb1141 0x24ee1a080e70575 0x66c4bdc68d0aad))))) (q (q (q (q (w 0x1ab4133832c9427 0x173436c86d30c82 0xcca515c5950ce2 0xab429482850ba2) (w 0x5a433c8aad054e 0x10fc31b4aef8b2a 0x13a400a4af18b9e 0x88436b4af389ca)) (q (w 0x9c257bc5e115eb 0xd4c49b42718476 0x2bee13a829a95f3 0x25da57ec99312ed) (w 0xe8442f4aff81de 0x163c2ff86389603 0x1bfc124835a9607 0x1dd2582c6a9137e))) (q (q (w 0x23b2583c4dd09ae 0xd044424b0986fe 0x9d449d4b0b8692 0x2c3e432887f161b) (w 0xa0c588c1670559 0x15e44764b138cea 0x2c5e2bc8876962b 0x1b4a58cc579115d)) (q (w 0x15e44754af795ee 0xb441ab89849637 0x163c49481e103be 0x2c760cd86890bfe) (w 0x2c7e07780eb0f29 0x2c8607780eb1005 0x17fc591c19b0aa5 0x2c9e1bb846c964b)))) (q (q (q (w 0x2ca654686451369 0x242595c2730575 0x49a596c23b048e 0x1782597c2a715d6) (w 0x1b5c1548405043e 0x2cc632a865b0daa 0x2cce0c081871381 0x6da59ac6a90dfd)) (q (w 0x6145604b3782f6 0x2cee34c86d69673 0x2cf62d285a70c45 0x2cfe09e813b036d) (w 0x2d063ba879f0b95 0x23a25a1c27d0575 0x2cd25a2c5810aee 0x12b44cd4b478d0e))) (q (q (w 0x2d2e20285e09693 0x1da25a6c6ad0dad 0x15020f7c31d03de 0x101436b431d830a) (w 0x140c2f4853c8ed3 0x2d4603c809a969f 0xaf25a9c6450571 0x543d64b558306)) (q (w 0x116a5abc909001e 0x145c40a4b59895a 0x14525adc13b0282 0x1afc4814b5d8b6e) (w 0x1af25afc5a50b56 0x1a7c3604b618b56 0x2d96343870496c7 0x2d9e114822b0dcd)))))))) (q (q (q (q (q (q (q (w 0x1baa5b4c36908b1 0x17225b5c2290456 0xfc45b6c7570f36 0x2db25b7c5a50416) (w 0x2d4c5b34b6d8b4a 0x1d825a9c229044e 0x9c28d47618e5a 0x1e063ab878096e3)) (q (w 0x26fa5b9c20b0b91 0x2dde2ff8b758e12 0x2d1a5bcc5a90a2d 0x191c2a04b7b8e12) (w 0x8a411382be96fb 0x2e0611482b896ff 0x11625b0c5a516c1 0xc445b14b83870a))) (q (q (w 0xfb450f86bc96c7 0x1242a045c38b86 0x8ac1138ac0970b 0x2e262818516970f) (w 0x2e125c5c4190a79 0x1ca43b14b85808e 0x2e3e1f88b72971b 0x18fa5c8c3370571)) (q (w 0x140c28a4b938bfe 0x2dc60aa8b70972b 0x2e5e1f983f70a35 0x2e6615786610dad) (w 0x16945b9875f0f41 0x16ac2d386e496e7 0xcf435186e89737 0x2e7e1fb8514973b)))) (q (q (q (w 0x1b4a5ccc6751731 0x171428d4ba18b6a 0x2de62d28b789747 0x2e962e282090d7d) (w 0x2e9e35b850f0c91 0xdba5d4ca1f0d7d 0x1aec28d4bab8076 0x17144e58ba4975b)) (q (w 0x2ebe01281b8974b 0x3c00c80150f2d 0x1c142ff87209763 0x50c5d54bb38dfe) (w 0x2ed60a5851a9757 0x14525dbc3ed08b1 0x1b9a5dcc5a50b52 0x18144df4bbb8d46))) (q (q (w 0xc9c2ea895c977b 0x1c244aa4bbf8cea 0x2f060bd82d892ab 0x2f0e3ba879f0b8d) (w 0x12025e2c7ab0bf1 0x190254cc7051532 0x1a743604bc78b6a 0x2f2e2ff85529793)) (q (w 0x2f3612782550eb9 0x2f3e30181a10aa5 0x1ec25e8c709177d 0x231c00c800f002a) (w 0x2f5632e870497a7 0x1c245df89930dfd 0x1ab436d4bbf8d52 0x2ce420a854097af))))) (q (q (q (q (w 0x2f660c285030aca 0xb425edc6ad0da9 0x1f740bb4bdd86ba 0x2f7e16f866f142a) (w 0x11f45f0c6030ab1 0x6ea340c6810b1a 0x545d54be382fe 0x242400c8b5697cb)) (q (w 0x2f9e2f386ea96af 0x11625f4c70712b9 0x10943824beb895a 0x16cc37d890897db) (w 0x51c0a182a897df 0x2fbe2d78bee97e3 0x155a5f9c6610559 0x25a5fac4810cc6))) (q (q (w 0xd0c4994bf784c6 0x154412281a49267 0x16c42844bf98aae 0x2fee12486128a13) (w 0x1b925fec76917d1 0x18144fd4bff8d36 0x300e03f81269803 0x30162e984c91271)) (q (w 0x2f7e16f8ad917bd 0x301e06b8a210555 0x2f7c36a821f1461 0x19bc38386a915b2) (w 0x107c30a4a3185be 0x30261ad870497bf 0xe525c5c39d1715 0x1d8412e4c0b8802)))) (q (q (q (w 0xcfc0c482b88ec3 0x303e0c582bc981b 0x3046208840d0a79 0xb42609c7a30bf5) (w 0xa0c603819306b2 0x305e107815a982b 0x14fa592c58f1649 0xdc2a94c198bce)) (q (w 0xde33e86df0aa2 0x174211847f0769 0x306e055811488ff 0xb3a60ec0ad08a5) (w 0x32c1554c1f81b6 0x308e3448a3e9843 0x1b4a612c7170da5 0x1a345594c278b9a))) (q (q (w 0x30a62db8ba89567 0xf1a615c41d0769 0x1445514c2d86fe 0x30be18b8c289547) (w 0x14f2618c5b50a29 0x1baa619c5eb073a 0x39c23a4c358bd2 0x30e633c82aa986f)) (q (w 0x5da61dc56d1085 0x5da291c03b0a46 0x25b261ec2ad145a 0x1ba420a85f10d46) (w 0xaaa61fc4730dd6 0x5bc2944c418cf6 0x15fc4244c438ba2 0x311e33f8696988b)))))) (q (q (q (q (q (w 0x11741e580b314b5 0x312e28385289893 0x1c34626c5930d2d 0x3240388108989f) (w 0x1624283872a98a3 0x2aee1248aba98a7 0x3156168817b15d9 0x313262bc1a314dd)) (q (w 0x10a43094c4d8e26 0x316e02d81a898b3 0x317633f85890d2d 0x313220bc4170835) (w 0x106e33685cd1296 0x1bba62fc67d1669 0x264c38086ff1576 0x318e1bf851898c3))) (q (q (w 0x28b2632c5030ac6 0xc9450d4c678166 0x31a606a8ab89437 0x31ae281855f0a2d) (w 0xae2636c49908b5 0x19a2637c13d027e 0x2ca2638c66d0a0e 0xa1c5d54b29862e)) (q (w 0x31ce23682a70556 0x1b9a63ac36b127d 0x12244454a05940a 0x111427f4c7598ea) (w 0x21b463a888e98ef 0xb9c0b482a690db 0x1a142ff86fa98eb 0x206040892e98f3)))) (q (q (q (w 0x1c0263dc1bf0aa5 0x87c0b94c7d89d2 0x3206305855a98ff 0x1b6a641c52508d9) (w 0x572642c6730996 0xbac1554c878e8e 0x317e3838c5e9913 0x313a644c66f1911)) (q (w 0xc0c37f4c4f8cda 0xc5c54643098612 0x32361a186e69917 0x1782253c4a70229) (w 0x17342944c8f8802 0x324e1c9852c9923 0x18341ad4c95939e 0x32661a182ba992f))) (q (q (w 0xa842944c9b84ea 0x1bec5fd86fe993b 0xa6a64fc67d17f7 0x1fc4974ca18166) (w 0x309e3388c269947 0xab2652c2750c91 0x113c0584ca782d2 0x32a607680c1050e)) (q (w 0x18f25edc5cd17b5 0x88c2f14cab8476 0x32be283852c995b 0x2a6a271c4e31341) (w 0xd0c1b349a18ce2 0x139435784aa9537 0x280618c8a009963 0x1892659c2210bc5))))) (q (q (q (q (w 0xc5c3624cb584b6 0x32e618b8298996f 0x32ee221807f0135 0x1d8265ec32912d1) (w 0x14aa3b0c8971002 0x6b42ce48978296 0x3306302863e997f 0xb52626c66d1899)) (q (w 0x31fc2934cc38516 0x31fe32886630a5a 0x5ac662c19b03bd 0x1b6c2da8626998f) (w 0x332e19b83669993 0x333623b813108e5 0x223c244888b06d6 0x33460598108999f))) (q (q (w 0x1c5c4b44cd388ba 0x173438486d299ab 0x2e8266bc6710d52 0x1a5a66cc515095a) (w 0xb5266dc66b0e26 0x19ec1564cdd8336 0x9341b34cdf81a6 0x163466d4ce1866e)) (q (w 0x339625686da99c7 0xa0c673c6790559 0x5a406082ac99d3 0x139c37d4ceb8cf2) (w 0x2ef62748bbc99db 0x5ca677c74f0321 0x4340584cf1843a 0x1e143a8410d88a2)))) (q (q (q (w 0xb6c1554785886e 0xb6c0b48ce899e7 0xf5c21c8c0099eb 0x643cc4c018e22) (w 0x33de45a8015001e 0x33e606080cf0f31 0x33ee05f80c90f31 0xaf419c809f1381)) (q (w 0xaa267ec2b9181a 0x18e267fc169050a 0x1b644eb860304c2 0x65c13081e09a03) (w 0x341634682d09a07 0xed2683c6850aa1 0x34262a985550d16 0x342e1fb849907a9))) (q (q (w 0x15624efc68d13bd 0x5ca686c5ff0d0a 0x1cac10d8d0f8076 0x25a4369865d0a52) (w 0x632688c7130b9a 0x344e29e85410462 0xf0a68ac5071425 0x16f421a86bd07e6)) (q (w 0x30ce2b48c329a2f 0x2f5e10189d717ad 0x346605a80b70e61 0x138e25b844d09c5) (w 0x346e2b6857f11e5 0x80a611c9931845 0x1b4c1108d1d85f6 0x1cc46854d1f8dae))))))) (q (q (q (q (q (q (w 0x1b0414d86bf004a 0xac0ec4d218532 0x225414d402b8066 0x348e18d86c0912b) (w 0x3452692c0cf1459 0x83c3624d158b16 0x92c21686129a4f 0xc6c69382989a53)) (q (w 0x7c40fd832e9a4f 0xaf402584769a57 0xe842a04d2d81d2 0x34c624988109a5f) (w 0x34ce09d813f1971 0x15843fa8cf51029 0x96c59f4d358ade 0x11e61cc84789a6f))) (q (q (w 0x2ae269cc0eb0f21 0x3bc0758791019e 0x8540ec4d3b8506 0x319e633845a9a7b) (w 0x34be0a0813d1a5d 0x34fe40c85e90a7d 0x11b46a0c4ad1279 0x19ec06982ab061a)) (q (w 0x50409f86489a87 0x3645884d458d36 0x3dc4b74d478cf6 0x70c4c982d092df) (w 0x207c09c82ad145a 0x352616d86890506 0x4e416d8c150fa5 0x35144188689103e)))) (q (q (q (w 0x35c3e94c158cf6 0x2b344c98ada9a97 0x207c09c8d4b145a 0x2b6e33d86890506) (w 0x11b428e84ad14d1 0x28b4186852302ee 0x31c22582ab055a 0x1a241418adb0f22)) (q (w 0x305433d8d451062 0x1f4a28ec80905ba 0x167416881a1180e 0x4e45168ab91326) (w 0x1a246988283103e 0x19ec28e80d91a92 0xb746a288311012 0x147669b882481b3))) (q (q (w 0x148e0a0813b18c5 0x34ec5668a1b0fa5 0x4e429188150cf2 0x3514418855d103e) (w 0xb5206cc2dd01b2 0x33c3c8819901de 0xa0c3448d490182 0xb6c06c882d0cea)) (q (w 0x2b6e291881494d3 0x161c40c8c190c79 0x123c4048adb0b9a 0x2cfc12687b9088a) (w 0x15740a0813d0e2e 0x147440880d9105a 0x120c406451d8aba 0x20642918aed1012))))) (q (q (q (q (w 0x4f42ca858f102a 0x34fa3dcc8110aba 0x20942ae8141027a 0x14743fa8a691062) (w 0xb6c0678b1294d3 0xb543468a6895b7 0x1e440cc80ef0f72 0x2b6c16d82830182)) (q (w 0x364416851d0fea 0x1ee44c887d28f73 0x20b428e87f505b6 0x3bc69c40d981b2) (w 0x1b6c2da8b5a8a3b 0x2a9422d882d095a 0xa940b488150ac2 0x1bc16781df066e))) (q (q (w 0x33c40487910332 0x20a405980d30182 0x192c16d80d91a62 0x203434488310caa) (w 0x1ee634688190d1e 0x34d43478d2f1019 0x20a43dc868d1032 0x33c58847b99a62)) (q (w 0xa0c32587b90a3a 0x28843e947b985b6 0xa9c0ef819314d3 0x1474067816700ea) (w 0xb6c06c881f0272 0x78c10a8d1c8a3b 0x4e40b38075054e 0x29a41534b11903e)))) (q (q (q (w 0x147455f881f0272 0x2c2534c2db0f72 0x80c1818ab70ca2 0x1e445348161159a) (w 0x36440f81391622 0xb540cc82b1157e 0xb6c3dc82830a3a 0x30406787908273)) (q (w 0x147416a81990272 0x4e616d82830f72 0xb60b3802d03bd 0x1c1428ec4d308e9) (w 0x1ee60d08a808f23 0x20a409c85850fe9 0x111404c481f9a62 0x42406587d294d3))) (q (q (w 0x4ec09e81b900c6 0xb7409c87f5103e 0x18e438888109503 0x20c469788190bfe) (w 0x93412d8941104a 0x205440685170b6a 0x2a0406d8d3b01e6 0x3640a0813b05ba)) (q (w 0x4e43fa881f167e 0x4e62c08d3681b3 0x28d240fc6670559 0x1a1451f4a8182de) (w 0xd046374b118bfe 0x1b6a06cc0d90ffa 0x1c3434b4b13861a 0x10041c94b3f8b32)))))) (q (q (q (q (q (w 0x1c1432f848096b7 0x30662e386be982b 0xed25f0c19717c1 0x34762a98c6f884a) (w 0x34d6077806f0211 0x1fe2697c56d1a5d 0x284a699c0d91a66 0xe645324d379a3a)) (q (w 0x34ee2ff80369a73 0x345269fc28905a1 0x12b44fe4d458732 0x148e2bc852293fb) (w 0x352638b8c27102a 0x266a6a5c4c70fa5 0xd243754d4d861a 0x1d5c6a7c5ef09b6))) (q (q (w 0xfcc25a87890d4e 0x7ac22d845d0936 0x3524412881d1002 0x4fc32486991a96) (w 0x7ae699882d0282 0x1a9e20382230bc1 0x1b5c36c81270ce2 0x4ec09f8299061a)) (q (w 0x347209dc0d90ff2 0x1a3468a85070b16 0x148c40c88150336 0x1fd41708d351a5e) (w 0x20c44f587fd0272 0x7ac059813b0e16 0x352c6a488250fa6 0x34cc416846f027a)))) (q (q (q (w 0x50409f86490d32 0x125206cc0d90ff2 0x36409cc45508de 0xb9434b40d99052) (w 0x34c406c413b8d06 0x4f626386d681b3 0x364404848f1021 0x4fe350864881b3)) (q (w 0xda0a0c68d0f71 0x16342ff86970c9e 0x163469d41eb8e1a 0x1ee61868b488a47) (w 0x1b623e9c03b0725 0x122440847f58baa 0x1df206cc0d9101a 0xdb43bb477d86da))) (q (q (w 0x1dee1b6877a8eef 0x32b2282c36d0a09 0x19ac5f447f9880e 0x200630f8b8e8ffb) (w 0x33e2404c7091621 0x1a140f5480d81a6 0x20462b08ad083d7 0x2c9240ac5611581)) (q (w 0x19e450d48198d0a 0x20963388bda903b 0x106a414c67f18e1 0x1a3c4b7441b8e26) (w 0x20c62c78d02905b 0x33fa4b7c5a51a15 0xb9c6754a1b8cf2 0x2c462c78be095a3))))) (q (q (q (q (w 0x2d3a592c2e11a69 0x15845c44b498abe 0x2dbe30f8b6e969f 0x2ff25c1c4b11705) (w 0xf8c6004b8f8d52 0x201e1f0880697b7 0x2d02598c64b1661 0x1a245df4b418b4a)) (q (w 0x2f8633d8c06977f 0x2d725f4c67b18e5 0x19b46884b5d8ae6 0x2e961038ba497fb) (w 0x318254cc6871531 0x1a145d94c018d12 0x301e2c78d009767 0x15562aa86570ab1))) (q (q (w 0x2b422acc67d189d 0x159459c4ad1850e 0x2e3e3838b8e9673 0x2ff2627c3ef176d) (w 0xfbc2e14bfd8b26 0x2ede2588bb68b87 0x276a630c1530465 0x131c65e49db8a06)) (q (w 0x2e6432f8c8298e3 0xca426586d70db2 0x645f24c7381ae 0x11b401d8c0a97cb) (w 0x25f45cc86d90cbe 0x19cc26580d70652 0x30ee2c28c3a9907 0x2222656c56113b5)))) (q (q (q (w 0x1ee64488a070f72 0x1a9c0934cbd8af2 0x1bea67cc6d919d7 0x1934325860b09d2) (w 0x27c5c289c099ff 0xa7414c822905e6 0x9d44ea82bd036e 0xa624e0c0d9030a)) (q (w 0x9d44e081b70412 0x7c14e49c1830a 0xacc43682751382 0x34063bd86489383) (w 0x26fa681c1590539 0x1c4463b4d0b8e16 0x1a0c171869698ef 0x34be0c282bc9a23))) (q (q (w 0x5dc092800b0229 0x12f44be4d3195d6 0x166466d4d338d56 0x34ee20086d89a6b) (w 0x14a46a4c3ff0fa5 0x173420d85271a97 0x354e2cc8d109aa3 0x36412e87611719)) (q (w 0xbcc17a82b88ec3 0x274e4e9853e971b 0x14f2114c22b0452 0x355e2818d558742) (w 0x19a25d8c8e51761 0x1b626acc6a90d12 0x2ec26adc5d5064e 0x2b826aec4b70986))))))))) (q (q (q (q (q (q (q (q (w 0x26fc30382211a3e 0x1b4c2e98bb109ca 0x23945de8d5d12c6 0x33e26aec6a9102e) (w 0xb9c6104d5f898e 0x1bc0cc81de9ac3 0x1a1c22684809ac7 0x359e25784589acb)) (q (w 0x35a6070827d0579 0x35ae2588a1108b1 0x2e26b6c2310bf9 0x35be06c87230e72) (w 0x239a6b8c20702bd 0x15526b9c57f0af2 0x3ac3db4d758c1a 0x35e64e58a8c9aef))) (q (q (w 0x156c538c5af14e1 0xb8466e4d7b8d0a 0x26fa6bec6530c96 0x3a46b74d7f8e0e) (w 0x131c36d4d8181c2 0x1a1c27384809b07 0x10fc26284fe9b0b 0x89c11886249b0f)) (q (w 0x33ce1418cf29b13 0x25b26c5c3190d81 0x146428b83f50b76 0x13543724d8d81b2) (w 0x24c43734d8f8d42 0x135426d896c9b23 0x15e41e14d9381b2 0x2bdc2ed86d29b2b)))) (q (q (q (w 0x29fe06c8a7e95ef 0x2cca44dc0d91135 0x3643914b3381b2 0x1e06c80068e47) (w 0x1cc2393c0d90e4d 0x364394473181b2 0x1cbe06c872e8e53 0x1d7a3aec0d90eb9)) (q (w 0x3643ac475f81b2 0x1cb606c872c8eb3 0x25b23aac0d90ea9 0x3645e6496d81b2) (w 0x7be06c81ee979b 0x30fa5b9c0d916e5 0x36467e4c3f81b2 0x225606c889499fb))) (q (q (w 0x3462690c0d91a41 0x128427740d981b2 0x346618b893c8943 0x365e24884851195) (w 0x3666037819903c1 0x23ca6cdc0770f7d 0x354a6cec5ef0be6 0x3244504d538e26)) (q (w 0x249c16a4d9f817e 0x66c662892900ea 0x1d440c74da18d1a 0xb844414da38e5e) (w 0x369e397875c9b4b 0x1e926d4c3a50a81 0x39423a47a58e52 0x36b649482d49b57))))) (q (q (q (q (w 0x141c0cd858b0aa5 0x23040a9883c9b5f 0x36ce03b81d89b63 0x1ab416a81930405) (w 0x1d2a6dac6550cc2 0x22126dbc15d0e5e 0x36e668886970cfa 0x6363ac874f0319)) (q (w 0x318a6a9c66b1aa5 0x19fc47c4dbb8a06 0x543db4dbd8cfa 0x36fe46b8019001e) (w 0x34ea6e0c73107a9 0x54c14e4d3b87fe 0x78401781da9b87 0x26a633089a8805f))) (q (q (w 0x37161118221024d 0x155450cc1451431 0x372616e8abe9b8f 0x372e3ab87890965) (w 0xa6414d80251b6d 0x1b9420786209b9b 0xe6c2394dcf8bde 0x1dea6e9c4db1ba3)) (q (w 0x37561d083a301b2 0x375e0f881fb0659 0x28526ecc1570531 0x27c6b74ddb85b6) (w 0x377e11585f89bbb 0xb3c57e819313cd 0x33c16e8ab893cf 0x378e4c987049bc3)))) (q (q (q (w 0x33726f2c3791b81 0xb6c6a34cdd8d1a 0x379e0cd855a9a8f 0x16b42d986710da9) (w 0x149c3e985289bd3 0x37ae2d885ad07ba 0x1b526f6c68d1b5d 0x37be2d685b30ce6)) (q (w 0x23926f8c0530769 0x1a345914df38a56 0x37d62c385529647 0x31ea6fbc1530379) (w 0x31ee2d885af039e 0x37e62a9805f0aa1 0x156a6fdc5b10b5e 0x16c42d781a314ee))) (q (q (w 0x37fe06587ea9bfb 0x1b52700c0f305a9 0x380e2d685b30cea 0x1daa6f7cdef1209) (w 0x2752702c0eb01de 0x19442404e07830a 0x382e34d892a9c13 0x1b9c48d84d914fd)) (q (w 0x383e168887c9c1b 0x134c4638c3710f9 0x1bf438086870d12 0x25b2708c5af0b66) (w 0x6140dd4e138b7e 0xb4462d82d29c2b 0x385e34286fc98b7 0x156c16c839913b9)))))) (q (q (q (q (q (w 0x32143f549dd8d1a 0xe41c94e19920a 0x14a468785269c37 0x16c42d681f71a1f) (w 0x387e06481089c3b 0xed2710c0e108e9 0x33c3b54e2381de 0xc341574e258182)) (q (w 0x111431b4e2786ce 0xd9a714c8d70e32 0x250c4634e2b8692 0x1a34345887d1c5b) (w 0x24242d885511c5f 0x16b422286370e22 0x7dc136826f0b5e 0x38bc4844e3183fa))) (q (q (w 0xf8c23783b49c5f 0x38d624488c69c67 0x38c47178dfb1c66 0x16bc22286370e22) (w 0x7dc136826f0b5a 0xdfc6f94e2f83fa 0x235a6f9c5ad06ee 0x122446b4e2f9c5e)) (q (w 0xc3418b8dee9c63 0x134c26f8bee9bdf 0x103c6e04e3388e6 0xf0c04f83ef0932) (w 0x117422c847308ee 0x38de44c85a306fe 0x38ce46383991c65 0x2ea46b780a3174d)))) (q (q (q (w 0xa9c33a830d120a 0x117422c80b3055a 0xb7466f88b506fe 0x54c03288630506) (w 0x6dc0dd814b0042 0x38c4719855b02f6 0x22642d885af0d1a 0x18cc2ae8847049a)) (q (w 0x9bc717858711ca 0x35ba719c1fd03ee 0xd0c4844e399132 0x9f40bd82bb1af6) (w 0x208c0fb8d6901c2 0x241271dc5b10402 0x38e44488cbd062e 0x1941bf845d1c76))) (q (q (w 0x38c44634e3980ce 0x18cc2ae8e391c77 0x16344808e3310fa 0x9bc717858711ca) (w 0x38e642381fd03ee 0x11741a180b31c4d 0x218c325865b1212 0x52c0a9855b1af6)) (q (w 0x38e40dd81bd02f6 0x16c410088230b5e 0x38cc43e855d049a 0x161c472837f108e) (w 0x7f40fb826f1c5e 0x19c71b8e3a9c4f 0x211c1bf83c700ca 0x161c4728e270732))))) (q (q (q (q (w 0x15740fe81f704de 0x37bc14c4e279c5e 0x385a6f7c27502a6 0x16cc54d89091996) (w 0x21f4319824d0b5e 0x7dc1378e2f1c66 0xd6c70b4e3783fa 0x38cc10085af0b66)) (q (w 0x7dc1378e2f0c66 0x130427f4e3983fa 0xd0c48d84d311ae 0x24143f58e391212) (w 0x218c71b830d1c06 0x21f471388b51bde 0x18d42c388e51c66 0x211c1378e2f0c66))) (q (q (w 0x14a231ac1fd03ee 0x8040fe88e512be 0x2c8a4afc5b10b5a 0xa9a591c5b10b5e) (w 0xcdc1b3830d1c4a 0x16bc2d986850e0a 0x6fc0e2819d049a 0x4c415f4def8c6a)) (q (w 0x2424713c3431476 0x24226f7c17b1bde 0x154c342868b1c5a 0x37be2d885af1bde) (w 0x1fac2a9864b1b05 0xc3418b817b120a 0x16bc2d9836713aa 0x38b612685b10b5a)))) (q (q (q (w 0xd0c48486850e09 0x38be2d785b3066e 0x235c6f78e2d10c5 0xdfc6694def9c5e) (w 0x1fac06d8c85116a 0x9d418b82bb120a 0x334e18685ad0b66 0x218c716cdff054d)) (q (w 0x75c63d8cd31c67 0xc342c588e503aa 0x93431a8def06ce 0x360c3f54c7b9c5e) (w 0x218c669c317120a 0x73c325865b0552 0x7541b3830d18f6 0x9342d685b31bde))) (q (q (w 0x31ee71788d70c6a 0x218c1b3830d19a5 0xb3c3298283066e 0x38c41da805d1bfa) (w 0x66c591855b03aa 0x235c63d887d0d1a 0x16b41f185af0b66 0x31ee31a824d0b62)) (q (w 0xe64669c4d308e5 0x37be1d988c718f6 0x36343a6820d0ea9 0x17c432186a1031e) (w 0x1bac4b080470bde 0x28ec4998a9b173a 0x93444c85a30686 0x31ec26981ad0a66))))))) (q (q (q (q (q (q (w 0x23f42c588e50aba 0xed26fec6350b1e 0x31ec1f18def08f6 0x16bc3468de688f7) (w 0x37f44844de78b62 0x16bc0fb85551af6 0x21f42d882011046 0x24226f7c6351bce)) (q (w 0x5ec0e38d07137a 0x16bc6f3887d1bde 0x31ec26986350b62 0x30344b6447b88f6) (w 0x1a841f882111822 0x18945dd86450c86 0x159c2f4892b1592 0x23c412688990b46))) (q (q (w 0x1f3231ac34308f6 0x18d447e89bd84d6 0x31ee1268a9b0c6b 0x17a449586431aa9) (w 0x9ac47e85671bdf 0x37f623d88f10f9a 0x21f43478e37918e 0x2a7c4784c7b98f6)) (q (w 0xd2463d4e3988f6 0xc346b087ea98f7 0x1a241a0887c9c77 0x38fe63d89091c7b) (w 0x93471f8e3b06cd 0x386271fc64b0cb6 0x16b42d9830d062e 0x9c05a87289c33)))) (q (q (q (w 0x218a720c45b08b2 0x231c43e8e3f161a 0x31ec48486870d12 0x149c4fe86da98f7) (w 0x386448288b50ce2 0x16b42d9830d062e 0x9d470749fd8b62 0x52c0e5829904e6)) (q (w 0x249403c83929c1f 0x2cc25687eb024e 0x22d4197845d08b2 0x14ac33b867106ee) (w 0xd9c19b8e0f0a52 0xf7410081f713fa 0x31ec12685b10b5a 0xa5c22e4925851e))) (q (q (w 0x23c428185610a32 0xdfc70c88b508f6 0x24944728e19116a 0x16cc2738704924b) (w 0xd244844e0f8b5e 0xd9c19b88d71c1e 0x249663d824d124a 0x134c70cc12f08e9)) (q (w 0xcdc1a489090e0a 0x242271fc5af0b66 0x131c36c870b1bfa 0xc3418b87eb120a) (w 0x9342d68e3f06ce 0x231c721c8d71c7f 0x1daa492cc7b124a 0x37c398476b82ce))))) (q (q (q (q (w 0x10443c88dab07aa 0x188c34e802907e6 0x2a3463586c50c4e 0x23f448285b716ba) (w 0x134c27787110e16 0x16bc2d986fd0e0a 0x22642d183e707c6 0x140c4638c7b049a)) (q (w 0x332c23d88f10ac2 0xa0c1684c6b849a 0x2a6c43e82db1997 0x934635890919c2) (w 0x31ae492886318f6 0x257e472867912bd 0x1e42670c471057d 0x16cc43e835b01ce))) (q (q (w 0x242410081fd0b5e 0xb5416b8e049b57 0x1fac56b8dab05b6 0x218c3298675120a) (w 0x11944d84dab861a 0xa0c67982d50cd2 0x11962d885b305b6 0x38ec4d8c2731275)) (q (w 0xc346d5846510fa 0x257c63d88c718d6 0x145a232c92510c6 0x235a635c20d0422) (w 0x7f4484835b1c1e 0x18d631a82b30402 0xa0c416876b03bd 0x18d41b3476b85b6)))) (q (q (q (w 0x1daa31ac24d0682 0xb6c14182d501ea 0x218c63d863510fa 0x380231ac465124a) (w 0xc34716476b8506 0x1dac43e834106ce 0x119431a81d3039a 0x93463d892510c6)) (q (w 0x3cc17082ce839b 0xd9c19b834110fa 0x1a1c67641d3849a 0x235a232c5af0b66) (w 0x1dae48086358926 0xc543af41cd839a 0x136c690482d861e 0xab40658332924b))) (q (q (w 0x8040fb8c7b8552 0x348632982d099db 0x381613b82791665 0x9b42d685af1c51) (w 0x7f40fb81cd04de 0xa7433c88629c1f 0x52c04f80a50a4e 0xdfc6f9872911ca)) (q (w 0xf0c032806706ee 0x1d6c3c184370792 0x11cc6b584d50ef2 0x123c45a84771ba6) (w 0x16c42d685a30742 0x15bc34d88d71132 0x235c71a847b11e2 0x14ac40888e49be7)))))) (q (q (q (q (q (w 0x38a62d6814b0362 0x18dc38b8df31209 0x235c2d785ad088a 0x9bc30b8e0f1202) (w 0x211c0fe81f704da 0x2df44d94df3839a 0xdfc4ed4e0f830a 0x111438886369c5b)) (q (w 0x242446b85ad0b5e 0x734136826f1be6 0x11da0e6c1fd03ee 0x1d62136c3ab01d2) (w 0x12bc35e4df38e8e 0x123c1c94e3b8d3a 0x2ba40844e4587ba 0x391400480390912))) (q (q (w 0x19e4297870b19da 0x422574c5b10b5a 0x1a241684ced94ca 0x2bec14d887d04e6) (w 0x231c1d08ced0166 0xc5c1b3833703a6 0x7542cd8ae910c6 0x9bc48281d7039e)) (q (w 0x7dc38786330e16 0x11ec478824d03fa 0x1bf20e9c8d7039a 0x2bec19b887d0d12) (w 0x16bc2d9831706ce 0x39142974ae9849a 0x16c42d68679019e 0xcb408d86d29c8b)))) (q (q (q (w 0x2ba44828de90ce2 0x33b40598e4510c6 0x16b410085b303ee 0x231c23d88f10742) (w 0x75c0e781d508ca 0x46e46b81d3039a 0x9cc43e81850571 0x32c15382af05ba)) (q (w 0xc5c43187eb0cf2 0xd9c1868de9120a 0x75e23d88f1049a 0x16cc19b8e3d0df9) (w 0x2df415c4ae98b5e 0x23c443e8b7d830a 0x1bea6f4cae908f6 0x16cc6f4868919a6))) (q (q (w 0x119446383a10b5e 0x46c423847b11e2 0x235c0e981cd0aba 0x1a4c23d859c8237) (w 0xc3418b8e3299a7 0x73c574824d06ce 0x74c0e68cd303aa 0x38fc43141cf8236)) (q (w 0xc3436a8e030c96 0x9342d685b306ce 0x231c0e68cd315d2 0x46c46b81d308ca) (w 0x231a08dc1cf120a 0x19f437d84d3122e 0x74c232811b1202 0x23c42d785b311ae))))) (q (q (q (q (w 0x267c240411b88f6 0xc3418b8a9c839f 0xaaa0e9c5ad0b66 0x9341b3830d1bfe) (w 0x24243258349153b 0x8040fe8bdd0236 0x2ccc0db4bdd8236 0x2f7616e8bdc99a7)) (q (w 0x46c10081fd06b9 0x46c55889089bd3 0x380c6f482d89c07 0x192c0e98e2a9bd3) (w 0x218c12686331bd2 0x46c48481cd17ba 0x38e419b8c1e97bb 0x2f7413781d51bfa))) (q (q (w 0x24040e681fd03ee 0x231c08d89090c6a 0x38c471b4bdd9c62 0x24040fb81fd04de) (w 0x37a608d89090c6a 0x218c54e8dab1535 0x73412681d51c86 0x18d434888c71202)) (q (w 0x21f41a1847b1c62 0x1a4608d890917ba 0xd0c7078ce11475 0x1a444238a9d830a) (w 0x7342ae8bdd10fa 0x46c484847b11e2 0x1b72348ce31118e 0x150c39486e3013e)))) (q (q (q (w 0xe841e381b100ca 0x23943ac852f06ee 0x54c0a6833d068e 0xa6c1b3814b02a2) (w 0xa0c43181d30532 0x9bc3198a9d10fa 0x168c0fe81f7108e 0x93444c85b10b5a)) (q (w 0x11ec47881cd0aba 0x38c4463811b1212 0x74e348865304e6 0x307c43e4691937a) (w 0x37a419b83431c72 0x231c08d89090d22 0x7340e981d51c62 0x71c0df85288237))) (q (q (w 0x73608d85b10b5a 0x1c440e9c6890df5 0x134c0e6826f034e 0x2bb4472867708e6) (w 0x7f42d785b303ee 0x23c41d0811b02f6 0x121446388d708f6 0x756321854a834f)) (q (w 0x46c0bd83a10a82 0x23c42b681a71212 0x121446341a788f6 0x1d7c3d541a7834e) (w 0x11ec2b688f08d23 0xcdc55882d2937b 0x241443e831706ce 0x192c329867113d6)))))))) (q (q (q (q (q (q (q (w 0x23944af81cd10c6 0x7140e3817b049a 0xe844634bdd8236 0x33864088c1f8912) (w 0x23c408d817b17ba 0x1b8c0eb4bdd88f6 0x38a447284730c66 0x231c1c988110a86)) (q (w 0x240a58489183e 0x9bc0d481bb036e 0x7dc4de8bdd108e 0x5ec12683dd03fa) (w 0x69c23d88f10236 0x1c4457481d6834f 0x15bc0db826f0296 0x9340fe81f7035a))) (q (q (w 0x69c484811b02f6 0x1c120ebc47b11e2 0xd9c19b8ae909ee 0x9342d785b313fa) (w 0x192c0e381a71212 0x46c0eb8847039a 0x211c0e3895f10c6 0x3384472811b03ae)) (q (w 0x11ec478811b02f6 0x52c14c411b91ae 0x71e2f6896c834f 0x1afa08dc11b0ed5) (w 0xd0c70541cd8d36 0x21f40bd89ea83af 0x16c42d78b230aa6 0x11ee0a5829e84df)))) (q (q (q (w 0x211a319c30d06cd 0x305c28a476b92be 0x9dc14c495f8a32 0x2f7613d82b8937b) (w 0x11ca60bc37f1acd 0x1e6a670c3a109aa 0x1cbc5e64dab8e5a 0x53c12a81bc9bd3)) (q (w 0x1e063c084369bfb 0x380e0aa83870a31 0x382e0c383ab1021 0x189a714c33d1775) (w 0x360a718c5b9189e 0x16b42d986750652 0x38de636896c9c67 0x1d6471cc1830e51))) (q (q (w 0x38fe12d86269c7b 0xcdc721c25b06cd 0x1a7424c86bc9c8b 0x1a7c18986be9c8f) (w 0xfc61f885ca9c93 0xac2725c5f10eb1 0x8244b64e4d85b6 0x394602e83b49c9f)) (q (w 0x2d72729c69b13ed 0xd9a72ac50306fe 0x396618c8e5784b2 0x74a72dc7210df9) (w 0x74e2d785b30e16 0x25b21bdc37b0785 0x19c42974e5d84a6 0x23c272fc5b10b5a))))) (q (q (q (q (w 0x12c3984e619bce 0x39963aa874c9cc7 0x1882733c3ef0c4d 0x39a62de86bd07de) (w 0x63a735c5b70c41 0xcf43ae4e659cca 0x96c3194e6d868e 0x2a16542892a8c67)) (q (w 0x38ce4828e330fd5 0x20447128cf511c9 0x18d4480817b0332 0x38d456b8e329023) (w 0x5ec68488f09c4b 0x23942d089e51c5a 0x18d42d883e30b5e 0xe4a684c617108e))) (q (q (w 0x52c2298e5f0016 0x5ec16181b70cd2 0x38742cf868d0ab6 0xed445a8d090ce2) (w 0xf742d785b3091e 0x18d42d883e707c6 0x185c170884710c6 0xf9e06487ea8587)) (q (w 0x1c5c31e84450f99 0x342608d85ad0b5e 0x5ec478868d0aa5 0x23942d089e51c5a) (w 0x123c1c988b51cbe 0x18d42d883dd0b5e 0x241eec8fd108e 0x360c33881750586)))) (q (q (q (w 0xd241b3830d0fd6 0x211c68488fd04b6 0x16b42d981f705c2 0x241446b8e2510c6) (w 0x5cc1ee417588de 0x218c0fb81ad04b6 0x2b1449542c38c2e 0x35542a1864302f6)) (q (w 0x296a1eec5e9183e 0x96c16181bb07ce 0x156c6f3817b108e 0xed41ee88f10d1a) (w 0x38942d883e30b5e 0x342448243e788de 0x1bc0bc81d88fd7 0x1a340d18dfb0b16))) (q (q (w 0xf7416188f1108e 0x24712811b03ee 0x24140ba8ab107ce 0x5d646b87eb11fa) (w 0x235c7128af910c5 0x235c71a817510fa 0xb0e042812682eb 0x235c71a8ad702e9)) (q (w 0xf7620a83d482eb 0xf9e1cc8c1f1cc1 0x1fae167817b0a85 0x1f3438884450a91) (w 0x6ec0d4825b11fa 0x16b40fe806300a2 0x1526423817b0236 0xf9c66e881111e1)))))) (q (q (q (q (q (w 0xb7416a81090a92 0x35ea2a4c6890506 0x1e441da88f1059a 0x152406d80ef153e) (w 0x16cc0fb86891bfe 0xf8c10088230b5e 0xf8e23789090b62 0x1c2c2a4c35b1c21)) (q (w 0x37aa3c8c20103fa 0x167c72a88e50cf2 0x22d431a890111e2 0x1a14604481191fa) (w 0x16cc38884f71022 0x123c10081fd0b5e 0x8040fe85489023 0x15263c889051022))) (q (q (w 0xafa3c8c0770f99 0x134c7178d7b02f6 0xe6460f847511e2 0x1e440848ced01b6) (w 0x21f46ff854905ce 0x80441181f707c6 0x5d446b89090b62 0x23c42d08d0683ef)) (q (w 0xe6460f83e70ce2 0x13cc239863d0da6 0x16cc0e984d309ea 0x46c2d885ad0b5e) (w 0x38441ad870b0c6a 0x74e10081fd0e16 0x13dc47e8e450e09 0x7f62d785b30e22)))) (q (q (q (w 0x13d412d863d11f9 0x7f45748bef06ce 0x242408d85ad0b5e 0x211c1f38ccc83fb) (w 0x7f6484868903fa 0xc5c0fe8b0d10f9 0x5d448481d3120a 0x38d446b81f710c6)) (q (w 0x15e43b5417591ae 0x157431a89010b0a 0x161448041d382ea 0x24020fbc1750c6a) (w 0x7f60ba86350ada 0x2a6c6e682070531 0x34b415d89fd01c2 0x9d444c857311ca))) (q (q (w 0x18d448081d310c6 0x23c4591887d0686 0x15740fb884703fa 0x384492420182ea) (w 0x27ac15d891b008e 0x1c5c482869b062e 0xd0c10088fd0c72 0x22642d685a30b5e)) (q (w 0x21f413a88d70236 0x211c0fe88f11646 0x218c0ba855d03ee 0x1a2c137411b83a6) (w 0x7f4478811b118e 0x5d42ae81f7108e 0x21f208dc1d310c6 0x7dc4238b23127e))))) (q (q (q (q (w 0x46c4848d070732 0x16bc0fe88f10b62 0x23f20e9c1750aba 0x231c23287110afe) (w 0x5d408d890903a6 0x46e31a890111ae 0x27dc0bac6430a7d 0x1d470f41d38bd2)) (q (w 0x7f60c18d6e83ef 0x1ca2100c4791af5 0x6bc4ea426f81d2 0x9cc5e043e386ce) (w 0x36a21f3c299036e 0xc41c94465830e 0x15261c0846088f3 0x6e22d1c2110c4d))) (q (q (w 0x16b60a985031382 0x18922d7c0b70e51 0x37722d8c419081e 0x11d423985b38092) (w 0x5540de4635999e 0x1e4601481bc8ed7 0x11da3e6c70b1669 0x10423b43ab8756)) (q (w 0xca409e48118376 0x2e7c22c413d8e2e 0x126c3244823870a 0x218e20a8bfe908f) (w 0x12d243ec4db08e6 0x12d23c5c7670f16 0x12bc5e443d187a2 0x22d62e286be9133)))) (q (q (q (w 0x6e40de82270321 0x235e02581b8918f 0x31c2472c7890969 0x237c48788f18e2e) (w 0x1a7c60c48fd91da 0x12bc3ab896d0f36 0x241634f86be9203 0x57c0dd81e50321)) (q (w 0x23920f2c8c71ae2 0x792472c7571202 0x1c9c397874d0e96 0x245447e87f29213) (w 0x6e46b881ba924b 0x1a3434488f89383 0x14ec37549f785aa 0x27f600c88028a77))) (q (q (w 0x25b2558c3d30969 0xdac5ff8b9b082a 0xa063978280958b 0x27f6007801513f9) (w 0x2ba618a8157053d 0x1ba4375849b07b9 0x2b121eec72f1cda 0x2b165ff891b046a)) (q (w 0x22d24eec1a313b9 0x51456648b58632 0x46c16e828313ee 0x2e7e06087b69647) (w 0x1d725f7c325165d 0x1d3c0f24c0984f6 0x30663ab87790e86 0x264606582dd1321))))))) (q (q (q (q (q (q (w 0x307e32482b51381 0x1dec3a1875303c9 0x2f9c2aa45058a0a 0x192424d8c1897cf) (w 0x141648480a50a0a 0x1dec3a5849b183d 0x384398872f07aa 0xe6c1de83a10a0a)) (q (w 0x141602483f3199e 0x309a60cc2dd1349 0x21943858c1f8d52 0x216c434886b10ba) (w 0x11d41c0850498e3 0xc44472450588e6 0x2412472c4af12da 0xe6c6e04ced8622))) (q (q (w 0x141422e4d098702 0x2cf2282ca7308b6 0xad443d4d7184b6 0xaac0a582dd0372) (w 0x1afc065830d055e 0x1c4460f89030fd2 0x2e6c4838d7111f6 0x169422d84ad08ea)) (q (w 0x16a432482730cf2 0x218447183bd0b56 0x1174539850511aa 0x1cc41ee42b588e6) (w 0xe9c0c0896c87bb 0x379e67787588a0b 0x37ae3f989911109 0x30d23c8c0230f21)))) (q (q (q (w 0x155a0e9c1d3158e 0x7c5d74ac78346 0x7c01281bc975f 0x9543488dde9bf7) (w 0x8c431a8dfb04b6 0xd0c3758a3b082a 0x2e745cd8473153a 0x37fe16e88829477)) (q (w 0x1d3c46383490a75 0x6e412782550eb2 0x12400f80251bf6 0x2e6c5ce8a3b1bba) (w 0x11cc02482b5199e 0x1c2c4d3453b88ea 0x28ee35488750fb6 0x2454708c2831831))) (q (q (w 0x1e041e54e1d9106 0x16a43244e1f8736 0x10543104e258b56 0xc5414f4e2f881a) (w 0xd7c51c4e33829a 0xa414e829f037a 0x8c43ac4e358046 0x1bac14b8315036e)) (q (w 0x1cbc5e6834906ce 0x333c05b80b50e52 0xfcc71a83dc9cbf 0x2a6a1eec45d1c66) (w 0x1cbc3ac8bcd062a 0x82414f4e358e52 0x2dac3ac4e61829a 0x1a841ea4b6b9cc2))))) (q (q (q (q (w 0x398637586e9082a 0x1d640a683bd0379 0x2e745b58e6106aa 0x2dae10581bc86ab) (w 0x93c1af875f1cc1 0x1a8420a878a86bf 0x6ea736c6e90dd6 0x1d3c1de83a10322)) (q (w 0xd7c73683470eb2 0x34241a6899c86bf 0x8cc0a9814d0a62 0x11cc024827501c2) (w 0x116c22e83f308ea 0x9e41af829a9cdf 0x39bc5ce8e3307ba 0x11d42398049199e))) (q (q (w 0x11741f98b9b0d6a 0xc1ee4e7188b6 0x124667845b1ce2 0xe5cd847508e6) (w 0x4fa72fcb9d1cbd 0xdfc1bc8d091baa 0x5f471a413f816a 0x1246678b9d13d6)) (q (w 0x2dc5cd847508e6 0xa71ac53b016a 0x12429d8b9b1cbe 0x2422001c47508e6) (w 0x39ba484c02706fe 0xd52737c23302a2 0x1ca422d845d07e6 0x11d423980490e62)))) (q (q (q (w 0x17c43754355999e 0xef41d088c69ce3 0x9d40a685309ce7 0x2e741af453182a6) (w 0xfcc23a84730092 0xa6c5cd845b08ba 0x12bc1898ac486bf 0xd5413c829b06be)) (q (w 0x11cc6678151029a 0x2e6c22d845d07e6 0xa7413c83dc86ab 0x1246678b9b06aa) (w 0xd5622d847508e6 0xd7e2d38bff1205 0x11cc1aa80491cbe 0x38d4737435588ea))) (q (q (w 0x14ec001835f06aa 0x141c6834003999e 0xd9a1aac5870bfe 0x1d645e6835f868a) (w 0x126c32482770522 0x1cbc1d08d090efa 0x333c0a881530e52 0x39ca148c04907e6)) (q (w 0x12466787270e9a 0x8c1b281bc87bb 0x38cc148829f07ba 0x11d4239845b08ba) (w 0x1e241cd87568523 0x1df21eec3f3096a 0xe6c1d0853b8eea 0xf7435c8ac58c92)))))) (q (q (q (q (q (w 0x37c14843dd87e6 0xc5c481429188ea 0x23ec3888c1f16be 0x241c42a88e31ae2) (w 0x12b414885a511aa 0xa4600182b508b6 0x333c24d8dd50c91 0x1e4a15ac29502a6)) (q (w 0xa64324830f0936 0xf3e1e78ab09737 0x1d62558c68905b1 0x1de2128c25704a2) (w 0x1f9271ac4b1095e 0x334a72fc8d1098e 0x26f2669c315061e 0xd143ac49bd8626))) (q (q (w 0xef44844e6f8676 0x6d41e549098742 0x39bc25a836707de 0x1e3c0a68297056a) (w 0xad622b8ccf01b2 0x6dc1b383450321 0x12d613b8293179a 0x333c06c82b51736)) (q (w 0x1e3c1e78dd50742 0xf4215acccf01b2 0x1ca415a43cd879a 0x2dc393874d0e5e) (w 0xad6667809f0092 0x171c1b389051799 0xf3e35a8b5f1cde 0xf3c0a684b50531)))) (q (q (q (w 0x103420a83a7196a 0x22642588b5f07aa 0x1ca415a86b5062e 0x1d3406c87a10e5e) (w 0x27c02480b70e4e 0x362451442b5999e 0xc3c2e48759077e 0x2e5c4638317062a)) (q (w 0x2ee444489db1122 0x1ca422b82b502a6 0x1c9c3a680d90f42 0x333c04f8049016e) (w 0x1a945e68366856b 0x38943248d091cde 0x39cc0a68295052e 0x1cbc3948dd506f2))) (q (q (w 0x27c05b87270e9a 0x11645038049199e 0x4a417c42b5856a 0xc15a43cf825e) (w 0xe23a84730522 0x231c12d83ef0f09 0x7c0128dfb0796 0xe8448484590c6a)) (q (w 0xa4404f8ccf0736 0xc23a84730092 0xf543a981908007 0x1e4a148c39b0742) (w 0x14ba15ac49b05ee 0x8ca17bc6710da2 0x1af21e8c0b702a2 0x30dc00144b58c8a))))) (q (q (q (q (w 0x11cc01385b28007 0x16ce667847508b2 0x18d647184dd0f15 0x176c34489931669) (w 0x309c369882710fe 0x1af608d86710d52 0x1d4e385870911b1 0x12b426986350d7a)) (q (w 0x1e1663b87d08c6b 0x333c31a88dd121a 0xfcc63684ad09a6 0x2b9a31ac45d08b6) (w 0x335438b830d08f6 0x1041e4447b8b9a 0x243c23d88de8f27 0xddc31a891511da))) (q (q (w 0x11ee22d845d095a 0x23444738c770f91 0x12b431ac7530d7a 0x275c36c47c989a6) (w 0x342c27f86070c56 0x239c3f28e5f0d12 0x1d4c468881710ee 0x131c3f448e78236)) (q (w 0xe8c684490991aa 0x4c423b8ae786f2 0x24245cdc0b509ae 0x1d4c47386bd199e) (w 0x1af63e4845909a6 0xf5423b80e501b1 0x1f2605a837915ce 0x2e6c22c84ad0f09)))) (q (q (q (w 0x243446e890309a6 0x11ec66786bd11cf 0x1aac5ab447b8006 0x361c27f8c250872) (w 0x173446f84c70e2e 0x23b448787f30ce2 0xc269847b122a 0x1e7c3c683cc88f7)) (q (w 0x38cc5cb85c916da 0x54c22d885518da 0x11dc02288d68d7b 0xf5406c878d81ca) (w 0x1ee23cfc4dd09ae 0x1af4473875306fe 0x1ee235ecccf0006 0x237c28587171612))) (q (q (w 0x11ec35e8915121e 0x1af626f800288f7 0x4d41b3447b88f6 0x235e1f9878a8f73) (w 0x35c422d845d18da 0x189a473c25b0b62 0x399a484c3ed07ea 0x11646eac78b07ee)) (q (w 0x397e2d884d71736 0x3752678c03319e1 0x239a6eac5b10932 0x333c12d8d711cbe) (w 0x11da23dc47b0006 0x2ccc29f48e781ca 0x51c0a282d09cbf 0x2c4e589829a9ccf)))))))))) (q (q (q (q (w 0xe1c4b782790e61 0x116c22e8855053a 0x25be66784dd02a6 0x3402739c6710a59) (w 0xaf415d81850dc2 0x11ee586847a8dc3 0x385a680c37908b1 0x16c42e34e758bfe)) (q (w 0x93c3cd8e7787aa 0x38cc44d87230e62 0xa6c13c829f02a2 0x1945e68be29cf3) (w 0x1cb25f1c77512da 0x171c0dd879b049e 0x11dc65a8041008e 0x2f8c209840f0832))) (q (q (w 0x9dc35f8e7917c7 0x38cc14d8b5f0c8a 0x8da73cc6b5062e 0x39e273dc1b50362) (w 0x333c22d8c6d0962 0x16941fa879e9cf3 0xa4c32284570d86 0x1e7a361cccf052a)) (q (w 0x2d7c3cfc4b1199e 0xa5414986c308b2 0x39da361ce790d6a 0x226469386c507ea) (w 0x389418b8b63179a 0x17fc6fa4e778f42 0x39da6fac6850a0e 0x2dc66780d90e5e)))) (q (q (w 0x39e422b86c3016a 0x1b141fa8be29cef 0x53414b8b631132 0x389422b8e770f1a) (w 0xc23d8e790d86 0x13741ea4be3999e 0xf1a73bcccf01b2 0x240273ec3a300ca)) (q (w 0x1ee4258824f04b6 0x171c3bb879c9203 0x13744804e7f8c92 0x53414b8e25199e) (w 0x38945f184590f3e 0x11ec0018e790d86 0xd87 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,468426044132204585),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,85771705958532),(21,6789194545579405975685),(22,70124486754712069675851909),(23,8560118009301034123397),(27,9408961004756541432034),(64,66498963782544987180384389),(74,13355376695),(108,15089819494550180372486),(134,8080475631340185878675),(141,235),(156,136354474942549),(157,1153058410180968631),(158,76473782561672965406498973),(159,172881056431560996360063363657586268348422),(160,8781695141208258961583),(173,10773132750418941878276),(174,10773348923201055662084),(175,10773348927599370608644),(182,828761848849604741),(185,810742502202318980),(186,554003234286264358),(187,1026915284316102788),(188,1026919682631049348),(198,262460819745340580137078677510),(199,10847144907794660253702),(200,10847144912193109417990),(210,819750800968704134),(211,90713736257586),(212,1035923583082487942),(213,1035927981531652230),(227,18777597050402363529304283675741339692),(230,69827377856572),(231,609133602644387472758243901590),(233,455617248347862551842549194846),(234,8523636823),(235,572025879736934455),(242,400220582430492951235215441899464352120836),(245,1148554810352263352),(247,37480611392548597437677612),(251,828755250706038917),(254,163424709834335950130238341124),(256,42373828161867756138708394333491093526),(276,3837386668333064380454),(279,30239925592079),(281,30240126828564),(289,6494042135699504857224),(296,14610330271413866733609),(310,56630687752199),(311,119989097627488584571437060),(312,1080968925809049744),(320,163425616602537183589726994436),(328,17614096576439003012277370320161398790),(339,846777897163456660),(344,9076653869361651949718),(346,15053110685878018875453),(353,544755279439118144215819878532),(359,855785096552431766),(363,6936804533563372576901),(379,76473007717346079250292900),(387,9076897086833086128283),(388,9445881518899099820187),(398,3837386691973973729321),(408,138551150149788),(410,9003056068993060470893),(426,1148550411634647238),(431,4026925103),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(445,468429891953074246),(452,11953940565911115702276),(456,125358554316997),(457,116561924366468),(458,125358017388676),(459,125358554259588),(469,56630687481863),(470,12027736550504854511622),(474,117661570228358),(475,126458200121478),(486,191323345494095),(487,549472143847866391),(488,382836208453361669),(490,15053020595190753755202),(492,923326993851793540),(494,17614299415394551831093160898097291314),(495,932334193106534532),(497,2287666511357753499685),(498,986377388634980484),(499,40877614981342249843050358738004549668),(500,119860593524899),(504,13429788191944442781740),(510,9445818464106941358256),(523,38387453479846891496267846),(525,9335174030110769250488),(553,981902380739747986),(562,468430992672366599),(572,116561924366473),(573,4575260952475675828265),(575,14966907031),(592,1008928926910300366),(595,122608030015634),(602,68726725247027),(625,1139534415481462938),(642,144296839210555928168030771995941166981159),(644,15436906723),(654,14965989398),(657,1148554810352263394),(661,1062977070777794724),(664,172881056005563541084963187352185109266436),(669,262474119626695511910847709250),(676,50583239294981),(677,8523825239),(678,486445941139071012),(682,1071984270166769830),(684,1148554810352246968),(721,4169432579004164341805),(726,262474724200294771623815618598),(727,119989023840511190087385094),(728,508963938873499696),(729,3468402264857574277141),(737,563007134804615245),(739,13429734148748914294828),(740,13429788193594314162220),(741,13429788191944442740780),(752,1080994217999302828),(753,1135039063399170220),(754,1135037413527748780),(763,13503584177088541540430),(764,13503521126143398363182),(765,13503584177088541343790),(766,13503584176538181550126),(777,1080995317645164718),(778,1144046262788145326),(793,103911432634409),(794,77078356052853977992953910),(832,75264524642103917297320087),(840,1652879341253935148),(851,131957302001805),(862,572014333119864873),(865,3837373175128784281641),(876,1153060608667254972),(878,56631157776406),(880,1010197459141419755740418351126),(887,1148555905367113890),(896,1153061708313116862),(897,1135032458745126981),(913,1751936540138848260),(914,130300517253180),(915,1769950938648330244),(916,1787965337157812228),(917,9187541525778134745284),(918,1751958533056086060),(919,1823994134176776196),(920,1842008532686258180),(921,7748447747163028619411),(925,3252501),(927,3318037),(928,3350805),(930,3219749),(931,3252517),(932,3285285),(935,3252519),(937,141304359002224),(938,1769972931565568044),(939,14352044320389790793794),(940,1783483730447679532),(941,14499618272979467206722),(942,1819512527466643500),(943,1842030525603495980),(944,2271773491464582780508344156209156),(946,3350833),(947,14794766178158820032578),(948,77380587633871627382005948),(949,3837377657284981751813),(952,3252551),(954,14942340130748496445506),(955,218259904036963),(956,14610298737421724516418),(957,224307217989731),(958,222108194734179),(959,14757962780698666025018),(960,33853834064321745236099138),(962,77078319244936979655917692),(965,37480611536681379444654146),(966,468422192754098183),(968,468412297619251205),(969,468418346409451527),(970,756685010740740136),(971,1026900988382969956),(972,954843394345042004),(975,170158797841019217364976647846239697928213),(978,1652857348336697348),(979,1134987379439861884),(982,1143994578694602878),(983,1080944183911415920),(984,963850593599782998),(985,819735405523927094),(986,1035908187637710950),(987,123155101302916),(988,6375833648),(989,80274013601924),(992,70730683699002957085638806),(996,2150158273491421307817314167988245),(998,9408979023552627589310),(1001,116561924366501),(1006,1121499673590669445),(1013,470472832268330708805624848454),(1018,9445872508950931800237),(1020,138554573168781),(1022,1148557009912430780),(1024,1639378441399312433),(1025,810728206269186100),(1027,113811198795911),(1028,1148557009375518910),(1030,99515802632276),(1032,31435281358727548951117831),(1034,544996034964398118),(1036,9408924972110828724393),(1038,8449437548707872874653),(1039,9002961468658854166676),(1041,468429893161099341),(1042,9445872508951535780027),(1044,9224493560170953719986),(1046,1842030525804879918),(1048,8892371076208741654664),(1052,42540468506035234244706733728592011414),(1059,53882311630898),(1066,3984965149811403989012),(1073,572025878461669447),(1078,1491011),(1079,604183958513249628683049336892),(1086,69827377684559),(1092,3984965149812410720297),(1094,3837377668281373466660),(1096,3837377668281373466665),(1097,138548934582325),(1098,2150098844208105591415719610859524),(1099,1062977070777794597),(1100,68725584339004),(1101,2150098844208105591415721020260358),(1102,1026915284316102793),(1104,1116972980930379896),(1106,604183654732200676539210301577),(1108,1117012568181407864),(1114,68727664844845),(1123,727940178934492589958258294790),(1131,37480611536681379444596802),(1138,170159794802593254659503701863332233723948),(1139,5839044615),(1144,9335137994716411764893),(1150,76776124413268102300434532),(1152,170158797759889578950296147656106563698729),(1154,68726724984891),(1156,508963937665458224),(1163,6912983127),(1164,8855473083358559150134),(1165,69827377741886),(1166,69827377741879),(1167,779213455781740692),(1168,563012082606972964),(1169,887309742778802308),(1170,9371761210254561247332),(1171,1116993323036344440),(1172,1071984270166614182),(1173,572024230469492798),(1174,1153061708313116883),(1175,8117549263472565567628),(1176,67624126308374),(1177,69825297047574),(1178,34088551882774),(1179,47832917008437),(1180,9445881522748330311893),(1181,5838921778),(1182,69827377725500),(1183,5839044663),(1184,8523538454),(1185,8523538487),(1186,1035932930072174726),(1187,8744711522236567945300),(1188,134702322122872),(1189,9445872512251077689564),(1190,495453140528439366),(1191,13540387581146570522690),(1192,14295564328),(1193,11274977320),(1194,9408979022454189686972),(1195,101716973256744),(1196,9408979012007419617453),(1197,101712879058984),(1198,9445881522748867313852),(1199,722988418740655753939327975428),(1200,69827176415287),(1201,9408979022453115945148),(1202,9999908916),(1203,9113790554088039424148),(1204,9445872508951536042172),(1205,139104663273524),(1206,262470492037476332793191841836),(1207,2109620691382907703057420254347270),(1208,9002857885867424587923),(1209,9002970478057333629075),(1210,6936804533563641110676),(1211,9408695262688423854230),(1212,7010591510957722353799),(1213,8560329705973257527462),(1214,9445872513898734067869),(1215,963872030854643752),(1216,9076901567341157204118),(1217,101708449873960),(1218,1053947328648847525),(1219,101712006660136),(1220,101716167950390),(1221,9445872508950931939516),(1222,9445872508949925167261),(1223,8781695141206178586793),(1224,139100503318685),(1225,9408893424920318804130),(1226,9408979025203170181304),(1227,9445854497302006636713),(1228,1044936279962443912),(1229,1153060607593250925),(1230,69825297342526),(1231,950360688727212182),(1232,9445872513900143747260),(1233,9445872513900344737885),(1234,9408668240540568174742),(1235,9445872513899069612189),(1236,1153060608667254963),(1237,9224371956933029240979),(1238,7932928714643804045462),(1239,1143997327339405366),(1240,12013199415),(1241,69822679760934),(1242,454896551270432809),(1243,74357940935341590908985522),(1244,2271904730338006202848682145497134),(1245,4949482416688577983912224267509798),(1246,68723436593188),(1247,9445881522749001547998),(1248,722988418703555085364703068164),(1249,5111771407403575510474127448834244),(1250,623994324093810174514053849224),(1251,9335106447525834768546),(1252,32989040255012),(1253,554002134774620196),(1254,1121496924677243028),(1255,9335097462319832735908),(1256,9002839869819446263869),(1257,4058752127206357917734),(1258,34088551882790),(1259,9335106447525364908189),(1260,13825794191),(1261,3837386693623106936873),(1262,4827785482278566801817604606115927),(1263,75566866777478066511241399),(1264,73753182904656193364131925),(1265,3837377660034230853670),(1266,4169419053361002782758),(1267,5172593862300327173842513933123734),(1268,69827377856604),(1269,69822679785510),(1270,76473634987712128990462130),(1271,68723033915412),(1272,8855464076159572877366),(1273,633898146676441616215547707565),(1274,9445818464106941382829),(1275,55617340012335922936791142),(1276,1153058409375260853),(1277,5192920853161189796119410466488524),(1278,8634058124478226268212),(1279,508963935249285128),(1280,68727664943149),(1281,563017031214342189),(1282,38388007008284184792236081),(1283,6778749013),(1284,5192920853161189796119410466226348),(1285,74357940935341591244529842),(1286,1026919676791791668),(1287,1026920776303419446),(1288,563017029805252677),(1289,8560329705973257527465),(1290,9002857885867559002276),(1291,40546200527283798821560506453423612054),(1292,8634116660276118233255),(1293,8449455565305607004329),(1294,55531511914516),(1295,554002134774620228),(1296,8633927506343123763357),(1297,9261364506677514371220),(1298,105015575691437),(1299,9003056068993060806820),(1300,508962286787174438),(1301,5192923329040936262423041348542620),(1302,9002839869819446468756),(1303,8117414155483744444549),(1304,5172640921855320734684142732902562),(1305,1121500773102297238),(1306,9335097462319832473764),(1307,13221142548),(1308,69825297104947),(1309,1148557005415686198),(1310,5838921766),(1311,9445881522749001547966),(1312,30240126844950),(1313,8560320698775009263749),(1314,68727664902197),(1315,7674638263315883761806),(1316,68725651243059),(1317,563000534983155732),(1318,75566940623001156706558099),(1319,594278926303732229409510375560),(1320,936828446616682629),(1321,4026982448),(1322,3691421734),(1323,8523825246),(1324,563017031214735452),(1325,101165137297417),(1326,101156613431305),(1327,936835043887792261),(1328,1135011022027194523),(1329,9187577559523090243768),(1330,10134151238),(1331,623995531322313148935049543828),(1332,8892344050210917433480),(1333,17047216301),(1334,17047691390),(1335,1121523316177813670),(1336,9408915964908889538722),(1337,6778691604),(1338,9408915964908486393908),(1339,9076694401758298259591),(1340,846777897162416149),(1341,1144046262788087982),(1342,8117414164280978415764),(1343,314470321470415540720478142508),(1344,9335097462319832539309),(1345,69827377684535),(1346,38387564232378275183771710),(1347,50583239794759),(1348,1026919676791652372),(1349,609136019573626447386241278120),(1350,563017031214735420),(1351,9076870067985174544455),(1352,4612194982366663966756),(1353,846777897163456669),(1354,8523251547150365376687),(1355,9076843046387409870919),(1356,5172633490890096238072543470485671),(1357,69823015346224),(1358,4685941425714160394281),(1359,6912925718),(1360,136351589769336),(1361,9076843046387410083975),(1362,69827377684542),(1363,9076870067985376133286),(1364,77380661366797577248817318),(1365,1022420481855627428),(1366,1022418282630906004),(1367,73752924623199418436657316),(1368,9408695262138332397718),(1369,8523224525002509566087),(1370,495453140528324646),(1371,628947897897719350262158770324),(1372,8449437547608159715461),(1373,9076874545743393079471),(1374,77380661434325732129390767),(1375,9076626847213997645974),(1376,495453140528439334),(1377,8523251547150365401238),(1378,2474716445160298588493794146533426),(1379,74357498236005667501957255),(1380,4685981960860727042096),(1381,74357940935336641697374386),(1382,631420148985217473379543826582),(1383,8892344050210917417096),(1384,125906229469331),(1385,468430992874070054),(1386,9335151509363249086587),(1387,8523849815),(1388,5192928284428055190603983178080418),(1389,1139511323186765957),(1390,9076870068535266418886),(1391,69827377872958),(1392,633902378211998707192077582498),(1393,1135007169977704471),(1394,9261364533069014925476),(1395,262470492369558261266127536146),(1396,55528894341140),(1397,125355601207437),(1398,56631627538470),(1399,623994626029900987564490457236),(1400,77380144857964065217847501),(1401,9408893443614701092999),(1402,77380587633871627382128813),(1403,633901773896676373163666931885),(1404,69824827285557),(1405,32989040254996),(1406,631420148985217471730276384918),(1407,9408695262688423854215),(1408,1035926876180766772),(1409,77380661380311127124476073),(1410,77380661434359819607163062),(1411,14942340133497879494722),(1412,1144039658134085701),(1413,17047142463),(1414,5838921781),(1415,1080963978207559767),(1416,9076883578782177681577),(1417,626473226745202411854532853780),(1418,1144039658134380649),(1419,1026920778719633462),(1420,1026937271394050132),(1421,1135032458745421929),(1422,631422266450292380783674204296),(1423,824251100920053800),(1424,824257697989820468),(1425,77075773324009688204820582),(1426,100616656552071),(1427,9003002017000365129797),(1428,563012082606710825),(1429,98410451886102),(1430,860283745827127432),(1431,564567155771016743521914953876),(1432,633901773785977887723682726069),(1433,2150190453584585897409895756611588),(1434,9445881522749001416894),(1435,752158315597078564),(1436,495452590638030889),(1437,9445872510600199241851),(1438,62129588469808),(1439,77078208587000982170697897),(1440,307042076661112988414421516332),(1441,34088551628819),(1442,1117018059497611305),(1443,9445881522747390746814),(1444,572019281996062790),(1445,1080994217999442092),(1446,9445872510600199241915),(1447,544994935452770340),(1448,7674638254518985359493),(1449,69822679752751),(1450,247725470047715335),(1451,1144034165945630846),(1452,14831755284),(1453,130306356584580),(1454,4612231016111485501508),(1455,16912310332),(1456,8389484636),(1457,8389361723),(1458,9408965508355497582782),(1459,69827176046639),(1460,6174711875),(1461,4021858607171692167176),(1462,307042983687519092713074475052),(1463,37480722203630075017445425),(1464,3984965149810598518789),(1465,307042983687456031321362907180),(1466,9408979023553701462238),(1467,9408979023553701404894),(1468,58830852235300),(1469,9408979020803647135934),(1470,3837386676580274069545),(1471,30239858483222),(1472,247725470584791078),(1473,68726255427661),(1474,468430992672219143),(1475,468430992873758767),(1476,486445941273698340),(1477,468430992672809039),(1478,33539064520742),(1479,9408979025203169960124),(1480,105007051849766),(1481,77380661380308928101482672),(1482,486445941273698372),(1483,468429892825489444),(1484,77380587498732848476881044),(1485,262472003526832778452882858005),(1486,8523595835),(1487,1008905832333623428),(1488,9445872513900345000045),(1489,4612154448318535409700),(1490,563007134804353069),(1491,4612176966318350024741),(1492,4612172464368527114300),(1493,108312969494662),(1494,37782769240639187515318308),(1495,468396903785209861),(1496,1026940575633997924),(1497,631425591586668718407550746814),(1498,743153319124181060),(1499,68725181653069),(1500,58830852235332),(1501,69826370846779),(1502,77380661434359820882550991),(1503,631425893486019173392735183010),(1504,9076653868811560337447),(1505,2271899778577775274351287710793772),(1506,15053047628335000698926),(1507,9445818460806795624557),(1508,68725651497020),(1509,77078097884011944036024486),(1510,1819512527466668073),(1511,74357830281905344559374511),(1512,1148557009375109293),(1513,981902380337037398),(1514,9408947493957323702462),(1515,5132053815798301307210009802981533),(1516,463926292258414633),(1517,77078319244940828349309135),(1518,34088820334630),(1519,1144046262788169902),(1520,579420320474669516182225436829),(1522,8634058124478226407589),(1523,70126220825214540153864254),(1524,544758000333941088814342766726),(1525,14831755332),(1526,77078245480477032680317118),(1527,564567155623429275735309918356),(1528,1098981675520925859),(1529,9261364504478491115668),(1530,609136625549340423124380074134),(1531,8892267488467496321164),(1532,609136625549358428175966994566),(1533,633902378359595187678180262094),(1534,76473745654667421699965096),(1535,69827377872990),(1536,5192928278685214803058177340702882),(1537,8117490733720443977873),(1538,9445881522748665798861),(1539,42540427911505465998566319173846450333),(1540,14905446623357811671084),(1541,130307430326404),(1542,56628540227631),(1543,463901001544548359),(1544,468430992672694351),(1545,14462814868921438027822),(1546,631423777755100336306609701014),(1547,68726255476821),(1548,9408663735841429176470),(1549,119859250946199),(1550,981902380739747991),(1551,9445881522748665929948),(1552,9002857885867424759965),(1553,633902378470239620021729198242),(1554,76473782561672966145056988),(1555,9445872513900143747292),(1556,4612194982366663966780),(1557,117661771554950),(1558,468429892288561160),(1559,4612194982366663966773),(1560,1067410293070250052),(1561,62129319985231),(1562,572019281996005438),(1563,6308945975),(1564,8449455563656138211476),(1565,126455112474729),(1566,604183654732200676539210301572),(1567,21103786607842453527173193406737793068),(1568,7859159753297432559764),(1569,73753367372096930460377261),(1570,1080956277666684968),(1571,9445854496202495418552),(1572,6789077416249530122308),(1573,9003074085041173471396),(1574,9335174032860353700024),(1575,5704917069),(1576,828748653166469253),(1577,1121526065091354820),(1578,609123930094064865856539369559),(1579,9187519006128649724039),(1580,1080995317645303982),(1581,609136019573626447386241253544),(1582,9445854496202428293304),(1583,1148557009912316094),(1584,454893802491289620),(1585,468429893161099300),(1586,56631627522084),(1587,73751264213560905471590485),(1588,8449437547608159789189),(1589,468429893160902701),(1590,52232909922324),(1591,131406002446470),(1592,66497561474192870334038068),(1593,77380587606841781669765277),(1594,1031427680908943508),(1595,9408924968812025708689),(1596,9445881521099398504670),(1597,623995531137845708197954158756),(1598,9445881514501254799550),(1599,70126147096801536703266948),(1600,77078097838972647616594086),(1601,9445872501803636400285),(1602,9335178530960543547549),(1603,14647165178680061501444),(1604,1121499673456427156),(1605,563017031214735413),(1606,69827176546359),(1607,1080994217999245484),(1608,76473561187228334476247204),(1609,604184865318429938479590047876),(1610,626471412913719610253556088964),(1611,9408915964909225197750),(1612,69822679760918),(1613,69822679785494),(1614,604186074354943536045479108789),(1615,633902378359608698477062373582),(1616,81917643235378),(1617,66498963782544987180384401),(1618,67076786413621),(1619,73752924434039987816964244),(1620,118209647952019),(1621,77380144857966262831538351),(1622,4464575992129231691817),(1623,9003056070092773687460),(1624,9408852908469007302810),(1625,1135039063399170237),(1626,508967238012370985),(1627,68726725247029),(1628,68723033915428),(1629,8892253978219175354504),(1630,633901769136772302177535696937),(1631,1117020816129425449),(1632,77380661380308926557970608),(1633,9076626847212990808211),(1634,70126220762173494038659208),(1635,574474002143936741095100186757),(1636,5132068673496107718019775329861680),(1637,9076653869361651949734),(1638,712774),(1639,67),(1640,101165137199125),(1641,144297005627674728114200627095939577954308),(1642,9335137994716412084412),(1643,1148557009375502556),(1644,5192923331761572236401782127566916),(1645,9335174032860353724600),(1646,8523224525002509721750),(1647,959367887847833764),(1648,69825901322327),(1649,9335174032860353716408),(1650,9335178535360133562461),(1651,8449437547608159846548),(1652,8449437548707872800916),(1653,72544293960510362747117716),(1654,8389492795),(1655,14647174191377277050886),(1656,98967322140813),(1657,9002857885317668872340),(1658,1031424932129874068),(1659,981901280825409620),(1660,633901773527669423098173825172),(1661,954849442665644116),(1662,17614360195764021198591594200123359236),(1663,9445881518349948297423),(1664,6174711885),(1665,454892702778163205),(1666,8523251547150365376678),(1667,9408911461862038323398),(1668,17614096576441723279861470218716069894),(1669,9408979023553500029150),(1670,9408924972660920205478),(1671,604186074354943536044875022504),(1672,9445854496202495025321),(1673,727940178971584252433408524294),(1674,1040457421293019305),(1675,4612235519711314026566),(1676,69827377725493),(1677,131956831363177),(1678,609136625549358436973200851078),(1679,5192923331761572821935160869372066),(1680,9076901570639759335590),(1681,563017029805056045),(1682,9002839869819446468741),(1683,563000534513369133),(1684,131957436235919),(1685,138551150149807),(1686,47832447205383),(1687,463901001544704022),(1688,37887460549781589250162963966414004372),(1689,1153060607526084765),(1690,9335174032860353331369),(1691,4990047236500344315675665480597638),(1692,13355901015),(1693,1153060606586691772),(1694,57128534157826009028919432),(1695,9076653871010986516646),(1696,121504558719036),(1697,527425932573054203882028130429),(1698,1040457420286271559),(1699,7859137233649826865285),(1700,121510263562405),(1701,604186074354943536047626813637),(1702,1153060607592603709),(1703,69826572378191),(1704,5132066197616804108732484799856824),(1705,1139547611097129129),(1706,495453140528414807),(1707,495453140528439383),(1708,77078356151936474907336882),(1709,9445872508950931742893),(1710,5192928284428498160191070814347364),(1711,633901773527669425846952894612),(1712,9002857884217955917981),(1713,8560118013149324804231),(1714,9408839397120100843670),(1715,68725584339012),(1716,47832447107091),(1717,68727664713805),(1718,13503584176538181550119),(1719,2435204416456364179460),(1720,62129588469801),(1721,131956697145449),(1722,9408884439712303276198),(1723,1008906931979468932),(1724,37783101313563761207377956),(1725,631419243840446821342454792354),(1726,1103508914581086358),(1727,9408979025203304448222),(1728,26296571794562482562048004),(1729,76473782561670216627486877),(1730,9408852905719624155286),(1731,9445818456959444689053),(1732,508963937866604583),(1733,68727664771117),(1734,153825244228829027910474014717492913881124),(1735,69826371084375),(1736,572017629976780822),(1737,2576128491667288936085707345477676),(1738,544991085618315332),(1739,14295171158),(1740,8560118013149794607239),(1741,100066900647990),(1742,1080990362929848399),(1743,1116979029250982008),(1744,5030626911290534868323264340721784),(1745,252559716987521837668862312452),(1746,1135008822265348150),(1747,262463237744553761983627837444),(1748,468430992672342023),(1749,1643872141999194156),(1750,609138438975003848568770707606),(1751,9076870067985376010409),(1752,8412679160296561352741),(1753,6789194545579406164113),(1754,5132071146352543551684886922543254),(1755,247607956756593339174915981316),(1756,633900564749441755664700391478),(1757,468430992874053668),(1758,136905774579814),(1759,123159933731020),(1760,262470492037476332790507159556),(1761,454892702778335252),(1762,1067474069576982676),(1763,589330189420618157237992784041),(1764,1107986125795221654),(1765,32039965719555534293139522),(1766,2028404386586195586886435954900998),(1767,4686022496006420889679),(1768,6308945999),(1769,8523538511),(1770,307043285808356591669883715632),(1771,103915929854108),(1772,454896551270432813),(1773,9002857885317668872356),(1774,2435204417556077133828),(1775,13503521126143398363185),(1776,1031424932129947781),(1777,5172633493308538258687149508755618),(1778,2150158272886700103058918511525892),(1779,262474118076966323544475885574),(1780,262463237744567271133242507268),(1781,1144053405720756278),(1782,1071983720276615337),(1783,4685981958661636546622),(1784,117661570228361),(1785,1319612968828518444),(1786,1148550411634647206),(1787,3837377660034230853640),(1788,9076870068535266394247),(1789,468400752277233669),(1790,468429889603969032),(1791,1135008823070654518),(1792,9076766459352336187558),(1793,3837377684775725506565),(1794,2150190453584401461496005454520324),(1795,463904850171043881),(1796,9076901588234025877654),(1797,4464575992130506661895),(1798,2576175541549621358745259415650348),(1799,4685941425713019543593),(1800,1148518522441482390),(1801,20771479616327491572077834781940203566),(1802,3837386668332997222408),(1803,9445881521099197178046),(1804,6308945983),(1805,116561924366485),(1806,76169005104756330836492342),(1807,18611342133925541510094445022378737672),(1808,51682885427219),(1809,963883583311110295),(1810,876594),(1811,8523276326),(1812,8523726907),(1813,8523317296),(1814,3837386693624247787561),(1815,508966138500735047),(1816,4169432590550647283760),(1817,29140078370836),(1818,119688268305299409180672066),(1819,17614197983535865760865219207527497748),(1820,119988322814690197361541124),(1821,68726725238869),(1822,17613609726801645310645872814238875652),(1823,508966138500743209),(1824,14647129172424775868422),(1825,62126568210473),(1826,105010944245801),(1827,68726725271643),(1828,68726724976693),(1829,119688342123810798424244268),(1830,9076653868811761819798),(1831,2150158270771006118243477641109550),(1832,117661570228375),(1833,572025879736934494),(1834,4612231016111619743829),(1835,62126568210477),(1836,68727060545581),(1837,5172638446277990208757447295500478),(1838,2292174755704676234238832587186220),(1839,149741855825782718108185127149784916967428),(1840,1010197459362776192571587182654),(1841,15089756444154457636868),(1842,262474118076930293647676858374),(1843,1107989974287311011),(1844,4612235519711716900941),(1845,4612194985665400447056),(1846,2576173060833507544699557974130750),(1847,217710416355372),(1848,572019281391763503),(1849,9335097462319832662180),(1850,9445881521099398504638),(1851,2150170653798582344836374688079878),(1853,33247747647359167246745609),(1854,468422194566078471),(1855,302091223530431626903634198572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e344b7879f140d 0xc361815316f2 0x6142a1447b88f6 0x1e7e26e8e348d87) (w 0x11dc54f83bd03c9 0xef639880a503cb 0xfcc6368ccf0f15 0x25be26e845b08ba)) (q (w 0xa5f1c0ef0f6d 0x137c483496f92de 0x46c41084d3177e 0x39e46b888fa9cf3) (w 0x241a73cc90310f6 0x2182740c8fb177e 0x25bc23d80031cf2 0x239e1d188e692df))) (q (q (w 0x104c207879308ed 0x270402384768f27 0x1d2c1d189c180ca 0x1e4e00087930eea) (w 0x31c473cc25b1ba9 0x2492741c4ad10c2 0x18d625684d30c6a 0x3a0c31a8d711cf1)) (q (w 0x3bc3d34635999e 0x50c56680eb124b 0xa0c6748ab9145a 0x220c48a8dff0cf2) (w 0x37fe08d886911d6 0x12dc2618bbd13f9 0x21ac3858c7110ca 0x2d024fec11b10b6)))) (q (q (q (w 0xd9c31183ed0422 0x179c4fe825b196a 0x1a2437f86fb066e 0x216c42886a90e16) (w 0x1e4c6e049fd90d6 0x21ea638c4d709ba 0x370608d88211d02 0x27c3a5875103c9)) (q (w 0x9c6388b070f26 0x39e61bc81e589ae 0x37fc2698ccf1b82 0x24240f24e818166) (w 0x27f47408d7104b6 0x134c66784dd09ae 0x2cc6ff863508b2 0x33a40a5878c83cb))) (q (q (w 0x238c16e80a30502 0x2cc66781ed1c4a 0xa0632e852683db 0x11ec00184df03c9) (w 0x9f468441e592de 0x18d6073893b08ee 0x35c4484cdf511f5 0x18d447788e3120e)) (q (w 0x28f40bd8183030a 0x116c22e83f318da 0x1834685463589be 0x161c293496f8d0a) (w 0x2d0e0708b4293fb 0x35ba684cccf0c69 0x3a06667825b1bf6 0x238c483890911dd))))) (q (q (q (q (w 0x3a0e00f83ca9213 0x1e2c1f78e859ade 0x3a044848ae708b2 0x2d0c0bd8183030a) (w 0x11dc6678341147a 0x137426f8d0901ce 0x2e44380490989ae 0x1b0c2a085e70c8e)) (q (w 0x24240f246c3830a 0x27f20f2c00308f6 0x46c10149098a0e 0x20e608d88388407) (w 0x285a3e0c11b0f81 0x46c50449fd8236 0x275e08d89d69413 0x270a50bc11b1441))) (q (q (w 0x46c4fd49c38236 0x261608d898493f7 0x271a4c9c11b1325 0x46c56c49c78236) (w 0x2b3608d8acc9443 0x2c7256cc11b15f9 0x46c0074afd8236 0x5608d8014801f)) (q (w 0x2bca00cc11b0031 0x46c5df4af38236 0x2e4608d8be0963b 0x3002518c11b1461) (w 0x46c68f4bbf8236 0x300608d8c2297c3 0x2f5a603c11b180d 0x46c5f24bd78236)))) (q (q (q (w 0x308e08d8de297cb 0x2862684c11b1b8d 0x46c4f34a198236 0x46e08d8db493cf) (w 0x79268fc3ef1d05 0x8ac2fe4db58d6a 0x23ec3428b769b8f 0x2dde4838d7111de)) (q (w 0x2f8a6f1c20f02bd 0x7b443d4e8181d6 0x104c4e041ed90c2 0x1ce439e87570e92) (w 0x1400080b903da 0x27c05c41ed999e 0x333c1ea8741153e 0x3c4014749804e))) (q (q (w 0x3a0e6b5896c9383 0x19e414182dd0555 0xa743c8d110ea 0x1164667847b1cf2) (w 0x299c57f801a9cf3 0xa0c16e86791bc2 0x2bfe3ed87e50fe6 0x1ee648082550f71)) (q (w 0x19240db85390ef9 0xc6435c8bcd02be 0x1dd43a387b90622 0x28c23b84131c6a) (w 0x333c23d8d6f1bba 0x1ae625880030932 0x95412d84dd11c9 0x24066fd88e5849e)))))) (q (q (q (q (q (w 0x126425881ed0d72 0x333c23d80031cf2 0x9cc16e89d083db 0x238c43d8b5f0cf2) (w 0x11ec0f688611c4a 0x7f20f6c0b31b6a 0x9c1a08a3d1686 0x7b4667847b08b2)) (q (w 0x1ae40c18a3c83fb 0x12c448081fd03da 0x7b6667800303fa 0x5c46c38c770585) (w 0xabc38887e902de 0x19e447d84ad061a 0x241c5b08b5f04e6 0x389447188d51ae2))) (q (q (w 0x134c23d81ed10c2 0x1af40598db50006 0xef41ee847683db 0xf543a5875101be) (w 0x1e4c26e8b0718e2 0x13743dc41fd999e 0x1174667847b03fa 0x116c258800318da)) (q (w 0x23940de41fd83da 0x12c422e80290046 0x333c00181ed08b6 0xc3461041fd83fa) (w 0x1fa4139867905ba 0x3894471887b16be 0x36d423d81fd10c2 0xb0e19f875c83fb)))) (q (q (q (w 0x333c0f6863503f9 0x6da0f2c1e50006 0x189a0f6c505170e 0x231a0fec1bb077e) (w 0x7c0128e030a06 0x1d721dec0b90002 0x1714324827f03da 0x7b628185170d6e)) (q (w 0x2f34209817f1021 0x1ce439f87570e5a 0x5fe66780b91ade 0x308a13fca0703c9) (w 0x19341928a171576 0xb7406582ad054e 0x21d43f186890506 0xf76409885b11be))) (q (q (w 0x1452282c37f03c9 0x7b628181ed174e 0x6dc1b3822d0521 0x2f3409a82f88523) (w 0x146c35b86bb0522 0xa4624c84130eea 0x6c473d81fd0bed 0x387c6b6862283fb)) (q (w 0xd1409981fd0376 0x2ea4188896d179a 0x7b4148814f174e 0x11dc20987750f52) (w 0x1404f80a30142 0x1d3c1de40a18932 0x1174050879f0e76 0x2e0c667847b0a0a))))) (q (q (q (q (w 0x137c001827f03ca 0x2a4c3f440a18006 0x2d7c16e814b061a 0x284430887b16f2) (w 0x28635a81e508f6 0x2e8a099c34b12d9 0x104c1bf8133029e 0x35a45a1847702fa)) (q (w 0x2845c18ccf01c2 0x7b6001849903ca 0x14640fec6471275 0xa460f280a10a0a) (w 0x945d3827b02fd 0x2e0c23d85c50522 0x9fc0f680030932 0x794050850508ba))) (q (q (w 0xc4418c817e8143 0x11740508ba916e2 0x9fc24c81ed0a0a 0x7945c1847b0006) (w 0x2841bf8bb88143 0x643d940a183ca 0x2aec4e3417f801e 0x1aa451682ab1846)) (q (w 0x237c14182dd0d12 0x7b633a88751026 0x1f4463b8e311219 0x2e5c62783cb036a) (w 0x134c66784570f16 0x237424c84ad03ca 0xa4600184dd0142 0x2454148870308b9)))) (q (q (q (w 0x28413f81e50a16 0xd2e4c887e28523 0x283c28a43bd90ea 0x2c1434288790a06) (w 0x258c36983210b6a 0x134c442870b0d52 0x141633a84ad0a16 0x51415680fb1831)) (q (w 0x1c2c4ac8bbf0286 0x17de16e82830cea 0xa441de85051bd6 0x134c13f84ad03ca) (w 0x29d442f42918006 0x208c6278503196a 0x1374685878b0bce 0x21a4428886b0d12))) (q (q (w 0x333c23d829110b6 0x126405081e509a6 0xc26f800304fe 0x1e2c0fe88228523) (w 0xa4405081e5199e 0x1ed2148c0030932 0x14160078019002a 0xc13f84dd0521)) (q (w 0x2ddc59c8dc084ff 0x79400184d31ae2 0x240c23d88610b4e 0xc26f80a104fe) (w 0x28613a8d2c8007 0x79600c80151381 0x16540b285d10a51 0x50c673881684ff))))))) (q (q (q (q (q (q (w 0x17442954291828e 0x21ba23dc59502ca 0x19e41538aad061a 0x2884679463582d2) (w 0xa1458246b98cea 0x18ac67c46bd8cb6 0x1b6432586711a16 0x1cee27f86a90dae)) (q (w 0x18ac07d8cdd0c25 0x107e27f86d9083e 0x344a3a5c64b12cd 0x1e401e4751970a) (w 0x4e63498138807b 0x1e4e4288cb71105 0x35ac36283611261 0x220c31a88768f3f))) (q (q (w 0x11641fa879e8c6b 0x1ee632282988f3f 0x27ea3cfcd810f3d 0x142c50748118bfe) (w 0x2cc00188370c6a 0x18d622c837708b6 0xd043a08b430171 0x360423b474187aa)) (q (w 0x1164013828f0826 0xcfc15f486f88b6 0x35bc39c804b0e5a 0x1d7c3bd40b98172) (w 0x192419f850d0a72 0x2e40518b431ad2 0x391c6c58d8108ee 0x21bc051c741093a)))) (q (q (q (w 0xa3c4368b630c6a 0x2e622d8459004e 0x28f45a18e6308ed 0x12761ea834101ce) (w 0x220c286c4dd09ae 0x1164013886d0172 0x9c3cf40b988b6 0x340405c453988b2)) (q (w 0x28e26e80a28173 0xa3c43680031306 0x2e422d8459004e 0x18d622c837916c6) (w 0x21323a0c58b195d 0xc05c863505ce 0x21b45cd88508173 0x2e431ac45908b6))) (q (q (w 0xa642898dcc8f3f 0x9d465b83171a4e 0x116422d80b50142 0x21b4001879f0146) (w 0x2d8c22d8459004e 0x1e4c65b85388147 0x116c43680a307ea 0xd9a051c0b908b2)) (q (w 0xfd614c8dcd040e 0x14e618783150eb9 0x28c4418b0d10d1 0x2c7c56c40a38172) (w 0x21046748ab902de 0xc3fb884f140e 0xb74141845b0166 0x5b44c940b98146))))) (q (q (q (q (w 0x2c940cd879705a2 0x27457f874911c2 0x13743bc88e70e52 0x281c14888ed0d12) (w 0x2cc15980b919ea 0x116c22c802716d2 0x28c16e8283051e 0x27626b845906f2)) (q (w 0x144c05cc7b90d81 0x2832289ccb7062e 0x20d2289c5130a16 0x116404e8b691736) (w 0x217a3c9c00308b6 0x27c3a484771a8a 0x9c3bc88e70e52 0x135c3a4c37910ba))) (q (q (w 0x2742898b6909ba 0x28c3c9845b08b2 0x116c22c8b691736 0x144e059845a8147) (w 0x21a422d8b9b08b1 0x27605188a3013a 0x28e2ca85cd0a55 0xab21d1c3a308ed)) (q (w 0x14623c9c1470286 0x1af4156479f8a06 0x144c437c1690cea 0x21d44c188770e16) (w 0xa3c0018885106e 0x1c2c4d387d69147 0xc427883f0d52 0x2ab4367852e918f)))) (q (q (q (w 0x19d40b48c7510de 0x269c3f2486f85ce 0x1aa443788d10e16 0x5a44d882ac90df) (w 0x231c173886f11da 0xddc059867509a6 0x281c451845b08b2 0x2efa437c09d09a6)) (q (w 0x213c41f870b18ce 0xa0c33a80030fee 0x1c2c35c48a385ba 0xacc33a81ed0f26) (w 0x7b645182dd0a26 0x144c67a8a0711d9 0x134c43788a303da 0x1fc2f0409d813a))) (q (q (w 0x21be09386db00fa 0xe8a31ac09d0c69 0xde428643a381d2 0x116c22c802710da) (w 0x2c3443546358c6a 0x1cee4eb873a9147 0x263436c84bd1b7d 0x264c30289d70baa)) (q (w 0x1d4c40988d90fc6 0x142c3a448c786b2 0x20d426e84d7141a 0x27431a8ccf0006) (w 0x2e6a04ec45908b6 0x116c22c809d199e 0x18d635d8622813b 0xa9c43b89f11769)))))) (q (q (q (q (q (w 0x91c382474998ea 0x18346bd80990cba 0xc9450b8a1904be 0x1efc07f8749063e) (w 0x32c3ff84310772 0x1d22472c6850732 0x21da3a4cc75141e 0x35d42fe858b1cd6)) (q (w 0xc9450b8a19044a 0x21fc4728749063e 0x21e41cc80cb0ffe 0x484181835a8e93) (w 0x2c442ff8a170e02 0x21e434287490e22 0x36c23b8a9f0732 0xc41b80cb0ffe))) (q (q (w 0x23966cd81088e93 0x260c3ed80cb0e92 0x1d023a4c003106e 0x387a480c67902d2) (w 0x2dfc00f83670c6a 0xe046b6818f08ba 0x12c424c80030742 0x12c04e8e350e9e)) (q (w 0x28f4286863588ee 0x1ea43a480e70682 0x12b426e84b1160e 0x274436813909a6) (w 0x143451d88828a1b 0x11dc0258e848e93 0xd0451e8b4308ba 0x21b43c583ef07e6)))) (q (q (q (w 0x1374286874901ce 0x2b32286c09d0932 0x204c0b081671d02 0xc41f83dd0e93) (w 0x143416e82b309a6 0x207640e8bee87bb 0x285c72a81a11085 0x31a44248841165e)) (q (w 0x2efc58f82d10e22 0x32c40e8acd1326 0xa0c00187f70fae 0x25d24b3c68905ba) (w 0x25d61ac8993142e 0x285c16b83a10f69 0x3ac0c9819b08ee 0x25d472682d101b6))) (q (q (w 0x1ed606586890506 0x16dc40d88190f5d 0xc3406d8ba9153e 0xa441538c1906fe) (w 0x340a181450292 0x32c59287b5002e 0xa9a3dac2dd0506 0x66460c49c19a7a)) (q (w 0x58403a89c093a3 0x3ac4c9801b1383 0x1a241418c1905a2 0x2bb43f347d58faa) (w 0x1f943ea817b0336 0x27423eaccf5164a 0x33c00d89fb81de 0x259c3da87d50182))))) (q (q (q (q (w 0xa0c04e84ad09a6 0x1f561ee850d05ba 0x259e00185f71099 0x3ac4c989c10f4d) (w 0x1a241418c1905a2 0x2bb447b49c1905e 0x270453ac17b0336 0xb741598dff164a)) (q (w 0x33c4fd87a69383 0x259c2fb89c10182 0x143414183dd0faa 0xf7604e84ad09a6) (w 0x1ea41a086351479 0x11dc2098775093a 0x39c04e84b10932 0x14361ee8853093b))) (q (q (w 0x24fa31ac3dd10b5 0x1cea3eac96f1602 0xe0422e473b8e16 0x27061ee87d892cf) (w 0x258c05986711511 0x1f544e089d70e76 0x134c28688690c6a 0xf743fd809d095a)) (q (w 0x146c18c815a8a1b 0x345442e85b71752 0x11dc00e83991602 0x18d641a80db1642) (w 0x18d408480770f79 0x2bf231ac83505c2 0xf0c1e58b0100c6 0x219438884ff0862)))) (q (q (q (w 0x18d641a82e10c6a 0x11dc1cc8d151601 0xe04473873101be 0x12b42698635141a) (w 0x14344288003106a 0x12c424c83d510b6 0x214c04e8e350e8e 0x2abc0ec463587ba)) (q (w 0x194c3328a0d02ca 0x1bc16782d51326 0x2c8440183770332 0x2cc05f80c908ba) (w 0x1ef617086890ff6 0x1f643de84dd0c69 0x14344288003106a 0x107c39d463587ba))) (q (q (w 0x2f843298d0b13ae 0x1c2c35486ff06b2 0x1f6420fc2e10d12 0x214442d863510d2) (w 0xf7441a87fb0a1a 0x27425684d30006 0x1436077897887bb 0x18d605f80c90f6d)) (q (w 0x1f5613082670405 0x572429c0d908b9 0x239c73b485d8e86 0xa4473873092f3) (w 0x117414d829f04f2 0x25e626e83d512f2 0x333c24c84b1062e 0x25e24e0c09d07ba)))))))) (q (q (q (q (q (q (q (w 0x1a24bcc317199e 0xf2c4fdc7270e6e 0x117405b80b511ce 0x13743c583ef07e6) (w 0x333c24c80031382 0x376a1eec09d07ba 0x285a4e0c67902d2 0x59c16b81d90476)) (q (w 0x337416889af00ea 0xa0c419868d0336 0x140c6894a89910a 0x239c54488f90742) (w 0x1d3c0658cf511da 0x21ac16e84dd1c6a 0x1fcc4538003109e 0x2a261ee8885013a))) (q (q (w 0x2a2255dcd1511f1 0x274258849912f2 0x12761ee88a7093a 0xf7424e8deb1229) (w 0xf2c05a89fa92f3 0xfbc1f988e708ba 0x7445384990f16 0x12744bc886b135e)) (q (w 0x25e604e83dd0006 0x1e2c1f783f31891 0x25e444282e1114e 0xc427849d0932) (w 0x229e26e809d07ba 0x21bc36d84070109 0xa9c3308161027a 0xb5c6b08c75024e)))) (q (q (q (w 0x19d417383290196 0x12b446f87f312f3 0x213c24e8915013a 0x229c45183dd0006) (w 0x10a4277409d87ba 0x279a1eecb35147e 0x175441c449d9326 0x144415a8648914f)) (q (w 0xa7414d8d030e62 0x1c2445342b588ba 0x229e34984948a23 0x80c56082891781) (w 0x20242f386071086 0x144442089931802 0x1a243fb8709183e 0x5144d287fe8a23))) (q (q (w 0x10c41e549a5828e 0x16ce2d9845a935f 0x1ed466e83a10fcd 0x239647287b58506) (w 0x20dc3eb881d1599 0x269425680b311ca 0x239606d80031306 0x1f5c56680cb1039)) (q (w 0x15424f3c9a5106e 0x285c342860d0b16 0x5a463a8879155a 0x1ed450787db0742) (w 0xc4f389a50732 0x274614189d08f6b 0x30406787db0036 0x11744f387b50196))))) (q (q (q (q (w 0x36c001898311ca 0x11d423980e7095a 0xa2c40145b38b66 0x424580807519ba) (w 0x260c42887bd164a 0x1f6407387b5906a 0x11d406d84730b66 0xc9c15445b38006)) (q (w 0x204c1418acd0e92 0x21d2154c67505ce 0x36c15487bd81ce 0xc41f88dd08ea) (w 0x30400a879491cb 0x349427484e50986 0x19d40f68959145a 0x20dc4268283159a))) (q (q (w 0x14b20f6c9a50006 0x5a443c8aad0b16 0x2b8c50786750742 0x19d4381495986ee) (w 0xa0c5668cf5145a 0x269422c847312b2 0x144c001898301b6 0x36c001898303da)) (q (w 0x239423a80e708ea 0x11ca0f6c09d0b66 0x176c29785071602 0xddc50681650ce2) (w 0x21a4001883508b2 0xc41a87fb093a 0x260c428847501b6 0x16cc0f68c370006)))) (q (q (q (w 0x29c5f141ed813a 0x1d241548adb055a 0xaa633a82e70506 0x36c55f8be10561) (w 0x1a2435486750e16 0x1fdc41b884d08ea 0x249444145138006 0x24960cc87a68e93)) (q (w 0x220c6ff8a751c39 0x1c2c35c8a3a92b3 0x2694256851312b2 0x7b4472847501b6) (w 0xc4c1809d0b66 0x220c4928e1c8d73 0x25661cc8472924b 0x6540ec823d00c2))) (q (q (w 0xa944e387b300de 0x19d438589631442 0x1ae406080cf124a 0x144c23a80db134a) (w 0x239425680031306 0x30dc04e85b303da 0x1ed43ec41ed813a 0x11d406d800308e6)) (q (w 0x11d4073809d03da 0x9e457341ed813a 0xa9644c829b08ba 0x309a289c3151bb1) (w 0x16ce35488d90ea6 0x131c3858dc51071 0x1c0c68a88f68d73 0x1ed61458cdc8e07)))))) (q (q (q (q (q (w 0x11623ecc96f0e75 0x1ca41cd8ae71c6a 0x226415280b5016e 0xa960248ccf062e) (w 0xe841788a711085 0x188c12982590eba 0x37144248c010bce 0x131c41c85110b6a)) (q (w 0x20dc42687d70e16 0x65c4eb42f18fee 0x162c28389630aae 0x239634284c70ce2) (w 0x97c55482470131 0x275c1958a190c1a 0x10dc30b8cf90646 0x1dc1e583ef0862))) (q (q (w 0x281c3ff80690f7e 0x21e44728877141e 0x1c2c26383a10736 0xc3ff88830fb6) (w 0x3643c380b30732 0x333c05b87270e6e 0x33743f34787816a 0x1ae400d83a10516)) (q (w 0x42403a80770fa2 0xb8459289a5093a 0x36c00182f10f0e 0x2dc39780b3054a) (w 0xbc666780b50092 0x163c2ff82670c71 0x1e1e26387d88d73 0x11d423980e705e1)))) (q (q (q (w 0xbc60f68139013a 0x188431387a31b8d 0xe841c083b90e4e 0x20e442485b51c5e) (w 0x36c66787d70a22 0x117422d84ad0092 0x213438587f705e2 0x11d423982a50006)) (q (w 0x37c09c81ed013a 0x27423a8003106e 0x5fe00a817e8a23 0x21e2381c7031105) (w 0x1e8e3ff8a0f11ca 0x33745f0867111c1 0xb8416989a5157a 0x1f6a3dfc6a90d12))) (q (q (w 0x192413987bf0f46 0x1c2c06f872f0efa 0xe043c5849b0e06 0x333c1d0839b06fe) (w 0x12b4024839901b6 0x144422e845b07e6 0x27423a8473054a 0x4e60f682f10272)) (q (w 0xad401483151b6d 0x9d407082330536 0xbc422d845d0272 0x11d42398049054a) (w 0x27400181ed199e 0xe8455d8b088273 0xa0c66e41ed8732 0xbc604e8c36856b))))) (q (q (q (q (w 0x23e2288c0db08e9 0x221428882b5122e 0x213c04e82e705e2 0x1eb2381c0030272) (w 0xe8403a88f90f6a 0x22141708b250212 0xc42780b305e2 0x4e4239847501b6)) (q (w 0x199450942f1813a 0x39cc48a47a399ba 0x141c11982a50296 0x2c2447c88850b16) (w 0x11741bb83a103da 0x21ac23a847305e2 0x27409c884f0e06 0x8b40c7409d8006))) (q (q (w 0x7b60cd8d048273 0x146a152c30b0405 0x1a346e442f18b6a 0x1efe1c08de48e07) (w 0xaba3e8c4df0139 0x17c437347d7942e 0x1ffe56b809c8fb3 0x39b2424c3ef0795)) (q (w 0x1efc22c8ddd1a3e 0xdac2a583490d42 0x27c3ff84730092 0x1f4404e8dd308ea) (w 0x279e1a48e6c924b 0x11741f9836b15ae 0x1f44239892508b6 0x140c411436b813a)))) (q (q (q (w 0x345453d8dae924b 0x377c1b349fb8d1a 0x10e427f4a0d8dce 0x1faa51dc717141f) (w 0x2d9c1b347eb866e 0x29d62f8862294e3 0x2a2605a80b71b4d 0xd2473080691091)) (q (w 0x1c9c3988737199e 0x11cc05a80b70092 0x274001847508ba 0x212666787d106d6) (w 0x2aa60a38cdd1035 0x279a3d1c58f0f45 0xa024f3c3f306d2 0x309c2ca85cd0ce2))) (q (q (w 0x11cc4f3809c9577 0x1ffe42487ff0fa2 0x39843228137093d 0xde46e9813f0f7e) (w 0x12406c80b508b2 0x27423a845b08e6 0xdac3ff8ccf0fa2 0xa6c106815c813b)) (q (w 0xfbc1e14137853a 0x23bc19b81ec827f 0x169c2d58d550dce 0x14fc47741ed8b52) (w 0x16a42d3817b0336 0x238c1bf851486d7 0x35544778d1507df 0x21142d485a70b4a))))))) (q (q (q (q (q (q (w 0x30e224fc003013a 0x2ee422e88e30166 0xdfc48088e28fa3 0x16a42d38d5511de) (w 0xddc001809d108a 0x1afc18687d10fff 0x192413988610b4a 0x1f4604e85a90b56)) (q (w 0x117447180b3194d 0x240c33a87ff1772 0x218400188450fa2 0x16a42d5864904e6) (w 0x211443082e7013a 0x27da3e8c09d0006 0x7b46aa849f1a72 0x21ec1b582730b4e))) (q (q (w 0x16a42d5864904ea 0x27400188450fa2 0x16ac3248275130e 0x1f44001809d0b52) (w 0x276263841e8007 0x50c3fd89cd1055 0xdae68e855683db 0x29ec2a9449f8b22)) (q (w 0x1ffe24988668fa3 0x228410180ab0615 0xa9c16b864d02c2 0x64c0cc8a1719e6) (w 0x1a244ba8e4d05a2 0x2f8216bc2831226 0x8544c9484986b2 0x240e34482d103b2)))) (q (q (q (w 0x261e42d80030ffd 0x2b6c4f3cad71221 0x245c47a49f7924e 0x2b6e2498e809583) (w 0x245a571c24914f5 0x2bfe47a8ae789be 0xc4fb8003056a 0x2c0600187ee93ef)) (q (w 0x27dc41580cb05ad 0x1eb216bcb010006 0x3bc1ac874915ae 0x64c55f82d101d6) (w 0x7b44e68a1702ce 0xacc06589911ac2 0xc33786830506 0x59c56d474985ae))) (q (q (w 0x27de07d82d7139a 0x36fa56dc35d1ccd 0x271c5334b098926 0x66400d4a678556) (w 0x299c06080cf05aa 0x1a0c55f82d5028a 0x27dc141866f1466 0x216a16bc2d70e92)) (q (w 0xb5c4c347498926 0x261e6f881e085af 0x29ec212820304ce 0x16444948a130492) (w 0xb541448665059e 0x164462349f78d06 0x299e0b28a349467 0xb5c17182db10cd))))) (q (q (q (q (w 0x2a7c47a42d78006 0xc5418880963f 0x180c2a94b2185ae 0x2da625c88a896c3) (w 0x2dc621d84411151 0x984504858f163d 0x142c00187110c0e 0x2a341bf8a1e96ef)) (q (w 0x2ddc4858b7f8b6e 0x20ac1868a17064a 0x15525c3c6b50006 0x282463c81bf08fe) (w 0x2ddc2ff858f0dde 0x23d4285882b0e22 0x282600180db153e 0x5845048a911215))) (q (q (w 0x32c5c382a70296 0xdfc06d89130d6a 0x1f3a504cb210006 0x32c0848b2180ee) (w 0x236a504ca090006 0x28265808a090006 0x18fa580c831163d 0x23d43018d091856)) (q (w 0x30415681d1153e 0x1d403788a1050e 0x271c19082611602 0x18f20e8c82b08de) (w 0x271c36882610c12 0x74638b81d08c13 0x244c368c6990a95 0x356c0e889630dae)))) (q (q (q (w 0x131c3f741d18e2e 0x39c00181d11603 0xc19487ee83a3 0x13a40fa8b0496ef) (w 0x12dc26188a90bc2 0x1c2c4b1895d1662 0x252428589411226 0x236c44080e71222)) (q (w 0x236c0e88b770006 0xc44089111292 0x11da0e8c2d71412 0x12bc258869b158a) (w 0x23d40cb8d7a9293 0x20ac49f8a9f0732 0x9cc4a48a099226 0x2ab450b831f064a))) (q (q (w 0x20ac06582a7055a 0x1fbc47481690cf2 0x2526001888110da 0xc94556893d1411) (w 0x20ac0658a17063e 0x1fbc18688e902d2 0x2a8463a4a099102 0xc4a488e91412)) (q (w 0xb5c001888101ce 0xca4549494983a2 0x2a4e38b8c269413 0x23a40b48a090fdd) (w 0x2a8600189110006 0x2b162e685950a51 0x80a598c5db0405 0xffc1c94a35946a)))))) (q (q (q (q (q (w 0x7444a48aa096ef 0x286c5558a3483a3 0x77c0f18239138e 0x286e1d08b489293) (w 0x296251ac49303a1 0xb5c43a4a1f943e 0xda52cca83146a 0x234a550c5910c1a)) (q (w 0x23642db8aa1172a 0x2ab41bf88df167e 0x196c3c982a7142e 0x744065866f055a) (w 0x2cfc49088d89543 0x52c33788df0cfa 0x28d40e88a591542 0x1e9a490ca350fc6))) (q (q (w 0x358252cc07500de 0x2a8650b8203050a 0x248651a892111b9 0x178a51ac49310e9) (w 0x2cfe29685290802 0x234446f85970ab2 0x32c1538aad064a 0x5a44684b498cde)) (q (w 0x28d42498a831692 0x2d2649081d105ae 0x1f8a5c3cb5b0a51 0x7445a48b9b8926) (w 0x32c50b82a69693 0x77c11c87f11747 0x5a45688a5903c6 0x2d2441788eb0b2e)))) (q (q (q (w 0x2362490c1d11242 0x1b4a50dc8d31436 0x281a52cc7071862 0x140c52c8b49895a) (w 0x198446988df06fe 0x286e50d866f055a 0x296624985990b22 0x65c0ef806f093d)) (q (w 0x124c52c8cdb1436 0x2ab415689c70cb6 0x19bc2378793054e 0x29660598a729437) (w 0x28243f24a1b9436 0x1bc0f04a1b9436 0x19942a9849f047e 0xca45508d61032e))) (q (q (w 0x52c6dd88d29543 0x2e3c2f087fc976b 0x286c2498bb49773 0x2a825dac1d11242) (w 0x16440b081430cde 0x1b9c2f385529543 0x11bc55087e2977f 0x248450d8bb50926)) (q (w 0x36ec3f34aa183a2 0xca40e8867f0296 0x286c55089210e96 0x1d2e52c81d11242) (w 0x1d2c50dc49311a1 0x1b3c294474b83a2 0x2522550c2a7155a 0x32524a4c1691332))))) (q (q (q (q (w 0x252403a806f06ea 0x1d2c2cb816915a2 0x24840e8866f08aa 0x14a401c8b5a83a3) (w 0x196c156874b8a5a 0x1c1c4cb49218cae 0xd1c48d49998cfa 0xa140b0820296b7)) (q (w 0x384a5dac2ab054e 0x240bc4bc18b7a 0x77c0f08213093e 0x625f1c64f0c96) (w 0x1ffa5f7c4b9098a 0x36323ffc00303a2 0x19ac4ca4c198c86 0x7443ff885a932b))) (q (q (w 0x1ffe66c845883a3 0xb5c610c9431101 0xb5e00181d105d2 0xc0e881ad12b5) (w 0x189c208862283a3 0x30ae1c989c292b7 0x182261cc49311b1 0x24844cb46098872)) (q (w 0xdd24cbc59702d2 0x2524562807500de 0x31260b48ad10b2a 0x4f6354813d0fdd) (w 0x319e30586851a15 0x22a25b4c4c516d1 0x31e2634c4e509d2 0xba44cb4c7189a6)))) (q (q (q (w 0x130c0f249978cde 0xa5428c41e5896e 0x244a64ac64908ba 0x32be3888ca795ae) (w 0x24a421287d5130d 0x66c66e87a30512 0x261e26d891c8f47 0x29c2657c003195d)) (q (w 0xc5c5bf4a71868e 0x242c66dc1d119b3 0x115c14d4ce78006 0xc5c6178cf5996e) (w 0x339a681c2750b6e 0xc48888e9195e 0x29d61298a74995f 0x32ba689c9431105))) (q (q (w 0x179c2aa4caf8926 0x347e0cd89f69a3b 0x2a7a4f3c00313cd 0xc47a8d2581b6) (w 0x72466188a09a4f 0x34e60848b2500ea 0x14bc08a83db0725 0x85c32986650246)) (q (w 0x76416a8219042a 0x7d405f88a10332 0x40c10bc0c902ca 0x12743f784fb1a72) (w 0x20ac22a858b1a4e 0x331a69cc0030d12 0xc4938d2700ea 0x85c0844cc79a72))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc59084fb042f 0x331c24e800308aa 0x331e00186891056 0x244a693c60b0769) (w 0xc65789e7198e 0x3841fa4caf85c2 0xc5c1a18c9b01d2 0x2c344404cc784ea)) (q (w 0x34f600181d11a73 0x66c24f4caf995e 0x358634185071a8b 0x32ba6c0c02908b9) (w 0x195c2964caf8926 0x2bb447a4d8b8c96 0x236a6c6c17b0336 0x237a6cdc003195e))) (q (q (w 0x2362386c70d15ae 0x1c3638688d119b6 0x21d44688d0311b1 0x366c657870c99b7) (w 0xa6428786be8e1b 0x237c13a869b0c92 0x143e18b887511a2 0x337416786f31251)) (q (w 0x336c0e84d038336 0x36be53b837099b7 0x1c346daccaf11b9 0x36de2c88d028e1b) (w 0x35846e0ca9f11a5 0x1c3406d846f01de 0x234a6e3ccaf1b36 0x237c68f8dd995ce)))) (q (q (q (w 0x376e40982e308de 0x1cc41ea84dd08e5 0xe8425884af11ce 0x1f2422c80b7016a) (w 0x74423984dd09ae 0x14aa26ec3a1111e 0x129408e47c9946e 0x17741108dc5099e)) (q (w 0x1f8c31a87c90ff2 0x59422a8d6309ba 0x36dc4698813093a 0xb8c6e38ddb0ab2) (w 0x32bc6cd870d0b2e 0x100403a89c489bb 0x21d458681d08e1b 0x6aa26ec4dd195e))) (q (q (w 0x13746da47c98472 0x27162c58cc489bb 0x32be25884af12d9 0x171a662c28b1141) (w 0x1adc28a4d9b9b56 0xc57e8b1e9b57 0x271458f4db581b6 0x36d467388e902d6)) (q (w 0x249c03a80db05c2 0x279c48989110006 0x36ec47449c58006 0x36640ec85950296) (w 0x42405f88a10332 0x2bf447a87ef03ee 0xc415849d04ce 0xc6c64afd85c2))))) (q (q (q (q (w 0x366621f83929b1b 0x23a42e8847b0c82 0xa2c16a81c91b1a 0x2bf403a806f1142) (w 0x1274344845504ce 0x2bf600182e11056 0x7643298665155d 0x22841c9819905aa)) (q (w 0x42410b80bf098a 0xb8422a87ef03ee 0x339c4748b2102ca 0xb84415849d0d12) (w 0x244c4888afd0006 0x137400188db13ce 0x279e6438e6e842f 0x85e69e89c5042d))) (q (q (w 0x22a24e2c4391be1 0x1a0c6a24afd89ca 0x321e24982169643 0x339e2cb866d1a21) (w 0x66c5908aa317c5 0x28cc327868305c6 0x17a46ab4be38b22 0x339c1718be29a7b)) (q (w 0x140c6d58c9497c7 0xdfc5f188d3140e 0x13740e8828f08de 0x85c67388d1042e) (w 0x26125f1cc8709ba 0x18c1e34d4586ae 0xe8406d845d19a2 0x234c176837f153e)))) (q (q (q (w 0x7ac66d4d8d842e 0x142c0e882ed0a1e 0x237a287c2171b1a 0xbb434b867d198e) (w 0x234443a85970cda 0x1a5a663c86d035a 0x331a34bc5970cda 0x74426e82170a1e)) (q (w 0x237210bcbe3190e 0x25b210bc217190e 0x5140ed44dd82ae 0x19fc24f450f8286) (w 0x2f8e26f8510893f 0x321e0fb8cc519b9 0x2cc3f78b2517c6 0xe6468e4cc58006))) (q (q (w 0x23d4662845c998f 0x1c5c489890b1a7a 0xdfc10b88db0e16 0x250c4894cc58006) (w 0x7446628d3899b7 0x9241674cc58006 0x23d40cd8ded13f6 0x137c2888d1d922e)) (q (w 0xc38587171226 0x23a469c800311b6 0xc10b81d1198a 0xeac06c829a8a23) (w 0xf543b3877f061e 0x85c35a89250c92 0xeae28181d104ea 0x14443b3cb0d1311)))))) (q (q (q (q (q (w 0x244a288c1d10006 0x235c22d477f89be 0x107c3bf492588ba 0x331626384d31056) (w 0x281c24c83cd0755 0x1e1c47a82170d6a 0x20ac44f82171226 0xc3f788db09a6)) (q (w 0xe8c06c878f1932 0x1fbc662888104ea 0x227c10b81d10166 0x1fba1d5c00311b6) (w 0xeac5394d3d813a 0x12dc26188a88757 0x36ae07388809b1b 0x11d41d5c1310755))) (q (q (w 0x36ee6438ac09b6b 0x11fc017862d0aa9 0x321c2c78c07124e 0x20ac69e4c879056) (w 0xb845928dba9a7b 0x1fbc05983ab1b56 0x29cc0018db501b6 0x13942ef88a88757)) (q (w 0x131c20f883909d2 0x107e41582e1093a 0x24fa161c3390585 0x36ae47a88398742) (w 0x220426f89130f0e 0x85c05987ef198a 0x134c00188db1056 0x176c481895c998b)))) (q (q (q (w 0x2cd44c982cb059a 0x5ac26f89130d12 0x22044c4892700ea 0xb2e26986711056) (w 0xb2c6dac3411269 0xc3bf42cb91d2 0x7c45ac8be08eff 0x1aa4344849d166a)) (q (w 0x134c338882b0efe 0x144400189891102 0x85c00183ab11d2 0x131c4eb89629b77) (w 0xb2c6da8dba9b8f 0xeac28881d1198a 0x34f2165c003042e 0xc440877f09a6))) (q (q (w 0x236c10b82cb01ce 0x197456242cb8006 0x30d23bfc6711526 0x59408d4cc58692) (w 0x19c42e68c250efe 0x309636f8d1c8237 0x20ac6128b010235 0x107c3f74c258006)) (q (w 0x11d406d8c251226 0xc46d88811312 0x23a428882cb186e 0xb2e00182170756) (w 0x1aac21c843f17c9 0x2a4c3bf8a2b1576 0x1c1c26f88de8757 0x107e16582170e2a))))) (q (q (q (q (w 0x347a288c0690795 0x11bc48b88d317c6 0x1c1c17188df1026 0x107c16582170e2a) (w 0x1c1c4a188de883f 0x1c5420f88750e2a 0x347a20fc2170596 0x124c4694a2b85c6)) (q (w 0x30961768a3317cb 0x309268ec4350f15 0xd943134d1f8cd6 0x325434c87fe9a7b) (w 0x286a3ffc37f0a06 0x19ac3ff8a3519ce 0x130c0bf4c959a3e 0x32540e84d1f896e))) (q (q (w 0x85e20f82170596 0x85a20fc9d70dad 0x209a6ddc1d1161a 0x14c26edc143158a) (w 0x124c41f453182a2 0x234c62e88d09bbf 0x1b642da88889bcb 0x37c625684571bd7)) (q (w 0x37fe211841d09fd 0x14f2701c3431c0d 0x10a459a4e138c8e 0x1efa70ec6a90dfa) (w 0x353442a47bf86d2 0x2bac5114855853e 0x353653988e29447 0x264a70fc2450c25)))) (q (q (q (w 0x3542717c8090baa 0x86c0b94d518cd6 0x17c42f78c189c63 0x30665ce86eb0dd2) (w 0x398641f857b11a1 0x205c648c6711921 0x50c0a487f70af6 0x15cc4684e638aba)) (q (w 0x18342a94e6b91b2 0x12b432e89e09cdb 0x19c42e689691342 0x1f463e8855693c3) (w 0x16040d68e63104d 0x218665288609cc7 0x39b235cc5d50d71 0x286634282031432))) (q (q (w 0x36b2736c4bd0dad 0x43c2554dad8d1a 0x18e2739c6510c9a 0x19ac09d4e778472) (w 0x181c6004e798e26 0x2e2273dc9d70656 0x91473b4b898aca 0x3a1610986409cef)) (q (w 0x164c2838d4b18a5 0x343c10d85289a97 0x343c74285289d13 0x1a245de8d8c9d0b) (w 0x12f436d4d8d983e 0x2c3441b4e8b8d56 0x3a3e26989169d1b 0x1ba4372833d14fd))))))) (q (q (q (q (q (q (w 0x268e4d18a06867b 0x3a462be837f1121 0x2f92749c4c712c5 0x15f473c858d0ffe) (w 0x80a73cc7130cd6 0x3a5632e86ad179e 0x3a4273cce791435 0x1aa44d14e91861a)) (q (w 0x250c43a49a38cd6 0x1c4c4d18a6d1d2f 0x224274cce790926 0x3a642be8e9b861a) (w 0x19f46ae4e9986fe 0x23b26aec7130cd6 0x21dc4688d5d1286 0x35763a48e791d32))) (q (q (w 0x1cac2948d3b0fa5 0x1c4c33589a10cba 0x4ea69dc5930b9a 0x39e6389866b0b26) (w 0x124c469883910e9 0x2ff46a58e791d33 0x357422a866b0b9a 0x16343ff88429abb)) (q (w 0x1c4c335813b0aba 0x210a746c8351d1a 0x39e46a588371072 0x3a3442085cd17fa) (w 0x210e22a866b1aba 0xdfc2be8e911bd5 0x1fbc46d84c70e2e 0x357642188da9a97)))) (q (q (q (w 0x352c4748b0112d1 0x161c57f4deb8e2e 0x309c489865d1a1e 0x19c4263832b183e) (w 0x1c5c6a588e90b9a 0x219c4258d5d1bd6 0x161c6254aff9086 0x210c57f87ee983f)) (q (w 0x300430689d69087 0x184c51f4aff8656 0x1c1c38a88de9897 0x357639785389a97) (w 0x23626f5c17d1451 0x1ab45984e798e2a 0x176426686d29663 0x1b4c32e8d0e9d1b))) (q (q (w 0x3a760be89ea9d23 0x268a74fc72f0a72 0x31fa74dc37f1d36 0x51c00688290726) (w 0x39b46df4c7f8b12 0x3a3463f8dc713ae 0x183430586a90cd6 0x2e6c2c48507006e)) (q (w 0x124c74d88d098ff 0x30e42c1845518fe 0x2cc436c4c7f94da 0x312a598c9d70dae) (w 0x264c3de4c4b9c3a 0x268c3fe88d10bb6 0x317c64f861113ae 0x245c54f84d31afe))))) (q (q (q (q (w 0x19f4354881311a6 0x31fc5368b9b0926 0x4ec74b47bd9bbe 0x3764468813b8b12) (w 0x124c53987bd0cd6 0x22441868df09347 0x23441bf8583140e 0x268c335813b11b2)) (q (w 0x124c3de8dd90f7a 0x1ef673c813b9bbe 0x152a4d1c583172d 0x268c3c58b9b8d42) (w 0x333c35a89a3940e 0x1c546a7815311aa 0x2d041028d0e98bf 0x32d431184350b6a))) (q (q (w 0x333c35a825b0b06 0x25642a84b419a9e 0x141c5a08c7f8bce 0x2d0463f8d8e9683) (w 0x234c33f85890a0e 0x137c468866b122e 0x1c546a587bd18be 0x1c5441f47bd8276)) (q (w 0xed209dc7bd0276 0x4ec3a4471595e6 0x18340a0413b9086 0xd146778e6e8f7b) (w 0x17ac0e34af38682 0x2d060a68298838f 0x28ba62fc29719a5 0x2c340bf4a2f8192)))) (q (q (q (w 0x183427484e51802 0x371c74681f112de 0x1c2c35486711056 0x1bfc70e8afc98ff) (w 0x1b4c6eb85d917c2 0x1aa4338882b12c6 0x236c63f8b010e16 0x219c53988e90d0a)) (q (w 0x245a57ec13b1226 0x23d4580ca9f0262 0x114a57ec13b15fa 0x2492057c0af0952) (w 0x227c47f86b51736 0x210c4858afd1a9e 0x96c71544a98276 0xc2a5cdc90b15fb))) (q (q (w 0xc2e14489df015e 0x357a63fc0650375 0x2cc28588db0e16 0x3a4c46d4c9f8fde) (w 0x327c4748cd38ce2 0x12a4489830d0fde 0x23a2677c8430276 0x227c47f86b51346)) (q (w 0x212c4858d4f052e 0x14e4473872e9347 0x1b6c2ed8203044a 0x2bc3388307061a) (w 0x141c368845508de 0x227c47f868d1346 0x48405a80b71056 0x2cc46d84c7061a)))))) (q (q (q (q (q (w 0xe8c74f46d18fde 0x1b4462f88f49347 0x23fc67789a31102 0x212c2c1825b113e) (w 0x2d405b88431216 0x1b4609d88670952 0x1c14494847f1561 0x264c30681a11aea)) (q (w 0x23a464f832b13ae 0x1aa43f7882b0b42 0x1c2c24a49a38d0a 0x183464fca3f18bf) (w 0x1a1419589d71326 0x11bc22a89a319a6 0x244c69c87ef1056 0x4ec42188670952))) (q (q (w 0x12b43858cf89347 0x334e4748a0711b6 0x334c677c6711d25 0x264c7478b3499a7) (w 0x236c3858cd30656 0x23d43f780b31056 0x24fc4404cd38d12 0x268c47a83a119a6)) (q (w 0x4ec25488431226 0x1b445cd884a927f 0x1b4609d893f1086 0x33ea421c66b171d) (w 0x13ac6b249a3819a 0x2e6e1418d46971f 0x1432669c2831bc1 0xb6c15a450d85c2)))) (q (q (q (w 0x33ee1708d62856b 0x276a5dec70b1779 0x19e463949db8aca 0x351e2c08d7098e7) (w 0x376a562c6711589 0x1a345e74d4b8292 0x357e3388e8c979f 0x35ba5b9c20b16e5)) (q (w 0x159c5644d63999e 0x35be2b78e149acb 0x38b2611c6891845 0x1a2c5fa4d718afa) (w 0x35d66678ddc97eb 0x2ee2591c6df1645 0xb8c6db4bb98cd6 0x31261738c489aff))) (q (q (w 0x39ea5dacbf11769 0x19c45984bf18e12 0x36de2bd81b69663 0x25d235ec2830d79) (w 0xda446b497585b6 0x2486325892091af 0x35425e0c5a51781 0x169c0e34d518b26)) (q (w 0x8a60c48228838f 0x1cea6d0c2e11b41 0x163c3d1473b898e 0x182638b86088f47) (w 0x25c259ecb3d1ba9 0x302a4b8c6750652 0x11b42928be90012 0xaac33086db0cce))))) (q (q (q (q (w 0x35c15386750996 0x31cc64140d78652 0x2fa63388d4a8a4b 0x25e2639c5631aad) (w 0x19c46244979898e 0x320e1bf8cbc9893 0x269265ec67f19c5 0x2ee20f6c1ed01f6)) (q (w 0xca450487fd043e 0x162417589949773 0x352e53988d099c7 0x4ec5368ce30926) (w 0x7b615981ec99c7 0x28844c985db0ff9 0x2af462d81ed1462 0x1a0c16f828f0e0e))) (q (q (w 0x4ec53681ed8506 0x195c6a847fd99c6 0x1ff474c4abd989a 0x124c1de47fd99c6) (w 0x1ff609d87fd1286 0x19ac2cc87131b71 0x338e17687fc989b 0x335a6a8c3930a55)) (q (w 0x36ea68fcbbd1a3e 0x15d46dd4d4d9a9a 0x371e483890f1aaf 0x28ae51580ef1ac1) (w 0x23b46dd856911f2 0x20cc4838885121e 0x238c6dd4dd588de 0x265434b855d1baf)))) (q (q (q (w 0x29cc6ea867d0e0e 0x228a34bc2ed189a 0x1ff434b82ed132a 0x15742cb8dd68d2f) (w 0x1a5e3fe8a730d2e 0x26562ae85971a99 0x353622a8abd11b1 0x28ae6b080131455)) (q (w 0x23446a6856917ca 0x1b7c1768a7308de 0x23525f2c49310ea 0x2f965f28dbb0926) (w 0x236422a8abd1435 0x28dc3a04a1b94e6 0x1d040a5829c8e83 0x234442d88d304ea))) (q (q (w 0x19ac6718a1b0ad2 0x1ff434b8a7317ca 0x16ac2d488608e83 0x1a5c5f287411b76) (w 0x34d234bc4930ffa 0x36ec6e385631b7a 0x40c5504741920e 0x19ac4a48169132e)) (q (w 0x1d04476499785d2 0x11544cb8d4a9437 0x1ff434b8493132a 0x1ff626f8cc48d2f) (w 0x265632a866105b1 0x3942550c69711b5 0x37b468a87a3084a 0x20ac2378ac1157b)))))))) (q (q (q (q (q (q (w 0x12a44c4888109be 0x244c4a18a7311d2 0x9242864be58d2e 0x34544fd860f076a) (w 0x2f9448b88f51bda 0x250c4408a7311d2 0x12a4237891309be 0x17424e4be58d2e)) (q (w 0xbc6a28da099c7 0x66c2ff8809124e 0x23a42b188f50f46 0x1c2c2ae882b1b1a) (w 0xed269ac9891102 0x3454533860b19c6 0x23d447485071bda 0x34d448585690aea))) (q (q (w 0x157441588811312 0x2f945508b0d1313 0x11bc43384a90596 0x1b6a254c69711fe) (w 0xa0625683770502 0x2a8644089910fdd 0x336a5f2c4a90d2e 0x11e25f2cbe50d2e)) (q (w 0x5a44808949139e 0x1da44ae44798a0e 0x273e2b581b68ed3 0x1fba2fec6910bf9) (w 0x1c2c348c6a9134e 0x1a5c2548be511b6 0x23a423c88f48953 0x11e62ae85750ad2)))) (q (q (q (w 0x25b234bca970dd5 0x3a5c46f4a978d42 0x2f941a5813a97cb 0x9046fa413b91b6) (w 0x336e41c88d297cb 0x28c443a82eb197a 0x2ee43f14a319026 0x24fc46d8a3105d6)) (q (w 0x27e2518c13b0dbe 0x7b638381ed0b12 0x141c2c4860b006d 0xbac41c8de49773) (w 0x28c428581ed10ea 0x1c1c33586df127e 0x34c209dc13b11b6 0x1b645cc86ad043e))) (q (q (w 0x124c09d41ed9a66 0x131c0f6897c927f 0x288c6c141ed8652 0x131c33a8ceb024e) (w 0x7b60f687170652 0x24fc36886910275 0x244c4a18aa08d23 0x1a46368893f0d22)) (q (w 0x1c2c48989911841 0x1b4449f813b0d22 0x1a460ba892a8277 0x4ee49f813b0fdd) (w 0x19ac6dc855d1929 0x1d046ea46d185da 0xbb462686d10e0e 0x21d2368c13b161a))))) (q (q (q (q (w 0x23ba383c66b1a22 0x165c10b88d10ffe 0xbb451987070aba 0x1b444a1866b0276) (w 0x234c51588748e0f 0x11bc46c857511a2 0x1c4c36886df0276 0x15a446c47418e0e)) (q (w 0x1c1e38387130e82 0x4ec38388d5042d 0x124c42d86d11286 0x23442b181d0842f) (w 0x19ac38988d5184a 0x19ae22a8997051e 0x2364468857505ad 0x265c50d866b11aa))) (q (q (w 0xba414784551332 0xfba10bc13b042e 0x165c6dd85a50b52 0x124c09d82170aba) (w 0x2ed216bc8db042f 0x1d9c09d42e9938e 0xbc31884fe87df 0x1e8c0cd8927190e)) (q (w 0x1c5c263882b180e 0x1dfc01d89268c63 0x158c474811b1576 0x20ac592863111ea) (w 0x34e438b84c70aba 0xfbc47f82cb08de 0x2cc09d82d70fde 0xed21f7c2170952)))) (q (q (q (w 0x34546f689fb0c1e 0x23a44408989164a 0x242c2b488f50aea 0xb2c16b83ef1286) (w 0x12a4059813b11fe 0x18c610b886708de 0x23946af84e90e29 0x244c354870b0f0e)) (q (w 0x15a447488f50c62 0x1fbc1f7890b0aea 0x12a4059846f10ce 0x23fc09d82cb1056) (w 0x255a1f7c2d7042e 0x12a61f7813b035a 0x250444080db0569 0x158c47a89131286))) (q (q (w 0x312447488ff0596 0x4f410b83ef0276 0x85c1f7867505ae 0x4f423c890a827b) (w 0x115416583ef0952 0x4ee10b88ff0276 0x157422e828108b5 0x236209ec13b0006)) (q (w 0x210210bc83f0b02 0x3112140c5850af2 0x398c3fb42cb8b0a 0x4ec140800285af) (w 0x11e62c2884e87df 0xa254c3f90725 0x341a318c13b0596 0x2d82335c4d312b2)))))) (q (q (q (q (q (w 0x12b473b8c270caa 0xddc4f08459138e 0x173433885070a4e 0xc2c2883e8da3) (w 0x199416947078276 0x86c68747158cae 0x30ec3a0c507183e 0x1d9e2e686710aba)) (q (w 0x27843b386d11875 0x15741f787070e2e 0x18c409d800305ae 0xe6453287c085af) (w 0x6840a085570492 0x141c001855d0d1a 0x137c34b847287df 0x1ae44c946318692))) (q (q (w 0x286234bc7091012 0x31e235cc7d513e6 0x1aa438485ff0cd6 0x4ec001855d11be) (w 0x12b41dd84588cd7 0x11cc1cc8b1117c2 0x1c244048c7909a6 0x1974327814911be)) (q (w 0xb5c001866b0cae 0x2c54001466b8276 0x5fa383c13b0da3 0x2f8426181e513aa) (w 0x5ec0a2819b0c9e 0xe646868d071622 0xcdc26984e508e6 0x17fc63c8685177a)))) (q (q (q (w 0x1c5c38386a91012 0x4ec001855d0cd6 0x52440c417f85ae 0xb8424e41e58d2e) (w 0x4ec2bc8002893b 0x1a5e2b688e08cd7 0x4ec00187078cd6 0x36c3d1417f82fe)) (q (w 0x137c43b82e108ea 0x11bc33588171286 0xc383817f05ae 0x6fc581417f8276) (w 0x19c460f87091bea 0xb5c0bf88df0b9a 0x3a5c34686308cd7 0x2af2318c0030aba))) (q (q (w 0x18c4335470785c2 0x18c609d817f0a0e 0x2fa42e684c7180d 0xe4a335c7170c2e) (w 0x1c5c33583ab0986 0x307c293816b0c62 0xc2ae84550a0e 0x173433882d70276)) (q (w 0x2dc6ae43ab82fe 0x69e0d38ac48c63 0x1c244ae8bf10fc5 0x2fa42e6867111be) (w 0x19ae16b861702fe 0x19ac3b3cb0d10e9 0x52c051466b90b6 0x11741868377053e))))) (q (q (q (q (w 0x173433882d7027a 0x1bac29a84728147 0xc469834909be 0x4f633583ab0276) (w 0x12dc2618bbd0a09 0x15b447c8cd70d12 0xeac0bf813b0006 0x195c5de4535827a)) (q (w 0x130c18681a70a0a 0x335c4ae8275096e 0x173433888f910f2 0xc29a856d0e2e) (w 0x4f41d5817f05ae 0x3ac5d541a78276 0x1dfc08d8abb164a 0x2fa43f384c705c2))) (q (q (w 0x15b405987170c2e 0x9d405083f48237 0x15b443c40a18686 0xc3408d80a10a6b) (w 0x333c05180b513c2 0x4ec001855d034e 0x5fc28582d7035a 0x28609e87170756)) (q (w 0x284051c56d10bd 0x28609d80030756 0x234208dc67505d1 0x5fe001813d8af2) (w 0x28416b8c490276 0x271c5a68202834f 0x15e434b42e98cea 0x19ae2bc88168757)))) (q (q (w 0x20c468489c50c7d 0x7ee0fd82610c06 0x11bc5ac8d5b05d2 0x19ac0d387170aba) (w 0xc16b80a105ce 0x7c40fd46978276 0xeac34b80b30236 0x157423782e70cd6)) (w 0x28416b813b0006 0x8dc1a70e2e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(21,6789194545579405975685),(22,70124486754712069675851909),(23,8560118009301034123397),(27,9408961004756541432034),(30,59243416400319521383055493),(64,66498963782544987180384389),(74,13355376695),(78,631425892895669298397084663965),(80,1139543208956190805),(81,1035926878462746676),(87,117661972979867),(92,563000534983155748),(107,1139527816062607517),(108,15089819494550180372486),(134,8080475631340185878675),(141,1139543212177416277),(153,2150158270771006118244576951386156),(155,88255274419400942389723140),(156,10847144917140509089798),(157,139096274690133),(158,125359358943337),(159,468425493705179204),(160,8781695141208258961583),(173,10773132750418941878276),(174,10773348923201055662084),(175,10773348927599370608644),(182,828761848849604741),(185,810742502202318980),(186,554003234286264358),(187,1026915284316102788),(188,1026919682631049348),(191,1026943868463669333),(198,262460819745340580137078677510),(199,10847144907794660253702),(200,10847144912193109417990),(210,819750800968704134),(211,1139543211908980821),(212,1035923583082487942),(213,1035927981531652230),(227,279808000370424893023302664236),(230,69827377856572),(231,609133602644387472758243901590),(232,6235476935654773530676),(233,455617248347862551842549194846),(234,8523636823),(235,572025879736934455),(242,9408979020804250853545),(245,1148554810352263352),(246,76472970819332340091953300),(247,37480611392548597437677612),(251,828755250706038917),(254,6644490295),(256,42373828161867756138708394333491093526),(257,102266259734690),(267,1080987067146510441),(276,468430989786751023),(279,30239925592079),(281,30240126828564),(289,6494042135699504857224),(296,14610330271413866733609),(310,56630687752199),(311,119989097627488584571437060),(312,1080968925809049744),(319,9003096601389706879145),(320,125355600846953),(328,828761848178442340),(338,619027450555899340452879679642),(339,846777897163456660),(340,9408979011455180775593),(344,9076653869361651949718),(346,1040432131384615062),(353,1819512527802261548),(357,131952670613609),(359,855785096552431766),(363,139099495915605),(372,77380587498728999716487330),(376,1067410293070004260),(379,76473007717346079250292900),(387,9076897086833086128283),(388,9445881518899099820187),(389,41543324348218522390642658449754120375),(398,3837386691973973729321),(408,138551150149788),(410,9003056068993060470893),(414,314473646016437503046470615084),(421,139103254798517),(426,1148550411634647238),(431,4026925103),(437,74357498236005668575559814),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(445,468429891953074246),(452,11953940565911115702276),(456,125358554316997),(457,116561924366468),(458,125358017388676),(459,125358554259588),(465,5838921735),(469,126459139006569),(470,12027736550504854511622),(474,117661570228358),(475,126458200121478),(478,139103254782006),(486,191323345494095),(487,549472143847866391),(488,382836208453361669),(490,15053020595190753755202),(492,923326993851793540),(494,633902378470275643323539177662),(495,932334193106534532),(497,2287666511357753499685),(498,986377388634980484),(499,40877614981342249843050358738004549668),(500,119860593524899),(503,4685803650598868570926139489050709),(504,13429788191944442781740),(506,2028404387190916764624879892971526),(510,9445818464106941358256),(523,38387453479846891496267846),(525,9335174030110769250488),(527,633901773896676362165463302301),(553,981902380739747986),(562,468430992672366599),(572,1144006672785547369),(573,1085493417432424617),(575,14966907031),(590,9408663730893022838934),(591,75264155684703894810968198),(592,1008928926910300366),(595,122608030015634),(596,116562259910788),(602,68726725247027),(622,17614319690372888063741565640496234533),(625,1139534415481462938),(642,1035947774888738918),(644,15436906723),(646,104465886945415),(647,1044936280432255139),(648,79792941377658213386731524),(649,55528894382125),(654,14965989398),(657,1148554810352263394),(658,1153060607123431581),(661,1062977070777794724),(664,21103644531929143198848045331077283846),(666,1035927977974374454),(668,1819512527668027438),(669,262474119626695511910847709250),(676,50583239294981),(677,8523825239),(678,486445941139071012),(682,1071984270166769830),(684,1148554810352246968),(721,4169432579004164341805),(726,262474724200294771623815618598),(727,119989023840511190087385094),(728,508963938873499696),(729,9408979014206711627888),(737,563007134804615245),(739,13429734148748914294828),(740,13429788193594314162220),(741,13429788191944442740780),(752,1080994217999302828),(753,1135039063399170220),(754,1135037413527748780),(763,77078356066365883635130549),(764,13503521126143398363182),(765,13503584177088541343790),(766,311994441502579288907440308268),(772,5132046384833039917103665514881186),(777,1080995317645164718),(778,1144046262788145326),(792,2150145887743282344719585862893574),(793,103911432634409),(794,123155839623302),(832,75264524642103917297320087),(840,38387564232378275183706150),(851,131957302001805),(860,2854842513474000280329566383196065650500247714),(862,9445881522747390468275),(865,633902377325937933076073472041),(872,9371972879436846129237),(876,1153060608667254972),(878,56631157776406),(880,1010197459141419755740418351126),(887,1148555905367113890),(896,1153061708313116862),(897,1040432131384664214),(899,72846304058985436283216034),(902,623994324093810170665763152005),(906,1022421581367271574),(913,1751936540138848260),(914,130300517253180),(915,1769950938648330244),(916,1787965337157812228),(917,9187541525778134745284),(918,1751958533056086060),(919,1823994134176776196),(920,1842008532686258180),(921,7748447747163028619411),(925,631425892895669293448812535956),(927,3318037),(928,4949504701725126823706373920293032),(930,3219749),(931,3252517),(932,16711581748),(933,73753035317191154599231637),(935,3252519),(936,727940178971584252433408524311),(937,141304359002224),(938,1769972931565568044),(939,14352044320389790793794),(940,1783483730447679532),(941,14499618272979467206722),(942,1819512527466643500),(943,1842030525603495980),(944,2271773491464582780508344156209156),(946,3350833),(947,123157516836917),(948,77380661434362020106969276),(949,3837377657284981751813),(952,3252551),(954,14942340130748496445506),(955,218259904036963),(956,14610298737421724516418),(957,224307217989731),(958,222108194734179),(959,76473450452716847795347620),(960,33853834064321745236099138),(962,77078319244936979655917692),(965,37480611536681379444654146),(966,468422192754098183),(968,468412297619251205),(969,1098979476296196244),(970,756685010740740136),(971,1026900988382969956),(972,954843394345042004),(975,468430992873914404),(977,596756922297671263831998087318),(978,1652857348336697348),(979,1134987379439861884),(982,1143994578694602878),(983,1080944183911415920),(984,963850593599782998),(985,819735405523927094),(986,8523224525001905586323),(987,123155101302916),(988,67623992074276),(989,80274013601924),(990,9408884439714383716527),(991,32039855016569794759639046),(992,8523251547150365327510),(996,1035927981732978822),(998,9408979023552627589310),(1000,628947897750361596845895303334),(1001,116561924366501),(1002,1085469776657326242),(1003,604169449632427742867517317268),(1004,572024230469156911),(1006,1121499673590669445),(1013,455617248347785985701014192191),(1018,9445872508950931800237),(1020,138554573168781),(1022,69826572509271),(1024,1639378441399312433),(1025,810728206269186100),(1027,113811198795911),(1028,1148557009375518910),(1030,99515802632276),(1032,5192928284126082183797983338430668),(1034,544996034964398118),(1038,544749234625593171526932471956),(1039,9002961468658854166676),(1041,468429893161099341),(1042,9445872508951535780027),(1044,9224493560170953719986),(1046,1842030525804879918),(1052,6912925751),(1057,1148557009912176828),(1059,53882311630898),(1060,5192928284428645734132113135296674),(1065,15089819495650564677638),(1066,5192923322689463487414233655967764),(1070,14315123785353289572356),(1072,810715010317434935),(1073,572025878461669447),(1078,1491011),(1079,42041906573286160531337529889649754257),(1086,69827377684559),(1092,3984965149812410720297),(1094,3837377668281373466660),(1096,3837377668281373466665),(1097,138548934582325),(1098,2150098844208105591415719610859524),(1099,1062977070777794597),(1100,68725584339004),(1101,2150098844208105591415721020260358),(1102,1026915284316102793),(1104,1116972980930379896),(1105,1144013269855035447),(1106,604183654732200676539210301577),(1107,123159665344633),(1108,1117012568181407864),(1114,68727664844845),(1123,77078356129417375983788144),(1131,4575269962973801201733),(1139,712711),(1144,9335137994716411764893),(1150,76776124413268102300434532),(1152,1040457421158785193),(1153,42372976196676532995588376372647837832),(1154,68726724984891),(1156,9003096605238333579460),(1163,6912983127),(1164,8855473083358559150134),(1165,69827377741886),(1166,69827377741879),(1167,779213455781740692),(1168,74659729681894428019957924),(1169,887309742778802308),(1170,37480611523167831783391252),(1171,1116993323036344440),(1172,1071984270166614182),(1173,572024230469492798),(1174,1153061708313116883),(1175,8117549263472565567628),(1176,67624126308374),(1177,69825297047574),(1178,34088551882774),(1179,47832917008437),(1180,9445881522748330311893),(1181,5838921778),(1182,69827377725500),(1184,8523538454),(1185,8523538487),(1186,1035932930072174726),(1187,8744711522236567945300),(1188,76473118411300978417803400),(1189,9445872512251077689564),(1190,495453140528439366),(1191,13540387581146570522690),(1192,14295564328),(1193,11274977320),(1194,9408979022454189686972),(1197,508966138500735024),(1199,722988418740655753939327975428),(1200,69827176415287),(1201,9408979022453115945148),(1202,9999908916),(1203,5704417285),(1204,9445872508951536042172),(1205,139104663273524),(1206,262470492037476332793191841836),(1207,9408979015306290380975),(1208,1139511872942481555),(1209,9002970478057333629075),(1210,631407152995754114171500994708),(1211,9408695262688423854230),(1212,1139534412930949277),(1213,8560329705973257527462),(1215,963872030854643752),(1216,9076901567341157204118),(1217,101708449873960),(1218,105015844151461),(1219,572025877991907383),(1221,9445872508950931939516),(1222,9445872508949925167261),(1223,8781695141206178586793),(1224,139100503318685),(1225,1148522920622260386),(1226,1130507972356915350),(1229,1153060607593250925),(1230,69825297342526),(1231,950360688727212182),(1232,9445872513900143747260),(1233,86321663098964),(1234,1148519070989205558),(1235,9445872513899069612189),(1236,1153060608667254963),(1237,9224371956933029240979),(1238,7932928714643804045462),(1239,114905944981512),(1240,12013199415),(1241,69822679760934),(1242,454896551270432809),(1243,74357940935341590908985522),(1244,2271904730338006202848682145497134),(1245,4949482416688577983912224267509798),(1246,68723436593188),(1247,9445881522749001547998),(1248,1031427681043259561),(1249,623995533130310267332200071364),(1251,1139514621721690274),(1252,32989040255012),(1253,554002134774620196),(1254,1121496924677243028),(1255,4169428057811008667684),(1256,9408663735840825065607),(1257,4058752127206357917734),(1258,34088551882790),(1259,1139514621251829917),(1260,13825794191),(1261,463926291520200745),(1262,4827785482278566801817604606115927),(1263,75566866777478066511241399),(1265,3837377660034230853670),(1266,4169419053361002782758),(1267,32040223852353383504846852),(1268,69827377856604),(1269,69822679785510),(1270,76473634987712128990462130),(1271,68723033915412),(1272,8855464076159572877366),(1274,9445818464106941382829),(1275,42208039758155370701052577470511071382),(1276,1153058409375260853),(1277,76775645023141753464930473),(1278,4949479939901214698630587385962646),(1279,508963935249285128),(1280,68727664943149),(1281,563017031214342189),(1282,38388007008284184792236081),(1283,6778749013),(1284,1139511872942538909),(1285,74357940935341591244529842),(1286,906210496653181138926179958844),(1287,9445818456959444811983),(1288,563017029805252677),(1289,8560329705973257527465),(1290,9002857885867559002276),(1291,851279847053607069),(1292,631419546256495266526410383522),(1294,55531511914516),(1295,37783101313563761207640132),(1296,633902378470018916152197423266),(1298,105015575691437),(1299,9003056068993060806820),(1300,508962286787174438),(1302,9002839869819446468756),(1303,990895282651799685),(1306,16711598134),(1307,13221142548),(1308,69825297104947),(1309,9335137992517187502287),(1310,5838921766),(1311,9445881522749001547966),(1312,30240126844950),(1313,8560320698775009263749),(1314,68727664902197),(1315,7674638263315883761806),(1316,68725651243059),(1317,563000534983155732),(1318,75566940623001156706558099),(1319,594278926303732229409510375560),(1320,936828446616682629),(1321,4026982448),(1322,3691421734),(1323,8523825246),(1324,10000048213),(1325,101165137297417),(1326,101156613431305),(1327,936835043887792261),(1328,1135011022027194523),(1329,9187577559523090243768),(1331,9335097462319832473769),(1332,8892344050210917433480),(1333,17047216301),(1334,17047691390),(1335,1121523316177813670),(1336,69827176136751),(1337,6778691604),(1338,572019282331631663),(1339,9076694401758298259591),(1340,846777897162416149),(1341,1144046262788087982),(1342,8117414164280978415764),(1343,314470321470415540720478142508),(1344,9335097462319832539309),(1345,69827377684535),(1346,38387564232378275183771710),(1347,50583239794759),(1348,2150145887743171664255145149112326),(1349,609136019573626447386241278120),(1350,563017031214735420),(1351,9076870067985174544455),(1352,4612194982366663966756),(1353,9335178533710396661980),(1354,8523251547150365376687),(1355,2576170584952838601561957374214188),(1356,5172633490890096238072543470485671),(1357,69823015346224),(1358,4685941425714160394281),(1359,6912925718),(1361,9076843046387410083975),(1362,69827377684542),(1363,9076870067985376133286),(1364,6789226070776596316262),(1365,1022420481855627428),(1366,1022418282630906004),(1367,73752924623199418436657316),(1368,9408695262138332397718),(1369,8523224525002509566087),(1370,495453140528324646),(1371,628947897897719350262158770324),(1372,8449437547608159715461),(1374,596756922851208694582801146018),(1375,9076626847213997645974),(1376,1117019159478911063),(1377,8523251547150365401238),(1378,9335137994716478775460),(1379,74357498236005667501957255),(1380,4685981960860727042096),(1381,74357940935336641697374386),(1382,77075810226509984157679766),(1383,8892344050210917417096),(1384,125906229469331),(1385,468430992874070054),(1386,9335151509363249086587),(1387,8523849815),(1388,77075810226508334890238102),(1389,76775866181383915736252579),(1390,9076870068535266418886),(1391,69827377872958),(1392,633902378211998707192077582498),(1393,1144046262788087999),(1394,9261364533069014925476),(1395,8523669591),(1396,55528894341140),(1397,125355601207437),(1398,56631627538470),(1399,623994626029900987564490457236),(1400,77380144857964065217847501),(1401,3911169145425986117638),(1402,77380587633871627382128813),(1403,633901773896676373163666931885),(1404,69824827285557),(1405,32989040254996),(1406,69826572156969),(1407,633902378470208070085325897885),(1408,843863),(1410,77380661434359819607163062),(1411,14942340133497879494722),(1412,136903829078220),(1413,17047142463),(1414,5838921781),(1415,1080963978207559767),(1417,626473226745202411854532853780),(1418,1144039658134380649),(1419,1026920778719633462),(1420,1026937271394050132),(1421,1135032458745421929),(1422,77078356138423475190014114),(1423,1117019159478853654),(1424,75264155684703895750516870),(1425,9408663735841026392166),(1426,100616656552071),(1427,9003002017000365129797),(1428,563012082606710825),(1429,98410451886102),(1430,860283745827127432),(1431,564567155771016743521914953876),(1432,77380587539282836839481501),(1433,2150190453584585897409895756611588),(1434,9445881522749001416894),(1435,752158315597078564),(1436,495452590638030889),(1437,9445872510600199241851),(1438,37480869840640757065072688),(1439,623995533130310267332199809188),(1440,270245118056177705),(1441,47832917008403),(1442,1117018059497611305),(1443,9445881522747390746814),(1444,14831886421),(1445,1080994217999442092),(1447,544994935452770340),(1448,7674638254518985359493),(1449,69822679752751),(1450,247725470047715335),(1451,1144034165945630846),(1452,14831755284),(1453,69827377741871),(1454,4612231016111485501508),(1455,16912310332),(1456,74357830281905344559308966),(1457,8389361723),(1458,9408965508355497582782),(1459,69827176046639),(1460,9150598491985956544632),(1461,4021858607171692167176),(1462,307042983687519092713074475052),(1463,37480722203630075017445425),(1464,9150598490336890331256),(1465,37480832969660160073408558),(1466,9408979023553701462238),(1467,121510263562372),(1468,58830852235300),(1469,9408979020803647135934),(1470,3837386676580274069545),(1471,4612194982366664106044),(1472,247725470584791078),(1473,68726255427661),(1474,468430992672219143),(1475,604184865318429938479120285828),(1476,486445391383175204),(1477,468430992672809039),(1478,33539064520742),(1479,1148538315932745878),(1480,64382089111547529435299997),(1481,77380661380308928101482672),(1482,486445941273698372),(1483,468429892825489444),(1485,959367338091946117),(1486,8523595835),(1487,1008905832333623428),(1488,9445872513900345000045),(1489,6789217066326187851933),(1490,563007134804353069),(1491,4612176966318350024741),(1492,4612172464368527114300),(1493,108312969494662),(1494,37782769240639187515318308),(1495,468396903785209861),(1496,1026940575633997924),(1497,631425591586668718407550746814),(1499,68725181653069),(1500,1148554809681158351),(1501,69826370846779),(1502,9408979023553701355727),(1503,609136625549358410580089585726),(1504,309519165997544756919495245870),(1505,2271899778577775274351287710793772),(1506,15053047628335000698926),(1507,9445818460806795624557),(1508,68725651497020),(1509,77078097884011944036024486),(1510,1819512527466668073),(1511,8892375605650314944687),(1512,1148557009375109293),(1513,981902380337037398),(1514,9408947493957323702462),(1515,626471413061253001856599474333),(1516,463926292258414633),(1517,77078319244940828349309135),(1518,34088820334630),(1519,1144046262788169902),(1520,633901773896676362166604251298),(1521,10134478935),(1522,9408924972111030116527),(1523,70126220825214540153864254),(1524,1139536611148849264),(1525,14831755332),(1526,77078245480477032680317118),(1527,1013431426018943123),(1528,77078356138405333248000157),(1529,9261364504478491115668),(1530,70126220933327874010955926),(1531,8892267488467496321164),(1532,609136625549358428175966994566),(1533,633902378359595187678180262094),(1534,76473745654667421699965096),(1535,69827377872990),(1536,77380661434355418943291554),(1537,8117490733720443977873),(1538,9445881522748665798861),(1540,14905446623357811671084),(1541,130307430326404),(1542,56628540227631),(1543,463901001544548359),(1544,468430992672694351),(1545,14462814868921438027822),(1546,631423777755100336306609701014),(1547,68726255476821),(1548,21103786607845476247582132495257681956),(1549,119859250946199),(1550,981902380739747991),(1551,9003096605238333579428),(1552,1116992771669819479),(1553,77078245444448234050519202),(1555,9445872513900143747292),(1556,4612194982366663966780),(1557,5111771407403501709985383521550468),(1558,468429892288561160),(1559,4612194982366663966773),(1560,1067410293070250052),(1561,62129319985231),(1562,572019281996005438),(1563,6308945975),(1564,16712073328),(1565,126455112474729),(1566,604183654732200676539210301572),(1567,21103786607842453527173193406737793068),(1568,7859159753297432559764),(1569,73753367372096930460377261),(1571,9445854496202495418552),(1573,633902378470275652120437309614),(1575,5704917069),(1576,828748653166469253),(1577,1121526065091354820),(1578,609123930094064865856539369559),(1579,9187519006128649724039),(1580,1080995317645303982),(1581,609136019573626447386241253544),(1582,9445854496202428293304),(1583,9482775010896554672340),(1584,454893802491289620),(1585,468429893161099300),(1586,56631627522084),(1587,9408979015306290381007),(1588,9408956494009484279928),(1589,468429893160902701),(1590,52232909922324),(1591,131406002446470),(1592,9445881521099398504543),(1593,60480052568151),(1594,1031427680908943508),(1595,9408924968812025708689),(1596,9445881521099398504670),(1597,623995531137845708197954158756),(1598,9445881514501254799550),(1599,468400752277372935),(1600,77078097838972647616594086),(1601,77380587052828650168033321),(1602,9335178530960543547549),(1604,1121499673456427156),(1605,563017031214735413),(1606,69827176546359),(1607,1080994217999245484),(1608,9335137996365948010660),(1609,604184865318429938479590047876),(1611,9408915964909225197750),(1612,69822679760918),(1613,69822679785494),(1614,604186074354943536045479108789),(1615,631425893744327642418371002558),(1616,81917643235378),(1617,66498963782544987180384401),(1618,67076786413621),(1619,1144050653183541335),(1620,118209647952019),(1621,77380144857966262831538351),(1622,4464575992129231691817),(1623,2535563671855448907461402672087084),(1624,9408852908469007302810),(1625,1135039063399170237),(1626,508967238012370985),(1627,68726725247029),(1628,68723033915428),(1629,8892253978219175354504),(1630,1139547611097522360),(1631,1117020816129425449),(1632,77380661380308926557970608),(1633,9076626847212990808211),(1634,69826572509278),(1635,1044962118283944007),(1636,5132068673496107718019775329861680),(1637,9076653869361651949734),(1638,712774),(1639,67),(1640,101165137199125),(1641,125906363785349),(1642,9335137994716412084412),(1643,1148557009375502556),(1644,4612194982366664106037),(1645,126458870292535),(1646,8523224525002509721750),(1647,959367887847833764),(1648,69825901322327),(1650,9335178535360133562461),(1651,1153058409173934249),(1652,8449437548707872800916),(1653,72544293960510362747117716),(1654,8389492795),(1655,9408979014206778474653),(1656,98967322140813),(1657,9002857885317668872340),(1658,37782916742520988477333554),(1659,981901280825409620),(1660,633901773527669423098173825172),(1661,1044935730206638215),(1662,17614360195764021198591594200123359236),(1663,9445881518349948297423),(1664,6174711885),(1665,636378257774015576790543966358),(1666,8523251547150365376678),(1667,9408911461862038323398),(1669,9408979023553500029150),(1670,9408924972660920205478),(1671,604186074354943536044875022504),(1672,9445854496202495025321),(1673,1135007170179334231),(1674,1040457421293019305),(1675,4612235519711314026566),(1676,69827377725493),(1677,131956831363177),(1678,307043285808307049324398362690),(1679,631425893670518143178331570230),(1680,9076901570639759335590),(1681,563017029805056045),(1682,10134282327),(1683,9408915964910768808070),(1684,131957436235919),(1685,138551150149807),(1686,47832447205383),(1687,463901001544704022),(1691,4990047236500344315675665480597638),(1693,9335174030110769184956),(1694,508966138500743229),(1695,9076653871010986516646),(1696,121504558719036),(1697,527425932573054203882028130429),(1699,66528037658665),(1700,121510263562405),(1703,69826572378191),(1704,71335183677954199131553924),(1705,1139547611097129129),(1706,495453140528414807),(1707,6235508461952616292437),(1708,77078356151936474907336882),(1709,9445872508950931742893),(1710,262463237855265752722788368388),(1711,9445872513899338244253),(1713,234198726703366148),(1714,4686017992406793510960),(1715,68725584339012),(1716,47832447107091),(1717,68727664713805),(1718,13503584176538181550119),(1719,4464575966839121977352),(1720,463926292661051433),(1721,131956697145449),(1722,234199826416320516),(1723,1008906931979468932),(1724,37783101313563761207377956),(1725,631419243840446821342454792354),(1726,1103508914581086358),(1727,77682892871240829436764310),(1728,46731727372293),(1729,76473782561670216627486877),(1730,9408852905719624155286),(1731,9445818456959444689053),(1732,508963937866604583),(1733,1112516666678870180),(1735,69826371084375),(1736,572017629976780822),(1737,2576128491667288936085707345477676),(1738,544991085618315332),(1739,14295171158),(1740,8892344070006422151300),(1741,277331515939669825596911108140),(1742,1080990362929848399),(1743,1116979029250982008),(1745,252559716987521837668862312452),(1746,1135008822265348150),(1747,262463237744553761983627837444),(1748,468430992672342023),(1749,1117019159478853687),(1750,71939646596753318401589398),(1751,609126650177158998776142250116),(1752,8412679160296561352741),(1753,6789194545579406164113),(1754,3691421718),(1755,4464566955791106752548),(1756,633900564749441755664700391478),(1757,761166618121920597),(1759,123159933731020),(1760,126458870292502),(1761,454892702778335252),(1762,1067474069576982676),(1764,1107986125795221654),(1765,32039965719555534293139522),(1766,2028404386586195586886435954900998),(1767,4686022496006420889679),(1768,6308945999),(1769,8523538511),(1777,10773389486384832880644),(1779,262474118076966323544475885574),(1780,262463237744567271133242507268),(1781,4169419054460850004009),(1782,1071983720276615337),(1783,4685981958661636546622),(1785,1319612968828518444),(1786,1148550411634647206),(1787,3837377660034230853640),(1788,9076870068535266394247),(1789,468400752277233669),(1790,468429889603969032),(1791,1153045214430617799),(1792,9076766459352336187558),(1793,572013781216305193),(1794,2150190453584401461496005454520324),(1795,463904850171043881),(1796,9076901588234025877654),(1797,4464575992130506661895),(1798,2576175541549621358745259415650348),(1799,4685941425713019543593),(1800,1148518522441482390),(1801,495453140528185395),(1803,9445881521099197178046),(1804,6308945983),(1805,116561924366485),(1807,1080995317645164711),(1808,51682885427219),(1809,963883583311110295),(1810,876594),(1811,8523276326),(1812,8523726907),(1815,77078356138431724748464290),(1816,851279296895164548),(1817,29140078370836),(1818,119688268305299409180672066),(1819,17614197983535865760865219207527497748),(1820,119988322814690197361541124),(1821,68726725238869),(1822,17613609726801645310645872814238875652),(1823,508966138500743209),(1824,14647129172424775868422),(1825,62126568210473),(1826,105010944245801),(1827,68726725271643),(1828,68726724976693),(1829,119688342123810798424244268),(1830,9076653868811761819798),(1831,2150158270771006118243477641109550),(1832,117661570228375),(1833,572025879736934494),(1834,4612231016111619743829),(1835,62126568210477),(1836,68727060545581),(1837,5172638446277990208757447295500478),(1838,2292174755704676234238832587186220),(1839,149741855825782718108185127149784916967428),(1840,1026943871618064489),(1842,262474118076930293647676858374),(1843,1107989974287311011),(1844,4612235519711716900941),(1845,1080989269927862377),(1847,217710416355372),(1848,572019281391763503),(1849,9039904516195933970589),(1850,9445881521099398504638),(1851,9445818463007429484711),(1854,468422194566078471),(1855,302091223530431626903634198572),(1856,123157584470148),(1857,20771662150581448313653463905917583404),(1858,42540245369819033059736523455644205224),(1859,8264988121267560022070),(1860,604186074354943536045479067816),(1861,9335151509363181977757),(1863,14966120535),(1864,42540427918933106160482617329886527656),(1865,9408979022453115682973),(1866,5132071149981424160061995609325730),(1870,571987392802971689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5400c800f06e9 0x130c32e89a10c12 0x2fa43bf8ac5096e 0x69c38b811b02d2) (w 0x28616b86170142 0x341433282891431 0xa08dc19b1326 0x69e050813b1ae6)) (q (w 0x46a0fdc24913f5 0x11dc4fd80db1552 0x14cc001855d07de 0x141c5338d150732) (w 0x28409d80030aba 0xfbe16b82e1034e 0x3732304c57f10fd 0x2192335c1e7061e))) (q (q (w 0xfbc68d46978afe 0xfbe09d80030142 0x15fc1f780a1161d 0x24021f7c13b0006) (w 0xb5c0d383ef146e 0x1d4037836e8eff 0x2b4417389490522 0x1574480877f0166)) (q (w 0x142c16b813b0006 0xc68d83ef034e 0x2152050c0a10276 0x56444a413b82a6) (w 0x6420d3cae9053e 0x1d0466a41918086 0x24e2148c5870b9a 0xb5e33986a915ea)))) (q (q (q (w 0xfbe0a3814505a9 0x237a3bfc27305b1 0x1f623c3c7170e12 0x130c67b47ff868e) (w 0xe2c2974819896e 0x27da418c6730bb2 0x14cc1718d7f1552 0x17450948418336)) (q (w 0x5e242ac5911642 0xbe0ed802f043e 0x34da42fc23b0405 0x145a432c19b0d1a) (w 0x5ac52148e596e6 0x131c3ef493f8a0e 0xdc45094957897e 0x7ec6f6495986ea))) (q (q (w 0x257629c81a683f7 0xdea1cac3f90729 0x11c426a8775086a 0xc341b28cc886f7) (w 0x262613b829a92fb 0x107a4cbc31515f5 0x2efa20fc6730996 0x195632a865d0d32)) (q (w 0xfa400a801906dd 0xb3a4ccc38f0716 0x17416749c58346 0x16444208d1093c3) (w 0x27ce4d580189083 0x368a4fbcbf11319 0x27ac074825b04a6 0x11d24fdcc9b1536))))) (q (q (q (q (w 0x1ce405d4a1b89aa 0x392a05dcccf0e46 0x10d431386250b82 0xa62128c77904a2) (w 0x30fa2e0c0bb004a 0xd8421a86e90d42 0x1f8a511c57f12fa 0x1ed2515c0cd091e)) (q (w 0x323a3dac2e101d6 0x26a40fd846d14d6 0xb8466e82cf133e 0x28c626586730336) (w 0xd9c34c83151445 0x28ce26f83490a96 0x132c518883f04b6 0x23543398ccf0fc6))) (q (q (w 0x1c7c46f8be311b2 0x28ae515848f11b6 0x30e06180d10f6d 0x28ac068c48f10b5) (w 0x9c653582709457 0x1ba451c86991625 0x299606687e29463 0x2bec14c802513f5)) (q (w 0x27ee64d80e104ea 0x197c32a851f08d9 0xc3436b86d919f2 0x29943f184cb13f6) (w 0x27ac1a1871f02f6 0x23643398ccf0a66 0x8b43af49fb91be 0x35a45a18e210dc2)))) (q (q (q (w 0x9d4630853101c2 0x14c61198afb041a 0x14c4370c0e916a9 0x27ec43a453184ea) (w 0x27ee515848f10b6 0x26d23d1c2e10f45 0x16d42a6c1530a9a 0x28ae61386d311a2)) (q (w 0x4ec44880b3164d 0x54c28b4aa18ce6 0x2aa62da85cd11a2 0x1b6c518830d0b81) (w 0x39434c86431552 0x25042a58a3901be 0x1614339834909be 0x2f8c3d1883f0142))) (q (q (w 0x1f8a06fc46f1026 0x37e06f85c18996 0x21d2518c75f1789 0x237c46d80df15f2) (w 0x124406889fb091e 0x25041bd8a2281bf 0x16d40598a7512ba 0x1e6436d803f164a)) (q (w 0x333c66e81f70cc2 0x1f7c18a830d1166 0x15fc3da82e10142 0xb3c0fd88af1a9e) (w 0x2f8c170819b1afa 0x7de05088b7117a 0x96c4598ccf1465 0x20ec45e80a1116e)))))) (q (q (q (q (q (w 0x284456895703ee 0x154c571855683f7 0x27940bd82d90b42 0x193c3298671115e) (w 0x7dc41d825b03f6 0x2f8c34688ad12ae 0x28445b88bd1172 0x42403a879883ef)) (q (w 0x9cc14d80b3164a 0x7ee17087b519ba 0x7dc0fd8afd1075 0x22f442b8be3116e) (w 0x145a0fbc0a101be 0x2c642da815303aa 0x255c4b486d9115e 0x75638b80a1061a))) (q (q (w 0x7ee4da86450a95 0x307c29384c30fa5 0x19c428385870522 0x7540fd8947115e) (w 0x7dc30b87a31076 0x202c35a846f17c6 0x22f445c8857115a 0x21c20eac0a101be)) (q (w 0x37c45e81d51286 0x19c460f41d58142 0x22b424981d483ef 0x26d20eac0a101be) (w 0xc344da41fb84ea 0xdee21183b48523 0x1d062e685870e81 0x5241f484490cd1)))) (q (q (q (w 0xbf433447a3828e 0x335c16b8509065a 0x20241ee84bb0892 0x1b5c20f86a90ce6) (w 0xf7451f84bb0c0e 0x289217ec6a90ce6 0x11a4395432d83e2 0x2a8432f8a2a87bb)) (q (w 0xddc444441f8ce6 0x1b6432f85b508da 0x2cc20f830d0dae 0x18f220fc6730276) (w 0x11a621c8a3b0852 0x204c344899305f9 0x12ee2728c7885fb 0x11b41bb81fd0a29))) (q (q (w 0x2bb20fec67301a6 0xe0c28c472b830a 0x1d9a4a0c57d02aa 0xb5c237885b05fa) (w 0x11d4269892c85fb 0x181c49c85b503fa 0x4f416b881305d2 0xbf4154887501ce)) (q (w 0x7f646f85c111a2 0x327217ec58b1431 0x106c4b48bfd0cba 0x106e2c985cd184e) (w 0x319a1f4c3e906e5 0x147437f476789d2 0x25a66ad82e892bb 0x27ee36985d919ed))))) (q (q (q (q (w 0x54c5bc81850b59 0x39842e0841e8b5b 0x1f8a20fc8d1107e 0x107c50cc85b0a4a) (w 0x2e240d78814883f 0x28965d78cfc9447 0x107c30b85c10b65 0x98e13182028b67)) (q (w 0x1a642d9854b11bd 0x107e2e0841f184e 0x1b840c28d690175 0x61457d8baf04ea) (w 0x16ce069846c8a97 0x3004469854b10e9 0x188c19b85e71c2e 0x1f8c292885b06ce))) (q (q (w 0x28449c82d70b6a 0x1aa418682171026 0x107c46c88df04b6 0x3a4216bc5c1107e) (w 0x14cc6b285b50b3e 0x2e822a5c6930ce6 0x19cc550854d0cbe 0x37c2a588d29273)) (q (w 0xcac42d893911a2 0xc3410b87e30a4a 0x236412d82d70dbe 0x234a10bc83f083e) (w 0x170410b42d781be 0x1aa42e086d6842f 0x152e10b867311be 0xb5a0afc02102bd)))) (q (q (q (w 0x152c36f85b51aca 0xa3c41f88d904b6 0x34c74342d7883e 0x1b6416b885a883f) (w 0x85c3f184cb0a4a 0xb5e0358108842f 0x14962658ceb1909 0x152e2f583a71299)) (q (w 0x149249ccd4711f5 0x8d42fc494d819a 0x36cc3dd45f98dca 0x340098143028a) (w 0x3841374a2b802e 0xf0c011838884df 0x19742ad4a338792 0xe3c0b5803c9477))) (q (q (w 0x2a862bf890e871f 0x23e23f6c57f0fd9 0x2b9c3c34aa98ada 0x123c46982171577) (w 0x4bc09a86dc958b 0x245a574c36715c7 0x188c21a81c709ae 0xc5436d85b51c7e)) (q (w 0x96c574830d061e 0x2364354888f0ce6 0x20fc42d85c111a6 0xb2c34982170e3e) (w 0x61451e4ac5958a 0x20fc56283bd15d3 0x7f21dec48f11a6 0x28620fecabb15ce))))))) (q (q (q (q (q (q (w 0x3a3c37d4a19961a 0x1a243548c730bce 0x1ff446f4abb90ea 0x7f446c8a191576) (w 0x1f8a3fec8d1077a 0xadc54f4a198a4a 0x36c26986dc856f 0x1b7634482cf0e0a)) (q (w 0x275c36d8219005d 0x264c1ac87e30996 0x2bb42f3817b0dba 0x1a4c339859b18e6) (w 0x1aa44688813077a 0x20e443a82e10552 0x7f434987fd0e3e 0x9bc607402f877a))) (q (q (w 0xce416187590e5e 0xbe247802e83fb 0x424075838f0f6d 0x30c17087c700ee) (w 0x3212137c50d0fc6 0x264c2ed87e30656 0x2b8c49b887504de 0xbc40988df0d52)) (q (w 0xbe573848f077a 0x35e17380d70fc5 0x123c1de802f10b6 0x9be13b866a805f) (w 0xbe017848f11a5 0x299414c830d1431 0xaa6468815304ea 0x5f41b38c6b03dd)))) (q (q (q (w 0x28f41a0864704f6 0x96c46a86b51276 0x237c35482a90ea6 0x20fc46882170f0e) (w 0xd9c2dd8af28553 0x334292830d0a9a 0x6f402188d50fc6 0x2344514825b02a6)) (q (w 0xd2c42d438f8d52 0x14cc1548875071e 0x237c3a9802f0f0e 0x250c154c83f042e) (w 0xef636f81d4871f 0x21d41a5802f0552 0x2c3442d42a9871e 0x4bc09a84748697))) (q (q (w 0x25341868367071f 0x11b4224892e8a1b 0x9340ec802b1756 0x2c943db80750a1a) (w 0xb840cd87b503ca 0x132c066834b10ea 0x19cc46f86a90fc6 0xbc1de802f0552)) (q (w 0x123c09e82a901ae 0x3361a383668057 0x66c16d868d1995 0x7963678e8881af) (w 0x154451781a306e1 0x188c2f387c70aa6 0x141c0f286db0b6a 0x79641f85851026))))) (q (q (q (q (w 0x68409a812f0401 0xcac4eb832306ce 0x27c05d412f861a 0x134c4ee87b6826b) (w 0x1f1c3338705145e 0x188c4c9846d0bce 0x1b6c2da85db0a3e 0xac2838a4d1026)) (q (w 0x1aa4339802f0d0a 0x204c3f181e5025e 0x96c5868875149a 0x161442d82170ea6) (w 0x1a140158507107e 0xbc06f86a90ce6 0x1e1a097c5c114ca 0x3bc1b941e59286))) (q (q (w 0x271c3348a4d157e 0x1a3414182dd0d92 0x19cc43a841f19a6 0x80640985070a16) (w 0x796017802b03ca 0x11d46b68b070f51 0x10d421980e7147a 0x32142da86270c46)) (q (w 0x1c7c12d86df0d52 0x1f8c19481e511b2 0x235444785330d26 0x4bc100883f0b0a) (w 0x4be017802b042e 0x2c3443a82e10235 0x299c409885b01be 0xbc01585070b16)))) (q (q (q (w 0x252403787b681bf 0x24fc06f82e715a2 0xbc015812f0b16 0x1a34334402b891e) (w 0x124401588da805f 0x23d208dc48f01bf 0x267460c412f891a 0x1d54187829883cb)) (q (w 0x63c6d1874d02b2 0x2d0c15d80e90a26 0x184a0c7c27513aa 0x1204122854f084a) (w 0x1bfc380865f132a 0x90c0ec42018d12 0x1e40b38ba304be 0x85e1738077001a))) (q (q (w 0xfec27c84a5099d 0x97e04d8127023a 0xb8c6bf89811b71 0x311a154c19b0b22) (w 0x24a432982cf0de6 0xcae3858be08647 0x23521dec56f0a79 0x14fa20fc8c50912)) (q (w 0x132e2d485a70ade 0x38f2286c60115b9 0x16d4522451f82fa 0x1ca471a80ba8a4b) (w 0x1c64486453d999e 0x3cc16c454d91ba 0x19ae20784728b83 0x19ce2db85770c45)))))) (q (q (q (q (q (w 0x180423e8a770769 0x1b262a9855705aa 0x154c2a8805f0349 0x1d4e33885e08dbb) (w 0x22da3c3c08d0121 0x1ea658c857f184e 0x25bc63c8af705d1 0x24dc458896b10ae)) (q (w 0x39c1a088bd153e 0x12dc40583db1286 0x122424788ab0d56 0x2cc09d895285d3) (w 0x22bc3ef873b013a 0x2cd41ac8be10ce2 0x202c2fb868910ae 0x22c204ec48f0f52))) (q (q (w 0x17de45e81d515ce 0x2742fb89a70fbd 0x122445582e910e2 0x27625b86ab091e) (w 0x5e2174c64b1a41 0x17de0f081d90a42 0x1cee01580a10f31 0x343a3d4c37f1729)) (q (w 0x202a3fec529043a 0x33da49bc80f0142 0x342a49fcbd30142 0x192c4a549498d0e) (w 0x182c1d78d069297 0x16fc2db8dcc929b 0xd541bd870092a7 0x331c239437b8e22)))) (q (q (q (w 0x139c3e6496b97fe 0x1aa438f47cd8d0e 0x7724b7c6d90db6 0x26060b5852d0062) (w 0x19fc28385890aa1 0xd5402f8df4933b 0x286618d8b4093bb 0x46608c82ff0665)) (q (w 0xcce43980a110e1 0x29363af87a10b95 0x14b2532c4931159 0x9246d64abb8b12) (w 0x1f060f881a10f82 0x1a7e34f869d1781 0x14aa55fc31706cd 0xa6c0a586450a4a))) (q (q (w 0x2562562c317053e 0x66c0ef8cfb00ea 0x22b256ec7b505c2 0x155a571c0a10056) (w 0x24da579c1450292 0x31ea49bc48d090e 0x50c0a381f30cde 0x9345154af583fe)) (q (w 0x19b42c48b3e9457 0x7cc35a8b29102e 0x2bde41381490286 0x1ecc34182e515b5) (w 0x7e4009800d002e 0x28440641f983fe 0x19bc17582ad15ea 0x203c0a18013028e))))) (q (q (q (q (w 0x37c3cc41ff8916 0x3400b80a1126e 0x22443ca40df8026 0x202c2b1837f1b76) (w 0x37c41783170922 0x3400988031042 0x7fc245880f002e 0x154c30083b481bf)) (q (w 0x206c33f858d0aae 0x122c0a4814501be 0xe4a06fc0131056 0x14a4200800d0922) (w 0x19b40a185930a5a 0x20ac06f88170292 0x20bc49b881281bf 0x20ac36f81f903ae))) (q (q (w 0x200a0fcc0df104e 0x5c41581ff1c0e 0x1c022c9c013001a 0xe842a185e71d1e) (w 0x20343878812901b 0x6142b58593066e 0x122c40780df104e 0x5c41581f90f5a)) (q (w 0x1e622c9c013001a 0x1c3e41780a10922 0xbb45158341157e 0x122c40785930fee) (w 0x4c00b81ff1006 0xfba2c9c82b001a 0x164c3d982e51a4a 0x203c0fc87ad0cfa)))) (q (q (q (w 0x34009882b0916 0x4c24f41f9802e 0x1c3a1f7c149028a 0x206c1f7879515ee) (w 0x7fc40180df03f2 0x5c415848b101e 0x7da06fc013001a 0x122440941f78b9a)) (q (w 0xdaa0ffc7b103f3 0xdae0a481450026 0x1a3441989430f65 0x7e4407836b0d0a) (w 0x5c009800d1036 0x1cec56b882e87df 0x127e009800d002e 0x1fec4b2867b055d))) (q (q (w 0x50c0a3830d062e 0x4c00b800d0f32 0x156c1cc8ccc828f 0x4c00b87ad0d0a) (w 0x5140a4881b001a 0x4fe1f9813e8b27 0x1e5c4138ba51cb9 0x2f343fb858b0b1e)) (q (w 0x1574009800d002e 0x1c3e41088050eea 0x187e2db861f1465 0x127e407849f0b25) (w 0x25222c9c3f71b95 0x7e424f47b389ce 0x16dc2c58816893f 0x157465a86210fee)))))))) (q (q (q (q (q (q (q (w 0xe2c35787a28fef 0x188c2da852f1332 0x162c33b879504b6 0x50c009800d002e) (w 0x1c3a1c5c55d0292 0x2a3431189050d3a 0x10cc1c587970b6e 0x182c41387f7086a)) (q (w 0x4c00680170bfe 0xe2e2a285e70aba 0x51c1c58ad71065 0x1cec001882f0f32) (w 0x157424f81f9101e 0x4c006801707de 0x96c33941479036 0x1e64247881283f3))) (q (q (w 0x5c009856d0006 0x37e06f8147001a 0x51e608839d0785 0xe2e35487091341) (w 0x5c009800d03fd 0x1b6c2ec8cea83ff 0x7fa1f7c4cd12aa 0x1d8c12e40df81be)) (q (w 0x127e05a85ae83ff 0x5260a48143144d 0x26a2a2c34d1775 0x16be1c9840307f2) (w 0x1a6c1a18a051535 0x1cee6ff83b48e1f 0x36fa3b1c53906cd 0xf641ef83e50912)))) (q (q (q (w 0x12c4680479581be 0x154412286148f2f 0x55c3dc47a38aae 0x2c220abca030636) (w 0x37c1ef83d907ca 0x14bc10d8a7c8f73 0x84c55747f79b8a 0x15440cd85a08ff7)) (q (w 0x123c6df48038ab6 0x2f4c2bf80030f32 0xf941ec83df0f2a 0x20163dc88a101be) (w 0x341a2d9c67b0b65 0x197435786b10d72 0x1c4463c85ff0b1e 0x20362c1890a8d73))) (q (q (w 0x205e2d885ef17fd 0xa6414d80b702b9 0x1ec240dc30f04ee 0x2742410c0c1019e) (w 0x3bc3d8482781de 0x34c620482b81d6 0x123c1bf88aa905f 0x1c403587b09067)) (q (w 0x1bc03a87b0920b 0x252652489b4926f 0x2902286c3af0a19 0x10840484955830a) (w 0x173c29344218136 0x273e12d89ce92cb 0x2a324e8c25b157d 0x141c4bd4a038c8a))))) (q (q (q (q (w 0x29c055811c940b 0x289e25281148157 0x32e22fdc7a50bf5 0x103433547a584ea) (w 0x22f424788de8cd7 0x47c53081269457 0x1de429e8bc8823f 0x28ce3948433086a)) (q (w 0x3472520c3ed0711 0x141c55d4a498866 0x1c445c94a618cda 0x173c2ca864094fb) (w 0xf6c2628080955f 0x92e125808c8103 0x36b255dc2490405 0x2b6e23e87c114f6))) (q (q (w 0x190431f82211575 0x350427f4abb85f6 0x2bde1d283c695eb 0x5ac294870d0a59) (w 0x16dc2af8b948e1b 0x2c2605783069607 0x1cba587c27b0a3d 0x95c3134b118052)) (q (w 0x19b462e42578b06 0x154c02f873a9627 0x19fc2c48507133a 0xa3614680b0933b) (w 0x92a286c68b0a19 0xc42b424b885a 0x2c66244848f10b2 0x2c861aa89dd0769)))) (q (q (q (w 0x2a12230c37908c1 0x2e146074a858bd2 0x1b6c31486d6964b 0x13b43438b748c53) (w 0x161c2864b278c0a 0x17e62fc86e88a1b 0x219a59fc3ad078d 0x1141d64b419632)) (q (w 0x2d425a6c3c30796 0x3d416a4b5180e6 0x146a5aac68f0516 0x1abc5fd4b75841a) (w 0x2e4e3848c04970b 0x1bfc5f08249137d 0xc0c42f4b998d52 0x2e9612486149743))) (q (q (w 0x2ed600580c90101 0x2c8c060816f19d1 0x162c5334bbb85ba 0x100c1c94a678a0e) (w 0x1ac43ea4035806a 0x1e62201c63f0df6 0x217a3ccc0ef01d6 0x7643eac2fb042a)) (q (w 0x164401689cc90bf 0xb60b3819b05b6 0xb6e12d838f157d 0x2efe50086451431) (w 0x24a42aa847f05b1 0x2f16346858f0336 0x108e1da842317d9 0x1cca228c451136d)))))) (q (q (q (q (q (w 0x26de14182ab058e 0x6840a0824905b1 0x31bc4bd4bc98d1a 0x2f8e22780110a0e) (w 0xa0c17d82c50555 0xa845c3852c97d3 0x19e4283830b1586 0x113c225865f0016)) (q (w 0x2f8c2a940ad815a 0x1a3405480ad17d2 0xed2056c6790a0e 0xb6421282a181ea) (w 0xc14008897b0aa6 0x141c14180ad0cd2 0x1d2a5f1c6790d1a 0x31c0538ac30546))) (q (q (w 0xc041828be3136e 0x1a340568669060e 0x2b633c82830a0e 0x14a411080c1055d) (w 0x141c0d0820302de 0x2b400b86790506 0x14a42e88ba4818f 0x19a410182a30dee)) (q (w 0x2a45e482d905aa 0x5c33c8283014e 0x154c4bd8425015a 0x2a63468507018e) (w 0x5bc2948221055d 0xa845e442a38cf2 0x109405482a30406 0x2b4063897b0aa6)))) (q (q (q (w 0x141c3468011002e 0x1d2c55c40178506 0xf7a054c67902e2 0x36bc2ab87a30346) (w 0xa0c283868d0152 0x114c56540ad802e 0x17441f082af0406 0x5c429483b50e96)) (q (w 0x149a063c6790012 0x173474a862916ee 0xec45e48615138e 0x68c4bd855300ba) (w 0x2a0433c82830d1a 0xdbc29342a18a0e 0x2a405682a10b9a 0xa0c28380df05ba))) (q (q (w 0x80a054c0170cf2 0xa8c15785e30642 0x14b4294874b071a 0x68c1b88171018e) (w 0x154c2a88141028a 0x19e414185070d1a 0x271c15240ad802e 0x1aa43068993015e)) (q (w 0x141c54080a91ab2 0x2a605686790506 0x270c29481710725 0x19a422983db0bc6) (w 0xa0c283868d0dde 0x17fc05480170cf2 0x1d2c15140c7815a 0x19e4141850702de))))) (q (q (q (q (w 0x25ec16e8a768283 0xa0c283868d0346 0x1a6c26f86e4828b 0x5143d887ad0f4e) (w 0x2a405685e7002e 0x2a66698141018e 0x183c5e48e5112f5 0xa0c28380a90342)) (q (w 0x310a054c0df015a 0x259400a40ad8cf2 0xc1433484491332 0x153c1da805d05b2) (w 0x2b410186790506 0x2a406f8507179e 0x27f2063c6010d1a 0x141c0b8837305ba))) (q (q (w 0xdba0a2c1a30cf2 0x350a150c52d1486 0x17340a287a7058e 0x17fc22a8a2b1756) (w 0x68c150817106e6 0xa0c00b80c70aae 0x37c28380ad0cf2 0x2eac293868d0152)) (q (w 0x31c2ab81a30542 0x37c00b86790a0e 0xa82063c68d0152 0x15440d1837102e2) (w 0x5c33c85070aa6 0x51634680a901be 0x5c4152c8050f5d 0x14b2150c6790542)))) (q (q (q (w 0x19a40b782a308ce 0xb6453d86f71326 0x68c4bd805d1792 0x19e414185070542) (w 0x1a3405480df002e 0x2a60a280c7028a 0xecc56340c7890a 0x18042f141458d1a)) (q (w 0xabc294800f0642 0xdbc01c8bab071a 0x1e5201cc6790a0e 0x282c01c852d02e2) (w 0x2bcc0d081410406 0xa0c34685570aa2 0x51406380170cf2 0x178a01cc5070152))) (q (q (w 0x19a40d08b610d96 0x3c505844d0406 0x14a43a5838d055e 0x5041b881710a5a) (w 0x5c33c82830d1a 0xebc2838145018e 0x324a00bc0a90072 0x5c00681430292)) (q (w 0x3633c8507018e 0x26200bc44d13d9 0x132436d40398882 0x20f44ff88c88153) (w 0x5060778ab2818f 0xa920a1c28305ba 0x342c3814319a6 0x3ac5dd8ab6801b))))))) (q (q (q (q (q (q (w 0x19e4346853305ba 0x2b6455b4143801a 0x320a4c283145a 0xa92006c1430182) (w 0x1b6a062c0c501aa 0xbda0a1c6d509f6 0x2e6436a83ff1c62 0x1aa433886f90de6)) (q (w 0x38c405442a18bb2 0x156c1d984531062 0xb644c98a670542 0x34283868d1ab2) (w 0x176435486710346 0x50c05484948547 0x12541ff832a8153 0x2a471888310a5e))) (q (q (w 0x299c15085530b12 0x141c34683591326 0x17643548671001a 0x16242a38c9e8287) (w 0x19c428385291062 0x210c05442c78bb2 0x86c17e42f78d52 0x50c16382f71c62)) (q (w 0x34283868d0766 0x50e2ec86710346 0x1b5405486f10901 0x16bc04540a98d52) (w 0x38c410a88310a5e 0xb3c08380610152 0x156c6bd860d0542 0xa240a18d1514de)))) (q (q (q (w 0x141c34682a30cce 0x176433881a3001a 0xa62030c0ef002a 0x1bdc16c408b9126) (w 0x1ac3e340a98cd2 0x2eca0a1c2c10212 0x2a4330814309de 0x1a342ad846b08c6)) (q (w 0x2a624784850346 0x10c441f8cb511b1 0x33c424780a90812 0x3433b89990a5e) (w 0x15745378d15002a 0x1a342ad85e70aae 0x18407781a30a0e 0x24ba054c2a501be))) (q (q (w 0x236c03f810516d2 0x2afc19b82cf0f9e 0x212c00a825b0fde 0x219c488890b1a2a) (w 0x50e00681a314de 0x232441e89d11199 0x1be424088590543 0x68c167899f066e)) (q (w 0x131465142a38d1a 0xc24487e10f8a 0x254c5198cb48583 0x1b1401280b5052a) (w 0xb1e18b845b0172 0x12b43e38ca30fc5 0x333c46c803f058e 0x41416088dd10b6))))) (q (q (q (q (w 0x1574001841f0546 0x1a342ab855b0bce 0xa940d18d150a0e 0xe3c45542a3801a) (w 0x96c55f88ad0912 0x20ec45b88bb10ae 0x3bc05481430546 0x37c0308015001a)) (q (w 0xb62054c2a51a2a 0x80c4c9828901de 0x156c30680a90bba 0x540d185070d1a) (w 0x1f1a054c0df054a 0x5cc109848f0122 0x164029800d19e2 0x396a02cc2a50152))) (q (q (w 0x17742a38993132a 0x123c02c852f0a5a 0x1a3433b89990922 0x18400a81a30a0e) (w 0xa94054805d01be 0x16241918a7680b3 0x1740d1868d05ca 0x12a41ff84fe8287)) (q (w 0x1be437985dd0a4e 0x29dc16786531326 0x50c24a805d01be 0x141c0d185530766) (w 0x203442542a38d1a 0x22c58c42c18596 0x52c71881270fde 0x149c29487fd07fe)))) (q (q (q (w 0x194c14482030bba 0xb1e006850704e6 0x20ec45b82db1175 0x2c64150c2a10006) (w 0x2da4041892e8597 0xcdc4c982cb0fde 0xa8c08282c705b2 0x68c006868d0f7a)) (q (w 0x17406f8061002a 0xb041d98059092a 0xa8e15280a90286 0x265438284f70df9) (w 0x242c4e88910858f 0xb045a082a11096 0xb1c19b800d092a 0x16424a82a30a8e))) (q (q (w 0x37c03081a30d1a 0x2a40a1805d0766 0x59467d4059854a 0x164030c58b093a) (w 0xa9406f80a900ba 0x22e405088ca80b3 0x1a341d88c808153 0x391c4b641438346)) (q (w 0x26e2150c91d14ea 0x8ac30d84190932 0x2d7c1b386e90dce 0x1a6c52283f70d6a) (w 0x2612151c317127a 0x11423b42c78512 0x24246a481f68597 0x19144d942f78b9a)))))) (q (q (q (q (q (w 0xc161a982be85fb 0x2bbc2a98197142d 0x5a43a5892118ea 0x163c17385070cf2) (w 0x28341fb894e860f 0x126434d893d0d7e 0x246c20c869b0d82 0x4e415e432395be)) (q (w 0x1c2c5cc41398576 0x1afa195c4c70ce2 0x82e18c83670416 0x20aa1b7c4bf1031) (w 0x19ec4b9437381e6 0xec634785c0871f 0x1d021ffc4891065 0x19b420d44498ce2))) (q (q (w 0x118e2bc8c2c8837 0x202233c5a51499 0x1f5455d40818016 0x12762d38a3088d7) (w 0x37ba234c71708d1 0x1aa41f744c98ad2 0xaa633f82a887df 0xdea0a4c7930291)) (q (w 0x1a34401437b93ba 0x149e2b285ac89df 0x1b222a3c0b712cd 0x187430f45658d1a) (w 0x9462c182508ad3 0x2320f2cb7903c9 0x8f604d8093047a 0x21ea2d6c56d11ed)))) (q (q (q (w 0x16ae2d585a910c2 0xc2ae8a371589 0x2e42da88968b5f 0xc5c1bb8457196e) (w 0x47c10d81268b83 0x371408f421b99e2 0x1dfc32445dd8ff2 0x2b7c23b833701b6)) (q (w 0xdb429d46158d36 0x1a6c30a8d6b0b52 0xdb623984db1b1e 0x54007837106a9) (w 0x1b722d4cb570032 0x187e31d85530472 0x12ee38886af0975 0x2b82086c28b0219))) (q (q (w 0x264c69f46299326 0x18a634486288d93 0x37c4c946cb81be 0x1bbc11c85528dbb) (w 0x2ec211cc6850cba 0x10e421f85a90af2 0x15742ff84bb13ea 0x7ce0f987110dbe)) (q (w 0x6ac4a282c90dfd 0x1abc27281dd03c6 0xe4c004800f0062 0x5943208439087e) (w 0xeac13385d108f6 0x15740f881f31876 0x9ac3e541f38e22 0xeac282843f155e))))) (q (q (q (q (w 0xdec14042c99876 0xb221bdc5ff178a 0x13a4272837b0ada 0x37c23786290dba) (w 0x115400181f30e22 0xc61b85348593 0x2c8461b8b1686f7 0x11bc26984e906f6)) (q (w 0x1bba1bdc2c90006 0x31e4380828117ca 0x1c4406f85ff0d72 0x16a621c842e88f7) (w 0x18fc2e781bf1925 0x13e465841bf8c6e 0x16a40df843f002a 0xc0c37d864b0cae))) (q (q (w 0x1bbc004805f00ae 0x115412081ab0406 0x15e3888701125a 0x9d405084b90115) (w 0x8cc059812680bf 0x32c4181832f0222 0x52c0b480a300be 0x21435786fb1b16)) (q (w 0x10fc22280150726 0x30ec2ae80a10872 0xb2423d85350756 0xdec3888701125a) (w 0x4422a800303e6 0x17c65840118012 0x8cc059811c8223 0x44427f845509a2)))) (q (q (q (w 0x14b40a581690146 0x192c32b8393010a 0x11ac2e7826b1742 0x4431b863f0806) (w 0x30ec2ae80a10012 0xb2423d85350756 0xdec3888701125a 0x115400181f301be)) (q (w 0x4462b685048023 0x18fc123826b0111 0x22a044c439085e 0x27ca045c2750142) (w 0x28c1f2808b00be 0x30ec0a5816902d6 0xc08885350756 0x2e845f58cb08117))) (q (q (w 0x14b41bb83931302 0x1bec32586570116 0x2bc404481110d5e 0x24b402b8011076e) (w 0x37c2ae846f0e02 0x11ec1d58c3b0e22 0xb2422a81f306f6 0x15b43f340118006)) (q (w 0x492044c00300af 0x198c3a5852d006a 0xc0c25c8e731962 0xeac2ae808905f6) (w 0xdec23d86050222 0x7cc00886070406 0x22e00180df08aa 0x17c63b80850245))))))))) (q (q (q (q (q (q (q (q (w 0x5a40b580a30112 0xc0c17d808b0296 0xb2429a83ab1876 0x44406f86070406) (w 0xdec23d80110c0a 0x17e001845503e6 0x15a042c10f0111 0x80c0428cb10972)) (q (w 0x4430281110c0e 0x17c570865908f6 0x37c1bd845503e6 0x13fa008c7110006) (w 0xdec0088711087e 0x17c262805680bf 0x7cc1bd847b0022 0x2432008c00308aa))) (q (q (w 0x17403040578afe 0x17e2838d1510ca 0x346c02f80950c11 0x157406f82c11ae6) (w 0xc008869308de 0x21600782a480c3 0x19e40b480c50fad 0xb0413982750d2e)) (q (w 0xaf2044cd730d26 0x6740cb808901ce 0x1824030855702f6 0x141c34287ed00be) (w 0x441608d731a36 0x1574349846f01be 0x2a0c30440118006 0x1a4c160846f10ca)))) (q (q (q (w 0x346c6b985070aba 0x17e00180a100ae 0x186712853b0c91 0x19e44808169170d) (w 0x137c4b540898a0e 0x17c04ac19d0117 0xb0468d80571542 0xc2ae86930142)) (q (w 0xe642f3861480af 0x17e68a8ded0d1a 0x16ac1ea87bf10a5 0x35ac43e84d500be) (w 0x1914001855d12d6 0x17e66782790c8e 0x17c4418da51579 0xfc00980a108de))) (q (q (w 0x15740048089033a 0x221202fc4550006 0x3692051c46f0e0e 0x1a341cc85e706da) (w 0x11bc68a8ded157a 0x31628585330142 0x374c4b584d50ee9 0x1a6c6b586490efa)) (q (w 0x314436888310f6 0x157405080a300be 0x4c29980570006 0x250c009c19d0a16) (w 0x16bc48a405f8022 0x39c09c40a38142 0x2dc05a87270e9a 0x9d4436805f0146))))) (q (q (q (q (w 0x14cc00880130566 0x21a2009c1ad007e 0x224009886b0116 0x15740508455033a) (w 0x4e00480110006 0x2a0c02fc5851099 0x22e00180a10026 0x161441b800d1069)) (q (w 0x2842d7805e8147 0xf52062c0030146 0x192426a829316be 0x3643d5877b0bf2) (w 0x22c05180c5199e 0x185c34d8d6b10fa 0xfc299801100ae 0x284009805f0a16))) (q (q (w 0xc00984790006 0x25458a40138022 0x28400982811636 0x4e00880030aba) (w 0x1e844f48d230b8d 0x2dc05a80d90a7a 0x2b5c58d408b8d36 0xc0088b150142)) (q (w 0x18405287be812b 0x116c1dd84af08ee 0xc2bc8d6b08ba 0x2114432887a818b) (w 0x11741b480c48223 0x78a062c87d0d36 0xc1c29480310c5a 0x19e448081690112)))) (q (q (q (w 0x29741e241258a0e 0x1d341cd866b0272 0x116439487271c6a 0x16bc2e080b7016a) (w 0x1154092886b04ea 0x14cc02b855d0142 0x1614427890701be 0xb9c45141398006)) (q (w 0x213c43288850272 0x239c28380130aba 0x11bc0088095199e 0x49209cc0030b0a) (w 0x28c43288511306 0x2a0c08880c50116 0x28422a846f01be 0x142c29986170aba))) (q (q (w 0xc2c28ccf0a0e 0x4e434d8d6b10fa 0x15c04a88e70026 0x219468940578022) (w 0x2454009850708de 0x1574008809500be 0x4e05080570006 0x2aa40508ad70b59)) (q (w 0x4600980030022 0x1e245e084b313d1 0x276c46940138eae 0x284457405791a2) (w 0x22e2eb840880bf 0xca409340958106 0x2e040db40a3898e 0x3b407887b6818b)))))) (q (q (q (q (q (w 0xbd417982ba81db 0x5a4254861e8223 0x307c283868b02e2 0x49633c85871212) (w 0x22c209cc44517ed 0x21e20cec0a10056 0x122446141ab8d1e 0x22c20f9c0a1037f)) (q (w 0x4ba140c1f30906 0x22c414088c30056 0x104c431412f83e6 0x10442078bfe83e7) (w 0xa2413f82028503 0x8d42a1427f8cca 0x29041e34293845a 0x15f46fb42c18792))) (q (q (w 0xbd659b82d08593 0xc1e26a84db0f7d 0x35ea197c56b1591 0x66c2b243698846) (w 0x124c008891086db 0xe6e0048c2a86f7 0x7f21dbc3b517f1 0xdec46e41fd981a)) (q (w 0xb2e02082ca86f7 0x2fca1ddc48f11b9 0x194440f43c58c9a 0x233424488dc8807) (w 0xeee1dd88bb06f6 0x2332204c2831359 0x103e45d837b0912 0x1e02217c5611729)))) (q (q (q (w 0x1792235c4af0962 0x14fa203c223080e 0x98a23cc5ed0302 0x193437d426384d2) (w 0xf5c1f084ce88f7 0xc76323831c8953 0x3452259cbb91641 0x1b7c15982a908fa)) (q (w 0xf542e38e3a8553 0x19dc60f45058f42 0x9fe329827e8a6b 0x6b429dc2b31305) (w 0x80c37789de8a7b 0x12042a787048acb 0x16a635487208a9f 0x216a2d5c48910b5))) (q (q (w 0x219c2d588590022 0x194c36d45ab8e92 0x16ac06888568b5b 0x16ae3af850481a3) (w 0x95a2d7c33f0e59 0x34f435f42578b7e 0x2e122e3c4350b7a 0x4c448d45f987c2)) (q (w 0x8c474146158692 0x185415d82bf04f6 0x138434d820b15be 0x187e1a4891b09b2) (w 0x18f2062c17d0189 0x181421c87010faa 0x12dc2618bd309d2 0x203c54985cd1342))))) (q (q (q (q (w 0x13a4507462d8d52 0x276272809c8cd7 0x2f4a34bc3f31421 0x1b9a35cc4e509d2) (w 0x1b961a1818505fa 0x2b237bc3b31af5 0x1bfa056c5070b0e 0xbe2383c6850d5e)) (q (w 0xd36351827b069a 0x194432c82dd0291 0x17e015805e8cb3 0x2c3a3a0c3e31391) (w 0x304152474984fa 0xdec45d4757987a 0x13ac2fc477d919a 0x62411482368eff))) (q (q (w 0x1e061a8822f0bea 0x17d40c48b53046d 0x22da117c351045e 0x192211bc02b0142) (w 0x139c314478984f2 0x1e8e20285e48f27 0x1e9e46780111179 0x1eae3f080110fbd)) (q (w 0x1ebe5e9801119ed 0x1ef6028804f059d 0x1f2e46180111161 0xa7a3ebc58f15b9) (w 0xc6e18d81cd041e 0x22fa0cec19d1185 0x17c46047e795c6 0x1fb601d8d9880bf)))) (q (q (q (w 0x1df23fcc5890111 0xdb23fec4910916 0x339c317850f04fe 0x141c2c48bcf05c6) (w 0x68c4f08c5684ff 0x114622880188a1f 0x1154401c49114c9 0x206642a8840901b)) (q (w 0x2b6a40fc5e31a1d 0x66c68a88190552 0x1624283866d05c6 0x354c2248d3a8553) (w 0x19145224449801a 0x20c627287069057 0x314c4e184050bb9 0x1624283800d0cda))) (q (q (w 0xa9414589769067 0x1f1a41ac0df1246 0x14a410c822104be 0xe3401d8031103e) (w 0x18d44198035106a 0xdc3f186f30a1e 0x124c2488b130e3a 0x1624283866d05ca)) (q (w 0x22fa01bca35001a 0x124c2488a650142 0x112201bc48b006e 0x1c4c2e6841b07ba) (w 0x291201dc5890a0e 0x86606888df0d36 0x862110c6b30615 0x3462985b50926))))))) (q (q (q (q (q (q (w 0xec3fe85070a46 0x14a43f68e848433 0x13e4315899c84bf 0x882185c719090e) (w 0x10a42ab800f058a 0x13fc4ce873b0662 0x141c336867f023e 0xec004800d0b12)) (q (w 0xe4c70d803514c6 0x1744101830b0b9e 0x2f3c006871904be 0x141c243858906d6) (w 0x20a2110c67f0cda 0x472185c6b30946 0x114c26889df0602 0x2c58482210616))) (q (q (w 0x80c70d83930512 0xdac12f85d10b9e 0x19fc2438719006a 0x16245e7800d0cda) (w 0x86a110c03b0a0e 0x16d4294845d0166 0x1a6c2c4866d148a 0x22b468c84ad0fc6)) (q (w 0x884283852311be 0x1ff410c8377101a 0xdc00680d10076 0x9fc1544037946a) (w 0xde51a80371bda 0x284c66e847d10a9 0xb8c2c8864f0ca6 0x284c23e88188077)))) (q (q (q (w 0x1bcc16882198cca 0x66c171867f1a06 0xb3a10dc5911a22 0xb8c33f82d10432) (w 0x294210cc5910336 0x7844ac82710066 0x2b743da80ff01de 0x10b4509866519ba)) (q (w 0x9245d28a7b17be 0x66c17180df0436 0x86e01d82190b22 0x784019809304e1) (w 0x2b743da80ff1b5e 0xb8c33f819b01be 0xed4213841d0432 0x1742c8803b08fa))) (q (q (w 0x37c3da83708077 0x8640b18adc8433 0x17432e803b1846 0x154c6d6892908fe) (w 0xb8c0cd821b131e 0xee2c880df0cfe 0x122c4388dbb10e5 0x21fc2ba887b0922)) (q (w 0xee01b803b10ee 0x3420b1c4c70db1 0x2acc40242199652 0xa0c06780c106e6) (w 0x88618c875e8437 0x1f82124c82b0535 0x2a5212fc7df0142 0x86c0a4427186b2))))) (q (q (q (q (w 0x16dc6bc421b81e6 0xc344e6814b04ff 0x5043ab87dd019e 0xa0c468866f0aee) (w 0x46c45642a9907e 0x22fc15488dd0142 0x46c237821a8237 0x234410c867f0cde)) (q (w 0x122c45f411b907e 0x46c46e80a10433 0x86e24888ac8237 0xec51a8c390236) (w 0x47201dc493006e 0xb9401d411b944e 0xc5c448403b946a 0x2841bd82a986fe))) (q (q (w 0x22fc468821b0afa 0x22fa180c0370916 0x1ff4245830b95ae 0xb8c0f588df1aa6) (w 0xec43a8301107e 0x33cc0538dae85c7 0xa0c31787d5131e 0xc2a053c2b501ae)) (q (w 0x784027837501ea 0xb415a836d014e 0x153414188130336 0x19fc3378cbd0c2e) (w 0x27e416f81eb11be 0x3ec61e402d8b1a 0xb7c3378283006e 0x21d417180d1005a)))) (q (q (q (w 0x1a04185402d8076 0x1f743f18a170342 0x7ac46f8813005a 0x185c2c689f90a9a) (w 0xb8c06882df197a 0x2e7a016c03b10ea 0x19fc0a48ab3019e 0xb414182df0cde)) (q (w 0x124c43a82e301a2 0xde4de8de8805b 0x27ba01dcbb712d9 0x16dc50f40a784ea) (w 0xb8e17580d085bf 0x1644283870d0ff1 0x89c0c743018d2a 0x3a4012872e831f))) (q (q (w 0xa6414d85130586 0x21b44ea82bd1ad2 0x29b2185c2750566 0xbb40f583319506) (w 0xb424988d9117e 0x2c4c6ab88d086d7 0xdb617688d51006 0xe3646a8d571005)) (q (w 0xe3446883010695 0xbb44018455005a 0x185c35a88bf06da 0x22fa180c49306d6) (w 0x1ff4050834b8926 0x122c401830106d7 0xa7407186308603 0xacc4368c9b0532)))))) (q (q (q (q (q (w 0x5ec5fa436d84ea 0xe3664d89eb01b6 0x21b415d8749057d 0x182c63e43b58566) (w 0x106e1a0802c87bb 0x14a41db84010735 0x16242598bb914c2 0x23440a5866d0a0e)) (q (w 0xacc33f89b50532 0x22b445f80a1107e 0x23621cdc02d04ea 0x34417581eb1c86) (w 0x32220f5c83f0736 0x3443f180cb1362 0x1ff40f5830d062e 0x124445f88ad0142))) (q (q (w 0xb4180841b0916 0x122c45f802d0662 0x864050821a805b 0x370c0c18a8883d7) (w 0xc3c18a89e51bd6 0x96c159886d04ea 0xb40f587fc8433 0x643ca893e805b)) (q (w 0x130c25f800f002a 0xb6249802c83d7 0xd9a10dc9cb1489 0x133449742eb844e) (w 0xcc600783e88603 0x12e4042c0150109 0x2121cdc4c517de 0xc3453c40858032)))) (q (q (q (w 0xdfc5bf8a731522 0xdbc4b443b78aea 0x26fa1f4c6010c06 0xcc220dc60b09da) (w 0x12d2198c451002a 0x107615d83b50b7e 0x212213ce651365 0x189a224c4bd099a)) (q (w 0x2ea21f6c88907da 0x16dc501845199ea 0x11f60c289ce88a7 0x1b5a23fc3390b5d) (w 0x4a251c6d90ea6 0x151473484db06a2 0x1a6c6c78bff15be 0x12fe1a18d908967))) (q (q (w 0x13463038cab0df9 0x342065c0cb01a1 0x19345724287850e 0x17c45b386248a1f) (w 0x1a5c21a83ca8a47 0x18405284768a8b 0x19cc1df87290526 0x1f6429182511cd2)) (q (w 0x16140f485f116ce 0x19c0328d4f0d36 0x10d471f41e9999e 0x7a45e08d470026) (w 0x7a66678d4f0b0a 0x192471f85b70eed 0x1d743ac872f014a 0x2d6c23a83bf04ae))))) (q (q (q (q (w 0xf4c26a8473122e 0x19434d858503d2 0x342052cccf00ce 0x58406841e9864a) (w 0x94615680d082c3 0x3420b6c16d01a1 0xaac06842578562 0x34e06980d08527)) (q (w 0x342155c2af01a1 0x35406842a7854e 0x30606080d081ab 0x342067c0cf01a1) (w 0x19d406842ad8cde 0xac633d80d0855f 0x342192c67901a1 0x59c06842e785ce))) (q (q (w 0xb7616e80d082cf 0x342141c28301a1 0xc7c0684285850a 0xc8619080d0863f) (w 0x3420b4c16901a1 0x5c4068416f82de 0xbbe14782ee82e3 0x5e20b9c28f02e5)) (q (w 0xca40684179851e 0xc9e19380d08653 0x3421e9ca1501a1 0x2734068454d942e) (w 0x163651680d08b13 0x3422c8c9c701a1 0x288406845af956e 0x18ae56680d08c4b)))) (q (q (q (w 0x342317caab01a1 0x22940684631955a 0x19be58e80d08cdb 0x342339cbd101a1) (w 0x269c06846759722 0x19ee59780d08cf3 0x34233fcca901a1 0xa3c695468199be)) (q (w 0x1ace39980d08d2b 0x342379cce901a1 0x23c4068470d95a2 0x1c665cd80d08e27) (w 0x34238ecdc901a1 0x23f4068473399a6 0x1d4e72680d08e93 0x3423abc99101a1))) (q (q (w 0x384406847959646 0x1f7656180d08f6b 0x34235ec6bd01a1 0x240406842b5856a) (w 0x1c0e38180d08fdb 0x3423fcc9c101a1 0x2074068480392f2 0x20364ba80d0900b)) (q (w 0x34240ccba301a1 0x7b4068481d9412 0x207e4b880d083db 0x3420eac28f03a9) (w 0x85c06840d781ae 0x17de14785f6842f 0x47a414c82f01a1 0x16cc068411f851e)))))))) (q (q (q (q (q (q (q (w 0x209e41380d08b67 0x3421c7c38f01a1 0x22406841498292 0x3600680d08113) (w 0x342147c28f0bb9 0x28c0684125824a 0x102620480d08147 0x3421e2c3c501a1)) (q (w 0x208406844038806 0x196632c80d08bbb 0x342056c0ad01a1 0xfa406843b7876e) (w 0xe1e1c3845c81a3 0xfa617083730211 0x208645c802d1161 0x20be4658c211225))) (q (q (w 0x15cc0f2882309b9 0x17c42f786e90c86 0x1cbc16144dd8dd6 0x2dc6c0829e9047) (w 0x20d6064803c9067 0x173c32083f90a55 0xbcc5b38e4e87f3 0x7346e786231c8e)) (q (w 0x1a6c7348bff15be 0x1c142d4870085e7 0x2a642aa45a98d0a 0x182c4c7865d0cc6) (w 0x198e1d784ed129a 0x20de35882850cd1 0x8d420885c312d9 0x10462db81f91c7e)))) (q (q (q (w 0x32bc4b6838505bd 0x35a16fc5b71c76 0xc7c15545c3901a 0xc44110431f850a) (w 0x147c63f872e8443 0x16fc6f98de29083 0x12e463b48438b6e 0x1a6c706484589ca)) (q (w 0xe8418e82b8909b 0xa9a427c1850ade 0x1bea428c0cf05ce 0x214e34386af09d6) (w 0x9421bdc0a106f5 0x1fba42ac64b0cb6 0x46c09348578f56 0x4a409582ba8237))) (q (q (w 0x60c07182bc8253 0x21660a68b6a8257 0x1daa42dcbad140d 0x216a3b5c57d00ce) (w 0x2fc1ec485b86fe 0xc5473248618192 0x2332137c26f07ea 0xc3418b87e102c6)) (q (w 0x22fc24988ca82c7 0x219623f885c90c7 0xf841ed84470479 0x240648079125e) (w 0x1ccc1b940098016 0x28fc3ea86388017 0xa0c6978872888f 0x94231cc83d04e6))))) (q (q (q (q (w 0x32c14948678296 0x8d44ea48698652 0x123c45f42358462 0x1f1406d82d690d7) (w 0x21cc3d883410576 0x5c41398283050e 0xb5e19282a70526 0xb5c43ec0cb0fc1)) (q (w 0x21f408442d7861a 0x3e2449c70d126e 0x294a07cc5dd0de6 0x3bc0ec8873049a) (w 0x24dc44980f900b6 0x16e16b81690e1a 0x9344648a69117d 0xd041b38e430f8a))) (q (q (w 0x1f82027c055009e 0xd0c467836903d2 0x230c142880f066e 0x9cc15e817b0c72) (w 0xf1415380db0576 0x944139863110aa 0x20f4439804f0bba 0x15619282d700b6)) (q (w 0x37d4466861f119d 0x390c3f088c90652 0xd04455888b118a 0x5c43d882870526) (w 0x13c2ee832500aa 0x230c0bd886b05ae 0x20f40058873030a 0xd0406d82bf00b6)))) (q (q (q (w 0x219a005c00b10e6 0x18c48281b9050e 0xbdc549404f8212 0x233c1918655119a) (w 0xd8c46485871bea 0x6140de88c304b6 0x944027814b02f6 0x18c48282870b0a)) (q (w 0x222c4628109092a 0xb5c02d883d064a 0x218c349886b0016 0x232202ac7c510fa) (w 0xb3c12d82470272 0x153408b817b037a 0x52c03189050d66 0x125432c8293009e))) (q (q (w 0x203c06586f30212 0x15bc3e28283064a 0x154439800d1186 0x21ac02d883d0016) (w 0x13e3f088630d26 0x54432384791129 0x15614f829b029a 0x14aa02dc65717a9)) (q (w 0x264c37e40f98e4a 0x1aa437a88488273 0x11602287308373 0x188a16bcb4307e9) (w 0xc5412c8299041e 0x636025818c86d3 0x20fa23cc30f1311 0x124c42545dd8912)))))) (q (q (q (q (q (w 0x20f44a8883b0022 0x39c22eec83f0bba 0x354093461f868e 0x1c5c27f40d580f2) (w 0x18e610389c88c63 0x9bc732809f132d 0x187c5ce8343008e 0x187e13a89331366)) (q (w 0x3c603580f10211 0x17a42918d8902e9 0x366c20c8e2882eb 0x13841ea45239786) (w 0x3d4240465989b2 0x24d207ac68f089e 0xb7a023c9d5008e 0x28046768a751b9e))) (q (q (w 0xe1a359c5b70d36 0x30c436d4387816e 0x2dd2386c6990c86 0x126c5b642118422) (w 0xa5422c8ba70c92 0x118a107c20f08ba 0x1034231449b875a 0x10dc5a6440d8796)) (q (w 0x38d43ad87710f06 0x130c19847259ace 0x2e6428488371416 0xabc35e85ff160a) (w 0x1a1c5de87b30cde 0x12dc0f5433189ce 0x12de2c28c7e83d7 0x2a2261c4c31315)))) (q (q (q (w 0x5c41c9475b891e 0x21b4420875c82e3 0x250c45e48378566 0x123c401825e9077) (w 0x123624688ca9007 0x20f624784930151 0x29cc41fc48f1155 0xd9c40085109083)) (q (w 0x1d6439383390e6e 0x36424f80b50f42 0x210414b848f1156 0xffc217879f02b2) (w 0x21b42818c0d164a 0x144c0d686b50566 0x17c2bc880304ea 0x118a0acc83d118a))) (q (q (w 0xbaa1ffc0430096 0x21b41ff8da3067e 0x1a423142eb8566 0x1e3c39b83cd075a) (w 0x3643938a070ee6 0xe1c05a8a5507fe 0x144635a82b310da 0x20fa178c2f10db5)) (q (w 0x200c42081ad0a22 0x5660ac883d00be 0x9b415b8b430175 0x9d449d8158856f) (w 0xdbc4b141599006 0x32c0f645118ece 0x2c340ac825f03db 0x2e5c5b988368e4f))))) (q (q (q (q (w 0x31405a8219061e 0x7ec50383871112 0x9d46d88a730a26 0x3161bf88c50bba) (w 0x86619f8339106d 0x22ac06281ed0fc1 0x161402f86b50e4e 0x123c41e81590bba)) (q (w 0x18f4068819c818b 0x251c4278717088a 0x93412d8363046e 0x284015880b0d6a) (w 0x97c1868e9281a3 0xd044a183670f4e 0x142c6da87c301a2 0xac05080c50ce2))) (q (q (w 0xc3c28f40d181ce 0x5a4428808882b3 0xd9c186851103aa 0xac338858b0682) (w 0x20e40ce41ed8142 0x177406281ed046f 0xdbc4fd41ed81a2 0x19c4354809d0ece)) (q (w 0x276050802b1076 0xacc436827507e9 0x31404e82368673 0xc417381e2813b) (w 0x75404481690fda 0x22f4264819d0b16 0x27438b870b116e 0xac0f6824d06c6)))) (q (q (q (w 0x28406280d10bba 0x22608084808063 0x27636a8b4b0dad 0x105a068c85f05a1) (w 0x40614085f309b6 0x17720f6c5e90d21 0x115c4c442378ff2 0xa62140c31116c6)) (q (w 0x127c0ae83a91c26 0x36a21d4c747016e 0x9e40a880551666 0xa6c14f864704ee) (w 0x158c3d440558ae2 0xf0c00f8044882f 0xd0c15140458796 0x22f405088ce8547))) (q (q (w 0x154c69385568787 0x21c4008887289b7 0x2b04465469190ea 0x122456b88ca8dab) (w 0x1f0c05087c48e4f 0x31460088728e6f 0xf6c2ef85d909e2 0xd243b144f1901e)) (q (w 0x125c46787750be2 0x231427880850d72 0x13c62f386171116 0xd9c3748315152d) (w 0x233c2f88b9d0692 0x13fc26984f109d2 0x189c4ad8431086a 0x125444588c50c46))))))) (q (q (q (q (w 0x115446585b50afe 0x10ac04c44f18696 0x21ca215c43b09fe 0x233c1708cc50c3e) (w 0x276435c850b0bee 0x134c03f82230d4e 0x13fc5a8809b0132 0x10ac30b888b118a)) (q (w 0xa622fbc5dd00ee 0x28e426e872d10ba 0x76230fc833173a 0x37b417085e1043e) (w 0x187c098893510e6 0x231446785e90f96 0x177430b84551116 0x2cb45f0421f8bce))) (q (q (w 0x87c68587010c96 0x232c40789d9011e 0x1aac24b85e70696 0x1dc2158441010a) (w 0x12aa047c6170bba 0x65408b821f125a 0x1a9c1f284a31662 0x23c04880790446)) (q (w 0x179c24b86ab1356 0x13d42208621010a 0x232c40785f70862 0x10ac30b85b50696) (w 0x94c1b285dd00ee 0x93412d836304b2 0x1f1422a849509e2 0x1f841a588cb0afe)))) (w 0x11f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(3,1805979735667294212),(4,72543814309101011777683589),(5,8449572657244435824692),(6,127008962437172),(7,119860593524869),(8,123703179010133),(9,172884213875445634454806026741069583433774),(10,119860593524871),(11,76473634987712128990503090),(12,119860593524883),(13,85771705958532),(21,139102516093015),(22,2040039),(23,75566866777478066511208626),(24,9335065928869056536631),(26,14228693133),(27,20771337532981402851932600449441513476),(28,8301958167859664371848),(29,20771337592412197324946041076980236332),(30,59243416400319521383055493),(34,123616502338688522714783762),(35,34088551882759),(39,1031441974760751156),(42,2292174759633242354063866572644372),(43,8486529217771300364329),(44,5172608729973948614067075218030724),(45,1148548762098712766),(47,1139536064412590180),(48,302088200883787141713769283634),(64,1013422626637512837),(66,131956026753228),(68,9076798001593970114745),(69,72845898136035275568423052),(71,5192923327831678374341254526443573),(74,72845898136035275568423069),(78,633901773896676373164203671724),(80,16979255381),(81,9335065897534787518516),(82,2576175541247758888272567550156809),(83,68723168157716),(84,1139547059529613432),(85,846763051743076492),(86,1085494519158644788),(87,117661972979867),(92,563000534983155748),(93,378313914779222020),(96,10000425012),(97,123159597719686),(98,1139536065151549495),(99,72543445140003215945023496),(101,10537312308),(102,69823015288879),(103,10000310324),(104,40877594701418502638571593429832450184),(105,14295408692),(106,8117414155483543019572),(107,1040435979809529908),(108,15089819494550180372486),(111,163),(118,123159731953796),(120,968375084887711879),(122,999917328065290387),(124,70126147029229946415054908),(128,4686036001306335371334),(134,8080498149338322731155),(136,33539064520726),(140,1135028614817218715),(141,6936813527567078408332),(143,76170443977819527712964661),(146,4888650045273899197649841059971124),(148,3691397147),(149,30239925542919),(151,139103657795686),(153,2150158270771006118244576951386156),(154,378315014492176388),(155,88255274419400942389723140),(156,633902378359595186575514108066),(157,633901772789241148365995319316),(158,125359358943337),(159,57180846399558),(160,1040432681274720391),(161,9408879933364500881543),(162,8560329705974398378119),(163,468430992672677956),(164,74357940746170611323273268),(171,563012082606710829),(172,17613609734229285804612571495567343620),(173,10773132750418941878276),(174,10773348923201055662084),(175,10773348927599370608649),(176,95119098552372),(177,77379960331966627763953717),(179,92919806599220),(180,125905424130100),(182,828757449729155124),(183,125905692565556),(184,8449563661043385016372),(185,774711505958502453),(186,4685981958661636489263),(187,1026915284316102788),(188,1026915284114505781),(191,1026943868463669333),(198,262464748901864310168371920935),(199,144296673280162957671068393711234342780967),(200,10847144912193109417993),(206,1139537163924217958),(210,819750800968704134),(211,262473816140686350512724017158),(212,1035923583082487942),(213,1112515566226948150),(220,631425893596650097140116676770),(223,126458937524310),(227,279808000370424893023302664236),(230,69827377856572),(231,609133602644387472758243901590),(232,6235476935654773530676),(233,455617248347862551842549194846),(234,1144053409075879989),(235,572025879736934455),(242,314470925970268385673990357028),(244,103915459944500),(245,139103322218702),(246,4685981958661636341798),(247,37480611392548597437677612),(249,69827377619015),(251,1139543212379906212),(252,563012083211083817),(253,454896551404675113),(254,17614360247760827874246398087079804932),(255,14610325736477352624168),(256,633902377990552206066352316566),(257,102266259734690),(261,68727664525357),(263,152464613160789033019430487050509244342309),(264,468429891147636781),(267,761194658420269108),(268,2150192928557859441011079327662084),(269,4612172464368526991396),(272,1842040974185308206),(276,468430989786751023),(279,572013781216280623),(281,30240126828564),(282,61026586763311),(283,1031427681042202664),(284,631425288912419899384035377314),(286,7674773355910401163398),(289,6494042135699504857224),(292,563009331076177940),(293,16040190086),(296,9002839868169239298100),(299,9076653869361651695668),(303,139102583947420),(305,1085469776657268881),(310,56630687752199),(311,1182078347344515509260360530214406964056834054),(312,9408879910273146044591),(319,4612194982366663901220),(320,562996687296487477),(321,12282388532),(322,12550823988),(323,12013690932),(326,7748474768760792842387),(327,76171182140351087094431797),(328,851235858467405865),(329,9002857885867223187508),(336,1416267480067691241893104160633931864637628460),(337,4686036000755170074677),(338,131951194325124),(339,846777896022474804),(340,4612154448319676325929),(341,9002857882567748780084),(342,16712114228),(343,16980549684),(344,16443416628),(346,1040432130579152948),(347,31133049966878134596968452),(352,97926828761958441661038596),(353,1819512527802261548),(355,860288146155643045),(356,454892702644117512),(357,5838544903),(359,855785096552431766),(363,16617114680373791856355710668324012038),(365,563012081667186729),(366,12416639028),(367,170159960956102633712153737105174216163372),(369,16711622708),(371,12416524340),(372,1103486374659940518),(373,20106642492116004871223959623458504708),(375,1116994424628641845),(376,5132068673496107718014827326111780),(377,314474553079809162984198832194),(378,4989943235330579381097316714094628),(379,76473561187227784720392404),(382,69827243204646),(384,76472601794365677871710348),(386,69822679662614),(387,314468810017979611403778146310),(388,9445881518899099820187),(389,32040260853936719080628262),(397,572025875709927444),(398,3837386676579804274729),(399,9002853371271070253108),(400,139100906020916),(401,314474553042897657137050665020),(402,16443547700),(403,139100905906228),(404,139100905775156),(405,631425893670464097783578378397),(406,12819284141),(407,4685981960860659482665),(408,5192928284428313620683942714949684),(409,1139528367697477686),(410,9003056068993060470893),(412,247606748421137097696426999814),(414,314473646016437503046470615084),(421,16711860310),(422,571990141984759834),(426,1148550411634647238),(431,4026925103),(436,4169459613795531243565),(437,136903559970901),(438,314468809648900597147781857298),(439,1139534415615606868),(440,896305396087570564),(441,100615448461398),(442,124804368744580),(445,8322211925),(451,55531041890309),(452,11953940565911115702276),(453,1148557009375502524),(454,574474001885821943895132921909),(455,959370087072161844),(456,125358554316997),(457,116561924366468),(458,125358352932996),(459,125358554259588),(461,1080987620459790493),(465,5838921735),(468,36264736058833528320209280019470976185843835011093),(469,126459139006569),(470,12027736550504854511622),(472,968378385771675814),(474,32038821863774984626946052),(475,6788964831207721967668),(477,2064508),(478,4464607518428148318249),(481,1144053407936053374),(482,1130504672546816052),(486,191323345494095),(487,549472143847866391),(488,382836208453361669),(489,9002857885867558862900),(490,15053020595190753755202),(492,923326993851793540),(494,9445881510652964102334),(495,932334193106534532),(497,2287666511357753499685),(498,986377388634980484),(499,40877614981342249843050358738004549668),(500,6752269520687709847638),(502,279807093713003210343625130025),(503,77078356151924928558637204),(504,13429788191944442781740),(506,2028404387190916764624879892971526),(508,77380144830940816575168676),(510,9445818464106941358256),(511,544991085953605639),(513,950360687451996212),(515,138554371768461),(516,7932928714642998607924),(518,36573843421020161032355848),(519,138553566331004),(520,170159960956102633712338150501066515775529),(523,59380540940373),(525,77380661434359820211380431),(526,2535581006945265998886185518415876),(527,876630),(528,932341889620869256),(529,77078245480472634096861318),(531,21103644621060826027381917074181128198),(535,544994935452770372),(547,42540468506038256817591281268511187106),(548,1139542661952815261),(552,309517654655852341339720425522),(553,37783101295547712356712501),(560,50583239761940),(561,544991085953859592),(562,468430992672366599),(563,37480722248663321169739820),(564,76473450484242045187252400),(565,309518863655422903468123865154),(572,3959857172),(573,9445881518900643741918),(574,508963386433019940),(575,1751958533391704108),(582,1013427578197704790),(589,6612365143111286650065565224337414),(590,33854018585804027250196524),(591,14647097636781151133702),(592,1008928926910300366),(593,633901773896658347768967299244),(595,122608030015634),(596,1135030266232471759),(601,21104030014093694190864440739932684343),(602,68726725247027),(603,544961945942671367),(605,1148550411634614491),(607,69826370789398),(609,9445872508951267483836),(612,572019281995948094),(613,544994385696464934),(616,633902378359595188228338614447),(621,631423777533779945867128914054),(622,1416262035549779929676059178658915905859698741),(625,1139534415481462938),(631,614090803816416130059610931383),(642,67793163363561775000773786327532978220),(644,15436906723),(646,1085494519158989007),(647,1130533264211607716),(648,77078356151939224693080148),(649,55528894382125),(654,14965989398),(655,2150098843603716459575852614696964),(657,172882053798822848574626307808197697978412),(658,130300517498933),(659,463926290647785513),(661,1062977070777794724),(664,2576128489248662452534512252690452),(666,8892393620049025999012),(668,1819512527668027438),(669,101717106917416),(670,101717107875892),(674,4612235519711314026504),(675,5704687621),(676,50583239294981),(677,4169432591651232735311),(678,851275997957562420),(679,42374213577181429352227435052864430230),(682,1071984270166769830),(684,1148554810352246968),(690,5172618633494152180603390147264674),(692,802222928558244474498673328177),(708,1121496923536261172),(710,9002839868169843277876),(712,1139514621251829812),(713,32947139713126520442175554),(721,4169432579004164341805),(724,631424382291869186307911303358),(725,170159794802593252241393799204344600838188),(726,9335178530961013309619),(727,628947897897719350260078379060),(728,508963938873499696),(729,990909030104334388),(736,70126146709430938404036629),(737,631419242253896213419093295156),(739,563017031214760013),(740,13429788193594314162220),(741,13429788191944442740780),(750,1376296),(753,1135039063399170220),(754,1135037413527748780),(764,77380661402831324217852123),(765,2555860942179479882243254735912964),(766,311994441502579288907440308268),(772,1080963974248079414),(777,1080995317645164718),(778,8523849751),(786,633902378470018916152197267508),(788,77380661380303427321823394),(789,77075810226505035684167732),(790,633902378470253128074651156566),(791,1022420481855488052),(792,9335137992517187502288),(793,103911432634409),(794,123155839623302),(796,270246217769164845),(810,9261310487120478986302),(812,15053115179580162408514),(817,9408884439713444389047),(821,9445881516150522347727),(822,604183654732187160241427783732),(823,77078356138423475189858356),(825,1148557009375043636),(826,64382089098034530724585524),(828,9445872513899069415476),(829,564567155771016736374351102004),(831,118207835955252),(832,959367887646392372),(840,963886880704634934),(842,138551150108725),(843,68727664648261),(847,37783470270965980770877486),(857,314474553079791146386330394690),(860,9408852910117939150934),(862,9445881522747390451764),(865,633902377325937933076073472041),(868,631423775873361286408464285858),(869,9445881516150320717996),(872,9371972879436846129237),(874,1117019165787357278),(876,1153060608667254972),(878,140200551833772),(880,391843407506776071),(882,572017632728244265),(887,1148555905367113890),(889,8449437548706731819060),(891,5172586445541567549735895783719047),(896,1153061708313116862),(897,1040432130981806132),(899,9445881510652762874046),(902,626471412470813048267707555908),(903,572025879736582199),(905,9335137994716411568180),(906,1022421581367271574),(908,959367337286344756),(910,1107986125392363572),(913,1751936540138848260),(914,1393949039022925094094407786310631829287764034),(915,1117016411169857656),(916,1787965337157812228),(917,463926292795285545),(918,1751958533056086060),(919,1823994134176776196),(920,1842008532686258180),(921,125906363392052),(923,139102583947408),(925,9445746396616090771590),(927,3318037),(928,279256165937225769),(930,3219749),(931,3252517),(932,76776124305164667873689652),(933,73753035317191154599231637),(935,3252519),(936,727940178971584252433408524311),(937,9076653868810956357684),(938,1769972931565568044),(939,139100503121972),(940,1783483730447679532),(941,1139547060267827320),(942,1819512527466643500),(943,1842030525603495980),(944,2271773491464582780508344156209156),(946,3350833),(947,1148557008704381135),(948,77380661434362020106969276),(949,55528558764037),(952,3252551),(954,14942340130748496445506),(955,218259904036963),(956,14610298737421724516418),(957,224307217989731),(958,138552828133500),(959,77380661402831324217827543),(960,4685941425712012869679),(962,77078319244936979655917692),(963,62266173747773407411372166),(964,67076786397203),(965,37480611536681379444654146),(966,468422192754098183),(968,468412297619251205),(969,633902378027459205012183679138),(970,9408663730891747278900),(971,8389304397),(972,954863736451006548),(975,468430992873914404),(977,1135037413527888044),(978,68723168157732),(979,9371959417022582866041),(981,1013427578130890873),(982,1143994578694602878),(983,68010121097625910757654649),(984,963850593599782998),(985,1148557009174143191),(986,1148518521434718260),(987,123155101302916),(988,136898996650116),(989,80274013601924),(990,855785096552194183),(991,32039855016569794759639046),(992,8560329682882506645654),(996,1035927981732978822),(997,8486515701484524347494),(998,1148557008301646014),(1000,628947897750361596845895303334),(1001,116561924366501),(1002,105016045478050),(1003,8892371075658583146658),(1004,572024230469156911),(1006,8523251547150365147188),(1011,139103255052409),(1013,455617248347785985701014192191),(1018,9445872508950931800237),(1019,604183958513357732669514031252),(1021,9003042556542897758381),(1022,16913473660),(1023,69827176570927),(1026,544749234625557139980396167220),(1027,113811198795911),(1028,1148557009375518910),(1030,631407152995700067127346233396),(1032,5192928284126082183797983338430668),(1034,544996034964398118),(1035,4686036006805034360880),(1036,6789185535631103860788),(1037,88255274563521079140515880),(1038,1139511871801630772),(1039,1139511871331786804),(1040,116556286443604),(1041,262463237929061735117369688068),(1042,9445872508951535780027),(1043,1148518521635921972),(1044,959370087072415796),(1045,68726724927539),(1046,1842030525804879918),(1047,1144050659156738168),(1048,9445881510652964200638),(1049,46733271146501),(1050,7231862353554427674757),(1051,17614380458366584147917967953282351108),(1052,6912925751),(1055,123709420126292),(1057,2535581007852476854415173825634308),(1058,9408924968811823866001),(1059,53882311630898),(1062,314474552710721136029979852844),(1064,846769649685143604),(1065,1153061708313092311),(1066,1112490274037334068),(1067,1117016417009041564),(1068,4021858611570007154696),(1069,4612154448319676391460),(1072,923326994590113926),(1073,14362280022),(1074,262473513798528459466831339524),(1076,9335151480773127938100),(1077,14363041878),(1078,1491011),(1079,42041906573286160531337529889649754257),(1092,3984965149812410720297),(1094,3837377668281373466660),(1096,3837377668281373466665),(1098,2150098844208105591415719610859524),(1100,68725584339004),(1101,2150098844208105591415721020260358),(1102,1026915284316102793),(1104,1116972980930379896),(1107,123159665344633),(1108,1117012568181407864),(1114,68727664844845),(1123,77078356129417375983788144),(1131,4575269962973801201733),(1138,20605305822063862181305002000046735396),(1153,42372976196676532995588376372647837832),(1156,9003096605238333579460),(1163,6912983127),(1164,8855473083358559150134),(1165,69827377741886),(1166,69827377741879),(1167,779213455781740692),(1170,37480611523167831783391252),(1171,1116993323036344440),(1172,1071984270166614182),(1173,572024230469492798),(1174,1153061708313116883),(1175,8117549263472565567628),(1176,67624126308374),(1178,34088551882774),(1180,131949516382249),(1181,5838921778),(1182,69827377725500),(1183,9335034403677772824780),(1184,55531914207237),(1185,8523538487),(1188,4612140932571314167849),(1189,1153060609405583580),(1190,9408884439714182652111),(1194,463901001746030614),(1195,139103322218580),(1197,508966138500735024),(1198,77380661420849018576756758),(1199,722988418740655753939327975428),(1200,69827176415287),(1201,9408979022453115945148),(1206,262470492037476332793191841836),(1207,626472622282310627746025013436),(1211,9408695262688423854230),(1214,626473226745130295440045637693),(1215,963872030854643752),(1218,105015844151461),(1219,572025877991907383),(1220,32989308690452),(1222,9445872508949925167261),(1225,1148522920622260386),(1226,1130507972356915350),(1229,1153060607593250925),(1231,950360688727212182),(1233,86321663098964),(1234,1148519070989205558),(1236,1153060608667254963),(1239,114905944981512),(1240,12013199415),(1241,69822679760934),(1242,454896551270432809),(1245,4949482416688577983912224267509798),(1246,68723436593188),(1250,8523251547150365147271),(1252,32989040255012),(1256,563012079989465129),(1257,4058752127206357917734),(1258,34088551882790),(1259,1139514621251829917),(1260,13825794191),(1262,1148550411634647175),(1265,3837377660034230853670),(1267,32040223852353383504846852),(1268,69827377856604),(1269,69822679785510),(1272,8855464076159572877366),(1273,75566055071188231870718099),(1274,9445818464106941382829),(1275,633902378470253114877692625053),(1280,68727664943149),(1282,8560329707622524969126),(1283,6778749013),(1285,74357940935341591244529842),(1292,562979093835259945),(1293,69825095983126),(1294,55531511914516),(1297,36574064813484140019458089),(1298,144297005627674726300701199195155183345670),(1299,121508518387858),(1300,508962286787174438),(1301,17046683732),(1303,990895282651799685),(1307,13221142548),(1308,69825297104947),(1309,9261373541367915528358),(1310,5838921766),(1311,9445881522749001547966),(1314,68727664902197),(1315,7674638263315883761806),(1316,37480869849646856606982210),(1317,563000534983155732),(1319,594278926303732229409510375560),(1322,3691421734),(1323,8523825246),(1324,10000048213),(1325,101165137297417),(1327,936835043887792261),(1330,16711843924),(1332,8892344050210917433480),(1333,17047216301),(1334,17047691390),(1336,69827176136751),(1337,6778691604),(1338,572019282331631663),(1342,77077913376038260135559344),(1343,314470321470415540720478142508),(1346,4685981958661636407358),(1347,50583239794759),(1349,609136019573626447386241278120),(1350,563017031214735420),(1351,9076870067985174544455),(1357,69823015346224),(1358,4685941425714160394281),(1359,6912925718),(1361,9076843046387410083975),(1362,69827377684542),(1363,9076870067985376133286),(1368,9408695262138332397718),(1370,495453140528324646),(1375,68723637919792),(1383,8892344050210917417096),(1385,468430992874070054),(1386,9335151509363249086587),(1387,8523849815),(1388,77075810226508334890238102),(1390,8560329682331811217570),(1391,69827377872958),(1392,633902378211998707192077582498),(1395,8523669591),(1396,56630687752233),(1397,125355601207437),(1398,56631627538470),(1400,77380144857964065217847501),(1402,77379554490082911488811068),(1403,468430990658830343),(1404,69824827285557),(1405,32989040254996),(1406,69826572156969),(1407,633902378470208070085325897885),(1408,843863),(1409,563012082741321796),(1410,77380661434359819607163062),(1411,14942340133497879494722),(1413,17047142463),(1414,5838921781),(1416,14942173484365392265222),(1419,1026920778719633462),(1423,1117019159478853654),(1424,9408924972111030304974),(1426,3837386691972967055367),(1427,1148557009375387855),(1428,563012082606710825),(1429,98410451886102),(1433,2150190453584585897409895756611588),(1434,9445881522749001416894),(1436,495452590638030889),(1437,9445872510600199241851),(1438,37480869840640757065072688),(1439,807168341448901063082990698502),(1441,47832917008403),(1442,1117018059497611305),(1443,9445881522747390746814),(1444,14831886421),(1447,544994935452770340),(1450,968375087236694163),(1452,14831755284),(1454,4612231016111485501508),(1456,74357830281905344559308966),(1457,8389361723),(1458,9408965508355497582782),(1460,9150598491985956544632),(1463,37480722203630075017445425),(1464,9150598490336890331256),(1469,9408979020803647135934),(1470,3837386676580274069545),(1471,4612194982366664106044),(1473,68726255427661),(1476,486445391383175204),(1477,468430992672809039),(1478,33539064520742),(1479,1148538315932745878),(1481,1148557009375371469),(1483,468429892825489444),(1484,633902378470275654318923940002),(1486,8523595835),(1488,860284847150874779),(1490,1144046262788145343),(1491,4612176966318350024741),(1492,4612172464368527114300),(1495,468396903785209861),(1497,631425591586668718407550746814),(1498,123708816728197),(1502,9408979023553701355727),(1503,563012079385419817),(1504,309519165997544756919495245870),(1505,2271899778577775274351287710793772),(1507,9445818460806795624557),(1509,77078097884011944036024486),(1510,1819512527466668073),(1511,8892375605650314944687),(1513,981902380337037398),(1515,626471413061253001856599474333),(1516,463926292258414633),(1517,77078319244940828349309135),(1518,34088820334630),(1523,70126220825214540153864254),(1527,1013431426018943123),(1528,77078356138405333248000157),(1535,69827377872990),(1536,77380661434355418943291554),(1537,8117490733720443977873),(1540,14905446623357811671084),(1541,130307430326404),(1542,56628540227631),(1545,14462814868921438027822),(1546,631423777755100336306609701014),(1547,68726255476821),(1549,119859250946199),(1550,981902380739747991),(1551,9003096605238333579428),(1553,77078245444448234050519202),(1555,9445872513900143747292),(1556,4612194982366663966780),(1557,5111771407403501709985383521550468),(1559,4612194982366663966773),(1561,62129319985231),(1562,572019281996005438),(1563,6308945975),(1564,16712073328),(1565,126455112474729),(1573,633902378470275652120437309614),(1575,5704917069),(1576,828748653166469253),(1578,609123930094064865856539369559),(1580,1080995317645303982),(1581,609136019573626447386241253544),(1583,9482775010896554672340),(1584,454893802491289620),(1585,468429893161099300),(1586,56631627522084),(1588,9408956494009484279928),(1590,52232909922324),(1592,9445881521099398504543),(1596,9445881521099398504670),(1601,77380587052828650168033321),(1605,563017031214735413),(1606,69827176546359),(1608,9335137996365948010660),(1611,9408915964909225197750),(1612,69822679760918),(1613,69822679785494),(1616,81917643235378),(1618,67076786413621),(1619,1144050653183541335),(1622,4464575992129231691817),(1623,2535563671855448907461402672087084),(1625,1135039063399170237),(1626,508967238012370985),(1627,68726725247029),(1628,68723033915428),(1629,8892253978219175354504),(1631,1117020816129425449),(1632,77380661380308926557970608),(1633,9076626847212990808211),(1634,69826572509278),(1639,67),(1640,101165137199125),(1643,1148557009375502556),(1644,4612194982366664106037),(1645,126458870292535),(1648,69825901322327),(1650,9335178535360133562461),(1653,72544293960510362747117716),(1654,8389492795),(1655,9408979014206778474653),(1660,633901773527669423098173825172),(1662,17614360195764021198591594200123359236),(1663,9445881518349948297423),(1666,8523251547150365376678),(1667,9408911461862038323398),(1669,9408979023553500029150),(1670,9408924972660920205478),(1673,1135007170179334231),(1675,4612235519711314026566),(1677,131956831363177),(1679,631425893670518143178331570230),(1682,10134282327),(1684,131957436235919),(1686,47832447205383),(1687,463901001544704022),(1703,69826572378191),(1704,71335183677954199131553924),(1706,495453140528414807),(1710,262463237855265752722788368388),(1711,9445872513899338244253),(1713,234198726703366148),(1714,4686017992406793510960),(1716,47832447107091),(1717,68727664713805),(1719,4464575966839121977352),(1720,463926292661051433),(1721,131956697145449),(1722,234199826416320516),(1723,1008906931979468932),(1729,76473782561670216627486877),(1730,9408852905719624155286),(1731,9445818456959444689053),(1732,508963937866604583),(1737,2576128491667288936085707345477676),(1738,544991085618315332),(1739,14295171158),(1741,277331515939669825596911108140),(1742,1080990362929848399),(1743,1116979029250982008),(1745,252559716987521837668862312452),(1747,262463237744553761983627837444),(1749,1117019159478853687),(1750,71939646596753318401589398),(1751,609126650177158998776142250116),(1752,8412679160296561352741),(1755,4464566955791106752548),(1759,123159933731020),(1760,126458870292502),(1765,32039965719555534293139522),(1766,2028404386586195586886435954900998),(1767,4686022496006420889679),(1768,6308945999),(1779,262474118076966323544475885574),(1782,1071983720276615337),(1786,1148550411634647206),(1788,9076870068535266394247),(1789,468400752277233669),(1790,468429889603969032),(1792,9076766459352336187558),(1793,572013781216305193),(1794,2150190453584401461496005454520324),(1795,463904850171043881),(1796,9076901588234025877654),(1797,4464575992130506661895),(1799,4685941425713019543593),(1804,6308945983),(1807,1080995317645164711),(1808,51682885427219),(1809,963883583311110295),(1811,8523276326),(1812,8523726907),(1815,77078356138431724748464290),(1817,29140078370836),(1818,119688268305299409180672066),(1819,17614197983535865760865219207527497748),(1820,119988322814690197361541124),(1821,68726725238869),(1823,508966138500743209),(1824,14647129172424775868422),(1825,62126568210473),(1826,105010944245801),(1828,68726724976693),(1833,572025879736934494),(1834,4612231016111619743829),(1835,62126568210477),(1836,68727060545581),(1839,149741855825782718108185127149784916967428),(1842,262474118076930293647676858374),(1843,1107989974287311011),(1845,1080989269927862377),(1847,217710416355372),(1849,9039904516195933970589),(1850,9445881521099398504638),(1851,9445818463007429484711),(1854,468422194566078471),(1855,302091223530431626903634198572),(1856,123157584470148),(1861,9335151509363181977757),(1870,571987392802971689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ac19b8809119d 0xa5c43982eb13aa 0x163c5398add016a 0x146c0ce85dd0296) (w 0xdfc1c384171112 0x23242e688c10af2 0xd2c465880f011e 0x1c5c45f408f8b6a)) (q (w 0x296443741179192 0xfd210fc8c10fc2 0xd0c14b8e43008e 0x88e32380b506da) (w 0x295a175c07707d1 0xbac2ee825b167a 0x233c53a822310e6 0x2cc3e2888b118a))) (q (q (w 0x1c2c45f42238c86 0x1ad422c822307d3 0x88e1a588cb0afe 0x19244398273005d) (w 0x116452486a1194a 0x674283888b118a 0x1f9c38588cf065e 0x15fc35a825b1c7e)) (q (w 0xfd2017c34b1196 0xd0c1b68047052e 0xcbe13a80b514ea 0x21cc1978c5f119d) (w 0x88c01785dd05d6 0x49c0908079015e 0x115444588c50166 0x15fc3e2821f0a16)))) (q (q (q (w 0x1b3436786c70c2e 0x23c08b87e10b6a 0xbe22e834b1196 0x25b43508c6d0dd1) (w 0xd84187831512b6 0x3072057ca7506ca 0x5ec4b682d9092e 0x19a42ee80c71c66)) (q (w 0x674283868d1bda 0x35942f383c1066e 0x2314311862706ce 0x9cc53a86171116) (w 0x2bec439829b04ee 0x31e1a588cb0afe 0xd8c12c8e371471 0x191413b8dcf018e))) (q (q (w 0x233c53a80af0536 0x15fc22a888b118a 0xfa41bc834b1196 0x45c30b87c5043e) (w 0x23c36686cf0d8e 0x317a057c02f0b6a 0xbac43940c78696 0x222c46285dd065e)) (q (w 0x2bf446742238166 0x38fc1e081bd052e 0x31c467822304b6 0xbc05787e1145e) (w 0x15fc3e2821f0a16 0x1b3c36381170c2e 0x11542da808f0d9a 0x1b4a017c34b1196))))) (q (q (q (q (w 0x295a047c6a90e16 0x18b44678c270d32 0x131c3f040af8e2e 0x18c426980af018f) (w 0x98c3e240af887e 0x1ab40578bd308d2 0x1c5c4078c270d56 0x1f82057c0c70b9a)) (q (w 0x2bc06288730eae 0xb5403a8372818f 0x36c4170819301a2 0x26a444689d70296) (w 0x203c0b186d91296 0x1f5a068c4c71182 0x146c0ce85dd0296 0x3442da84171112))) (q (q (w 0x1c5c40780c70fc2 0xdfc06288730af2 0x2bc460848f1156 0x78c2ee40c790c6) (w 0x87e6b585aa822f 0xa4a111c56d16f9 0x177212cc64f0cca 0xa1c128416982d2)) (q (w 0x3cc38e42d98182 0xcbe24488da85d7 0xa4a1f4c57b0005 0x20ba215c64d0cc2) (w 0xa220c46f0022 0x1bc2ee44698b02 0x12ae2e8863c80df 0x14c20efc1df0bb9)))) (q (q (q (w 0x16d40e68e49052e 0x234c1aa8c1f11be 0xacc43683990742 0x54c468814b11aa) (w 0x6d410c89d489e3 0x1c8c3b682c10362 0x19dc278847701c2 0x21b40a8815311a2)) (q (w 0x161445688d50566 0x1e9413a8a190dc2 0x22fa0d8c5850006 0x63c4ea42c1986e) (w 0x13c60bd8a3c831f 0x236210dc1530435 0xb74315451b8afe 0x106424e453181e6))) (q (q (w 0x191451c8c8d0b57 0x4d601281348bc3 0x399c16881930a99 0x46a29ec53d0506) (w 0x7d40f4807d0156 0x74424487e08157 0x15743ef87e90fc6 0x5840f186811032)) (q (w 0xb7414181f104ca 0x162442b411b80ee 0x74610b81670fc6 0xf7c13589d914d1) (w 0x78e03b82a50f6e 0x78c067871903a1 0x14c431582d101d6 0x1a24141811b1326)))))) (q (q (q (q (q (w 0x46e41382dd01be 0xb3429e88570f8d 0x4242c4890301e6 0x59c38c807510a2) (w 0xb743448283019e 0xac442b849483a3 0xb740a4880d055a 0x1f1a0f1c6890ea6)) (q (w 0x3ac06081e30912 0x46c41381d10f76 0x123c3cc411b81be 0x316c3888e7683a3) (w 0x264c46485e505a2 0x2ac72a859d0102 0x13c3d888ab1182 0xa0c46187c510c6))) (q (q (w 0x3ac07782dd0d12 0x215c3ab83bb01f6 0x37c08d8493091e 0x264c62a408181e6) (w 0x744399816d115e 0x1a2414187cb0022 0x124c247885705ba 0x124c0408b1f01e6)) (q (w 0x316a040c0db01be 0x264c54582d10486 0x32c03c80ab00e2 0x2043f187c70f6e) (w 0x1a2414180ef01d6 0x20608d82dd01be 0x2ae244849310ad 0x32c06981e38fc6)))) (q (q (q (w 0x1ed40d480510212 0xb7408d80810e3a 0x13ec18440818d12 0x19ec08e820309e6) (w 0x20642a6816d0066 0x5040658271054a 0x1a2414180df05ba 0x4e2069c081001a)) (q (w 0x4742158c1b03ea 0x9c440c854d15d6 0xa0c16e80df0196 0x22a08dc00d0d12) (w 0x46a041c083087e 0x34c2ff84bb0e22 0x32c406408b8102 0x20404580d701be))) (q (q (w 0x123c42b408b81d6 0x3cc0458081005a 0x2ecc1ab8a268117 0x12a457584a1023a) (w 0x19d440c842b0cf6 0x32c13885c30a9a 0xb7406f80eb0eae 0x204006802d0506)) (q (w 0x1f8a069c08b01e6 0x1f1a045c0d30116 0x276426783fb148e 0x261448f84a9094a) (w 0x32c33a8819100a 0xad414187e30eae 0x1f743da80df0e06 0x22c3ca81f505ba))))) (q (q (q (q (w 0x2fba069c0810a66 0x12e427d811519fe 0x20644028149123e 0xb7415a86890196) (w 0x1e540fa80df0e06 0x122442b40d78a66 0xb434481490562 0x22c06980d705ba)) (q (w 0x30400d411b8102 0x34c06b811b019e 0x20404582dd0282 0x123c055401b8506) (w 0x1f3c00887c28157 0x70444e40d38f8a 0xb54192881914d6 0xa0c2d7871d04ae))) (q (q (w 0x35e06580df05ba 0x13c6538aa50f4d 0x123c16e82830cda 0x1dc069411b8912) (w 0x5b6244848f0926 0xd8c6538c3b0379 0x1774336811b009e 0x1a3442a814b02da)) (q (w 0x124c24480d70c96 0x32c16e801b0506 0x18c05587570776 0x4424988a88237) (w 0x7441ec83df07ca 0x37c16e87330016 0x2e07580ef01e6 0x5b61b9801103a1)))) (q (q (q (w 0x8f208dc0ff0235 0x1e4497844507c2 0x1acc06984ad1192 0x23044558579140e) (w 0x5b43d38ad7083e 0x1d5c1dd8ccf0036 0x2c07580ef01e6 0x46c249848f0212)) (q (w 0x2e16e80ab0196 0x124c00587271225 0x6c05587570776 0x1d5c56b87fc8017) (w 0x6c3f188db11be 0x2ae07988630016 0x137c1a4891b0775 0x237c45f811b8fce))) (q (q (w 0x2c05580f30036 0x234c57388be8157 0x42406b868d0d1e 0x2ac3f188df0196) (w 0x6e00d82dd0016 0x2ae3f0802b0f55 0xd844f4861915bd 0x10c427f8af5095a)) (q (w 0x74638b84c281af 0xcca0f4c6a90ed1 0x21210bc8730056 0x1b6a11ec4eb09da) (w 0xf6c18042438a1e 0x9c627386b884af 0x1dfa15ac55f0a95 0x1c4433542cd8d0e))))))) (q (q (q (q (q (q (w 0xc06342841a85a3 0x21a2184c0711069 0x19c417b43db855e 0x106e388879285ef) (w 0x4e2218c5a70bf9 0x16946cd41398d12 0x12860168bb2892b 0x2f0a252c02d09dd)) (q (w 0x15d45bf44a98b4a 0x133e4c3837a8987 0x922277c02d0b51 0x16944214249862e) (w 0x136e34284da8a7b 0x153a0f3c1e71035 0x1a6c538454b8d0a 0x111e38484468a9f))) (q (q (w 0xcc2206c5790819 0xe9c08043318e16 0xe9e2de85688203 0x208a1f6c5b907d9) (w 0x269456c455f999e 0x17722b4c2830566 0x16642ee42ed85da 0x99613285dc8aeb)) (q (w 0x1772133c2670bb9 0x165c2ee416182c2 0x16562ca85dc8b13 0x17722c5c58b0bb9) (w 0x9ac2ee458f8b1e 0x98613085dc84d7 0x17720e2c1c50bb9 0x1d42ee407780ee)))) (q (q (q (w 0x1ce03985dc80eb 0x1772036c06d0bb9 0xb842ee416782ce 0x7260e485dc85c3) (w 0x17720c9c1930bb9 0x65c2ee4195832a 0x66e0cd85dc832f 0x17720b2c1650bb9)) (q (w 0x72c2ee416b82d6 0x7060e085dc8397 0x17720e1c1c30bb9 0xb9c2ee41998332) (w 0x76e0ed85dc85cf 0x17720ecc1d90bb9 0x7742ee41e183c2 0x6960d681a483bb))) (q (q (w 0x5da0d4c1ad0351 0x6b40b94177835a 0x165e0d685a082e7 0xbba2ccc1ad0b3d) (w 0xc25941ad835a 0xc940b4852c85df 0x83e0a3820e8967 0x1eda2cec82b1971)) (q (w 0x9040d2459f891e 0xa0c16e88288b43 0x1edc24487ae8b53 0x37c1ec83e507be) (w 0x1ee445043d98b3e 0x163c5e543d987b2 0xdc42a843df8336 0xdd415285ff01be))))) (q (q (q (q (w 0x1aec28b43718f5a 0xa7614e829f0c8e 0x1a14152858f06e1 0x9ec11885e0854b) (w 0x1eb21b8c2bb057e 0x22d41b842a5854a 0xdc634d8343191a 0xdd623780310fcd)) (q (w 0xf621f2c26b159d 0x1546170807516aa 0x167e34782e11c01 0x1ec13280730135) (w 0x1ee15882aa80e7 0x80a2d7c19907b1 0xb3a2dcc26704c2 0xf6211dc1930476))) (q (q (w 0x1d403781c91986 0x1c244fb41c985c2 0x5400783d88b87 0x2c84464400f8032) (w 0x12342b6857f1186 0x1d7200cc48307ae 0x13404b448d960e 0xcc0b9404d8136)) (q (w 0x23340e688ce8067 0x100e201846c812f 0x11b610b8ad71105 0x26f414d802502b9) (w 0x1d143aa831304ee 0x178618a8e568bbb 0x234446c8e6b1851 0x17de1a08e428bcb)))) (q (q (q (w 0x42c14645fd91b2 0x18660cd859e851b 0x36ba30fc3fb0db1 0x9ac3e3462181d6) (w 0x78414485b88c57 0x1f8a316c2e10b3e 0x3746ae46318c6a 0x33c0b382a68c9f)) (q (w 0x15460cd85508cd7 0xa2c16a817b15a5 0x1bc03a87b701d6 0x234c2b1868305da) (w 0x1f240ef466d805a 0x34944694675822e 0xb466d467b805a 0x1a0e03b87c68d03))) (q (q (w 0x1a9e33d82ed0212 0x77c355c1990c61 0x21d417686a70206 0x7822c4c5890d02) (w 0xb1e16782d5058e 0xa2416781930405 0x1622353cad91326 0x2b5c46f86a702ca)) (q (w 0x21d424888ad06f6 0x204c176867b0d02 0x140c0a58c628b13 0x99c08b45638ac6) (w 0x23622bac5750d67 0xdfc2b185751606 0x1a9c2c488d10cda 0x1a0443a8ad711be)))))) (q (q (q (q (q (w 0xb446982ed1026 0x19ec24888ad06f6 0x12446b888ac85db 0x158e01688d305da) (w 0x36c3f180cb0291 0x19f401688d3153e 0xab62b182e3055a 0x234c156872b10e9)) (q (w 0x33f2156c2ed005a 0x9d40c280a71432 0x223c2a383a306f6 0x151e01688d311aa) (w 0x6142a086431401 0xe842b882b903fa 0x34bc070837b030a 0x150603381ba83fb))) (q (q (w 0x96c2a0831d03f9 0x23642b883a1030a 0x22b42a382e30ab2 0xbb446a888f0922) (w 0xab4468802d11a6 0x21d4016808083fb 0x1ef466842e383fa 0xb3c13981a90536)) (q (w 0xc5c4e8833705a6 0x6ec31a8a5a863b 0xd64167817b033e 0x1f8c692825b063a) (w 0x15c4456837b05c6 0x236433e802d11a6 0x7f443a82e50ab2 0x124417682ad11a2)))) (q (q (q (w 0xab656b837a83fb 0x7f446f8491115a 0x17a43f58a8485c7 0xbb60b486f285cb) (w 0x1d41ec80eb1985 0x11bc08d431d80de 0x234208dc2e311b6 0x1ec19288ad07d2)) (q (w 0x5f415c82730556 0xb8c46d82a705ce 0x5f46db88d080f7 0x52c0b0816f049e) (w 0x155c2ae800282df 0x1a144148259115a 0x5f41cc88d305ce 0x28f423b817b0312))) (q (q (w 0x5bc101828501ce 0x237c409833f00f6 0xb8c46d82250236 0x22b4192817e80f7) (w 0xb7414185a90526 0x4220b7c2e311b6 0x1ec43a417f80ee 0x32c3f1407b82de)) (q (w 0x1ec2a687e28313 0x1ee11288130312 0x2d0c606818f07e9 0x9d43a0804706ce) (w 0x163c0f0418f867e 0x35dc35342938336 0x7840b2816b0332 0x20544688595022e))))) (q (q (q (q (w 0x1f1c03b829311a6 0x8ac113825311b2 0xd7c1708813049a 0x93c1af4227862e) (w 0xc5c0c78875044e 0x237446a888f00f6 0xb8c46d846f0fce 0x8ca03dc11b11be)) (q (w 0x26220c7c029004e 0x104c23a433f8626 0x1064609435988ee 0x2ad457689170bba) (w 0x237403d811b11aa 0xb8c46d846f0fce 0xd7c1ef88d286bf 0x1a2430b86650506))) (q (q (w 0x23421efc11b11be 0x30c576835f05da 0xb540cd819911a6 0x22b4344861707be) (w 0x81417188db0006 0x46c46f82e10d4e 0x66c6d642ed9026 0x4d21afc58f0bfe)) (q (w 0x9cc14c829b01ca 0x1a243da82d5062e 0x2374001811b11be 0xb8c46d846f0fce) (w 0x5ec17640e581b6 0x4d617080db01ca 0x1882176c19b1b81 0xd7c686892900ea)))) (q (q (q (w 0x234c2c785ff0526 0x204c09a82ed153e 0xb8408d88df0d12 0xd7e2b688d2826b) (w 0xc740f043df8336 0xb8409a855d07be 0x237c17188db0d12 0x37d446841358236)) (q (w 0x15b42bc88d3063b 0x46c46f82e311b6 0x52c08381dc87bf 0x4d443a82e70f4a) (w 0x236c23787e711ba 0xadc18541dd85c6 0x16542c788d111a6 0x1e94053802503ba))) (q (q (w 0x21d446a82e7062e 0x11bc3f388dd026a 0xb8c46d83df0006 0x21d42c78cda83bb) (w 0x181c31d43e9826a 0x16cc1018c0b072a 0x3fc058811905fe 0xa1c1c7816902c2)) (q (w 0x30c1ec87a50896 0x76c03780750296 0x22b40ee83e903c2 0x237440983df0006) (w 0x11bc17188db0fce 0x4d443a811b11be 0x2c609a887509e2 0x2c2061c6890d91)))))))) (q (q (q (q (q (q (q (w 0x1bbc21140b18c56 0x68c29a83550ba2 0x2c044698df50342 0x237c344846f1026) (w 0x2c0446941198236 0x237c1628df5026b 0x37ec05d41dd8236 0x9e41fb849504aa)) (q (w 0x32e42ce80b9137a 0x77408c814b0f1a 0x185c03d850b0b0a 0x236c3f388dd062e) (w 0x2c40d688ad08de 0x17146d341ad85c6 0x1e344de82790706 0x54c4da88910436))) (q (q (w 0x1ec46a888f0af6 0x236c3f388dd062e 0xbd20eec46f05c6 0x125410282551326) (w 0x2e44de827307ee 0x2e634483171972 0x52c09ac5350269 0x237c40985b50172)) (q (w 0x161430b807b0236 0x2c446881b110ea 0xb8c46d87e711ba 0x174409a40b988de) (w 0x16740a581190dba 0x6b40d888750172 0x46c46f81dd11a2 0x236c3f388dd0162)))) (q (q (q (w 0x2e6456846f05c6 0x4660a682951cfd 0x68410286ef1845 0x1e944de8875092a) (w 0x234c40986b70232 0x33b40a6848c8233 0x11cc26981190b3a 0xd5422c83990962)) (q (w 0x234c2e085ff1bea 0x15742bd856f11a2 0x235444780b90006 0x185c03d811b11be) (w 0x11bc3f388dd0162 0x21d205cc2e311b6 0x37d4006817b147a 0x15ec2b788d111a6))) (q (q (w 0x236c058811b11be 0x1c39e411985c6 0x2ebc1d18007817a 0x5ec43a81359ad2) (w 0x237c4478df5001a 0x46400180b10236 0x6b617188db0172 0x52209ac1850269)) (q (w 0x1a2416e87331d02 0x6b4469813510ea 0x2c408d88df111e 0xc45682b10166) (w 0x2e417188db0232 0x6b600d8874826b 0x2f646b48baf0bf5 0x382c0d681851672))))) (q (q (q (q (w 0x185c03d811b111e 0x46417188db0162 0x6c609a88d10172 0xb2c15f8dfd0585) (w 0x1ce439f872301d2 0x2a3a05ecd69017a 0x134c23b833700b6 0x1c71080e11686)) (q (w 0x1a1405e817b0306 0x156c1cc83c6800f 0x7c0bd85190a02 0x7e0aa8baf004e) (w 0x17fc00f80070359 0x23440d888d30d0a 0x2e408c8003026a 0x46c46f88d5111e))) (q (q (w 0x1e17188db0162 0x191c16189410e5d 0xe8c6b482bd057e 0x1a642ad88b502f6) (w 0x2c446a888f0cba 0x236c23787e711ba 0x237c2ff868505c6 0x250428f40278236)) (q (w 0x24c4323827b116a 0xcdc5a182bb057e 0xe6426980270942 0x2354447847708ea) (w 0x2374058811b11be 0xb8c46d846f0fce 0xb0c5ee4027835a 0x147a05cc255179a)))) (q (q (q (w 0x9a05ec3110632 0x2ba40d688d301ce 0x234a013c1ad0162 0x4660bd81851bea) (w 0x6b401388d1147a 0x9e058811b11be 0xcfc0a983f70929 0xa7c71982491496)) (q (w 0x2c40038027062e 0x1f9c46e807b0c2e 0x1e23782e311b6 0x1cbc3c48b010ef5) (w 0x1d743b783891cfa 0x1ec46a888f0ebe 0x16f42c08469177e 0x237435b800711b2))) (q (q (w 0x11bc17188db0fce 0x23744e8833b004f 0x1c46c846f0fce 0x2c60a882e311b6) (w 0x256c21a869d1b95 0x223c0588e3f0d7e 0x11a42c0825b11aa 0x237418b800711b2)) (q (w 0x11bc17188db0fce 0x1a7c2d88dd08163 0x4d618b8cb70d82 0x26f414f8dfb004d) (w 0x160409a80b10b3a 0x236403d888f04b6 0x1f9c46e8317000e 0x9e17188db08de)))))) (q (q (q (q (q (w 0x26f455f848d1c31 0x2c62ce85bf0b7a 0x4d60cd858b1409 0xe9c6aa839911a6) (w 0x236c3f388dd0006 0x236430d846f05c6 0x1dbc058861d000e 0x21d432385bf0ebe)) (q (w 0x1e9465c859d137a 0x236403d88d5111e 0x11bc3f388dd000e 0x1afa058c2e311b6) (w 0x2ad43a8861b0c86 0x5ec46982ed0742 0x45c0ec855d0b16 0x1f9c46e887505c2))) (q (q (w 0x93423782e311b6 0x1c46c87c700ee 0x11fc02382d682ab 0x29c012815d0e86) (w 0x17743a6815504ea 0x1ec46a888f040e 0x11bc3f388dd062e 0x2c40a582e311b6)) (q (w 0x2572012c8d1004e 0x2804353869901b6 0x279a0aac689040a 0x3bc07587b7003a) (w 0x316437e401d91aa 0x7c4330819b0dfe 0x743538977059e 0x21d434482e102aa)))) (q (q (q (w 0x9455f8337161a 0x237c40980270162 0x1c8446c88dd0236 0x11bc46d87e7000e) (w 0x21d200ec8d105c6 0xb9c37982511362 0x74192818902d2 0x171c3ba402591a2)) (q (w 0x16c426b827b0eba 0x24ec0738e591262 0x235444783410582 0x23742c0825b00f6) (w 0x2364012846f0fce 0x21d417188db000e 0x104200ec01d0036 0x100c1738e43029e))) (q (q (w 0x1a740a58377095a 0x2a3413f85e50d8a 0x15cc28588d5111e 0xac446c85b719da) (w 0x10bc5888b4e804b 0x188c4ad843104da 0xd841b2875d1686 0x16dc2b98ced0632)) (q (w 0x22b40c48024804f 0x236400e85730006 0x11bc3f388dd000e 0x3992012c2e311b6) (w 0x69c1858157056e 0xa469680251652 0x2a3413f85e50c8a 0x142c03d88d5111e))))) (q (q (q (q (w 0x16dc2b98ced0006 0x237400388d9003a 0xb8c46d846f0fce 0x46c46a888f004e) (w 0x1c46c801d00f6 0x236c23787e711ba 0xc340b7402785c6 0x9c43a8189004a)) (q (w 0x234c0cd80e4804b 0x1a744b682b506b2 0x29140ab82e107e6 0x945948c2f196e) (w 0x33b403d88d5111e 0x236400e85b70ae6 0x11bc3f388dd000e 0x9c43a82e311b6))) (q (q (w 0x9616381de803b 0x9e1a385f515bd 0x174c31b84470c3d 0x31e42ff84eb1b7e) (w 0xc0435486851026 0x16441fd84d08053 0x1aa42e981e90da6 0x2094284407b855e)) (q (w 0x2c1400b8b4705f6 0x36fc2758c790d7a 0xabc339853100f6 0x1a1c59386a91026) (w 0x21d2058c8dd0fce 0xcdc4698e07118e 0x13ac4298b4718f2 0x39635487e70c2e)))) (q (q (q (w 0xc3443a81fb11a1 0x1f8c4c685c31abe 0x204c05880e51b7e 0x23743f38b270d52) (w 0xa62c780288163 0x13ac42988c7168d 0x185c40985c31b7e 0x2e62072c7e3164e)) (q (w 0x13ac25e8b051ce6 0x172420b41558d0e 0xc3457d849f0f3a 0xfac5c9898d115a) (w 0x2c9428981551b7e 0x1f8c072887504ea 0x2c9c30b8813111e 0x2c401488d30a06))) (q (q (w 0xa646888dd0fce 0x111c3f1860713ad 0xa42e6838b0b2a 0x1f9c05886871026) (w 0xe2c284402991ba 0x80c0b0811681cb 0x76a028c19500a2 0x65c5b0415582c2)) (q (w 0x6144e941578b1e 0x5be3fa862882bb 0x6262e6800d0249 0x16542e882670c81) (w 0x69e325847a832b 0x8e20d8c58715e1 0x7762ff8a7d13ea 0x77e1ee88310109))))))) (q (q (q (q (q (q (w 0x181431f84ab197d 0x24b46c241e98872 0xafc1cc85e701b6 0x139c0c286c302ba) (w 0x14602881da8437 0x18f20edc439001d 0x76211cc43f0bae 0x5943e382650d56)) (q (w 0x3cc35381c90212 0x1a1c06f887505c2 0x14a2136c6930b36 0xa5633885db02ca) (w 0x1bc158c07507b1 0x10844ec8090856b 0x99408b81e1043a 0x3cc35387c700ee))) (q (q (w 0x21d413682e101be 0x87614582b48123 0x1c84048c0910fcd 0x5841e9426d8d26) (w 0x1c742b48591056f 0xb9c157868701e6 0x3ac06081488583 0x1ed406785ae8183)) (q (w 0xb9c34480c10292 0x66403681d88183 0x66407b840880db 0xc9c15b40cf8a76) (w 0x4da07bc2af0a76 0x30cc1d487470c8e 0x4de0e3896d0eb2 0xcfc3e380b302fd)))) (q (q (q (w 0x8143cb8899026e 0x395411386a71066 0x237417080f3062e 0x22b446988d910ea) (w 0x346c06f846f083e 0x22fa048c091199e 0x2460488137803a 0x189407b82370139)) (q (w 0x19ac10a8116813b 0x44c33f83d900ea 0x58419288190b36 0xbac06780c103ea) (w 0xb9c06f80f30a62 0x1a4c16688750d0e 0x21ca060c09104da 0x6c067c8710006))) (q (q (w 0x24668d80910182 0x37c35482af0139 0x115c022409d8a76 0x8242d14045816a) (w 0x3de0c7845c8183 0x2dbc1e54113816e 0x105c1bf840d0d4a 0x1a40f383cf06ce)) (q (w 0x1cd43a187590a72 0x37439187290e5e 0xd040c589350bc2 0x3034159886d14aa) (w 0x37320a4c2750226 0x178418b8cd901ba 0xd040a4818b126a 0x22b446988d914aa))))) (q (q (q (q (w 0x9d4159886d11aa 0x1eda0bfc0911a36 0xca440f80f10cd6 0x22fc17387e30196) (w 0x2caa078c7c7003a 0x32c084825101b6 0x23443f1832502d2 0x1dc07883bb076e)) (q (w 0x236417383410f8e 0x246048817f115a 0x2c14334832101c9 0x3c275844d0d7a) (w 0xabc160870900f6 0x1a1c06f86a9164e 0x3c603d800e81cb 0x98402882b1022d))) (q (q (w 0x16540658819063e 0x5a4173832505b2 0x2374384802880a3 0x18d401f889482ff) (w 0x81434181090166 0xb8411380f30d4e 0x22fc40988d5111e 0xc5c419856d0006)) (q (w 0x62c19c418f8fc6 0x142c0c5ca550682 0x71e05380b5062e 0x2e0c281820f082d) (w 0x1e940e388d106fe 0x185c0bf818f10ea 0x1f8a0c7c56d111e 0x14c417581611032)))) (q (q (q (w 0x71e17386871026 0x79e40980510fc5 0xb0c112825d06cd 0xf543ba88190eca) (w 0x51c2e2814b0d76 0x105c6318a070fc6 0xdfc5c18c170a06 0x71c43a81e711a2)) (q (w 0x63c17380e50776 0x204c46a888f0c2e 0x234c2b68003117e 0x9c2048c091115a) (w 0x1aa4385832b1abe 0x105c2da80d081cb 0x1eac072805f06fe 0x1a443be86890e16))) (q (q (w 0x4468d80df0912 0x23140a440d18122 0x346c06884891192 0x1f2a068c0910022) (w 0x34604880d10912 0x99405f806d0f61 0x1a9c628810902ca 0x17e2036c07705c2)) (q (w 0x47c03984fd04e2 0xddc22c84ad125e 0x5ac5da80790612 0x1b4075816d01f6) (w 0x4406f869301a6 0x1b634487ab0d6a 0x33c05380b50315 0x1f2c22988c100da)))))) (q (q (q (q (q (w 0x346c18b84891192 0x1b606880910022 0x314039c2e7009d 0x1df4385809d019e) (w 0x2440088d1b0912 0x1224048409d80da 0x395403988c081a3 0x3443e580111192)) (q (w 0x1b60368091013a 0x22c404ecb011155 0x1b6036814981a2 0x3440b5c0c70ef9) (w 0x62e048801100da 0x2c9c2ea81eb0db1 0xc0c271418f8e22 0x63c303800f0406))) (q (q (w 0x1f343d98b2703a2 0x71e262800e831f 0x11c103849f03fd 0xd043d2831706ce) (w 0x185c13a8afb181a 0x746008888b062e 0x34c03b807d07c9 0x37c38886930c52)) (q (w 0x6541cb809483ff 0x13145da816d0d4e 0xb840ff8271087e 0x1a443d580df0e22) (w 0x62c06887cb03a2 0x256048801100da 0x1a1c4418d1f0661 0x10e4660418b81be)))) (q (q (q (w 0x16540b483f9001e 0x844d741958e22 0x21541e2895f09a2 0x52c06587471032) (w 0x51c2da87ab1c6a 0x140c20b8a070f3e 0x31c460877d06fe 0x203c38882e700e6)) (q (w 0x442b6888b118a 0x74600d8690828f 0x1f2a0ffc0af0189 0x24404a80d1028e) (w 0x3542036c14900da 0x12f40b740918ba2 0x170c5f8800f09d6 0x7aa04ac709164e))) (q (q (w 0x125412440d1964e 0x1af400b4147867e 0x5260b086b2802f 0x38ec4ad803b0c4d) (w 0x5be35486788077 0x2840ce85671191 0x11641bb80f8840f 0x14606f805081f3)) (q (w 0x3a08bc261022d 0x2464067420989d6 0x1a4219849a841f 0x368c3b987351b12) (w 0x24d406e87310e46 0xe1c52a834107fe 0x14cc46888d900d3 0x21d42c5855d08de))))) (q (q (q (q (w 0xecc125422790da 0x8de4ec85530aae 0x188c0e586710669 0xc5c129810911ba) (w 0x37341378a4f0c62 0x37403b85e70766 0x1f1c2a9855701b6 0x5ec2f08935008e)) (q (w 0x14cc11b8a550682 0x23642bf88d504ea 0x141c4a685070a16 0x23420e5c7e30d0a) (w 0x23642bf81cb00d2 0x1b4299822710ea 0x33a034c46f10da 0x1a409b41cb8c12))) (q (q (w 0xb842a8802480d3 0x141c0a2819b01e6 0x243e342278b16 0xebc1d98449054a) (w 0x260cd82e116aa 0x2424086f90949 0xad466c88dd0fc6 0x2d54167866511a2)) (q (w 0xb842cf8227133e 0x1b7c46c851b01e6 0x1a4036819b0d0a 0x17417080248013) (w 0x162c50284db1546 0x1a60cd86850a0e 0x3732004c009026d 0x12240044237808e)))) (q (q (q (w 0x9765d384588497 0x47c1028865046d 0x12b4147852b006a 0x20cc65080f9016a) (w 0x1e9418b80a70296 0x142c2c580e50efa 0x21b4036868501be 0x1eac13a8011118a)) (q (w 0x39612580090396 0x23040628cd90ef9 0x72c464857f01ca 0x39600480110496) (w 0xdca0e5c06900d9 0xb8416a8ceb0192 0x2bfc4b186d90ca6 0x1c2c055876703d6))) (q (q (w 0x72c4608cd90efa 0x66c12588c90afe 0x37c004801101ca 0x21d2004c06d0d0a) (w 0x37d40cd817b14aa 0x167a055c06d0012 0xff2072c19b1252 0x1c24429800f0c56)) (q (w 0x163c2ff88dd164e 0x9745d441cb80da 0x1e94468837f0af2 0x21d211bc31704ea) (w 0x2ac0e5823701ca 0x1b4004858f0bfe 0xad42dc82928157 0x36b468280eb06ae))))))))) (q (q (q (q (q (q (q (q (w 0x163c0cd892905c2 0x2ac09b40e58bfe 0x253421f800e8157 0x139c63c865d03ba) (w 0x8e20e5c4bb0e22 0x1bec09c827104ce 0x1a140cd85530cba 0x4e6388858f0bfe)) (q (w 0xd5407c84ad0e75 0x114207cc71113ba 0x23041bf857904ba 0xc5c3d2814b01f2) (w 0x72c00881ff0efa 0x4e4439827501be 0x163c05581cb0022 0x2606f806d0012))) (q (q (w 0x5840e186f70549 0x20743358259050a 0xca406583db103e 0x37e2055c2e70dbe) (w 0x58415282030c1a 0x20743358259050a 0xca406583db103e 0x3e617386850dbe)) (q (w 0xa9a0b0c2830c31 0x14b43a584011966 0x162c0b483250a52 0x58443a41c38a0e) (w 0x3a0b0c00900da 0x2c9c384807b10a6 0x80c1428250846f 0x5a419281570e96)))) (q (q (q (w 0x163c06f8507015a 0x37c05587e28497 0x2ae03680090776 0xeec05580f90fc5) (w 0x2ae004806d01be 0x7d4275835b0e0d 0x10042f1808503e2 0xc9429484b3129a)) (q (w 0x1b4283858b02d2 0x1ad439082b30012 0x3e60b086930156 0x3e446882e7076d) (w 0x2ae46c80ab0012 0x96207cc00903cd 0x343468381970a9a 0x7820b0c58f0bfe))) (q (q (w 0x65e2c78261032e 0x59c152810b0cfd 0x5240cb88190406 0xe641d9846300c6) (w 0xb9c3f180cb02c2 0x3e4468858f0dbe 0x37c03680090156 0x3e624480ab826e)) (q (w 0x24385816f0fc1 0x1ca085c0ab0022 0x52605580110012 0x2304004897f076d) (w 0x42c3be88c90292 0x3e6055801101f2 0x3c63888bbd01e1 0x37d40ca81c50495))))) (q (q (q (q (w 0x1eaa085c4bb0d0a 0x101c18182fb0246 0x18dc2dc87a31cea 0x10fc1fe89f503ba) (w 0x3c40858bdb001e 0x163c25d87110396 0x1a1406f80f90bfe 0x26055800900da)) (q (w 0x5044d140ab915a 0x2bfc2888cf90ca6 0x19c428840f98e16 0x215c3858aff01f2) (w 0xb84349876703d6 0x2ac036848901be 0x5b408440f98012 0x52c05980770612))) (q (q (w 0x9fc1bb82490f86 0x15fc1708c2f0b6e 0x1740124141862e 0x162c50284db00a6) (w 0x14e0cd86850a0e 0x14c457814110ad 0xb8424480f91176 0x2445b80ab0d26)) (q (w 0x2c34455405d80da 0x2ac02e88710912 0x1224055405d8012 0x50627287ae81f3) (w 0x22ac58680e510e1 0x2ac02e858f0396 0x17600480df00da 0x14ec0cd808b05a9)))) (q (q (q (w 0x17403686850506 0x1c2c0b788568117 0x3e4055805d0d26 0x5a45ae88ae8293) (w 0x8946c488190772 0x191c13d804b1cca 0x28f472c84770fbe 0x37c07383411276)) (q (w 0x14cc173857f1166 0x3e4455805d00da 0x22c43881491176 0x552025c009116e) (w 0x34141ab89930b72 0x163c141853b0336 0x77463884748117 0x2f6c3d780e7087e))) (q (q (w 0x12ec388810b01e2 0x22ac2c786850156 0x12c045887101f2 0x2406f806d00ba) (w 0xefc32383bc8013 0x10d4233885906d2 0x2d942f38cb50c46 0x1ad419b833b068a)) (q (w 0x362025c25b0d52 0x1e84256845b096e 0x119c2e586db0302 0x32d431184350b6a) (w 0x17846b8825b0d6a 0x176721830f061a 0x3902045c187096d 0x308c3ac85db19ca)))))) (q (q (q (q (q (w 0xc3418785e70bda 0x12c72185e100ba 0x19c46b886a901be 0x12e004825b0116) (w 0x156737849f00a9 0xd9c02a814d07cd 0x1aa40dc86db061a 0x13343f1405d84b6)) (q (w 0x13ac04285d900ba 0x19c4045804b09da 0x3cc12d8d7111a2 0x37c469887511b2) (w 0x333c34380a1083e 0x28445f80090b0a 0x274404580548097 0x237412d8bbf062e))) (q (q (w 0x223c46a88d311b2 0x2952025c0090096 0x2402588d3030a 0x58a02ac4890097) (w 0xcdc3118e430b6a 0x96c6858b350bce 0xe4069405d8e16 0x26a41748ab101fa)) (q (w 0x34a431185b5011e 0x28fc122823f0bce 0x1c2c12d86931896 0x17427481eb04e2) (w 0x243e5856f0d12 0x177c0b140399192 0xe419b89931c86 0x37c385805d04e2)))) (q (q (q (w 0x243e5856f1192 0x10cc65a40398d12 0xcec01d8bc10bd6 0x15bc462888b068a) (w 0x226400888c904b6 0x2efc4e880090f96 0x232401c877d062e 0x2402a804b0022)) (q (w 0x1df201cc055041e 0x2254053830d19de 0x104010814d19fa 0x35bc23e88c10f56) (w 0x6144aa8527181a 0x231412d803904ea 0x1543e588c91116 0xe6004804b0022))) (q (q (w 0x1944329854b1561 0x275c020c5b512de 0x182c30686230892 0xcdc3f184ef0bce) (w 0x160406f86931c86 0x12e004825b0d52 0x13bc2f380410c45 0x2e3a020c6a90d26)) (q (w 0x18d405f81150766 0x264c03e81270246 0x106079804106ae 0x289c0a186350239) (w 0x3d41ab807d0a0e 0xebc2778c230b2e 0x104224860b0cc6 0x12c18687e30f8e))))) (q (q (q (q (w 0x160401c80df0d26 0x96c43a86a901e6 0xfc431140418012 0x1cb42f3879b196a) (w 0xd1419d814d09de 0x390c4da8299066e 0x275c4cd404b84b6 0x179c30686f10c46)) (q (w 0xa6c059825680ab 0x49a055c2730516 0x6840d189d70c6a 0x1fc22480ab1562) (w 0x390c3e383370fc6 0x68c55388d08157 0x2cc31a8a730766 0x36460187c681b3))) (q (q (w 0xc343f1844900aa 0xe434280df0156 0x3c43a80f30b02 0x96c02084ed09d6) (w 0x802020c8dd0012 0x1ad44e88721066e 0x225202ac0f30d26 0xe7c1e440ab893e)) (q (w 0x366055843300ca 0xd1419d8e6f12da 0x2efc4e888331132 0x107c2c08ccf062e) (w 0x13ac00783eb08de 0x21d4020805509da 0x37441b40418012 0x5f449a85e1061e)))) (q (q (q (w 0x160452a83410096 0x44c12d893904ea 0x12e02080090072 0x104025834113a1) (w 0x2d40ac404b8012 0x7ec1c38a290a26 0x15613a8ccf18c2 0x17641a086330db5)) (q (w 0x234435484490ce2 0x13b400788dd0fc6 0x2449c805509d6 0x2d405b821880ab) (w 0x1540538a1913a2 0x160449c825b0096 0x10602082750012 0x27cc5c783b307b1))) (q (q (w 0x12e04286af010a 0x1d02020c04111b1 0xd040be89350c9e 0x15613a812b14aa) (w 0x22fc020c4890081 0x23a042c00908d2 0x2302047c6710bb2 0x174138808f1906)) (q (w 0x7ac38584690b02 0x17634287670012 0x39bc01d80d91781 0x2afc44c83450676) (w 0x222c2c08833177e 0x1df418b825b118a 0x11a4042803900ba 0x236201cc0410012))))))) (q (q (q (q (q (q (w 0x10401c88c90022 0x2e342f681ee8073 0x11f40c2815d041a 0x16041a08e4311a6) (w 0x2400d893910ea 0xe40d640418072 0x2166ba845a80bb 0x112406a80ed0095)) (q (w 0x12e15780cb07de 0x80c0db814b063d 0x165a047c17b0482 0x23c2aa855b0a0e) (w 0x182c1d784ef065a 0x32c15786870096 0x1f8c06583ef047a 0x1f1c1a08e43061a))) (q (q (w 0x6c15780df0d26 0xe4004858104b6 0x1061dd804100ba 0x17b4010853d0075) (w 0x96c0ae847d1ade 0x390c18885811cb2 0x841b085fc8043 0x2354447801b10ea)) (q (w 0x104004803911a6 0x12e01c801a8043 0xa142508c970df5 0x37405e405d8cc2) (w 0x6dc0de8067076a 0x96c46a888f0b02 0x179c0fc408f8682 0x29e19281a711a2)))) (q (q (q (w 0xc34155814b011d 0x1f8c72c8e430196 0x1ad4343834100ba 0x1c840048875014e) (w 0x10435a80390d26 0xaaa010c04b0042 0xa1c253404b9c12 0x281c468405d850a)) (q (w 0x52c02e82ab064a 0x300c08e84ad011e 0x390c065807f061a 0xd043e387e31cb2) (w 0x8411e801b10ea 0x122400480390082 0x1061098a468043 0x5ba02ec2851415))) (q (q (w 0x8446c408f8e16 0x6c43940218912 0x2423480210072 0x8423488be814f) (w 0x37ec2a440bd8012 0x36613e864881ab 0x1d1c0dd815f036d 0x256c01d877902fa)) (q (w 0x38c04240ed9c76 0x96c06a841d010b 0x12dc6ba82be81e3 0x3b40be876b14e6) (w 0xee2c087970076 0xc4401d86bb01e1 0x222c2fb83610632 0x160412d8469118a))))) (q (q (q (q (w 0x29c01c808f0efa 0x1f840048021017a 0xe600484690042 0xe446485850005) (w 0x22b4010c0090042 0x50201dc4890073 0x37c1958d5f09d2 0x1aa401c870b0076)) (q (w 0x381414886d8814f 0x145c01185b50b76 0x54c2c08cad0a06 0x33e457f88b08047) (w 0x4ec0de80b30046 0x29c45781531452 0x22cc06f87df12ae 0x160412d870b110e))) (q (q (w 0xe43448009116e 0x8e01c800b0042 0x21c4586808f0fbd 0xe401d88ab0046) (w 0x8e01088bb0042 0x22dc01d82db1155 0x23e00480230042 0x2e047800b0071)) (q (w 0x135c2188bc10c45 0x9ec0be81850826 0x28f472c847708ea 0x16041a080e71276) (w 0x8c005887104b6 0x221c45b803b1156 0x2e01086df0012 0x1172010c9d10035)))) (q (q (q (w 0x234a011c0b70f22 0x2201cc8dd1012 0x2c4005403b8b0a 0x2c1dd87090012) (w 0xd140558e6e811f 0x9cc0bd83b0814f 0x2f60a68a19036e 0x12dc164817b0639)) (q (w 0x29c04588d300ca 0x20cc6678875017a 0xc5c00483370016 0x1614237841f011e) (w 0x22e0d681370012 0x278c0de822d0321 0x1ec10440bd82a6 0x1a1c3848b7b164e))) (q (q (w 0x9f404f82bc81db 0x3b42b78028813f 0x237401c88bf0e12 0x2400580df06f6) (w 0x1afc25884948053 0xd0404540398d82 0x5ac078c4890117 0x3d604580110016)) (q (w 0x143e585e71cbd 0x8c0558e750dfa 0xe400d86990c86 0x2c38883370c2e) (w 0x22c34480111116 0x39bc1a2833b0012 0x61c053400586c2 0x6c1c389e3017a)))))) (q (q (q (q (q (w 0x107c737874f06c2 0x14004888b10e6 0x107c07a80f110e6 0x161a0808b0022) (w 0x1c4434384e715c1 0x1fc059811e8047 0x34c3d58e33098a 0x2434980c70036)) (q (w 0x8c388862904e2 0x4401d8005040a 0x37c00583370116 0x29c1a08690814f) (w 0xec00282050046 0x2c06f83370116 0x21d40bf801a800b 0xc5c0d640238016))) (q (q (w 0x8e00283670046 0x179c1cc80db1829 0x6140ae8b7d057e 0x464468408b8d0e) (w 0xaaa053c1b710b6 0x29c05ec14b0196 0x234c250864d0cc2 0xc3400587e30116)) (q (w 0xd9c01483170d6a 0x22e01180050012 0x12b406a80850769 0x23543f180cb1806) (w 0x13b427587c7001e 0xc3401483170116 0x8c004800506ce 0x37d44ee85a08053)))) (q (q (q (w 0x2c438488dc810b 0x9cc0a5804a8117 0xae40db839901b6 0x12e0c28b7d057e) (w 0x1dac41b80dd0769 0x4841818203044a 0x2872053c8d5061a 0xed406e80e31ac6)) (q (w 0x234405384ad01aa 0x32c02588d3010a 0xa434380df065a 0xc5c46a830d0566) (w 0x2c04587e30622 0x8c002800906ce 0x10145d0863c8097 0x110c03f8c03023a))) (q (q (w 0x1f1c196800f0196 0x1bd427684eb0df2 0x22c18b87e30096 0x2c06f8367061a) (w 0x241598029000a 0x8e00188bf0046 0x241b383190115 0x8e01180050016)) (q (w 0xc0b580298912 0x742025c0230016 0x140258abf0052 0x22e063800a8097) (w 0x179c2ff815d0f95 0x2f2053c0090016 0x61415c81b704e6 0x23045a482d08163))))) (q (q (q (q (w 0x1f2c25d80850f5e 0x361c38081a70162 0x2afc159800b0e22 0xc34045877d0fc2) (w 0xa4053800306ce 0x14011804b0012 0x34c0658c028097 0x1a4c0258271098a)) (q (w 0x22c3be87e1157e 0x8c1b38029061a 0x242c28003000a 0x12d46b58494800b) (w 0x6d41ce83c68047 0xa044de83f70952 0x333c12a8ced16c6 0x1192014c3171132))) (q (q (w 0x1d6401c80ab0c86 0x333c12a824f0052 0x51a014c3171066 0xa446940398962) (w 0x2c047850b0c2e 0x240028003083e 0x12c04088748097 0x21e46b888768097)) (q (w 0x23ac04a87e48117 0x9dc1c288e4812b 0x54c4da88910c8e 0x3c37c80168163) (w 0x3b4157807b046e 0x5e1dd8709164e 0x54c4a48457053d 0x204468831700ae)))) (q (q (q (w 0x12c004808f10ea 0x381a025c0090b0a 0x15e004800506c6 0xf4402b88ef00a9) (w 0x15e00482b310da 0xe2c11b86070b21 0x15c1dd807b8d0e 0x15202bc00b01be)) (q (w 0x241e882b310da 0x238c51188ee8103 0x1404085a50b4e 0x15c28480170012) (w 0x229c00580df0d0e 0x9ec01140178096 0x9ec65780238c8a 0x5745be82b9082a))) (q (q (w 0x2354159886d0682 0x15e12a8229030a 0x2e0c5ec8c170ee9 0x234c0c280b900ae) (w 0x2c30b801711aa 0x12c159886d000a 0xda00bc03b0012 0x17041e381b500ca)) (q (w 0xe45254037816a 0xe6418b8833006e 0x142c2c38355001a 0x95412788d5111e) (w 0xaa400d400d8c2e 0x23c002800d11a2 0x3600b800b0012 0x1e9418b834107c5)))))))) (q (q (q (q (q (w 0x3443a8009011e 0x1abc27584a0806f 0x21409285cf001e 0x1dd201cc5ff0a1a) (w 0x6bc0da80b9081a 0x157c15c404b86fe 0x10340d98065013e 0x29cc323801f0e4a)) (q (w 0x185c1bf804b0a32 0x235444780030a66 0x1a142578b8304aa 0x234443a80050bfe) (w 0x22fc00680370072 0x5c04786b50006 0x234450380090016 0x22fc00680370072))) (q (q (w 0x24001808f0d6a 0x242c2800b002e 0x220c68f8876801b 0x139c66b8784802f) (w 0x1fc425c81c6803f 0x1a4c0f4801f01a2 0x140048711049a 0x37c006800b0836)) (q (w 0x1a1c00b80df012a 0x23aa00bc00b001a 0x17fc0e587b30b0e 0x3400580df002e) (w 0x2304057877c802f 0x34008800b002e 0x142c045818a802f 0x63c6b888f6803f)))) (q (q (q (w 0x93c30b80b1061a 0x105c65f8bc6806f 0x19bc1dd40398a16 0x2c06f801f006e) (w 0x139c00b80050012 0x1ecc2074017801a 0x2c00680170bfe 0x34008800b02d6)) (q (w 0x122400640178076 0x7c0ff877c803f 0x5c006800b0022 0xa416e804e802f) (w 0x185c34980391182 0x1c4400888c5049a 0x1a4c0698445002e 0x1f2c00580050012))) (q (q (w 0x116a014c00d003e 0x12b41d28023144a 0x8e0c284ff0d86 0x173c1a080a70c79) (w 0xe4460802304e2 0x5c388824d0c2e 0x222c4628255049e 0x1a4c06984450022)) (q (w 0x1f2c004800b000a 0x7c00680290d22 0x25b4031840c8047 0x33b45678b8306fe) (w 0x16d420388c11c76 0x17fc53e863d0b0e 0x1ad4388824d0046 0x231412a824f002e))))) (q (q (w 0x34c22280111116 0x140048693003e 0x1f2a00bc00b001a 0x5c2ae856f14fa) (w 0x1a4c00f80d3088a 0x14126800b0012 0x364568005801a 0x1404e40178912)) (q (w 0x5e00288b1002e 0x3c11c87d50db1 0x20247178c0106de 0x17fc3448711177a) (w 0x1f8976 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,66527433515093),(2,140201960611925),(3,16175071319),(4,140201960611880),(5,140203840405625),(6,140202766663801),(7,14631420108),(8,123703179010133),(9,172884213875445634454806026741069583433774),(10,119860593524871),(11,140203169316985),(12,77077470622645396767055958),(13,1499188),(14,1835095),(15,631425893486005664243120357460),(16,824227458869346345),(18,609136623815170812868958421032),(19,69827377815599),(21,139102516093015),(22,2040039),(23,76473302838225805165371445),(24,9335065928869056536631),(25,774709855079800873),(26,14228693133),(30,59243416400319521383055493),(32,7674624748118955139214),(34,1012666387638228292889223798805),(35,34088551882759),(38,936845489248239751),(40,1085493414814187560),(41,77077544427636638461911080),(42,3911007011441958264836),(44,5172608729973948614067075218030724),(45,1148548762098712766),(46,74357940935341591244529716),(47,1139536064412590180),(48,302088200883787141713769283634),(52,9408879935014238085160),(54,1148544363044741160),(55,9195020328),(57,1031441968183803944),(58,9195003944),(59,9731907624),(61,77078356138427325628039220),(65,72846082657519208192385181),(68,9076798001593970114745),(72,596757225082654602035285229700),(75,9372081014205542219836),(80,16979255381),(81,9335065897534787518516),(82,2576175541247758888272567550156809),(84,1139547059529613432),(85,65965089436714193438302656806399295492),(86,1085494519158644788),(87,9335137994716412035158),(88,20605305822063861701617595740781396009),(93,378313914779222020),(96,508963937866719277),(97,77075920911479125554020514),(98,1139536065151549495),(99,1139543211977130070),(101,10537312308),(102,69823015288879),(103,7896161326732369788982),(105,1117016417009041552),(106,3837337145229770563589),(107,77379554490038381133570129),(108,67076786413587),(111,163),(114,9408924972107942871080),(123,382836208453189637),(128,572025879065714767),(134,8080498149338322731155),(136,33539064520726),(139,72846340749790158718566440),(141,15033426007),(143,76170443977819527712964661),(146,4888650045273899197649841059971124),(148,3691397147),(151,139103657795686),(153,2150158270771006118244576951386156),(154,1040457421293019176),(155,1835222),(156,631422266339584894192486891560),(158,125359358943337),(159,57180846399558),(162,8560329705974398378119),(171,9076883578784056729640),(173,10773132750418941878276),(178,125905692565544),(180,125905154768936),(184,8449563661043385016372),(185,774709854475821097),(186,4685981958661636489263),(187,1026915284114505769),(188,1026915284114505781),(196,626470506440724837014913581108),(198,262464748901864310168371920935),(201,100617059360808),(204,100616522227752),(205,127005875298344),(206,1139537163924217958),(210,819750800901324841),(211,1153061708783010014),(212,1035923583015108649),(213,1112515566226948150),(216,77380144857963515462033613),(223,126458937524310),(224,91820295004200),(225,623994323872435739228702670888),(228,9076847523593658114088),(230,69827377856572),(231,609133602644387472758243901590),(233,455617248347862551842549194846),(234,1144053409075879989),(235,572025879736934455),(236,6789194543930004275240),(237,1085491219885859020),(238,5192928283823850728894325843427490),(239,77380661375804778315612350),(241,1736860),(242,314470925970268385673990357028),(244,42540468493657344861576027869608779817),(246,4685981958661636341798),(247,37480611392548597437677612),(249,69827377619015),(251,1139543212379906212),(254,140204444483671),(257,102266259734690),(259,76473413563726246045360213),(261,68727664525357),(264,468429891147636781),(267,1139528365683712054),(269,5192928275964873094176271323553833),(270,100617327550504),(271,170161456459297300822346463049242842087468),(272,1842040974185308206),(273,4464575975086398824489),(275,9076838541687533264936),(279,572013781216280623),(281,30240126828564),(282,61026586763311),(285,6789226075175448133672),(289,626471413061293559543624073380),(296,9002839868169239298100),(303,139102583947420),(305,1085469776657268881),(307,132503030833192),(309,132503030603816),(312,1148541615004549206),(323,12013690932),(326,7748474770410060284051),(327,76171182140351087094431797),(329,72846303856306410151280680),(330,9335097462319832473640),(334,37782769240639186508480532),(336,1416267480067691241893104160633931864637628460),(337,4686036000755170074677),(341,9002857882567748780084),(342,8523538517),(343,16980549684),(346,9799016488),(359,855785096552431766),(360,1148550411231920335),(364,1098979475155214388),(367,170159960956102633712153737105174216163372),(368,12416639016),(370,455617248347862551842549194822),(371,12415565864),(375,21104030033901641661378205245181018167),(376,5132068673496107718014827326111780),(377,314474553079809162984198832194),(379,9335137995816192155860),(382,69827243204646),(386,69822679662614),(387,314468810017979611403778146310),(397,572025875709927444),(399,9002853371271070253108),(400,139100906020916),(401,314474553042897657137050665020),(402,16443547700),(404,139100905775156),(407,16644759672),(409,1139528367697477686),(414,314473646016437503046470615084),(421,16711860310),(422,571990141984759834),(431,126458870571113),(437,136903559970901),(438,314468809648900597147781857298),(440,38388006963242143821783062),(441,100615448461398),(442,139096341798967),(445,8322211925),(451,55531041890309),(454,574474001885821943895132921909),(456,125358554316997),(457,116561924366468),(459,125358554259588),(461,1080987620459790493),(469,126459139006569),(470,12027736550504854511622),(474,32038821863774984626946052),(475,6788964831207721967668),(477,2064508),(481,1144053407936053374),(486,191323345494095),(490,15053020595190753755202),(492,9798992004),(502,34155991781786502891438121),(508,77380144830940816575168676),(510,9445818464106941358256),(527,876630),(528,932341889620869256),(531,21103644621060826027381917074181128198),(533,1130506872912248884),(544,9372063005859312754773),(560,50583239761940),(565,309518863655422903468123865154),(566,7896026188506978770998),(572,3959857172),(590,33854018585804027250196524),(591,14647097636781151133702),(593,633901773896658347768967299244),(594,72544330867513709645316279),(605,1148550411634614491),(607,69826370789398),(609,563012082606972988),(612,572019281995948094),(613,544994385696464934),(615,572004987136761911),(622,1416262035549779929676059178658915905859698741),(642,67793163363561775000773786327532978220),(646,1085494519158989007),(647,1130533264211607716),(654,14965989398),(657,172882053798822848574626307808197697978412),(658,130300517498933),(661,1062977070777794724),(668,1819512527668027438),(674,4612235519711314026504),(679,69827377463343),(690,5172618633494152180603390147264674),(709,128108608659496),(710,9002839868169843277876),(711,132506789404712),(712,1139514621251829812),(713,32947139713126520442175554),(714,132506789388328),(716,1117024664621465641),(719,968374537145335848),(725,33854018585813373099032620),(726,9335178530961013309619),(752,62126568153133),(777,1080995317645164718),(778,8523849751),(788,77380661380303427321823394),(790,596757224566015142690764685352),(791,1022420481855488052),(792,15033606278),(794,123155839623302),(796,270246217769164845),(810,9261310487120478986302),(812,15053115179580162408514),(826,574473698252265853157117050920),(840,963886880704634934),(842,138551150108725),(843,68727664648261),(851,77075810226505035684167720),(869,9445881516150320717996),(872,9371972879436846129237),(874,1117019165787357278),(882,572017632728244265),(887,1148555905367113890),(896,1153061708313116862),(902,626471412470813048267707555908),(903,572025879736582199),(905,9335137994716411568180),(906,1022421581367271574),(916,1787965337157812228),(918,1751958533056086060),(919,1823994134176776196),(920,1842008532686258180),(923,139102583947408),(928,279256165937225769),(932,76776124305164667873689652),(933,73753035317191154599231637),(938,1769972931565568044),(940,1783483730447679532),(941,1139547060267827320),(943,1842030525603495980),(944,2271773491464582780508344156209156),(952,3252551),(954,14942340130748496445506),(955,218259904036963),(956,14610298737421724516418),(957,224307217989731),(958,138552828133500),(960,4685941425712012869679),(963,62266173747773407411372166),(965,37480611536681379444654146),(966,468422192754098183),(971,8389304397),(972,954863736451006548),(979,9371959417022582866041),(981,1013427578130890873),(991,32039855016569794759639046),(992,8560329682882506645654),(997,8486515701484524347494),(1000,628947897750361596845895303334),(1001,116561924366501),(1004,572024230469156911),(1019,604183958513357732669514031252),(1021,9003042556542897758381),(1023,69827176570927),(1027,113811198795911),(1032,5192928284126082183797983338430668),(1035,4686036006805034360880),(1038,1139511871801630772),(1040,116556286443604),(1042,9445872508951535780027),(1046,1842030525804879918),(1049,46733271146501),(1051,17614380458366584147917967953282351108),(1052,6912925751),(1055,123709420126292),(1058,9408924968811823866001),(1059,53882311630898),(1062,314474552710721136029979852844),(1067,1117016417009041564),(1072,923326994590113926),(1073,14362280022),(1077,14363041878),(1078,1491011),(1096,3837377668281373466665),(1100,68725584339004),(1101,2150098844208105591415721020260358),(1108,1117012568181407864),(1131,4575269962973801201733),(1156,9003096605238333579460),(1165,69827377741886),(1166,69827377741879),(1170,37480611523167831783391252),(1171,1116993323036344440),(1173,572024230469492798),(1175,8117549263472565567628),(1176,67624126308374),(1182,69827377725500),(1183,9335034403677772824780),(1185,8523538487),(1188,4612140932571314167849),(1200,69827176415287),(1206,262470492037476332793191841836),(1211,9408695262688423854230),(1214,626473226745130295440045637693),(1226,1130507972356915350),(1231,950360688727212182),(1240,12013199415),(1241,69822679760934),(1242,454896551270432809),(1245,4949482416688577983912224267509798),(1250,8523251547150365147271),(1252,32989040255012),(1259,1139514621251829917),(1260,13825794191),(1268,69827377856604),(1269,69822679785510),(1272,8855464076159572877366),(1283,6778749013),(1293,69825095983126),(1300,508962286787174438),(1301,17046683732),(1303,990895282651799685),(1307,13221142548),(1308,69825297104947),(1309,9261373541367915528358),(1310,5838921766),(1314,68727664902197),(1315,7674638263315883761806),(1316,37480869849646856606982210),(1327,936835043887792261),(1330,16711843924),(1332,8892344050210917433480),(1333,17047216301),(1334,17047691390),(1337,6778691604),(1343,314470321470415540720478142508),(1346,4685981958661636407358),(1347,50583239794759),(1357,69823015346224),(1358,4685941425714160394281),(1359,6912925718),(1386,9335151509363249086587),(1387,8523849815),(1391,69827377872958),(1395,8523669591),(1396,56630687752233),(1403,468430990658830343),(1404,69824827285557),(1413,17047142463),(1414,5838921781),(1419,1026920778719633462),(1423,1117019159478853654),(1424,9408924972111030304974),(1428,563012082606710825),(1433,2150190453584585897409895756611588),(1437,9445872510600199241851),(1438,37480869840640757065072688),(1439,807168341448901063082990698502),(1442,1117018059497611305),(1450,968375087236694163),(1452,14831755284),(1456,74357830281905344559308966),(1460,9150598491985956544632),(1464,9150598490336890331256),(1473,68726255427661),(1476,486445391383175204),(1477,468430992672809039),(1478,33539064520742),(1483,468429892825489444),(1486,8523595835),(1490,1144046262788145343),(1495,468396903785209861),(1498,123708816728197),(1504,309519165997544756919495245870),(1511,8892375605650314944687),(1515,626471413061253001856599474333),(1517,77078319244940828349309135),(1523,70126220825214540153864254),(1535,69827377872990),(1537,8117490733720443977873),(1540,14905446623357811671084),(1547,68726255476821),(1551,9003096605238333579428),(1557,5111771407403501709985383521550468),(1562,572019281996005438),(1564,16712073328),(1575,5704917069),(1584,454893802491289620),(1586,56631627522084),(1588,9408956494009484279928),(1596,9445881521099398504670),(1605,563017031214735413),(1608,9335137996365948010660),(1612,69822679760918),(1613,69822679785494),(1619,1144050653183541335),(1623,2535563671855448907461402672087084),(1626,508967238012370985),(1629,8892253978219175354504),(1634,69826572509278),(1639,67),(1648,69825901322327),(1654,8389492795),(1673,1135007170179334231),(1675,4612235519711314026566),(1684,131957436235919),(1703,69826572378191),(1713,234198726703366148),(1717,68727664713805),(1721,131956697145449),(1722,234199826416320516),(1729,76473782561670216627486877),(1737,2576128491667288936085707345477676),(1738,544991085618315332),(1739,14295171158),(1742,1080990362929848399),(1743,1116979029250982008),(1745,252559716987521837668862312452),(1749,1117019159478853687),(1779,262474118076966323544475885574),(1788,9076870068535266394247),(1793,572013781216305193),(1799,4685941425713019543593),(1807,1080995317645164711),(1809,963883583311110295),(1811,8523276326),(1812,8523726907),(1817,29140078370836),(1820,119988322814690197361541124),(1823,508966138500743209),(1824,14647129172424775868422),(1825,62126568210473),(1826,105010944245801),(1833,572025879736934494),(1836,68727060545581),(1842,262474118076930293647676858374),(1845,1080989269927862377),(1849,9039904516195933970589),(1861,9335151509363181977757),(1870,571987392802971689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752600 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x9a434c85250c79 0x8e2ff862918f2 0xe0c13c878d0175 0x22444da8949053a) (w 0x22ac0d888af02a6 0x8c27484e7001e 0x1c4418b87c3088a 0x22ec25d85ff0012)) (q (w 0x344388017003e 0x6c00280df0016 0x22aa00bc00510e2 0x6141a08a3d0436) (w 0x2c0068711000a 0x31e200fc0170012 0x11dc26983991476 0x28f4073817b08ea))) (q (q (w 0x3438884891156 0x22c42ff8685002e 0x160058005003e 0x1c4425d81b1001d) (w 0x1614002400b8bfe 0x2624280058012 0x199424084290ab5 0x3cc0cd859f133e)) (q (w 0x361d7868b05c2 0x66c3168b550569 0x3cc08440178b1e 0x8d4375401f85c2) (w 0xa545eb402386a2 0x1fdc01982428053 0x1b6c093865d006a 0x218409340338ce2)))) (q (q (q (w 0x2f3c0a2803513ae 0x19c428385871212 0x242201bc0df0ba6 0x173433880370fa6) (w 0xa201bc2f703ee 0x37c2c785cd0a0e 0x5e06f80168053 0x127201cc6610b59)) (q (w 0x162c294403b8456 0x13e09788d28097 0xcba02bc0770f9d 0x387c37e40638916) (w 0x1de4bb82cf0cc2 0x1bba040c0df0405 0x37c2c8408581be 0x23e06f85648117))) (q (q (w 0x39204ac0df04c5 0x37c0ee409d81be 0x29e06f8138813f 0x30a05cc0df0d4d) (w 0x37c03d40bb81be 0x5e170801680f7 0x2f607180dd0e51 0x12a061c60d0101)) (q (w 0x154a025c5070cee 0x346283819b0b16 0x1a6c49e85930d7d 0x1c14112808481bf) (w 0x1a14205860b12da 0x30e061870481c7 0x38c45486af021e 0x38e34288ff113e))))) (q (q (q (q (w 0x66c16a821d0049 0x396170868d0b1e 0x232a076c48f11b5 0x3c60318881161a) (w 0x3d646d848f1171 0x18c4658ca706f5 0x76451b87fa81f3 0x29cc47440fd82ca)) (q (w 0xb54329866501fa 0x4240598d9f0332 0x15c17080b90d12 0x2c7a02bc0f101f2) (w 0x14e06d88cb00a6 0x15c02984c311d1 0xdec18b87ef01f2 0xb8403188cb01ea))) (q (q (w 0x23a2029c90b01e2 0xab445c405798ca 0x3f603188cb01da 0x7642ca814b00ad) (w 0x4246cf8199004a 0x1a2405c82670fde 0x39447a80fd1226 0x22e402980f105c2)) (q (w 0x27458f405781da 0x15c06d8ad71226 0x22e41bd805301e2 0x15e03188cb01da) (w 0x22a2048c3f90121 0xe5c5ed8b690106 0x1fbc6cf810d0122 0x72416a82670382)))) (q (q (q (w 0x244c38886890172 0x1d4075828b01fa 0x2a402b82b500de 0xb8446d806301da) (w 0x23a2029c05301e2 0x180431f8587140e 0x754488405783d2 0xd2426f86d50042)) (q (w 0x232c48980f100a6 0x184a010c90b00c6 0x67c3828c2b07ae 0x25dc16786610ca6) (w 0x3246cf81050e2a 0x193461540838d12 0x1844517870500b6 0x5ca048c3d70d2a))) (q (q (w 0x297c1c9852b0082 0x1c140d48994813b 0x24404e8d29010e 0x24634483d70876) (w 0x28bc01a81730a55 0x2760f88695023e 0x21429489d90081 0x16c27e864d132a)) (q (w 0x27430987010e0a 0x1154041828f0122 0x2ca447486890142 0x1fbc1bd87cf0b32) (w 0x232c07a80f10042 0x14c46d890b00c6 0xdec18b8e448083 0x49c10a811e80b7)))))) (q (q (q (q (q (w 0x1dc08381050136 0x13a427b84f500fe 0x1f3c02d804118d2 0x1fbc34480a11216) (w 0x3c446d802100a6 0x10603188cb01ea 0x1de6cf81051389 0x1f409382150841)) (q (w 0x25dc0d08107011e 0x193432f8661132a 0x20e344860b0e0a 0x14bc2878e730185) (w 0x1e403f81731152 0x1f3c22a811f006a 0xdec59488e90a0e 0x84147890b0d12))) (q (q (w 0x14c3f780a101e2 0x21603188cb01ea 0x13f44ca89d9148d 0x23e34487010e0a) (w 0x1abc3768b7109fd 0x291c026808c8123 0x24437f84fd011b 0x1f40938215011e)) (q (w 0x1dc041808503e2 0x2ca447485070f9e 0x1a243f7837b0082 0x232c07a80f10042) (w 0x14c46d890b00c6 0x20e03e808c80ef 0xdec18b8e4500ed 0x242c03188cb01ea)))) (q (q (q (w 0x854041407780a6 0x20e093811f0d2a 0x1fc04180bf00b1 0x13a427284f5176a) (w 0x1043e7807718d2 0x1fbc59488e90142 0x242c07888db0042 0x18c46580f506f6)) (q (w 0x8543c3404180a6 0x1a54497811f07c2 0x3fc3e78a2f00f2 0x249c07580ef01f6) (w 0x3c43f780a10082 0x10603188cb01ea 0x19742168a5f1855 0x1bfc38087cf0c9a))) (q (q (w 0x28422a859900b6 0x8459488e90d12 0xe6c1bd890b01e2 0x3d402987ef098a) (w 0x13e427980631196 0x16646d804109f6 0x13ec02c8e4503bd 0xc5c4858041098a)) (q (w 0x236c01080530fde 0x18c46580f506f6 0x3b407c88b88043 0x2544ec80ba8083) (w 0x40c026809304d2 0x1fc0418d9f020a 0x1f3c22288451152 0x104031875b05a2))))) (q (q (q (q (w 0x236c07880210fde 0x1f3c1348056809b 0x22e463484390d96 0x12b426084c516d2) (w 0x1fbc0208711009a 0x14c46d80f10042 0x1062a7889a8043 0x18c026c493026d)) (q (w 0x1a3406840218042 0x15e0ce88f680a7 0xbe202cc68b0355 0x2e741a7805b825a) (w 0x18e34d831304ee 0x1de1d281870a85 0xd3203cc1310045 0x1e4732830f0252))) (q (q (w 0xd0c64c85e1008e 0x137203cc2751366 0x845ce86e90d42 0x11844b6407f8692) (w 0x1ba426c84e1167a 0x1446f40838ffe 0x2446140858042 0x2446f408d91f2)) (q (w 0x10fc0ed408f917e 0x24e10b88828123 0x26e64d813112c1 0x27618a86391535) (w 0x37a05cc69b0135 0x15b4001810119c2 0x23da05dc3170042 0x24487404f809e)))) (q (q (q (w 0x4d443840bf9192 0x134c5f340c3915e 0xd0c4f5838d02f6 0x36e00283c281a3) (w 0x37e3f980090fc1 0x102075c0051179 0x15e44604041862e 0x846b9801701df)) (q (w 0x392078c0210756 0x109446480f59c46 0x1a340298135044e 0x3e40df88d281f3) (w 0x3c6010857f01e2 0x21d207cc2a3119d 0x233207ec08f0546 0xa8a080c137018e))) (q (q (w 0x1224077410b999e 0x3be010813d0042 0x23443c810b009d 0x12c2da81cc811b) (w 0x9d418b82990296 0x27e04f8c788097 0x1c4400c82710872 0x157402588cf1642)) (q (w 0x6400280f88033 0x4dc46488730202 0x3c40778ccf0042 0x333c24480fc8033) (w 0x12e07880210032 0xc3424282f70db5 0x2040a586ad1392 0x19c42e6829503ee))))))) (q (q (q (q (q (q (w 0x236443a88dd02ae 0x64345804b0912 0x3bc078855d0a0e 0x15fc0788021011a) (w 0xd2419140198042 0x231466780a7119e 0x12e18b88c91186 0x236467848f0009)) (q (w 0x8402588730546 0x4dc4648101199e 0x8a053c4890097 0x3746d187310cb2) (w 0xdfc6ca8387189e 0x11c1cc8485115a 0xd0c4f58c9b01a2 0x23c2c788d5199e))) (q (q (w 0x84469801710ea 0x12c05388d911a2 0x8e34d8c8a802f 0x4240ec80c902f1) (w 0xa2c1ae82b50476 0xb3c16a8a6b0512 0x2e5c3c5404b85c2 0x1cda064cccf140e)) (q (w 0xe44064814b007a 0xdcc07d80ff176a 0x1fc27084d90096 0x66c3f0848f1156) (w 0x1b7c4628ccf0d1a 0x4dc4608023119a 0xf40628872807b 0x230409b8023119a)))) (q (q (q (w 0x230c09b8021011a 0x122400cc0170032 0xecc318801e807b 0x199415a8ba5094a) (w 0x342cf8b55059e 0x185c170819b01e6 0x21d2006c0210012 0x6400b800d00f2)) (q (w 0xf404788d311aa 0x13a404f400d8042 0x388c3e040178872 0x14c09a87d10c1e) (w 0x162c170868d0336 0x231403c40198a0e 0x230c36f801910e6 0x23400680a70c2e))) (q (q (w 0xa201ec4890042 0x23642428b6105ee 0x1e43f1817b0ce2 0x235405c89eb11ba) (w 0x21d404785070b16 0x4dc469868b044e 0x36010803d001a 0x34014c48f0039)) (q (w 0x1e613580d2807b 0x3943cc80750526 0xf445b869105c2 0x74008846f0d26) (w 0x344a03fc021001a 0x8401582b30216 0x1df2015c07f001a 0x27e085808d83aa))))) (q (q (q (q (w 0xac36f800d08de 0x8c046402b80fe 0x22bc00686df08de 0x74008802b007a) (w 0x3aa011c021001a 0x840088023091e 0x2a011c00d003a 0x62005c711002e)) (q (w 0x109407a401780d2 0x1a44061801700a6 0x22f200bc0210a16 0xf400b8005013e) (w 0x7401080110046 0x1f2a00bc00d08de 0x5c00e846f091e 0x14cc00bc021001a))) (q (q (w 0x8e24781368033 0x8c03687a7026d 0x2ea015c0210032 0x4dc00888b3199e) (w 0xac0118021002e 0x15c573802a802f 0x5e01080170032 0x1964031820b0ebd)) (q (w 0xae34d8ccf0692 0x153c36084b1118a 0x233c34d88ab062e 0x6400b802300da) (w 0x11ac022403d8042 0xcf42f9831b07aa 0x15b401e8bff1ca6 0x333c36084b1095e)))) (q (q (q (w 0x22ac18b88c3118a 0x8c03688cf0d36 0xf600b80210032 0x2e2c3ac849f1249) (w 0x30d471486430d42 0x40446485e91256 0x27401e88c5199e 0x11c4618275045e)) (q (w 0x6403688cf0686 0x8c00b88ab0042 0x14e0808206808b 0xf43be88ab008a) (w 0x8400c8023002e 0x5d459e8a86808b 0x2a142f0818d04a6 0x333c1a48cc503da))) (q (q (w 0x38a402288c51156 0xf408088c90bd2 0x1b400b88cf1186 0x14c01080190046) (w 0x1df400b88ab0032 0x5e010803d0046 0xac48d403d890a 0xc5c36083f70692)) (q (w 0x1cba015c69b148a 0x333c29c829701ee 0xd9c3518760808b 0x22b2029c09b1066) (w 0x27402940578912 0x326c06e8343008e 0xdb41a18047008a 0x1e0420f8c9b01ba)))))) (q (q (q (q (q (w 0x5c237800d04ea 0x1140988cc4808b 0x3464d803d00ae 0x21d201ec01708de) (w 0xf400b80458912 0x11e244808e807b 0x8400b846f007a 0xf42b6800c807b)) (q (w 0xf600b846f0042 0x66401285950095 0x84004801f0c6a 0xf4079868f05c2) (w 0x64c1ae401f802e 0x113c5aa828d05a6 0x7a012c68f0516 0x9200fc0170912))) (q (q (w 0x8400482b50206 0x5c01e80f305c2 0x134c0bd81ce804b 0xb940e981ed0732) (w 0xd24012801f11b2 0x3cc34782e10912 0x5c237800d007a 0x3424487e2801b)) (q (w 0x11c010400d802e 0x36006801708de 0x64010848906bd 0x235a006c00d002e) (w 0x1dec22e83cd108e 0x1e3c24f8c6108b6 0x12144168759115a 0x2e40c18741061e)))) (q (q (q (w 0x27ac74e8e030686 0x23c46a8275013a 0x342378ccf10ea 0x93c06640178042) (w 0x2cec0414019801a 0xcc2e688d90e3e 0x11e41a48ccf0d26 0x234446e86711c66)) (q (w 0x8400688ad14e6 0xc3418b836516b2 0xde432c401f915a 0xa6c22e875f1472) (w 0x11e4719801f0032 0x3420f8009199e 0x2141a488ad0042 0x116200fc46f090a))) (q (q (w 0x19641d687bf027e 0x1dcc37584e109b2 0x1946f387310462 0xa5c0db81bd1666) (w 0x333c18a830f06ca 0x2d41a4800d083e 0x19457b4025816e 0x1a8c02d8b9c8067)) (q (w 0x10da01ec34904ee 0xcc1e485f306f2 0x1e0c03283a500ee 0xf43ac87550156) (w 0x2374468803711a6 0xac12a80b111b2 0x9400c83671c86 0x333c1a4801f016e))))) (q (q (q (q (w 0x21400b82b3083e 0x1214456846f001a 0x10f40438098803f 0x173465d8e8b002a) (w 0x19c4126825b11b2 0x1ab40cf835c802b 0xe436d82d505a6 0x20c34c84a28067)) (q (w 0x176c2e688d90e3e 0x11e434980330bb2 0xfc02088dd0ce2 0x29cc4688e33199e) (w 0x541a48021001a 0x23745ac8a7311a2 0x38cc667803f0082 0x1f1c3f180b30c6a))) (q (q (w 0x6444d4015801a 0x660068e33199e 0xfc00c830d0029 0x2cc08181050c6a) (w 0x21445687e3003e 0x1a3c079841f090a 0x84004846f002e 0x8400685850912)) (q (w 0x4da00ac0230013 0x40446440178012 0x15200fc0090033 0x1d6424f823302a2) (w 0xd0c0c18741061e 0x2314455809d13d6 0x5c3d38e9d199e 0x2400a80cf000a)))) (q (q (q (w 0x33c57c8021001a 0x2400280170f4e 0x20fa011c0150042 0x20a019c0170012) (w 0xc3c012802f15aa 0xd2472185e1061a 0x231401182b3199e 0x34010825b01b6)) (q (w 0x115412f84c7003e 0x233433880170066 0x39043bc40238012 0x79427084d9167a) (w 0xfb406d8ccf0692 0x96c0a981bd0086 0x8400484551452 0x2314011805f001a))) (q (q (w 0x840198009119a 0x153c015401f803e 0x1e9c462801f062e 0x8400a8005002e) (w 0x2b9c3e5401f8012 0x1445e800903aa 0x7c00180151176 0x22f456b80170042)) (q (w 0x7c0018015000a 0x1c4440840098042 0x342c28008802b 0x3602e80098042) (w 0x209200bc0090035 0x1ca00dc0090642 0x1214435401f8012 0x84247811a8043)))))))) (q (q (q (q (q (q (q (w 0x8e2f482ee8043 0x962c082b310da 0x21b4009827b00c1 0x4e26a869b0566) (w 0x73423881110149 0x4c2de8d170a8a 0x353c012869b1236 0x21b42c082ef0be2)) (q (w 0x123c04740138566 0x9607680210052 0xafc15d817d1811 0x21b42b380228053) (w 0x4cc01440238566 0xdf4159886d0eea 0x38fa014ca1b076a 0x1244012402b9782))) (q (q (w 0xce00482e6805f 0xde1ec80750ce9 0x18bc03781170115 0x16540fb8c91006e) (w 0x240b4832505b2 0xd0c0c281ec806f 0x2a7424488aa8073 0xbc07580510ade)) (q (w 0xbc45687df0012 0xbc02887de807b 0xc4063403f8012 0x6c04086030312) (w 0x2b401783bb0e2e 0xd44dd40318012 0xec24e812702fa 0x106418683110632)))) (q (q (q (w 0x161456f83231236 0xd0c459886d064a 0x22c42c3850701d6 0x24065802f116e) (w 0x307c0b889088077 0x12b426289e90b6a 0x3ac45683250076 0x2401788b71162)) (q (w 0x22c401f80310fbe 0x22b424988b9007a 0xda01dc02f116e 0x94201bc00905ce) (w 0x24155403d8012 0x1060048286807f 0xaba021c00902b5 0x24192404b8012))) (q (q (w 0x156004832880a7 0x22a02bc0090b19 0x240f7405b8012 0x17e004871280bb) (w 0x35d2030c0091ac5 0x243a440638012 0x1b6004881c80d3 0x28a037c0090249)) (q (w 0x2405640738012 0x1de00480ca80eb 0xc7a03fc009076d 0x240b440838012) (w 0x21e004842a810b 0x622028c00900a1 0x240e1408b8012 0x26004807a811b))))) (q (q (q (q (w 0x7c01b848911b1 0xde01d837b0776 0xde01b81851c4d 0x37a03dc4891191) (w 0x122c004891300d2 0xeec1bd850b0202 0x242a004c0370076 0x2446c80bf0926)) (q (w 0x2601d837b006e 0xde017805103c5 0x61404786150609 0x1a424588da80d3) (w 0xdc0048137000e 0x1a5c5d7845e80d3 0x32bc3ac884d0e52 0x82c06c827b0092))) (q (q (w 0x17cc29b89b3057e 0xd0c3728e0f0bea 0x15bc26587a70d36 0x218a024c185000a) (w 0xbc436804915d2 0x2401b80690912 0x9ec10f40378076 0x26cc01381f30416)) (q (w 0x1a6c0c28e0f0686 0x2ebc22e40498ade 0x136432c87bf0e62 0x7cc1d2827d1ad6) (w 0x614111891b0572 0x148a034c56f0d36 0x141411081cd1132 0x367410580999ad6)))) (q (q (q (w 0xd0c48d8adf0bea 0x122c48580bf0d36 0x14cc436850b08de 0x242c008801f11f6) (w 0x2364004803b0926 0x124487409b806e 0x23ec017850b000a 0x12461c890a8093)) (q (w 0x21b400480370136 0x16c56a40098076 0xbdc2f386030dce 0xbc02985cd0116) (w 0x341128080806f 0x173c676800f093a 0x179c20c806f0b6a 0x1a6c56f891d0416))) (q (q (w 0x23c1a180370776 0x1d4286868b11b6 0x4dc003802d0a0e 0xbc02988d311b2) (w 0xc402740078012 0x1bc3018080801b 0x23d2007c02f00ea 0x6c243800f001a)) (q (w 0xdec2e68717015e 0xc642d5400d8776 0xc8c48d8adf0622 0x3c11281a4801f) (w 0x179c2d385531bf2 0x1a00dc86d15be 0x52c01f40318912 0x93c0be830d036e)))))) (q (q (q (q (q (w 0x1dc1a1800f0646 0x161400d865b0fc2 0x231428385870686 0xc400f88c30f4e) (w 0xbc02980050022 0x24003800d10da 0x2c220400d8076 0x218c24988f50b0e)) (q (w 0x1c004803b0912 0xcc046400b801a 0x4403d400d805e 0x2c479802d1216) (w 0x1e01d8009000e 0x2635084990dd1 0xd0c25f820b14fd 0x1d2c01f400b8d36))) (q (q (w 0xbc02986570cb6 0x21fc02887da801f 0x17cc04c4031800e 0x1a6c56f891b0416) (w 0x17c1dd80271616 0x1b7c43d886d0a16 0x21d443f802f10e2 0x9e00387db000e)) (q (w 0xd2400d80370775 0x21e402c85070b0e 0x1c43f8031004e 0x9e24988808037) (w 0xbc00d80318d22 0x9a00dc00710ea 0x21d400d8885000a 0x1f8a003c02f000e)))) (q (q (q (w 0x6e042803300da 0x442013c5830071 0x17201bcb9d0262 0x6ec0de817d041a) (w 0x1b5c0318b588077 0x12602a86991262 0x116c64c827d00c1 0x1244b08b3d0262)) (q (w 0xdc01d806500ce 0x390c12d85830776 0x1c7c46a80530686 0x9c469802d0c2e) (w 0x22b443680070dbe 0x1f8c1dd801b005e 0x8843cb86588037 0x2b7c2f8870f123a))) (q (q (w 0x1c43683430036 0x6e46a802f115a 0x2452440278912 0x17406083c108b2) (w 0x4c4375403b8be2 0x32d2024c343097e 0x13e2c184330bde 0xd0c0be82fd0fb1)) (q (w 0x16659e845a80a3 0x24c415f80d91c71 0x2cfa02dc777017a 0x16c00080670702) (w 0x13642d387790ee2 0xd4c48e8adf09c2 0x17e02083d880bb 0x1863be836b0151))))) (q (q (q (q (w 0x22cc011800d0f95 0xbc1ba80110efa 0x7c00d80070c2e 0xd0c2644023804e) (w 0x8c054800d11ea 0x1c30b802f003e 0x7e00d8493004e 0x19c1e0806308b9)) (q (w 0xd4296814b037a 0x1dc263812712fa 0x160c01780530f56 0x60c32a830d04b6) (w 0x141c1a18e4302f6 0xbc2c180390f96 0x9f410688368047 0x26cc0db8b8d00ce))) (q (q (w 0xec0de40358376 0x154c007814b0077 0x8c25f81110bce 0x1f2c283830d10da) (w 0xd40bd801b0072 0x96c02883431c86 0x1df400f80070b06 0x16a007c02f004e)) (q (w 0x125c524877901aa 0xf6421a8807127e 0x204330804112fa 0x21b42858083007e) (w 0x13c2c18039118a 0x1cc03e8c03145e 0x131c09080530f8a 0x1dc721830d0efa)))) (q (q (q (w 0xd0c00f800704b6 0x9c00d87ab1156 0x1644b04023805e 0x360c033869900c6) (w 0x8c0a58521037a 0xc3443680530f56 0xd0c72180350306 0x1c2c1825b00a2)) (q (w 0x6c007877d003e 0xbc01388ab118a 0x12fc088803a801f 0x21b4011800f0296) (w 0x96c2c183431c86 0x22ac462801f000e 0x172007c02f004e 0x232c01c800f0f2e))) (q (q (w 0x21b4017850b1156 0x1c00f8583004e 0x4c3718960801f 0x22cc3be869b05de) (w 0xbc285800306ea 0x7c2c1802710da 0xc1c22c4013800e 0x1a6c0288961195e)) (q (w 0xc4407080e9099e 0x1c47f886d0632 0x9c054877d003e 0x3c01780131172) (w 0xd61a18e428047 0x1440148caf08b1 0xd418883190046 0x23fc3be8343099e))))))) (q (q (q (q (q (q (w 0x3c00980a91172 0x7c013886d005e 0x124c00d400f800e 0x3ac45c400f801e) (w 0x6e04788da8027 0x7e4658005119d 0x8e002801111bd 0xbc0028489119d)) (q (w 0x9e007801b001e 0xa646584890035 0x36aa013c00f004e 0x1c30b80a1001a) (w 0xbc00980270046 0x122c026400d801e 0x7400d400d801a 0x19c72c83b48037))) (q (q (w 0x160c12d837b037a 0xfa01ac34101ce 0x14c1b3830d1362 0x1c006834104b6) (w 0x3400380350296 0x9c01188ff00ee 0x215c017800f0026 0x3c00d802708de)) (q (w 0x362458007805e 0x1e006804d000d 0x21d40178031008a 0x182003c017000e) (w 0x22fa006c77d01b6 0x2a007c8ad090a 0x4c464c837104f6 0x2e48e8c171706)))) (q (q (q (w 0x21c0a584ad05e1 0x1dc02a806d08b2 0xeec3f180238096 0xcc1bf800b004f) (w 0xdc2018c00711a2 0xd0c48e80690262 0x199c1cc8088806b 0x1e2c01f813f0cb6)) (q (w 0x1f426984e102ee 0x1c34517812712c2 0x12c1a184ad0012 0x1164003805500ee) (w 0x1f1c46a87e30046 0x1c1dd88d106fe 0x21b401880350013 0x1c43a88d511a2))) (q (q (w 0x3c00388d10af2 0x1fc1bf80268047 0xcc30b8e6b11a2 0x2e0c1504027800e) (w 0xdfc00482110b6e 0x234401b80490bde 0xd0c30b8e6b1c86 0x107c43a8027000e)) (q (w 0x236c011800f10da 0x122c004c8bf002e 0xd2a004c0090696 0x5c049400f8916) (w 0x9e00b88768047 0x22018c05702ed 0xd62448009803a 0x9c4a180071182))))) (q (q (q (q (w 0x120c4394027800e 0x6601a8018806f 0x2e455800b004d 0xd400580170d21) (w 0x2e00c8021199e 0x2e005803510c5 0x5c06740199286 0x24237848f0032)) (q (w 0x11bc23640198016 0x9c2bc80188073 0x1b7c00b84408033 0x8445c800b0012) (w 0xc401e400b8032 0x124c0044019800e 0xcca005c00b004f 0x312018c007018a))) (q (q (w 0xc201dc007090a 0xc6004803b0912 0x24018848910e5 0x32bc41f40318776) (w 0x17c42f783110632 0x16dc56f809713d2 0xd0c01a88c1118a 0xc435a8ccf0012)) (q (w 0xd600386df0016 0xc4418c8caf10e1 0x73401b85f10bde 0x27c458b89e905e6) (w 0x185c004841f1102 0x1c0188ccf0016 0x218a018c017006a 0x240188693090e)))) (q (q (q (w 0x1cb43a180428063 0xde4a18030806b 0x8e018846f0046 0x240088021115d) (w 0x109a008c0070062 0x145401a86470002 0x17c46c98697172e 0x246c18883190b4e)) (q (w 0x15cc4f481cd15be 0x75c34d80310b6e 0x441a180230016 0xc4406b802a8003) (w 0x17c426984d51c86 0x96c56f891b102e 0x241a180010b02 0x2c30b871b0062))) (q (q (w 0x1b7c34980230d6a 0x5c018886d0072 0x401b88808003 0x2342000c017004e) (w 0x1c4768005091e 0x2600388e90002 0x7a005c48f0035 0x23c24780118912)) (q (w 0x8600080290002 0x84001800b0025 0x2600080090ac2 0x2444088390041) (w 0x11c4674009802e 0x451540238002 0x1c00086d0804f 0x12011c023004e)))))) (q (q (q (q (w 0x2e00080230016 0x12ec04883fd0029 0x1c2c785ff0e22 0x236c48988f500f2) (w 0x11bc01280a90012 0x56000800b0042 0x34485803300fd 0x23a400a802108de)) (q (w 0x2400580251042 0x29b4004c0070002 0x3c004400b8002 0x24005849303fa) (w 0x1ac02f80188013 0x2e004810700e2 0x3600086930035 0x36006801d1b2d))) (q (q (w 0x40068a650025 0x42498012801b 0x2382006c00d091e 0x2d142bb856b005a) (w 0x6a007c0070012 0xc00840138002 0x448988ed0af6 0x1c017800d0012)) (q (w 0x53c16f40038026 0x14fc2f685eb1712 0x3c2db8503030a 0x16dc676800d0012) (w 0x462448012801f 0x2c04a824714d1 0x1c040d386b106b6 0x17fc009871118f2)))) (q (q (q (w 0x23d4069851d0006 0x220400f80e7153e 0x4c0018011000a 0x6000802f00ee) (w 0x242db857d1c7d 0x20418180e28013 0x300c090822500fa 0xc641888221024e)) (q (w 0x1dc00288ff061a 0x130c006400b805e 0x2c6018c68802b 0x10cc1ea8015061a) (w 0x12bc25884ad0012 0x227c00788f5140e 0x1dc00288ff11d2 0x34c003802f001a))) (q (w 0x34017800500c2 0x4c44080011216 0xbc0088003000a 0x4c0088857002e) (w 0x4dc2458001805e 0xc24980008007 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h36 h41 h44 h58 h59 h64 h76 h79 h108 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3989,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1073 85),(R u101 Z1937 101),Z2838⟩,⟨⟨Z291,Z4062,Z291,Z291⟩,Z1256,Z2222,(R u121 Z3028 121)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4157,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,(R u85 Z1482 85),Z2488,Z3261⟩,⟨Z943,(R u36 Z1727 36),Z2665,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4007,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u101 Z1988 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u1 Z411 1),Z4098,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1325,(R u101 Z2304 101),(R u57 Z3117 57)⟩,⟨(R Z720 u80 80),Z1533,Z2580,(R Z3316 u96 96)⟩,⟨Z980,(R u36 Z1773 36),(R Z2699 u100 100),Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4026,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),Z2052,Z2911⟩,⟨⟨(R u76 Z488 76),Z4125,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1368,Z2368,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u32 (R u15 Z1559 15) 32),(R (R Z2618 u59 59) u179 179),Z3420⟩,⟨Z1018,(R u36 Z1831 36),Z2769,(R Z3905 u8 8)⟩⟩,⟨⟨⟨Z139,Z4044,Z139,Z139⟩,Z1215,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨Z528,Z4141,Z528,Z528⟩,(R u76 Z1428 76),(R u15 Z2402 15),Z3227⟩,⟨Z920,(R u32 (R u16 Z1609 16) 32),Z2649,Z3545⟩,⟨Z1040,(R u101 Z1895 101),Z2802,(R Z3951 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3995,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),Z1957,Z2842⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4082,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u121 Z1274 121),(R u108 (R u76 Z2256 76) 108),(R u121 Z3038 121)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4161,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,(R u85 Z1493 85),Z2537,Z3292⟩,⟨Z954,Z1737,Z2675,Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4011,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),(R u101 Z1998 101),Z2887⟩,⟨⟨(R u65 Z441 65),Z4102,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1336,(R u101 Z2320 101),(R u121 Z3132 121)⟩,⟨(R u16 (R u15 Z725 15) 16),Z1545,Z2589,Z3321⟩,⟨Z985,Z1784,(R u37 (R u21 Z2719 21) 37),Z3824⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4030,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R u121 Z2096 121),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u76 Z496 76),Z4129,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1376,Z2372,Z3188⟩,⟨(R u85 (R u65 Z875 65) 85),(R u32 (R u15 Z1563 15) 32),Z2627,Z3493⟩,⟨Z1025,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2777,(R Z3910 u8 8)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4048,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,Z1224,(R u108 Z2154 108),(R u121 Z2945 121)⟩,⟨⟨Z532,Z4145,Z532,Z532⟩,Z1435,Z2416,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z924,(R u37 (R u1 Z1666 1) 37),(R u36 Z2653 36),Z3602⟩,⟨(R u21 Z1052 21),(R u101 (R Z1904 u69 69) 101),Z2811,(R Z3955 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3999 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),(R u37 Z1961 37),Z2852⟩,⟨⟨(R Z400 u80 80),(R Z4086 u48 48),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1293,(R u108 (R u76 Z2265 76) 108),Z3050⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4165,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u32 Z1504 32),Z2551,Z3298⟩,⟨Z962,(R Z1759 u100 100),Z2682,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),Z2011,Z2901⟩,⟨⟨Z455,Z4117,Z455,Z455⟩,Z1340,Z2346,(R u121 Z3144 121)⟩,⟨(R u16 (R u15 Z731 15) 16),(R Z1549 u96 96),Z2593,Z3327⟩,⟨Z992,Z1810,(R u101 (R u85 Z2745 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1189,(R u121 Z2109 121),(R u121 Z2933 121)⟩,⟨⟨(R u76 Z500 76),(R Z4133 u48 48),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1389,Z2380,Z3204⟩,⟨Z897,Z1571,Z2641,Z3505⟩,⟨Z1031,(R u37 Z1879 37),Z2792,(R Z3916 u8 8)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4054,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1232 u96 96),Z2188,(R u121 Z2977 121)⟩,⟨⟨(R u76 Z547 76),Z4149,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1447,(R Z2434 u79 79),Z3245⟩,⟨Z929,(R u101 (R u65 Z1698 65) 101),(R u36 Z2657 36),Z3645⟩,⟨(R u85 Z1060 85),(R u37 Z1908 37),Z2815,(R Z3959 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1106 85),(R u37 Z1972 37),Z2862⟩,⟨⟨(R Z404 u80 80),Z4092,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3105⟩,⟨Z707,(R u32 Z1515 32),(R (R Z2565 u58 58) u178 178),Z3307⟩,⟨Z970,Z1765,Z2691,Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4021,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z2045,Z2907⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4121,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2359,Z3168⟩,⟨Z830,(R u32 Z1554 32),Z2610,Z3412⟩,⟨(R (R Z1013 u28 28) u148 148),(R u36 Z1819 36),Z2765,(R Z3898 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1197 32),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z505,(R Z4137 u48 48),Z505,Z505⟩,Z1393,(R u15 Z2398 15),Z3208⟩,⟨Z903,Z1597,Z2645,Z3521⟩,⟨Z1036,(R u101 Z1890 101),Z2796,(R Z3944 u14 14)⟩⟩,⟨⟨⟨Z284,Z4058,Z284,Z284⟩,(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2981 121)⟩,⟨⟨(R Z564 u79 79),Z4153,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1470 u157 157),(R u108 Z2472 108),Z3257⟩,⟨Z934,(R u36 Z1723 36),(R u36 Z2661 36),Z3665⟩,⟨(R u85 Z1065 85),(R u101 Z1932 101),Z2829,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3990,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),Z2839⟩,⟨⟨Z293,Z4063,Z293,Z293⟩,(R u121 Z1265 121),(R u108 Z2250 108),(R u121 Z3029 121)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4158,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u85 Z1487 85),(R u57 Z2490 57),Z3262⟩,⟨Z944,(R u36 Z1728 36),(R u36 Z2666 36),Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u1 Z414 1),Z4099,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1328,(R u101 Z2307 101),(R u57 Z3118 57)⟩,⟨(R Z721 u80 80),Z1536,Z2583,Z3317⟩,⟨Z982,(R u36 Z1774 36),Z2700,Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4027,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),Z2053,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z489 76),Z4126,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1369,Z2369,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u32 Z1560 32),(R (R Z2619 u59 59) u179 179),Z3488⟩,⟨Z1019,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2770,(R Z3907 u8 8)⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,Z1218,(R u108 Z2144 108),(R u121 Z2942 121)⟩,⟨⟨(R u15 Z529 15),Z4142,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1429,Z2409,Z3231⟩,⟨Z921,(R u32 (R u16 Z1614 16) 32),(R u36 Z2650 36),Z3547⟩,⟨Z1041,(R u101 Z1896 101),Z2803,(R (R Z3952 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3996,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),Z1958,Z2849⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4083,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u121 Z1277 121),(R u108 (R u76 Z2259 76) 108),(R u121 Z3039 121)⟩,⟨⟨Z650,Z4162,Z650,Z650⟩,Z1496,Z2541,Z3293⟩,⟨Z956,Z1755,Z2677,Z3746⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4012,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),(R u101 Z1999 101),Z2888⟩,⟨⟨(R u65 Z443 65),Z4114,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1337,Z2325,(R u121 Z3137 121)⟩,⟨(R u16 (R u15 Z727 15) 16),Z1546,Z2590,Z3322⟩,⟨Z988,Z1785,(R u37 (R u21 Z2720 21) 37),Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R u121 Z2100 121),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z497 76),Z4130,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1379,Z2374,Z3193⟩,⟨Z883,(R u15 Z1565 15),Z2630,Z3495⟩,⟨Z1026,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2778,(R Z3911 u8 8)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4049,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1227,(R u108 Z2156 108),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z541 76),Z4146,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u76 Z1436 76),Z2420,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z925,(R u37 (R u1 Z1672 1) 37),Z2654,Z3613⟩,⟨(R u21 Z1053 21),Z1905,Z2812,(R Z3956 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4000 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z2855⟩,⟨⟨(R Z401 u80 80),Z4088,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1294,(R u108 (R u76 Z2268 76) 108),Z3052⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4166,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1507,Z2560,Z3301⟩,⟨Z967,(R Z1760 u100 100),Z2684,Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4016,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1143 21),(R u36 Z2017 36),Z2903⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,Z1341,(R (R Z2351 u14 14) u48 48),(R u121 Z3150 121)⟩,⟨(R u16 (R u15 Z733 15) 16),(R Z1550 u96 96),Z2594,Z3328⟩,⟨Z995,Z1811,(R u101 (R u85 Z2746 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1191 32),Z2112,(R u121 Z2934 121)⟩,⟨⟨(R u76 Z501 76),(R Z4134 u48 48),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1390,Z2382,Z3205⟩,⟨Z898,(R u15 Z1572 15),Z2642,Z3506⟩,⟨Z1032,(R u37 Z1885 37),Z2793,(R Z3941 u14 14)⟩⟩,⟨⟨⟨Z179,Z4055,Z179,Z179⟩,Z1235,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨⟨(R u76 Z548 76),Z4150,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u21 Z1449 21),(R u108 Z2462 108),Z3246⟩,⟨Z930,(R u101 (R u65 Z1703 65) 101),Z2658,Z3651⟩,⟨(R u85 Z1061 85),(R u37 Z1910 37),Z2823,(R Z3960 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1107 85),(R Z1983 u167 167),Z2863⟩,⟨⟨(R Z405 u80 80),Z4094,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2284 37),(R u57 Z3106 57)⟩,⟨Z716,Z1518,(R (R Z2567 u58 58) u178 178),(R Z3312 u96 96)⟩,⟨Z971,(R u36 Z1770 36),(R Z2694 u100 100),Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),Z2046,Z2908⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4122,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2361,Z3178⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 (R u15 Z1556 15) 32),Z2613,Z3415⟩,⟨(R (R Z1014 u28 28) u148 148),(R u36 Z1821 36),Z2766,(R Z3899 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4041 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1200 32),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨Z512,(R Z4138 u48 48),Z512,Z512⟩,Z1422,Z2399,Z3209⟩,⟨Z904,(R (R Z1600 u79 79) u96 96),Z2646,Z3522⟩,⟨Z1037,(R u101 Z1891 101),Z2797,(R Z3945 u14 14)⟩⟩,⟨⟨⟨Z285,Z4059,Z285,Z285⟩,(R u57 Z1248 57),(R u108 Z2201 108),(R u121 Z2982 121)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4154,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R u85 Z1475 85),(R u108 Z2473 108),Z3258⟩,⟨Z936,(R u36 Z1724 36),Z2662,Z3666⟩,⟨(R u85 Z1066 85),(R u101 Z1933 101),Z2830,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3991,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,(R u101 Z1939 101),Z2840⟩,⟨⟨(R Z296 u69 69),Z4064,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),(R u108 (R u76 Z2253 76) 108),(R u121 Z3036 121)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4159,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,(R u85 Z1488 85),Z2511,Z3263⟩,⟨Z945,Z1729,(R u36 Z2667 36),Z3694⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4009,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,(R u101 Z1996 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),Z4100,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1331,(R u101 Z2311 101),(R u57 Z3124 57)⟩,⟨Z722,Z1543,Z2586,Z3318⟩,⟨Z983,(R u36 Z1775 36),(R u37 (R u21 Z2710 21) 37),Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4028,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),Z2057,(R u57 Z2925 57)⟩,⟨⟨Z491,Z4127,Z491,Z491⟩,Z1372,Z2370,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u32 (R u15 Z1561 15) 32),Z2625,Z3489⟩,⟨Z1020,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2771,(R Z3908 u8 8)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4046,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1220,(R u108 Z2147 108),(R u121 Z2943 121)⟩,⟨⟨(R u15 Z530 15),Z4143,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u76 Z1430 76),Z2411,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z922,(R u32 (R u16 Z1620 16) 32),Z2651,Z3551⟩,⟨(R u21 Z1044 21),(R u101 Z1898 101),Z2804,(R Z3953 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1081 21),(R u37 Z1959 37),Z2850⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4084,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 Z1280 121),(R u108 Z2261 108),(R u121 Z3040 121)⟩,⟨⟨Z651,Z4163,Z651,Z651⟩,Z1500,Z2547,Z3295⟩,⟨Z957,Z1757,Z2678,Z3747⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4013,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1140 21),(R u101 Z2000 101),Z2889⟩,⟨⟨(R u65 Z447 65),(R Z4115 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1338,Z2329,(R u121 Z3138 121)⟩,⟨(R u16 (R u15 Z728 15) 16),(R Z1547 u96 96),Z2591,Z3323⟩,⟨Z989,Z1791,(R u101 (R u85 Z2736 85) 101),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,(R u121 Z2102 121),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z498 76),Z4131,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1384,Z2375,Z3195⟩,⟨Z894,Z1566,Z2636,Z3500⟩,⟨Z1027,(R u37 Z1873 37),Z2790,(R Z3913 u8 8)⟩⟩,⟨⟨⟨Z173,Z4051,Z173,Z173⟩,(R Z1229 u96 96),Z2168,(R u121 Z2974 121)⟩,⟨⟨(R u76 Z542 76),Z4147,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u76 Z1440 76),Z2425,Z3239⟩,⟨Z926,(R u37 (R u1 Z1678 1) 37),(R u36 Z2655 36),Z3632⟩,⟨(R u21 Z1057 21),(R u37 Z1906 37),Z2813,(R Z3957 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4001,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),(R u37 Z1970 37),Z2856⟩,⟨⟨Z402,Z4090,Z402,Z402⟩,Z1296,(R u108 (R Z2270 u100 100) 108),(R u108 Z3090 108)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4167,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u32 Z1511 32),(R (R Z2562 u58 58) u178 178),Z3302⟩,⟨Z968,(R Z1761 u100 100),Z2686,Z3769⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),(R u36 Z2023 36),Z2904⟩,⟨⟨Z469,Z4119,Z469,Z469⟩,Z1355,(R (R Z2353 u14 14) u48 48),Z3158⟩,⟨(R u16 (R u15 Z734 15) 16),(R Z1552 u96 96),Z2600,Z3351⟩,⟨Z1001,(R Z1813 u100 100),Z2753,Z3870⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4037,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1193 32),Z2117,(R u121 Z2935 121)⟩,⟨⟨Z502,(R Z4135 u48 48),Z502,Z502⟩,Z1391,Z2394,Z3206⟩,⟨Z899,(R u15 Z1573 15),Z2643,Z3517⟩,⟨Z1033,(R u37 (R Z1888 u5 5) 37),Z2794,(R Z3942 u14 14)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4056 u48 48),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u57 Z1239 57),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u121 Z2979 121)⟩,⟨⟨Z554,Z4151,Z554,Z554⟩,(R u21 Z1452 21),(R u108 Z2466 108),Z3247⟩,⟨Z931,(R u101 (R u65 Z1704 65) 101),(R u36 Z2659 36),Z3661⟩,⟨(R u85 Z1062 85),(R u37 Z1911 37),Z2824,Z3981⟩⟩⟩,⟨⟨⟨⟨Z35,Z4005,Z35,Z35⟩,(R u85 Z1108 85),(R u101 Z1985 101),Z2872⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2290 37),(R u57 Z3111 57)⟩,⟨(R Z718 u80 80),(R Z1525 u14 14),Z2571,(R Z3314 u96 96)⟩,⟨Z972,(R u36 Z1771 36),(R Z2697 u100 100),Z3813⟩⟩,⟨⟨⟨Z87,Z4024,Z87,Z87⟩,(R u85 Z1158 85),Z2047,Z2909⟩,⟨⟨(R Z483 u12 12),Z4123,(R Z483 u12 12),(R Z483 u12 12)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2365,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u32 Z1557 32),(R (R Z2615 u59 59) u179 179),Z3417⟩,⟨(R (R Z1015 u28 28) u148 148),(R u36 Z1822 36),Z2767,(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1205 u8 8),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨⟨(R u15 Z524 15),(R Z4139 u48 48),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u76 Z1423 76),(R u15 Z2400 15),Z3210⟩,⟨Z906,(R (R Z1603 u79 79) u96 96),Z2647,Z3524⟩,⟨Z1038,(R u101 Z1892 101),Z2798,(R Z3948 u14 14)⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,(R u57 Z1251 57),(R u108 Z2205 108),(R u121 Z3026 121)⟩,⟨⟨(R u76 Z599 76),Z4155,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u85 Z1478 85),(R u108 Z2478 108),Z3259⟩,⟨Z941,(R u36 Z1725 36),(R u36 Z2663 36),Z3668⟩,⟨(R u85 Z1068 85),(R u101 Z1934 101),Z2832,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1077 21),(R u101 Z1941 101),Z2841⟩,⟨⟨Z333,Z4081,Z333,Z333⟩,(R u121 Z1271 121),(R u108 Z2255 108),(R u121 Z3037 121)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4160,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,(R u85 Z1490 85),(R u121 Z2516 121),Z3291⟩,⟨Z946,Z1732,Z2674,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u65 Z434 65),Z4101,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1335,(R u101 Z2317 101),Z3129⟩,⟨(R Z723 u80 80),Z1544,Z2588,Z3319⟩,⟨Z984,Z1782,(R u37 (R u21 Z2716 21) 37),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4029,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),(R Z2058 u100 100),(R u57 Z2927 57)⟩,⟨⟨Z495,Z4128,Z495,Z495⟩,Z1375,Z2371,Z3186⟩,⟨(R u85 (R u65 Z873 65) 85),(R u32 Z1562 32),Z2626,Z3491⟩,⟨Z1022,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2776,(R (R Z3909 u8 8) u48 48)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4047,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1221,Z2152,(R u121 Z2944 121)⟩,⟨⟨(R u15 Z531 15),Z4144,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u76 Z1434 76),Z2414,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z923,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2652,Z3560⟩,⟨(R u21 Z1046 21),(R u101 Z1901 101),Z2806,(R Z3954 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),(R u37 Z1960 37),Z2851⟩,⟨⟨Z383,(R Z4085 u48 48),Z383,Z383⟩,Z1288,(R u108 (R u76 Z2262 76) 108),(R u121 Z3041 121)⟩,⟨⟨Z654,Z4164,Z654,Z654⟩,(R u32 Z1501 32),Z2548,Z3296⟩,⟨Z959,Z1758,Z2680,Z3749⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1141 21),Z2009,Z2894⟩,⟨⟨(R u65 Z450 65),Z4116,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1339,Z2335,(R u121 Z3143 121)⟩,⟨(R u16 (R u15 Z730 15) 16),(R Z1548 u96 96),Z2592,Z3325⟩,⟨Z990,Z1808,(R u101 (R u85 Z2742 85) 101),Z3865⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4033,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1187 32),(R u121 Z2106 121),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z499 76),Z4132,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1388,Z2376,Z3199⟩,⟨Z896,(R u15 Z1569 15),Z2639,Z3501⟩,⟨Z1028,(R u37 Z1876 37),Z2791,(R Z3915 u8 8)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4052,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1230 u96 96),Z2170,(R u121 Z2976 121)⟩,⟨⟨(R u76 Z546 76),Z4148,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1442 u96 96),(R Z2430 u79 79),Z3241⟩,⟨Z927,(R u101 (R u65 Z1692 65) 101),Z2656,Z3641⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),Z2814,(R Z3958 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1105 85),(R u37 Z1971 37),Z2859⟩,⟨⟨(R Z403 u80 80),Z4091,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1305,Z2276,Z3100⟩,⟨Z705,(R u32 Z1513 32),(R (R Z2563 u58 58) u178 178),Z3304⟩,⟨Z969,(R Z1762 u100 100),Z2688,Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4018,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1154 u151 151),(R (R Z2035 u8 8) u48 48),Z2906⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,Z1358,Z2358,Z3166⟩,⟨(R u15 Z736 15),Z1553,Z2606,Z3352⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1815 u100 100),Z2764,Z3872⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1195,Z2135,(R u121 Z2936 121)⟩,⟨⟨Z504,(R Z4136 u48 48),Z504,Z504⟩,Z1392,(R u15 Z2395 15),Z3207⟩,⟨Z901,Z1592,Z2644,Z3519⟩,⟨Z1034,(R u101 Z1889 101),Z2795,(R Z3943 u14 14)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4057,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 Z1242 57),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨⟨Z558,Z4152,Z558,Z558⟩,(R u21 Z1456 21),(R u108 Z2467 108),Z3252⟩,⟨Z932,Z1712,Z2660,Z3663⟩,⟨(R u85 Z1064 85),(R u37 Z1913 37),Z2827,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),(R u101 Z1987 101),Z2875⟩,⟨⟨(R u1 Z408 1),Z4097,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2299 u41 41) u173 173),(R u57 Z3112 57)⟩,⟨(R Z719 u80 80),Z1532,Z2579,(R Z3315 u96 96)⟩,⟨Z979,(R u36 Z1772 36),(R Z2698 u100 100),Z3816⟩⟩,⟨⟨⟨Z88,(R Z4025 u48 48),Z88,Z88⟩,(R u85 Z1159 85),Z2051,Z2910⟩,⟨⟨(R u76 Z486 76),(R Z4124 u48 48),(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2367,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u32 Z1558 32),(R (R Z2616 u59 59) u179 179),Z3418⟩,⟨Z1016,(R u36 Z1825 36),Z2768,(R Z3902 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,(R (R (R Z2142 u41 41) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨(R u15 Z525 15),(R Z4140 u48 48),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1424,(R u15 Z2401 15),Z3211⟩,⟨Z908,(R u32 Z1608 32),Z2648,Z3525⟩,⟨Z1039,(R u101 Z1894 101),Z2799,(R Z3950 u14 14)⟩⟩,⟨⟨⟨Z288,Z4061,Z288,Z288⟩,(R u57 Z1254 57),Z2214,(R u121 Z3027 121)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4156,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R u85 Z1481 85),(R Z2485 u80 80),Z3260⟩,⟨Z942,(R u36 Z1726 36),(R u36 Z2664 36),Z3670⟩,⟨(R u85 Z1069 85),(R u101 Z1936 101),Z2837,Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
