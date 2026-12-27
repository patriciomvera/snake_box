import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2693017 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12148056213) (lf 1876069) (lf 3424599)) (node (lf 936845489248239752) (lf 125908377182341) (lf 139104127590573) (lf 12080873524)) (node (lf 990895282651824268) (lf 16040730831) (lf 16712130791) (lf 126455112319016)) (node (lf 1532067) (lf 123709622509781) (lf 3408153) (lf 131955757547606))) (node (node (lf 78582687194285503361908741) (lf 12819341499) (lf 1108016365720846534) (lf 3244397)) (node (lf 3556941829) (lf 963883583311200390) (lf 1080995317913600174) (lf 12080889908)) (node (lf 811043) (lf 132505178579089) (lf 16980599003) (lf 131953475846196)) (node (lf 1433647) (lf 14698569883) (lf 3211569) (lf 15435915366))) (node (node (lf 11208302727) (lf 68723570810925) (lf 8121098341) (lf 3187075)) (node (lf 188423) (lf 1794253) (lf 1153054011731607728) (lf 12080930868)) (node (lf 125905424130181) (lf 1744981) (lf 139104127525053) (lf 1925187)) (node (lf 7583703085) (lf 123709890928797) (lf 3350935) (lf 7583703085))) (node (node (lf 147339658756109) (lf 680003) (lf 1958123) (lf 11275468840)) (node (lf 120407060603027) (lf 15906513101) (lf 2056403) (lf 1335403)) (node (lf 783718705347707014) (lf 1761367) (lf 141304157569248) (lf 16643981384)) (node (lf 483379) (lf 123710025097375) (lf 3195211) (lf 483379)))) (node (node (node (lf 1597573) (lf 20804157478) (lf 1099008066820260036) (lf 3178845)) (node (lf 10134659219) (lf 1630279) (lf 9298226494919463764140) (lf 14228357204)) (node (lf 122606218076303) (lf 16040845519) (lf 3080313) (lf 136350717116456)) (node (lf 7315267629) (lf 123159866687700) (lf 3195163) (lf 15436873830))) (node (node (lf 13221568645) (lf 12819325107) (lf 1108016365720617126) (lf 3342703)) (node (lf 99516339626131) (lf 40136939708425) (lf 62129856946225) (lf 14228373588)) (node (lf 1859747) (lf 1728595) (lf 2072701) (lf 1597512)) (node (lf 11879702695) (lf 68725718605909) (lf 3391797) (lf 138553901154406))) (node (node (lf 13355901063) (lf 103915996946589) (lf 8120999977) (lf 3416479)) (node (lf 5838659591) (lf 1925327) (lf 811059) (lf 589859)) (node (lf 8412490009117514285188) (lf 1531270608053633044) (lf 9445872513899808129212) (lf 16643981379)) (node (lf 132503030849705) (lf 139103053717709) (lf 3522881) (lf 132503030849705))) (node (node (lf 918828892453707908) (lf 1728707) (lf 68727060930661) (lf 14228258900)) (node (lf 981886983952621714) (lf 13758931085) (lf 1728691) (lf 16643981347)) (node (lf 11879653543) (lf 1540278906820018198) (lf 3252619) (lf 125358553464916)) (node (lf 12550824083) (lf 141302345490649) (lf 3342667) (lf 12550824083)))) (node (node (node (lf 1335443) (lf 16711590057) (lf 9003074083391570215076) (lf 3318163)) (node (lf 14161207443) (lf 47833655336967) (lf 7584210991) (lf 15436316774)) (node (lf 999886538786652302) (lf 1712209) (lf 17249018073) (lf 12080185396)) (node (lf 11879686309) (lf 6376087635) (lf 3211559) (lf 16644833400))) (node (node (lf 13221666949) (lf 16845856923) (lf 6913040457) (lf 3506547)) (node (lf 117108525670533) (lf 630851) (lf 132507192107217) (lf 15436333158)) (node (lf 55528894275589) (lf 5839151123) (lf 1711436586065690684) (lf 14362894422)) (node (lf 12819226791) (lf 123709890978005) (lf 3359031) (lf 16644923512))) (node (node (lf 4899020807) (lf 851282596235411612) (lf 7583899689) (lf 3359103)) (node (lf 117657878806662) (lf 1679437) (lf 2056437) (lf 14362001443)) (node (lf 6912548903) (lf 121510599237829) (lf 25636585582) (lf 14227767368)) (node (lf 132503030833297) (lf 1826911) (lf 3260741) (lf 132503030833297))) (node (node (lf 113811198713999) (lf 55531042054213) (lf 68726792429613) (lf 15436218470)) (node (lf 103914386137229) (lf 8707854109071898083468) (lf 16712114389) (lf 98967321215016)) (node (lf 385069) (lf 119311441649815) (lf 3416479) (lf 131955623329876)) (node (lf 1387141674136125460) (lf 1013431976714764496) (lf 3260753) (lf 1387141674136125460)))) (node (node (node (lf 4630585349) (lf 2031784) (lf 7449927719) (lf 3424615)) (node (lf 1220629) (lf 127008023109831) (lf 132507192058063) (lf 16644276344)) (node (lf 8191210140077751713934) (lf 123709085573265) (lf 8389615707) (lf 125356405981236)) (node (lf 11611185293) (lf 14832853147) (lf 3244331) (lf 15772450916))) (node (node (lf 4764803079) (lf 8389107771) (lf 7584145449) (lf 3408249)) (node (lf 954862087049461892) (lf 745539) (lf 1153054011731837136) (lf 16912728188)) (node (lf 99517413531813) (lf 14698602707) (lf 141304224768237) (lf 15302418532)) (node (lf 16040452239) (lf 121510733455517) (lf 3522871) (lf 138554572243056))) (node (node (lf 92918464454791) (lf 21475328048) (lf 909419) (lf 3473791)) (node (lf 155037179535378) (lf 7315628109) (lf 2023651) (lf 15301640227)) (node (lf 96218610196615) (lf 9003002018649834406036) (lf 141304224751841) (lf 15435874376)) (node (lf 1466419) (lf 123710025195735) (lf 3375433) (lf 1466419))) (node (node (lf 936828446616682632) (lf 97926681079912863791333380) (lf 132507057823917) (lf 16912613500)) (node (lf 990878240020267148) (lf 7449862223) (lf 16980549813) (lf 116559507521576)) (node (lf 1925293) (lf 9076798002144061571222) (lf 3547567) (lf 125358687682646)) (node (lf 12148170901) (lf 1153045214430691536) (lf 3490133) (lf 12148170901))))) (node (node (node (node (lf 1106053) (lf 103915996881045) (lf 6778560549) (lf 3473751)) (node (lf 1543675923) (lf 954875284410613892) (lf 130307497500845) (lf 1278019)) (node (lf 87421577519247) (lf 14966972615) (lf 16712130775) (lf 11275165736)) (node (lf 1925307) (lf 136903762043093) (lf 3490073) (lf 136353804124246))) (node (node (lf 9463472261) (lf 12685107379) (lf 1108016365720846502) (lf 3309933)) (node (lf 5704425477) (lf 1035941177349128326) (lf 1076488969238724782) (lf 1294403)) (node (lf 1351843) (lf 132506252353681) (lf 16980598971) (lf 136351522422836)) (node (lf 3288719399) (lf 16846119067) (lf 3244337) (lf 15772467302))) (node (node (lf 13355786375) (lf 103916399665309) (lf 7584129097) (lf 3219847)) (node (lf 5838659591) (lf 1925325) (lf 1153054011597390000) (lf 548899)) (node (lf 125906229502117) (lf 51132995624981) (lf 9445872513900345131228) (lf 1597547)) (node (lf 7583703081) (lf 139103322218701) (lf 3375425) (lf 7583703081))) (node (node (lf 86321394720901) (lf 811075) (lf 1925347) (lf 12080775220)) (node (lf 120409073885339) (lf 14027432077) (lf 2056371) (lf 1925283)) (node (lf 1384489) (lf 52232641372183) (lf 3162371) (lf 16912449608)) (node (lf 417811) (lf 122610245099679) (lf 3244363) (lf 417811)))) (node (node (node (lf 1204359) (lf 20804157462) (lf 1099008066820260004) (lf 3277149)) (node (lf 10403094675) (lf 47834058006599) (lf 1957999) (lf 14362574934)) (node (lf 105014031999119) (lf 14966972559) (lf 17249018103) (lf 138549740404776)) (node (lf 4094009381) (lf 136354006221012) (lf 3178789) (lf 1835115))) (node (node (lf 11074117765) (lf 12819325083) (lf 9076870067985174806694) (lf 3482023)) (node (lf 117108525670547) (lf 4899528713) (lf 7584210993) (lf 14362591318)) (node (lf 1351717) (lf 5839167571) (lf 68727732019293) (lf 14227767363)) (node (lf 12819243183) (lf 68725718556749) (lf 3424565) (lf 16107044971))) (node (node (lf 13356032135) (lf 139100905971885) (lf 6778593321) (lf 3441021)) (node (lf 118208171532435) (lf 1794243) (lf 679987) (lf 1335368)) (node (lf 1368103) (lf 1531274456545656852) (lf 9335178535360133824700) (lf 16644595832)) (node (lf 132503030849681) (lf 121510330736797) (lf 3547567) (lf 132503030849681))) (node (node (lf 87420906365063) (lf 1859779) (lf 68727060930637) (lf 14362476630)) (node (lf 86322065875085) (lf 15906611405) (lf 9224480056518695862450) (lf 16644333688)) (node (lf 11879653541) (lf 1540282755446259734) (lf 3293443) (lf 126458065109076)) (node (lf 837768498751226002) (lf 123709890961617) (lf 3440973) (lf 837768498751226002)))) (node (node (node (lf 1597587) (lf 1474728) (lf 1099008066820014244) (lf 3514795)) (node (lf 12013756563) (lf 56630687948871) (lf 7449927759) (lf 1278059)) (node (lf 999903581552459926) (lf 62127843434569) (lf 1153058410315284696) (lf 116560312827956)) (node (lf 12685025453) (lf 6376087579) (lf 3309863) (lf 16913268860))) (node (node (lf 13221798021) (lf 9224227824150620029082) (lf 6913040425) (lf 3539315)) (node (lf 117110136348821) (lf 745549) (lf 141303419347153) (lf 1925278)) (node (lf 88253503491431971867082756) (lf 14430150867) (lf 1711436586065559612) (lf 1835075)) (node (lf 11745419407) (lf 139103322218715) (lf 3408183) (lf 16912449643))) (node (node (lf 2751537157) (lf 1135011022429913260) (lf 8120770601) (lf 3383707)) (node (lf 188437) (lf 6241787981) (lf 2007267) (lf 14362632278)) (node (lf 6912598055) (lf 119311307415701) (lf 25636585566) (lf 14362001480)) (node (lf 132503030800529) (lf 6376087639) (lf 3293509) (lf 132503030800529))) (node (node (lf 114908697043081) (lf 46734143692805) (lf 110016382146554406048989228) (lf 1925264)) (node (lf 121506572181645) (lf 1695823) (lf 16712114357) (lf 11274838056)) (node (lf 483375) (lf 118211661586583) (lf 3449251) (lf 136353669906516)) (node (lf 1387137825643986964) (lf 1153045214564942040) (lf 3375445) (lf 1387137825643986964)))) (node (node (node (lf 2483200005) (lf 16644473000) (lf 6912794663) (lf 3228009)) (node (lf 3556941843) (lf 118211393151111) (lf 132507192058031) (lf 16912711804)) (node (lf 303139) (lf 132505178595473) (lf 8389615675) (lf 126455917625396)) (node (lf 15906218149) (lf 14967070931) (lf 3309867) (lf 131956697071716))) (node (node (lf 1543626759) (lf 4094074925) (lf 8121016393) (lf 3424633)) (node (lf 1237015) (lf 12175328519692063703106) (lf 1153054011731837104) (lf 11274616867)) (node (lf 125905692598437) (lf 14430134419) (lf 139105067180253) (lf 15435874371)) (node (lf 1450033) (lf 139103053766813) (lf 3359035) (lf 138555109113976))) (node (node (lf 92918464454789) (lf 1597507) (lf 876643) (lf 3506559)) (node (lf 87421711769747) (lf 100344827939109294114897932) (lf 2023635) (lf 15302156388)) (node (lf 127005338443943) (lf 9002984002601856041108) (lf 141304224686305) (lf 876616)) (node (lf 434227) (lf 123710025195679) (lf 3408201) (lf 434227))) (node (node (lf 7674638247921714299016) (lf 125908377247941) (lf 139104396091597) (lf 1294492)) (node (lf 990895282651873428) (lf 100949364644900102929432590) (lf 16443547861) (lf 117659019165736)) (node (lf 1433763) (lf 9076770979996205891734) (lf 3383707) (lf 126458199326806)) (node (lf 103915996995749) (lf 6913040483) (lf 3539285) (lf 103915996995749))))) (node (node (node (node (lf 1204357) (lf 9002857884217955877012) (lf 13134568224772871192612) (lf 3490135)) (node (lf 1812127763) (lf 1026932878448541828) (lf 8855504637150434525356) (lf 1597596)) (node (lf 105014032031895) (lf 16040714439) (lf 16577781975) (lf 15771959336)) (node (lf 1053944579064430754) (lf 136904298930391) (lf 3522841) (lf 138552827412566))) (node (node (lf 10000343173) (lf 12685107355) (lf 1071983720075411622) (lf 3211631)) (node (lf 5704687637) (lf 1035945575395639430) (lf 1974385) (lf 1597598)) (node (lf 1368227) (lf 1080987069898670284) (lf 16846119099) (lf 138550545711156)) (node (lf 7449485359) (lf 9224371956933029675162) (lf 3326257) (lf 131956831289446))) (node (node (lf 13355835527) (lf 139100906021045) (lf 7584129065) (lf 3375485)) (node (lf 712727) (lf 1695939) (lf 1007699) (lf 1335363)) (node (lf 125906229436549) (lf 1531274456545771588) (lf 9445872513900345131196) (lf 16107044931)) (node (lf 11216124826914795126824) (lf 123709890863261) (lf 3408193) (lf 11216124826914795126824))) (node (node (lf 95118293082253) (lf 1614019) (lf 2056427) (lf 1179715)) (node (lf 981871590655615122) (lf 14832738501) (lf 1859795) (lf 16107044899)) (node (lf 26940786663461) (lf 1540282755446358086) (lf 3187075) (lf 117661971955796)) (node (lf 12550840499) (lf 122609976598687) (lf 3260747) (lf 12550840499)))) (node (node (node (lf 1335431) (lf 170427658059798) (lf 1062975421309026468) (lf 3211615)) (node (lf 12013707411) (lf 56630151028807) (lf 7584211047) (lf 1835164)) (node (lf 122606218043535) (lf 16040714383) (lf 16712130777) (lf 12080144436)) (node (lf 7315234853) (lf 1794139) (lf 3227941) (lf 1925344))) (node (node (lf 13221601413) (lf 16845889723) (lf 7584145509) (lf 3359091)) (node (lf 117110136283283) (lf 4899512329) (lf 7584194609) (lf 1835166)) (node (lf 55528894308389) (lf 6107603027) (lf 68726792364093) (lf 14228676692)) (node (lf 11879702671) (lf 1567303803656110156) (lf 3506485) (lf 16108052592))) (node (node (lf 7305658333200028598407) (lf 139100905971869) (lf 8121098313) (lf 3506557)) (node (lf 118208171532423) (lf 1925339) (lf 1666398938913718322) (lf 14227767331)) (node (lf 3154452519) (lf 121510330785989) (lf 9445872510601273245884) (lf 16912449603)) (node (lf 97318390276241) (lf 139103053717661) (lf 3178821) (lf 97318390276241))) (node (node (lf 96217938927759) (lf 1613893) (lf 68727060930605) (lf 1835152)) (node (lf 103914386186381) (lf 14832738445) (lf 16980582645) (lf 16912449571)) (node (lf 11342749833) (lf 12617996332616565440534) (lf 3326211) (lf 14227955796)) (node (lf 1482805) (lf 141302345474257) (lf 3457359) (lf 1482805)))) (node (node (node (lf 873787397950718084) (lf 16644473000) (lf 1892455) (lf 3309923)) (node (lf 14161240211) (lf 56630687883271) (lf 7449927727) (lf 1925276)) (node (lf 999903581552459918) (lf 1513271052884099148) (lf 2056315) (lf 117659824472116)) (node (lf 15906250925) (lf 14967087323) (lf 3162411) (lf 126459138850916))) (node (node (lf 1105927) (lf 1548349) (lf 8121098343) (lf 3252619)) (node (lf 117110136283269) (lf 647235) (lf 141303419347121) (lf 16107421808)) (node (lf 88255274414894044227608610) (lf 14698586323) (lf 14020088513050138345532) (lf 1835203)) (node (lf 16040452263) (lf 123709890977949) (lf 3424567) (lf 16913358972))) (node (node (lf 4899020805) (lf 12819316910) (lf 13282196226605658472488) (lf 3408255)) (node (lf 172041) (lf 6241755205) (lf 2007251) (lf 1835043)) (node (lf 6912532487) (lf 9003002018649834406084) (lf 25636487262) (lf 1835080)) (node (lf 797232803100295312) (lf 6376054863) (lf 3227975) (lf 797232803100295312))) (node (node (lf 114910844559501) (lf 55531042086981) (lf 139104396091621) (lf 16107307120)) (node (lf 121508719730829) (lf 6375989319) (lf 16980549861) (lf 13087604776)) (node (lf 10994736881380318609442) (lf 9076798002144061571270) (lf 3490053) (lf 138552693194836)) (node (lf 1387141674136010772) (lf 1153045214564942032) (lf 3391829) (lf 1387141674136010772)))) (node (node (node (lf 4630683653) (lf 1531963) (lf 61029808136231) (lf 3309929)) (node (lf 5704425491) (lf 127007486173319) (lf 132507191861423) (lf 1335454)) (node (lf 319523) (lf 132506252353741) (lf 1007707) (lf 12080472116)) (node (lf 15906349229) (lf 16846151899) (lf 3326251) (lf 136354743648356))) (node (node (lf 4765048839) (lf 8389107765) (lf 8121016361) (lf 3449251)) (node (lf 188435) (lf 1695949) (lf 1085498367919390896) (lf 11275624488)) (node (lf 99517145063557) (lf 14698569875) (lf 139105067180221) (lf 15436636262)) (node (lf 3288719401) (lf 123709890928845) (lf 3391803) (lf 3288719401))) (node (node (lf 92368171745412) (lf 565315) (lf 1007723) (lf 3539327)) (node (lf 102815008792731) (lf 14027432133) (lf 2023603) (lf 15435874339)) (node (lf 127004935774343) (lf 9003002017000365523092) (lf 141303956250849) (lf 1925192)) (node (lf 3959857203) (lf 123710025162959) (lf 3457353) (lf 3959857203))) (node (node (lf 936845489248256140) (lf 117111747289221) (lf 139104396091565) (lf 1335452)) (node (lf 990895282651873420) (lf 14027448519) (lf 16443547829) (lf 15033761832)) (node (lf 1532079) (lf 9076798002144061472918) (lf 3293453) (lf 14362173526)) (node (lf 12685058213) (lf 106993846205060452603936802) (lf 3359063) (lf 12685058213))))) (node (node (node (node (lf 1335429) (lf 3422871575) (lf 130307497435301) (lf 3539287)) (node (lf 3422740499) (lf 1026937276495052932) (lf 9298240007368015970476) (lf 1278024)) (node (lf 105014032031887) (lf 13893165199) (lf 2039929) (lf 131952670539816)) (node (lf 3288703013) (lf 136904298930389) (lf 3162395) (lf 15302656100))) (node (node (lf 11074084997) (lf 16845873339) (lf 1108012517094375590) (lf 3285391)) (node (lf 46732801122309) (lf 4899528773) (lf 7584211053) (lf 1294408)) (node (lf 1466531) (lf 1080978823360118928) (lf 1135045110511911098) (lf 589891)) (node (lf 7449468967) (lf 1810525) (lf 3375413) (lf 136354877866086))) (node (node (lf 11208417415) (lf 139100906021021) (lf 8121000009) (lf 3391869)) (node (lf 5838659603) (lf 1794255) (lf 1007667) (lf 1597603)) (node (lf 6641602578041397330052) (lf 1531274456545771540) (lf 9445872513900345000124) (lf 16107724912)) (node (lf 97318524493969) (lf 139103322218653) (lf 3506497) (lf 97318524493969))) (node (node (lf 112710479126669) (lf 1630403) (lf 1941613) (lf 1179720)) (node (lf 981886983818403986) (lf 15906480325) (lf 1859763) (lf 16107462768)) (node (lf 11342766245) (lf 1540282755446358038) (lf 3227907) (lf 15034122324)) (node (lf 12148170899) (lf 123710025179345) (lf 3293515) (lf 12148170899)))) (node (node (node (lf 1597575) (lf 20804059158) (lf 1099004218327990436) (lf 3293535)) (node (lf 12013723795) (lf 56630687899719) (lf 7584211023) (lf 15302099044)) (node (lf 855771350710796430) (lf 8781650092566125265038) (lf 17249018101) (lf 13087703092)) (node (lf 7315365933) (lf 6376104027) (lf 3309861) (lf 16107962480))) (node (node (lf 11074183301) (lf 12550824091) (lf 8121016421) (lf 3391859)) (node (lf 99516339626117) (lf 12101424440460528091144) (lf 141303419363565) (lf 15302115428)) (node (lf 55528894341157) (lf 5704933395) (lf 1711436586065690716) (lf 14362001475)) (node (lf 16040468655) (lf 1567320846287716428) (lf 3522869) (lf 16643981419))) (node (node (lf 1122313) (lf 139100905906333) (lf 8121098281) (lf 3539325)) (node (lf 86871553228934) (lf 1053962173398220994) (lf 2023669) (lf 14228414548)) (node (lf 2751782919) (lf 117112149942421) (lf 210014909087838) (lf 16913031292)) (node (lf 132503030833321) (lf 139103053652125) (lf 3227973) (lf 132503030833321))) (node (node (lf 113810124972175) (lf 46734412161093) (lf 68726792429645) (lf 15302000740)) (node (lf 121508719730843) (lf 15906480269) (lf 16712114405) (lf 16912769148)) (node (lf 792726454291169416) (lf 122610110881991) (lf 3350935) (lf 15772319828)) (node (lf 1387141674136125476) (lf 9445746397716005191888) (lf 3178833) (lf 1387141674136125476)))) (node (node (node (lf 1089541) (lf 2031796) (lf 7449927751) (lf 3391845)) (node (lf 7748434236364146507923) (lf 98531217785703672605851654) (lf 110620845065368920025317422) (lf 16107405424)) (node (lf 999903581552427150) (lf 132506252353743) (lf 1024123) (lf 15033860148)) (node (lf 12684992677) (lf 16846135515) (lf 3195179) (lf 15301697636))) (node (node (lf 2617319431) (lf 4094124085) (lf 7584145481) (lf 3375481)) (node (lf 810733704834072708) (lf 745551) (lf 141303419117745) (lf 16644292728)) (node (lf 88255274378863047984037892) (lf 14295916691) (lf 1711436585126035516) (lf 15301640259)) (node (lf 16040583343) (lf 139103053766869) (lf 3506487) (lf 136355548954736))) (node (node (lf 4899282953) (lf 499761) (lf 893035) (lf 3441023)) (node (lf 153933104447496) (lf 7315497029) (lf 2056439) (lf 1835171)) (node (lf 88859811084653856798556166) (lf 8117540287063797563540) (lf 141304224751857) (lf 15301640264)) (node (lf 1080961229026328744) (lf 1576312102422495310) (lf 3342663) (lf 1080961229026328744))) (node (node (lf 792713258540826760) (lf 55531042021381) (lf 132507057823949) (lf 16644178040)) (node (lf 846763051944411276) (lf 7449731143) (lf 16980549845) (lf 11274879016)) (node (lf 1433773) (lf 8191327264458147414166) (lf 3514795) (lf 15034138710)) (node (lf 12148170917) (lf 1153045214564909264) (lf 3424597) (lf 12148170917)))) (node (node (node (lf 4630814725) (lf 11585104750433446281242) (lf 13208364209366475784230) (lf 3178861)) (node (lf 46732801122323) (lf 127008023044231) (lf 131407143362735) (lf 11275583528)) (node (lf 417827) (lf 123709085556881) (lf 1007675) (lf 15772057652)) (node (lf 15906218125) (lf 14967070875) (lf 3178801) (lf 138553766936676))) (node (node (lf 10134560903) (lf 8389107757) (lf 6912811049) (lf 3539321)) (node (lf 5838659603) (lf 1679555) (lf 9445818464107209818288) (lf 12080021539)) (node (lf 125906229469349) (lf 8043744303020015894674) (lf 141304224522429) (lf 876611)) (node (lf 7583703087) (lf 139103322218709) (lf 3440955) (lf 7583703087))) (node (node (lf 1155085) (lf 581699) (lf 1941739) (lf 1294480)) (node (lf 120407194837147) (lf 14832771277) (lf 2056419) (lf 15436374118)) (node (lf 127005338427527) (lf 9003002018649834291348) (lf 141304157634800) (lf 16107044936)) (node (lf 3557187603) (lf 123710025162911) (lf 3162443) (lf 3557187603))) (node (node (lf 936845489248256136) (lf 125907840311429) (lf 139104127590605) (lf 11275567144)) (node (lf 8117414155484147122316) (lf 14966989007) (lf 16443416757) (lf 125355600674856)) (node (lf 1925295) (lf 9076798001593970114710) (lf 3375385) (lf 15772336214)) (node (lf 12685058197) (lf 15504023779) (lf 3408215) (lf 12685058197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x154a3dec28f06c9 0xcac1b347bf8a2e 0x14bc26283448f83 0x1f1626285528f87) (w 0xf8408b8049061d 0x5f40d581af01d2 0x185e32486168f8f 0x15262a684d10a91)) (q (w 0x76c2a6c0a503e1 0x1f2e32985fc8f93 0x191a3e6c6530b61 0xb9407f47cf8c92) (w 0x134c20940ff85d2 0x139c211440d881a 0x12342a8441389ba 0x1f4e3e5857e8fa3))) (q (q (w 0x16dc2a984c70415 0x18142b985770cae 0xf6c16747d58c02 0x132c1b347d787c2) (w 0xd7c26a83568fb3 0x150c270835886af 0x76c105435f89ee 0x1f7619583468fb7)) (q (w 0x19143efc6530ca1 0xddc26d837c8fc3 0x1c9423a871886ef 0x13e43dd437d8e42) (w 0x135c2a147e389e6 0x194432986368fcb 0x194c2f947e78a12 0x19242e245fd8bfa)))) (q (q (q (w 0x1fae32185e08fd3 0x13323f6c5fd0691 0x144a316c57b0c5a 0x13c428947ef89da) (w 0x15ec32885528fe3 0x1fd631e85aa8fe7 0x17d23fbc7cd0b4d 0x11d420447f98c92)) (q (w 0x1ff62bd85a68ff7 0x153a3f4c7e90b51 0x18f42fb47ff8a2e 0x15dc2d681f29003) (w 0xf7c1bc48038bf2 0x201e2bb865a900b 0x612404c5170aa1 0x48c09c813f0f32))) (q (q (w 0x202e32985c28273 0x20362b886390a11 0x190c2c4480f8bea 0x203640685a88b13) (w 0x7ca408c1db03e6 0x13b4392481383b6 0x11d42a4481589e6 0x13b427b8772902f)) (q (w 0x166c30885e69033 0x167240dc1750576 0xd622cec1750ade 0x1f141b2481d8666) (w 0x93427c8546903f 0xf3427b83589043 0x209632485a89047 0x1d2e375874b0029))))) (q (q (q (q (w 0x209e1e7847b0a91 0x20a62fc86130b59 0x52401c8030691 0x202c328482b81b6) (w 0x20b630985f89017 0x18ea414c8290691 0x1fe431c482f8c7a 0xcac418c5090692)) (q (w 0x20d6216878e9067 0x154a41bc4750971 0xf0c1f74839898e 0x20f626583489077) (w 0x20822cdc59b02e9 0x37c088483f878e 0xcf407083a49083 0x210e245855481c3))) (q (q (w 0x523e2c7c506cd 0x192a34ec69d0d4a 0x18f432546a58fea 0x211635285328feb) (w 0x14c2423c5170a65 0x212e23388498a2e 0x5fc0be839d0a4d 0x213e3e68644909b)) (q (w 0x145c29988518412 0x215629284ea90a7 0x7c242bc5790c9d 0x15cc2d5885983b6) (w 0x58c109485b8c96 0xaec3f5862490bb 0x18f43004625892e 0xd94430c65710bf)))) (q (q (q (w 0x16e442b853090c7 0x195c31e85b490af 0x219631a85668b6b 0x121a433c0010b32) (w 0x21a6204840f0336 0x21ae122824b0309 0xaec00088650bc5 0x21b6322853090cb)) (q (w 0x7ba437c28110d1 0x18d42f1487183b6 0x37c1dd83a490e7 0x21de23f840a90eb) (w 0x61243cc1db0411 0x952127c247049e 0x8ae08b81110456 0x5822b6c56f0ad9))) (q (q (w 0x21ee025856f824a 0x21f61a2826d0811 0x16dc43fc6130c09 0x220e28a85529103) (w 0x18042b986570f7d 0x221619583650c03 0x14ba443c3d10f7d 0x148427548898a2e)) (q (w 0x223632285329117 0xd92447c4ef0a25 0x16c443c48918656 0x65425c457b8af6) (w 0xe0c28945b18982 0x16c4244489389e2 0x5a40b045b18972 0x11443c048958352)))))) (q (q (q (q (q (w 0x22662368530912f 0x161244dc4a90a61 0x9c41a245858af2 0x227e400864a913b) (w 0x119c136852f0696 0xd1a450c40b081e 0x192c2fc8533098a 0x16ac2d685730aee)) (q (w 0x15a42b380008aef 0x15cc2fb83468acf 0x14cc0f8864b0996 0x13bc20445698aee) (w 0x145c11e85688ae7 0x11443cd45ab814a 0x1c1a2fcc6ff0bef 0x17e62fc84430896))) (q (q (w 0x228e3ab84690ebd 0x1c6242ac33910a9 0x14ba452c71104e2 0x2641a542d785ae) (w 0x16e62bc85b8914f 0x204a454c15b0309 0x15e42d74813814a 0x16be43381748af3)) (q (w 0x7c2433c4670a5d 0x5d22bbc4c70aee 0x112c3cd45998b32 0x178c15d48ab88a2) (w 0x1d5c222875e8bc7 0x9241218184915b 0xd1426285328493 0x17d62b885f50c8e)))) (q (q (q (w 0x812457c4430dfd 0x37c1d248b189c6 0x22d645686f69167 0x7ca013c02700b9) (w 0x18ac2ee48b7814a 0x22e605286808bbb 0x1c62049c09303d5 0x22f638888bb8886)) (q (w 0x102a45fc8390411 0x1fe42c048c18902 0x15942b180009187 0x1596225879e8ac7) (w 0x153a462c7cb0b4d 0x22da302c605100e 0x211a403c11b023e 0xb3a45bc5710c8e))) (q (q (w 0x11443a948c781be 0x225609288949193 0x1d42465c2670541 0xd62466c6f908a2) (w 0x103a467c099074e 0x11443dc48d18502 0x2356277840a91a7 0x1a5a46bc44b0ed1)) (q (w 0x36c07d48d988a2 0x7c4263853291b7 0x15c62b885a90c8e 0x20aa2c3c6410b0d) (w 0xd4408080fb00c6 0xa041ab435386a6 0x191e225868e8b53 0x1d4c415c44b0ef1))))) (q (q (q (q (w 0x99c44982a091bb 0x14d628b85348543 0x237e3c084430ef1 0x1302470c4510ee1) (w 0x37c07d48e38aae 0x239e277856491cb 0x1dc2474c08b0221 0xccc1bc48eb8886)) (q (w 0x8c411784ea91db 0xaec3f5860c8463 0x1fae11282528c1b 0x7c2440c88106d1) (w 0xc1c46348ef8fee 0x99c3eb81170226 0x1f5e173840a860f 0x227c29948c7881e))) (q (q (w 0xa641c448f18fba 0x23d6036807e91e7 0x109a2a7c48d0a9d 0xdd247bc50107fe) (w 0xf641ba48f987ba 0xc1425048fb8672 0x1f742fe836891fb 0x19422fec32b051e)) (q (w 0x22941a446518ffa 0xc5c1fb47fd8656 0xc5c1ee83f691ff 0x240e1e283f89203) (w 0x24161ec83b507e5 0x109a483c4690a61 0x18ea484c14b0512 0x1fd6299863b8fea)))) (q (q (q (w 0x8ca485c7cb0c6d 0xe04476423381ba 0x243606e80fa91db 0x243e229843d0eb1) (w 0x5860d8804702c1 0x1d7a488c4750a89 0x109a489c781051e 0x15b400049158086)) (q (w 0xffc28284268adb 0x17262e585c8922f 0x4022e5c3230101 0x1bc18749198056) (w 0x186631e86189237 0xfca31ec3bf06b1 0xffc210491d87a2 0xaec43985ce923f))) (q (q (w 0x113c3af45cf84f2 0x137c208487388a6 0x9c43cf49218a86 0x6640a449238ec6) (w 0x4940b0402b8056 0xae091802a82c3 0x149a0ccc12703d5 0x118425141eb88ca)) (q (w 0xa8e13382a28947 0xa0a19fc269067d 0x994142428384ca 0xa1e1328286850b) (w 0x1282152c2670549 0x117c24244a188c2 0x121e22f8486890b 0x522244c45f0911))))))) (q (q (q (q (q (q (w 0x48c0a341498246 0x149e2818892828f 0x23f2049c22f0125 0x115c239489388c2) (w 0x55e08e815688e7 0xa5a13cc25d04f1 0x46c099429784be 0x125e22c84968267)) (q (w 0x4da1fec45b07f9 0x46c09a41378236 0x21de27a8876826b 0x2342460c4f51181) (w 0x13d449048d189f6 0x21be27d886e91fb 0xd4a3e3c1ad0f8d 0x15ac000435384ca))) (q (q (w 0x862ba80208003 0x5d22b5c59502e9 0x16ec10f41758b2e 0x16562de821e8aeb) (w 0xaea10fc5bf043d 0x178415d45978bbe 0x16f62f282ba8b77 0xaea2dfc5e70575)) (q (w 0x17ac16d42bb8bd2 0xbee2f682fa85b7 0x13321fec61507f9 0x18cc26645df8c5e) (w 0x133631884cc8bc3 0x16522bac6530ae9 0x19242ef45958c92 0xbee31582fa8bbf)))) (q (q (q (w 0x822c1c6130b05 0x19042b540218c26 0x165e32085968ad7 0x16ea0bac64302e9) (w 0x18d42c645bb8c86 0x175631a85d48b1b 0x17422f2c6350c35 0x189c2f845d18c4e)) (q (w 0x16f631385bc8bcf 0x174a2bec6110af9 0x184430745d38c22 0x630880008bd3) (w 0x16922dfc6110b7d 0xb1400a45a58b82 0x9a61348014858b 0x52132c2650029))) (q (q (w 0x96c00a45c18e86 0x99e133801484b7 0x52135c26b0029 0xb2c00a42bf857e) (w 0x17ae37a80148597 0x522f6c7390029 0x1cb400a45f18e52 0x18463a780148c1f)) (q (w 0x52309c7470029 0x1cf400a46158e62 0x189e39a80148c37 0x52315c70f0029) (w 0x4c16740158d0a 0x18be36382ce8027 0xb3a004c009059d 0x1b8c317400f801e))))) (q (q (q (q (w 0x24e0938092859f 0x96a2e0c6e10b81 0x4a4135425b8d8a 0xff609083fc84d7) (w 0x17b22f5c6bd0bd5 0x1b2c2f845ed8db6 0x183e367860e8c5f 0x184a308c6ef0c21)) (q (w 0x1b4c30a46138dce 0x186e36f861a8c2b 0x18aa313c6d70c4d 0x19f400a462b8d82) (w 0x18c600587c6802b 0x1d5a319c23d0d35 0x16ba31ac4530892 0x1d2a0efc1df03ba))) (q (q (w 0x1ec4004800f0026 0x19062dc820a8b5f 0x73c12846438cba 0x15242a184c30a46) (w 0x151a324c4f508ea 0x1384329c485033a 0x13dc1ac835705ce 0x1c6a1afc3bf06be)) (q (w 0x1a9a342c711051e 0x11343ab46c7888e 0x111c3a844418882 0x8f434046e38ed2) (w 0x194e32985428deb 0x1c62387c31707dd 0x1d8a394c711088e 0x1f543e0472d888e)))) (q (q (q (w 0x1cd624585508e63 0x1da39cc1d90415 0xcb4432473d8372 0x20f40f84743865e) (w 0x15a23a3c8250ff2 0x2f42b345698aee 0x21604280d88aef 0x14841f1833910e9)) (q (w 0xcec06580968e9f 0x1f1e05480db03ce 0x34c39cc7390409 0x78c105483d8132) (w 0x82a43ac0bd10cb 0x148c2a349218996 0x249e0598358924b 0xd62494c4f9079a))) (q (q (w 0x131c104492b816a 0x1ac0328076925b 0x15de0608576925f 0x115c22e85310f65) (w 0x24ce28b89069263 0xd6249ac7750ed2 0x146c29949378132 0x24ee3e788889273)) (q (w 0x24f606580cd0e95 0xd1249fc1a50aa1 0x24fa4a0c26104ba 0x167a496c1a3125a) (w 0x165c2f7459f8ad6 0x11840da886a8bdf 0x68c1074943824a 0x24e611c89388347)))))) (q (q (q (q (q (w 0x151a2d1c5670b45 0x251627c820509c6 0x9924a3c33306b9 0x3c2f649498066) (w 0x25224a5c0090026 0x147c2a849498246 0x126414c830e929b 0x253e1f2806f0636)) (q (w 0x25462df862308e5 0x18524a9c629092d 0x1dfc0098009001e 0x255e11a884692ab) (w 0xd124acc44b0ec1 0x148c2a5495b865a 0x10840da818492bb 0x11f426f8523084e))) (q (q (w 0x16ba4afc5490a8e 0xb941424961904e 0x2b44b1c35906b6 0x148c2a24965800a) (w 0x25a6219875892cf 0x25224b5c49b0851 0x24142496d801e 0xd641ad82e512df)) (q (w 0x235e46b875092e3 0x22fa4b9c24d1289 0xe0c1ac48bf8fbe 0x1f7c42149758666) (w 0x155c12688269087 0x22b645588ac904f 0x25de05980b50029 0x25e6102802b01ed)))) (q (q (q (w 0x170c4bdc7cd0415 0x25de056897692fb 0x99c093888b059d 0x6d42b7497f84d6) (w 0x7aa4c0c4270842 0xcec1344983872e 0x261e0338100930b 0x26260e5806d00f9)) (q (w 0x1caa4c5c4db06b1 0xb9c14249419282 0x9e42e98622931b 0xd1c0c7801d08e6) (w 0x11bc13a87c2803b 0x7120c7c7cf0ff2 0x554106459f8b3e 0x166c2cc80010aee))) (q (q (w 0x1fc011807c8aef 0x174e11e85308047 0xec4044800904cd 0x1241aa835b077a) (w 0x26462ef8654931f 0xd5a4c9c4f106b5 0x11d42a14995877e 0x21fc32d8550932f)) (q (w 0x266e233840c9333 0xa8a020c0411229 0x1c0248ac3790606 0x9e24cec6f70876) (w 0xd722e6c5630b9a 0x50c205499f866a 0x113438349a188f2 0x269623a87069347))))) (q (q (q (q (w 0x15ca4d3c3ff0815 0xccc1bd49a987fe 0x20761c0881c9357 0x15424d6c3bf0a91) (w 0xd1a4d7c5170fce 0x8221c8c38f0722 0x3141b449b1823e 0x26d619186649367)) (q (w 0x26cc485c90b0a11 0xd124dbc26104be 0x294418480f901e 0x18da418c25d04c2) (w 0x82c4dcc5090f9a 0x26f61ff84ea9377 0x37c34149bf89de 0x270e1ff873a9383))) (q (q (w 0x27161aa803106b1 0xe1439949c789e2 0x272e10886f29393 0xaba4e6c2110e19) (w 0x1bcc02b83f50622 0x97412f82110a22 0x27462ae8744939f 0x15424e9c3490e55)) (q (w 0x195432282591136 0x8f42ef862d0b8a 0x145c131826103b6 0x275640083449137) (w 0x275e130825f1365 0x1cdc4ecc4470e4d 0x277631b850893b7 0xe044efc9b70e5d)))) (q (q (q (w 0x278e4d9872e93c3 0x1a0a4f2c44d0e4d 0x279e045825b0162 0xfd24f2c9e50e89) (w 0x27ae2ad89e98646 0x25ba4e0c9c10d45 0x18b444649ed8502 0x98c13081db047a)) (q (w 0x27be2268744911b 0x27c6009800904b5 0x22dc31c49f3862e 0x27d64858368916f) (w 0x27ca4fbc50506f5 0x101c1ae49f3863a 0x22de45b850893f3 0x27ee27b83cd0a95))) (q (q (w 0x27f604580b104b5 0x3bc10284e711a1 0x51427e8281128e 0x103c21d89c281df) (w 0x270e27e8727028a 0x1cec0ad8299122d 0x40400482490876 0x1bcc4e1802d04fe)) (q (w 0x1d04362872708a6 0x96c0778941074e 0x1a8c31c80db0ff2 0x1a0c4db872f0a12) (w 0x22c057825a81df 0x14da077c68301de 0x251c1d385379336 0x96c0f782810256)))))))) (q (q (q (q (q (q (q (w 0x18e406d85790f9e 0x27f428486a30c7e 0x8f4418872b09f6 0x1a0c077870d03b6) (w 0x27044ed89b70e5e 0x36c35140ef8e9a 0x251e32086068d8b 0x276a362c6c50d05)) (q (w 0x266e4f3835d0502 0xefc4cd833313bd 0x20f24cdc25b09ee 0x114c12686f3027a) (w 0x1fe439386830692 0x18fc31c84f90b72 0x98441885090e1a 0x3bc4cd872b04ba))) (q (q (w 0x3be39986c504b6 0x4f62bf81db12f5 0x26541f082e113d9 0x39c4fe83f307f2) (w 0x151c2a1822501d2 0xe1c1df89c709c2 0x96c27687410ab2 0x1144393497b8e66)) (q (w 0x224cdc6f3132b 0x270e1fc83e105c2 0x98405288290f91 0x110c39b482984ba) (w 0x1c324efc72713b7 0x894073824d1052 0x270c1f94225846a 0x26448c82049053)))) (q (q (q (w 0x82c0ed83490e1a 0x181c2ff85b90ff2 0xe1439780c513ae 0x151c29180e91052) (w 0x9843a083c70a92 0x8942ac84ed04ba 0x84422886f281d3 0x1ccc0748682844b)) (q (w 0x1d244e0897b0e56 0x20fa074c25b01de 0x138c39988298ab2 0x3a4049822f01ce) (w 0x39e07787491382 0xfda074c9950e89 0xc0c1bd422f8632 0xe0c1bc44e386f2))) (q (q (w 0x1564399483f8a06 0x18b42d381f09233 0x26561c2851292f7 0x144a402c3851009) (w 0xe1c31e49c38a02 0x1b1407349e789da 0x1b163a089f281cf 0x22343a283a707e2)) (q (w 0x1c9a446c5171136 0x140439d89ed886e 0x145c4c887be93e7 0x76c131826107a2) (w 0x27fe0ed85de93fb 0x2282500c55d07ed 0x20f4080872b074e 0x514057806311a2))))) (q (q (q (q (w 0x1a8c33280db04b6 0x16e412c82350d06 0xdb241ec5170b92 0xe144f1436d818a) (w 0x1cdc1ff883c9143 0x70c21c84450e76 0x13cc10886f3107b 0x27f43df870d0cba)) (q (w 0x140444749e387a2 0x98412f88a09407 0x98412f836c9143 0x1cbc1ef86a286db) (w 0x133443f8a0586da 0x145c131826103b6 0x140c3974a0787a2 0x22841b68a098a26))) (q (q (w 0x281c38684f30c02 0xf444f187450aba 0x9840ed84cc8c03 0x273a266c51704c6) (w 0xe1c4a08727074e 0x278e3628a00939f 0x273c4f1883d0e89 0x181c30082110de6)) (q (w 0x180c2ee85ff0ff2 0x21fc266870d09e6 0x278c07486f2907b 0x20f445086010422) (w 0x1ccc4e080e70e9a 0x1c324f1c0ef0e92 0x20f445089e3111a 0x3bc3a489c10c02)))) (q (q (q (w 0x39e39980e70e9a 0x1cac4eb80a50fd9 0x9841c283870e5e 0x1241bc40ef84ba) (w 0x2724289460186ea 0x20f627685030fdb 0x27b43a2488d9232 0x1d1241ec83d0aae)) (q (w 0xe0c30048a1886e 0x1c9a48cc5030666 0x272637989c1887e 0x13324f1c23d0f91) (w 0x9840528349105a 0x8444e44a0184ba 0x20f43a68a010e1a 0x273241ec9190e56))) (q (q (w 0x20f44e086f313fa 0x272621f89ca907b 0x39c41e888d0e99 0x57c18484a0907b) (w 0x277a446c4270842 0x5744cd49cb87fe 0x140c3a289cb084e 0x1574399499b853e)) (q (w 0x112c39b84ef0fda 0x140c0ae86f30e4e 0x3341bf47ed9336 0xe142ae85129397) (w 0x134c39989df8a06 0x140c4cd87ed084e 0x277c44647ed853e 0xe141bd837709aa)))))) (q (q (q (q (q (w 0x140c14f8427008e 0x27f623a840a9337 0x39c41e87ed0e75 0x1c3411287268fdb) (w 0x15743a687451136 0x2806399883d8ab2 0x2472505c5010fdd 0x21fc1a28891074e)) (q (w 0x1d342668733105a 0x13c4276870d0e56 0x97c500851309e6 0x1fb4397825d04c2) (w 0x3bc39944cd8a02 0x221e44389ce9123 0x21fc3fc85dd0cb6 0x1c344eb85ff0c06))) (q (q (w 0x224639783891122 0x89406a8315055d 0xd141d7860b0bce 0x97c077870d0692) (w 0xac412e8261056a 0x17742ff87f90572 0x3be39989d70c06 0x1c9c397872b1122)) (q (w 0x8941c38732844b 0x9840528348844b 0x89426642b184ba 0x157445042258fda) (w 0xac44e4870c856b 0x1cac4eb85ff0ff2 0xae63998727070e 0x144a266c1fd0815)))) (q (q (q (w 0x22464f385e789b6 0xe7c17f831d001d 0x275a1cfc3f307f2 0xd044a085f30f96) (w 0xfdc18b88a09393 0xf0400780e507c2 0xe644e4872b077a 0xae40058741074e)) (q (w 0x2282072c733056a 0xad40728741073e 0x1cbc39d82b90e66 0x39c3f682250e4e) (w 0x89626389ba81cb 0x265a14dc29b06fd 0x26d44f742b989ea 0x57448b43998e4e))) (q (q (w 0x10ec39d839f853e 0x114c37989d90e6e 0x1fb64db872f0e4e 0x39607380e50e92) (w 0x39e1d383c11281 0x1fb412d80630cc9 0x1cbc07c86a30f8e 0x274a332c0e5136e)) (q (w 0x98433280990166 0x18e438687f904ba 0x278439585091062 0x18e43fc80e68ccb) (w 0x199634185090cca 0x1d3428b87e70aa5 0xfc41fc83d10ab6 0x1b1600786c48fcf))))) (q (q (q (q (w 0xe6633283990fcd 0x27c2332c33706b1 0x11d44b347e7801e 0xc5c3a086c48fdb) (w 0x1fe407386828d8b 0x39e1cc85090c72 0x121a1ccc7410fcd 0xffc20747e7833e)) (q (w 0x39e07389e49063 0x1a0a450c4f51221 0x13842a14911878a 0x13dc16e82e106aa) (w 0x1d3444d8744922f 0x144a4b3c5590aba 0x251a4cbc9670a06 0x26d60ed836d018a))) (q (q (w 0x1d244da89970e5d 0xf0c1f783d101ce 0x39c3a4896709da 0xfbc503874c932f) (w 0x1d244b389971222 0xef44a0491181ce 0x17fc3fc83f9074e 0xf442798a0906da)) (q (w 0x195c42f8a0486db 0xdb42ac874d0f7e 0x19c07e436d87a2 0x226611f88989283) (w 0x1a0c4cbc3c507e1 0x1d24488870d06da 0x3143ed436d81ce 0x1a0e1da86829223)))) (q (q (q (w 0x1a8a4dac0c50415 0xf8435149b787b6 0xdb41fb89b70732 0x1a8e0ce848686db) (w 0x39c3a4883d06d9 0x11444e8851286db 0x20f607387490e4e 0x1cea074c6c501d1)) (q (w 0x39c3a485011382 0x1a0e34183a49377 0x20f44e0c4d109aa 0xdb407280e91376) (w 0x20f62ac87ee81d3 0xe6617f89b70731 0x144a074c36d01d2 0x1d244db80e51382))) (q (q (w 0x259c4e649b781ce 0x39c3a489b712cf 0x276a4dbc0e90de6 0x259c4ddc51309de) (w 0x26dc36287450e4e 0x1bcc1b680e70e92 0x10dc39d40e981d2 0x27cc07449678a02)) (q (w 0x1b124dbc0e70e92 0x3944db87450d06 0x3a426d84d706da 0x26ea072c36d0732) (w 0x39c3a4874512ce 0xdb4072831d0e4e 0x1cec4d489da81d3 0x1c9c3a280e9056a))))))) (q (q (q (q (q (q (w 0x39416e831d05c2 0x396073874906da 0x180c2ee88870e99 0xac4386887f0cb6) (w 0x9844d985ff0ff2 0x1cac1c2872f04be 0x39c3a480e5070e 0x3a429480ee81d3)) (q (w 0xe1c397872b0e4e 0x39c3a480e5070a 0x8f40f740e58e66 0xc84033808081cf) (w 0x3be126881681d3 0xac639f86c30b3d 0x12ea15ac3ff0811 0xa8c1ba436d893a))) (q (q (w 0x167e19c83788733 0x205a2eec4f50ff5 0x13dc1aa46038ab6 0x6ec12c4683877e) (w 0x1b161d3854a8d87 0x183a397c7d90419 0x1dbc00780090026 0xde414f89848e7f)) (q (w 0x3e23fdc50506ee 0x1282443c3c500ce 0x72425d4967835e 0x26162a4824f0936) (w 0x232a4dbc32b13e9 0x26ee21184250a0a 0x51a3f8c3870fe1 0x15cc0cb89c18066)))) (q (q (q (w 0x205c2a184df0816 0x25724e4c55708ea 0x23a24aec185049e 0x11343d248e98112) (w 0x1f6410549cd8876 0x273e3e587cd018a 0x7c24e8c5b90bf5 0xf41b441df83be)) (q (w 0x18dc2dc87cb041a 0x39a4e9c0c90c7e 0x1b92073c11b023e 0x1b224ebc6c908a2) (w 0x8224ecc6dd087e 0x47c08e89db9372 0x279623a89a693c3 0x1b6436e89ef827e))) (q (q (w 0x1b9427c84470876 0x27c622986bb089a 0x4742ac89db0dd1 0x27c436449db823e) (w 0x27ce0a2828293e3 0x1fc420584090786 0x14041ff881708ea 0x112c36e86e50db2)) (q (w 0x1aec364843f08a2 0x1ba427c89db0422 0x279436c49db93e2 0x114422586dd0dca) (w 0x276c0fe86c9087e 0x1ba427c82110d76 0x31410646c993e2 0x1b7628089d88db3))))) (q (q (q (q (w 0x1b52372c1431181 0x278437446c98d92 0x13cc4ef89d693b3 0x15424edc2110d76) (w 0x276c36a49e18b6a 0x2796173828293b7 0x84435d855d13ad 0x47c19585de93af)) (q (w 0x1b743f841218242 0x1bb428b81210d9a 0x16cc10886bb0d92 0x276c36880c5041a) (w 0x4864eb811f023a 0x47e08f811d0db1 0x4864ec81210da9 0x25aa35dc4770505))) (q (q (w 0xc1446546c982b6 0x39a36ec4230db3 0x39e09086bf104a 0x47407385b31361) (w 0x204c3fb811e92d7 0x47e09086bf0236 0x26c6177819f0909 0x1afc3e6811d10f1)) (q (w 0x201c35f49d78242 0x15ec2d348078242 0x276e1e385468af7 0x8d404c857b03e9) (w 0x135c26d854706b2 0x15641c383bf0fe2 0x48435f811b023a 0x1bb408f86cd09ee)))) (q (q (q (w 0xd444d4411b92d6 0x46e08d86d4823f 0x27621a8c1c711e9 0xbfc1fc411b8236) (w 0x203640681ee8af7 0x39c37685590da9 0x47429388790b66 0x46c36881210d7e)) (q (w 0x46e4eb85a681cf 0x46c07388070d99 0x130c18084a281cf 0x26e443c411b8976) (w 0x39c374811d0d9b 0xa0a073c1210d7e 0xc74261411d8066 0xe0431e412188f6))) (q (q (w 0x13aa31ec33309ee 0x8c404980df03d6 0x98e13183fc8d7f 0x25d21fec2ef0fcd) (w 0xccc41f46d189e2 0x1ba616f89168dab 0x1fb2376c5031009 0x14044df47e789ea)) (q (w 0x201627f892a8fdb 0x63a403c4ff12c9 0xb1c318418f8756 0x20fe27789c88c63) (w 0x109621284d90851 0x3ba214c337100d 0x13844fc40ef878e 0xf342a38549128a)))))) (q (q (q (q (q (w 0x25b2403c0b3049a 0xcc4c649178026 0x25142a484e106ba 0xf34059824d1042) (w 0x243c4ce492b89ee 0x25ae4d8810092cb 0x17324b6c13103e5 0xac08045cd81ce)) (q (w 0x14841dd882092eb 0x267617385489043 0x1cbe3e687cb0e5d 0xa3c06b87d31365) (w 0x26c606280570fa7 0xda24dcc2e50239 0x2fe1478331017e 0x17f2198c38b07e5))) (q (q (w 0xac42d145fd818a 0x35a158c0e7038a 0x1e644a545a3818a 0x11f412585489297) (w 0x26fe14783688497 0x173415d83a90689 0xd122e6c0e70ada 0x1f3c3fc83ab05ae)) (q (w 0x1ee4226876285af 0x275e223875e9393 0x1ea24ecc4410f36 0x111c3aa49f18876) (w 0x15ec1f949f58f0e 0x27e61e3854a8af7 0x280618e83c507e9 0x1422502c3810d05)))) (q (q (q (w 0x8fc29947f58fea 0x76c4be8258940f 0xf7c06587fa92fb 0x1542504c011000a) (w 0x175c14b4225844a 0xf4c1ea881a8baf 0x172412c4a0d81ce 0x1532508c64f141f)) (q (w 0xc64004454d83ba 0x13941ae4a13863e 0x155c3f74a1589a6 0x39c2b147ef8a06) (w 0x1d0e07387428ac7 0x159a2b6c0e70ad9 0x39c000456781ce 0x166e073859a8003))) (q (q (w 0x16622cec0e70b39 0x39c2b5459981ce 0x5d607381748ad7 0x15da40dc0e71035) (w 0x39c0ef457781ce 0x42c9815681cf 0x4dc000858e83bf 0x2400786268b27)) (q (w 0xaea50bc78d0026 0xb944ce4a198ada 0x67c0ce8100933b 0x22a609288a89437) (w 0x18241d64a1d884a 0xa8c1bb43ad8b2e 0x6c2c94a1f8ff6 0x109a00dc1ef03e2))))) (q (q (q (q (w 0x14140ae8593853e 0x125e0d284969443 0x102a511c26f1431 0xb0c2048a25823a) (w 0x232a513c46308be 0xa242124a298086 0x108c02584209457 0x28be2318461145b)) (q (w 0x28c62f185d5052d 0x252a4e5c29f1395 0xb3416482c3085e 0xb360a888788587) (w 0x35a519c5170fa1 0xccc1cc4a358b0a 0x206a1ccc5031232 0x10b43d6446d88da))) (q (q (w 0x1cbe062872e946f 0x1a522ebc56d0bad 0x26ca51cc7b513f6 0x102251dc20d0996) (w 0x5e44e0c40b1382 0x12e251ec46308be 0x11843c6855d0646 0x114c3ae4a3f88be)) (q (w 0x75c51f87b10e0a 0x5e60bf817903aa 0x75602480450455 0x102a51fc44d0eb9) (w 0x60c0bf87990272 0x22fa09cc46308be 0x142431f86370b72 0x22fe0b481788307)))) (q (q (q (w 0x314520c9211365 0x18dc3e5863f0b72 0x1acc0ea89ba9487 0x5fc23088bf084a) (w 0x232a45fc4630592 0x5a42114a45870a 0x28161998a0482d3 0xefc27b83331389)) (q (w 0x1f2c3ef881e948f 0x14043d885090c6e 0x12c14f877f0846 0x22fc1e8846308c2) (w 0x11840b4481f8512 0x232c282817908c6 0x10920b4c2c9103e 0x60c3d842c988c2))) (q (q (w 0xb240a584210a02 0x22fc1e8846308c2 0x8f451c416982d2 0x60e22f8465046a) (w 0x1dbc164c0a50e8d 0x102c20684fb04da 0x207e231845f02d6 0x60c3da84f5144d)) (q (w 0x142431c881f047a 0xb0e0b487a30586 0x10bc3cc84fd0271 0x5a43d182c30e3e) (w 0xb0e3f482588273 0x1ed438f823d0f92 0x1fa60dd84ed09e6 0x1e6433981d3146d))))))))) (q (q (q (q (q (q (q (q (w 0x117c3f4816b0816 0x5a60b487a308c6 0x1acc19986ed0f19 0x25f405d80c50efe) (w 0x8440dd871f0306 0x4e43d881690ede 0x13ec205413982f2 0x14641d4852e82d3)) (q (w 0x118c22f88d482f3 0x6ee21c87a28307 0x14042118a2f0add 0x1dfc28189948d67) (w 0x1e341e386948eff 0x11943da84ed0a86 0x1184359446588be 0x262a0bfc46302fe))) (q (q (w 0x2643f883c1070e 0x76c3e481f10ede 0x1e34108871f047a 0x1dfa34ac4650d2a) (w 0x1a542d387cd1222 0x1a56108871f0f1a 0x5fe382817f0375 0x4e425d87ad0d2a)) (q (w 0x21220ddc45f08c2 0x11a43e485790c9e 0x1c7c3cc876f047a 0x6ec27984ef09e2) (w 0x4e425d87ad08ca 0x1e320ddc45f08c2 0x206a232c1bb0ab2 0x20c00d44698382)))) (q (q (q (w 0x76c16681f10416 0x21e444c890702aa 0x15e42dc8517047a 0x28cc32a87cf0cba) (w 0xb360a588788107 0x110c3ae46958846 0x1ace3c6855d0f5a 0x6ea382c0830f45)) (q (w 0x8440bf46b38d66 0x6ec3c6855d0f5a 0x59c211870482ff 0x60c0bf871f147a) (w 0x15743d686b30f32 0x1ed4285850f0f1a 0x118c23081bb08ca 0x764104417f8e82))) (q (q (w 0x1f543ec86428307 0x118e06281bb8f7e 0x1196297889f1139 0x7ba287c8630a9d) (w 0x2844483412d825a 0x28cc40582588c87 0x1c1613883488d67 0x118425e83230ce5)) (q (w 0x1d1a09cc13908be 0xfc222fc0a504e2 0x11861e083df0702 0x19ce13883a912b5) (w 0x4e63d681390f19 0xc522b5c56b0c3d 0x69c2ce43158bde 0x1c7e1d5852e8bdf))))) (q (q (q (q (w 0x1d062cc814f0acd 0x153a3aec1c304b1 0x9b4419454f8a2e 0xe401b8a3a8edf) (w 0x5d42c84037818a 0x28fc09c403982ae 0xb5a09cc17f0f62 0x2c42d441578656)) (q (w 0x16460a5820e82ff 0x96443c816503dd 0x5962e485b90af2 0x276a2d4c0290505) (w 0x25ca3bfc55b049a 0x1ffa3c6c55b078e 0xbde1ea836505ee 0x16f62de860b075d))) (q (q (w 0x1fd22d2c5a50389 0x4023ccc3a90a32 0x11c429847a3878a 0xaec43a856c88e3) (w 0xe4416a8277006e 0xbd41a383490b46 0x3143e0832b1366 0x3be2ad80ee84ef)) (q (w 0x173a3d6c51b0a61 0x35c17a80190552 0xb543e0839106d2 0x6619583470692) (w 0xaa6112841d041d 0x4be11d812f03e9 0x1eb2238c23f08e1 0xa2c50c45cf8472)))) (q (q (q (w 0x116c31647b184e6 0x147415d462d88ba 0x1ed6035804c8a3b 0x165c2e8828b04f1) (w 0xb541d786090c16 0x98e2df826284f3 0xebe1d583a90bc5 0x165e3c383c70d1d)) (q (w 0x17463aa83c70d0d 0x1ec2304c4750819 0x1022305c26f0522 0x31c43247b189be) (w 0x1f562408146818f 0x21ba0c2c1390309 0x4e412747d98272 0x92609c8248849f))) (q (q (w 0xc1a3f4c13910d1 0x4e42d843078272 0x1fd609c886a8b63 0x3a004c1390011) (w 0x4e4009400f8272 0x202e09c895e8027 0x25ba40fc13912e1 0x4e44c748498272)) (q (w 0x219609c898490c7 0x284a434c13912b9 0x4e448b486b8272 0x227609c8a1c90df) (w 0x18aa09cc1391151 0x4c308489f8012 0x4c007861a9153 0xa241b448bf8012)))))) (q (q (q (q (q (w 0x245e0ed89d291ab 0x227e009800f113d 0x17ae00480130bd5 0x22a6004800f1151) (w 0x7bc00d818704b1 0x8dc11d859a830f 0x257605287168477 0x1e524afc29106d1)) (q (w 0x294390496f937e 0x25ce052871892e3 0x20c2064c0c912bd 0x1da4afc4fd027e) (w 0x73c0c2407780da 0x31400c49858392 0x3740c2427784ee 0x93c08080fb00ca))) (q (q (w 0x263e0cb85489317 0x6122f5c00f0bd5 0x18aa486c24f121a 0x1f2c13b49958112) (w 0x18dc2dc85850ff2 0x288a13bc63f0c72 0x28c2b649d384e6 0x9c400c456d813a)) (q (w 0x15b41a44a138692 0x288e1248204943b 0x7ba513c4910aa1 0xc5c1fa41ef831a) (w 0x24fc12c4a2f8ab6 0x11d427a87b0927f 0x62c09b4a378572 0x1b7636e84269473)))) (q (q (q (w 0xd2251dc8930845 0x15644ed4a3d93a6 0x28fe09d88c093b7 0x16ba524c49b0845) (w 0xc7c2d74a4b876a 0xc8c1fc4a4d8632 0xf844b04a4f8ab6 0xf842d749618a42)) (q (w 0x156c4b0833094a3 0x1eec12687e30efe 0x9d613a85bc8eff 0x28ba4b0c4310f4d) (w 0x127425f4a5387c2 0x12fe3fa85410392 0x1fe42c1887f0031 0x24ba00cc5b30b6e))) (q (q (w 0x156c15c492f80b2 0x295e240818494ab 0x121a52cc1ab022d 0x102a52dc40b05ce) (w 0x122c2114a5d93ca 0x287415d4a5f8aa2 0x29862b682ba943b 0x82a320c4c90c81)) (q (w 0x21843e84a638b66 0x12440ef4861937e 0x35c064855100aa 0x17cc2c287cb0fbe) (w 0x181a248c0c50bf6 0x131c2484a35946a 0x31443a820b041e 0x2792248c5fb0b72))))) (q (q (q (q (w 0x2796207840b0062 0x147c0f089911299 0x189c01a8000929b 0x24be0e6892e9323) (w 0x11b2532c2891365 0xf14009446d88d6 0x12842104a67876a 0x140436e88cb02b6)) (q (w 0x1dfe1e3877e94d3 0x29ae19584910691 0x5ba01bc03701ad 0x12dc18e840d0b52) (w 0xe2c19883f10966 0x29aa25bc3610682 0xf5443085bd05aa 0x1edc1c780c50656))) (q (q (w 0x82c0a584c7096e 0x3140b18019041e 0xf441d387910802 0xf4423142d5827e) (w 0x14840078a68896f 0xc8c18c865309be 0x156440a83f50cc6 0x31439845a98e4a)) (q (w 0x29a614187e88b7b 0xb74535c1410505 0x150c26f85730816 0x23dc3424a6d89de) (w 0x83c4d9814b0512 0x17ec2f985b90f96 0xc5c25f4a6f818a 0x292e1e28a4a897f)))) (q (q (q (w 0x29c60c281391491 0x227a539c4df0a46 0x221253ac3b30786 0x35a442c3d50516) (w 0x29e60618a7780a2 0x1fde3e487f71221 0x174a53dc48b0849 0x15e40c34a7d8952)) (q (w 0x160406b4a7f8b92 0x2a0e05280189503 0x19720cac195090d 0xcfc3f64a8594fe) (w 0x2a260a5820c950f 0x206a545c3fd0201 0x11ca546c3ab0752 0xc741fc456b8ad6))) (q (q (w 0x83448489b2951f 0x140436e4a918f96 0xa541498a189527 0x29ee1448a7a9433) (w 0x1fe41a48275068d 0xda400f827884eb 0x21fc0f98349068e 0x16cc2db88250ff2)) (q (w 0x7e0ed832b0416 0x9e60e681c70309 0x298a4a3c9470f81 0xcac1ea83d304ea) (w 0xf4c00f427583b6 0x295426f89fc803f 0xc744374a9589ea 0x192451b8521062e))))))) (q (q (q (q (q (q (w 0x251a324ca55152a 0x7a437c0c503b6 0x39451e401f84ea 0x4ac136883084eb) (w 0x1b24127880a928f 0x28f62dc87da9017 0xc1c29082510a8d 0x6dc024800f02fa)) (q (w 0x108c549829d1126 0x120423f816711ee 0x9b41d389a9081e 0xcac1b08349068e) (w 0x9461ff84ed0a02 0xc1e09189fd0dcd 0x2a5e18182fd07e9 0x127c184830d0455))) (q (q (w 0x1b6636c89809533 0x23da51aca350f81 0x274a54dc2890296 0xac45849d384ba) (w 0x35c15589b28057 0x17ec2f985850f96 0x1c42458c2710692 0x2a7e3908a9d886e)) (q (w 0x103a550c4990971 0x1f5627a84090faa 0x1eda551c44b0f39 0x109a552c79d0886) (w 0x13d44fe4aa7808e 0x1af422486db13fb 0x1bda554c1230252 0x13f44f74aab90e6)))) (q (q (q (w 0x1f0648587c093df 0x22841d384df10f9 0x21f627a8475102e 0x109a485c4370f6d) (w 0x2aa43734aad9476 0x1f02554c44f02c6 0x3c31747c1818a 0x1f22557c0130012)) (q (w 0x20ca51cc8131472 0x1e9a558c8110806 0x11443db4ab3887e 0x2ade21b87a6956b) (w 0x204641989471021 0x130a4a3c0a51561 0x11ec2614ab183a6 0x203e1d3880e9573))) (q (q (w 0x23d223ec47d0309 0x6a425d48f58396 0x1e1c21987889577 0x2afe24e84b8957b) (w 0x51a55dc1b51575 0x52c53d4ac18006 0x2b1621f87949587 0x15041f58aa114e9)) (q (w 0x102c4ce811c9543 0x13b445084df0ae6 0x75a563c4750aae 0x6b60408079035a) (w 0x295a0ebc0010475 0xf3c2a14a578a46 0x10e43ac4ac988fe 0x1b62565c75f0873))))) (q (q (q (q (w 0xb843294acd8006 0x151c52b85488ca7 0x194c2a14a57849e 0x2b3e228878e8ca7) (w 0xc3eac2830fa9 0x12044c788c095a3 0x114421f87a49183 0x2b4e21b8700931f)) (q (w 0xcfa56ac3c714ad 0x7c204ac0950742 0x291a1d0c1db0586 0x13f44034a478702) (w 0x4862ad8120900f 0xc1a4edc4ed13b5 0x13d456443078252 0x98613087429593))) (q (q (w 0x175a1ccc3830731 0x13d452b45d784be 0x295e27a8ad48e87 0x182a518c25f1461) (w 0x115c236460b84be 0x97e12f8a1888db 0x173225fc55b097d 0x201c495426184c2)) (q (w 0xc1e27a83068b9b 0x2aba2d1c0570b45 0xf441fa82e10632 0x20842a487310cce) (w 0x156434385d1049a 0x174610980c50eaa 0x182c3cb88f70f41 0x26cc0a583490512)))) (q (q (q (w 0x1f2c382820f018e 0x15fc1e987f90f9a 0x168c4d88a350b02 0x15e1958057018a) (w 0x294c2f545818dfa 0x19fc41383c71042 0x160402b869f0ab2 0x11fc18c85ea8c17)) (q (w 0xf1c410854907ea 0x198433f8807849a 0x1c1439886ff07a2 0x1bcc1958491018a) (w 0x1c1c2c08559082a 0x26922c0c0570c16 0x14542a486ff10c2 0x93441483c70e0a))) (q (q (w 0x26cc2ff867f0ff2 0x1c04147832b018a 0x15c37e85590b02 0x11f202bc2130ba2) (w 0x93c2a385490a46 0x117422d85e088fb 0x21bc488801f0b72 0x314072832b03b6)) (q (w 0x16062948711003f 0x1d642e8c42d0ebd 0x15c10885808bc3 0x31419588b08b03) (w 0x29b40e484c28c17 0x21861918ab0904f 0x6dc1a883e7022d 0x23dc21180410092)))))) (q (q (q (q (q (w 0x14040ad806d1526 0x2194324486f87fe 0x1b0427689c31542 0xab41a448b18ab2) (w 0xab6062832b0fa6 0xdf439088b1158d 0x9423e9c7190a52 0xab438d87d3094a)) (q (w 0x1c5c3508a6f0ab2 0x14a400f860b0e32 0x15c2c0832b0682 0x294202bc0570422) (w 0x14a400f425187b6 0x1d8200fc0570e46 0x1ec42a542ad8886 0x1dfa2c0c3a704da))) (q (q (w 0x182e35b86990a52 0x182a3bfc0570f21 0x15c00f834106c2 0x126c3fa460b8efe) (w 0xa0c18e899d0972 0xffc4d38409028a 0x1dfe23a855b09f2 0x182e02b860b0f6d)) (q (w 0x1ec602b876108a2 0x16f416a84910695 0x10dc3d3895f04da 0xab43ce87b10e12) (w 0x1ebc19585290c16 0x15c3b0801f0e92 0x15e218879c803f 0x1e2216ac49d0309)))) (q (q (q (w 0x270c3c384918862 0x13b41a08557158e 0x1bf41268acf0eaa 0x84c1c487550d1a) (w 0x1e522dec34106c2 0x10c437f460b8896 0x256438447b18e02 0x11443b047d38f3a)) (q (w 0x862495c7b71163 0x25d44a245bd8b7a 0x15644acc3c7049a 0x25d4323868692eb) (w 0x2644ba867f0132 0x191e10985bd003e 0x25d624f8a970841 0x3c009897f1301))) (q (q (w 0xf1c276855912ea 0x1f442da820e92eb 0x1f463ac875f02a2 0x1f424bfc31907e9) (w 0x20840628975131e 0x135c28a84e109be 0x201a3e8c5591052 0x1f44398866107a2)) (q (w 0x51423f8a57018a 0x9344a285490246 0x3be2ac83c701de 0x10fc348877f11b1) (w 0x19fc33e83410d0e 0x16f400f809901de 0x27e2077c6470426 0x13e44b581010056))))) (q (q (q (q (w 0x25642ad824d078e 0x84c2de801f0132 0x191e52c822a8057 0xae077802b0d31) (w 0x2aca3e8c25107e9 0x1bac1a082130efe 0x16f43b0802b0e12 0xc642d7402b81de)) (q (w 0x1d840158ab48b7b 0x1c22015c0ef0e12 0x175a077c7b71162 0x3144d9820f007a) (w 0x31e063832b0146 0x1c6c3bfc5571385 0x7c221843112e2 0x257400f480789da))) (q (q (w 0x238c1f385a89043 0x219423d81c90936 0x10c44b8871b08fa 0xd844b988070886) (w 0x1b0445c83c70a52 0x13b441085590056 0xf9e00f80a50e22 0x14a44b8837d104d)) (q (w 0x295c20083c70682 0xdf62ac88b90d82 0x280c350886f0cc5 0x295c1be84370e36) (w 0x294360871107ce 0x20842ac802b06c2 0xac108801f1172 0xdf621887868057)))) (q (q (q (w 0x1e3c1f3c4430f0d 0x7040df859c8b53 0x706052801e837f 0x2192403c02b0f21) (w 0x170c0c3482188f6 0x21e42d987cd104a 0x40ed81df0476 0xac0e08722904f)) (q (w 0x19dc17185bc8383 0x40406f838b07e2 0x1cc435b83d101f6 0x1a6412683c7018a) (w 0x7c04c834106c2 0x7e0e088070056 0xd1a015c6350ded 0x1fe419588330b02))) (q (q (w 0x70600f85090c72 0x18d401584470dfd 0x2aaa171c01f0057 0x1af22c0c8731346) (w 0x203c2a545bd9552 0xa0a31ac47509ea 0x225425e873185ba 0x61424d8a4902be)) (q (w 0x7f431a84d70a46 0x9b401982150dca 0xd041ff89a70812 0x7c2de85070656) (w 0x2594171847509ea 0x85600f8581003e 0x1d52171c4d71491 0x2702403c6fd08a6)))))))) (q (q (q (q (q (q (q (w 0x65e1ff89a7032e 0x1d62063c3d5018d 0x7a407c447085e 0x20a600f8729128e) (w 0x18fc458c5b91221 0x7c41487190a12 0x236621d87569053 0x68441349458f2a)) (q (w 0x1e2c3468869122e 0x18e43fc8345074e 0x1424072809f014e 0x10040b1832b1066) (w 0x10241368a3f082a 0x129418384f508ea 0x1c5c00f821507fe 0xf1c43248279052))) (q (q (w 0x156c252830708ea 0x19241e18282928f 0x504413855b128e 0xd041ff89a70812) (w 0x20a423a84f5042a 0x7d409586088c93 0x7041a4823504da 0x15e423a84f50656)) (q (w 0x142431c87f90c7e 0x75c53f41c1803e 0x21e40ed891702a6 0x27c05387890f16) (w 0x39431f85b90382 0x8540b1832b0a12 0x7c32488290802 0x1c6c21d8710814f)))) (q (q (q (w 0x29c00f864903af 0x76c48b8186814f 0x142431f85790b92 0x27c3fc887d046a) (w 0x142407281c10c72 0x8540b1801f0656 0x29c2ad88290802 0x27e00f864903ae)) (q (w 0x16e4053c0c70f81 0x142431b87cb0c7e 0x61e4fa801e818f 0x9b431a824d0d19) (w 0x4fc4fe860909be 0x85400f832b030e 0x24940c24187813e 0x25120e0c4f90fea))) (q (q (w 0x299444e4609901e 0x9da31ac17d0936 0x85431a81c10dc2 0x92c31b87cb01ca) (w 0x18e43fc8347074e 0x61c2ad809f0656 0x31a324c01f0a12 0x31e00f8597088e)) (q (w 0x264091878d0cf9 0x92c31a81c08cfb 0x10542ad832b018e 0x85428486370f96) (w 0x61c324867d003e 0x31e00f8609013e 0x18d636d84470d95 0x3c009800904d5))))) (q (q (q (q (w 0xf0c26f88a1097e 0xc1c54a89fd0766 0x61c2ad80c7027e 0x27e10a84a5013e) (w 0x31e26f84d30a8d 0x61e04f89d9003d 0x12fe390844d0e21 0x1d7c21ac4350eb1)) (q (w 0x61c27a88108c93 0x27c25f80a5003e 0x2734324467d803e 0x7c04f867d0c93) (w 0x7c3b7895e8cfb 0x1b8610a81870cfa 0x1ce23b7c09f0ebd 0x13d40628697049a))) (q (q (w 0x61c33e8099027e 0x29a0c3c215013e 0x1f2c0c3844d082a 0x142431f85b90c6e) (w 0x1dba053c01f0dc2 0x27c05389cd086a 0x112c3c3401f803e 0x7d409880e6813f)) (q (w 0x15643f840a7825e 0xedc1e485ea81cf 0x2ac19b8822825f 0x85624d84c0830f) (w 0x2344017c02f06ad 0x2c408044358502 0x21ac03c467d80c6 0x1cfa081c0df0206)))) (q (q (q (w 0x1d52370c3b30786 0x18141b24739959e 0x1dbe0d581848c0b 0x23423c6c50101cd) (w 0x1a223e0c3ff0282 0x852408c3bf078e 0x156c23e81d30646 0x40e03181029047)) (q (w 0x14242458a2b1485 0x164406287df044a 0x27742c8c0c50f9a 0x20a6055862a904f) (w 0x21a406e89410909 0x12160e681c7030a 0x85a434c0ab11b5 0xc6439f487d8f1a))) (q (q (w 0xf4450683f505a2 0x14542908553144e 0x8d411b818b13b6 0x76c07281f103e6) (w 0x1dc42ac801f0eda 0x1a24412865d1046 0x1f6c2d985b91022 0x21f43b986cf0cd2)) (q (w 0x7c4138819018a 0xb4651d88f68317 0x5bc0e3848507fe 0x5740b781d30a02) (w 0x4ac33e88690c4e 0x1b5c0f881f3046a 0x19b43468825079a 0x1f6c2d987910d5a)))))) (q (q (q (q (q (w 0x13c0ed801f1032 0x7c3b380c501ae 0x209c062818b027a 0x14040738716827b) (w 0x209c09e87230e26 0x297a09ec213003e 0x62e26b84df0a2a 0x108c182800f1195)) (q (w 0xd7409c827b084e 0x135c27085230a42 0x1c22242c3ff09ee 0x4c13248199546) (w 0xa0413d82cf001e 0x1a5c226868690fb 0x3be2c080ee913b 0x236e3b8844d0ea1))) (q (q (w 0x22ca48bc4bf0e45 0x24961e68521066a 0xbf414280030541 0x11ec23a88e3142a) (w 0xd7a150c1c91492 0xd7e2ac83871406 0x1dc2471c4510df9 0x131446a48cd919a)) (q (w 0x12ac3c3855111ee 0x21a44c848d58886 0x1e2c11a823b0cfa 0x8ec46a897c8477) (w 0x19b44c581a102b6 0x39404d80a10132 0x1ab434683cd0dae 0x16dc43f85b90cba)))) (q (q (q (w 0x238c3aa80c50fb6 0x1e3c3aa813d042e 0x4f404c821706be 0x16d62da87c48477) (w 0x2194405815b0541 0xf3423e849b0a02 0x1b5c10984ed0aae 0x13b43bf83870d1a)) (q (w 0x4f410b80990476 0x21bc0c586528477 0xf444c583f502b6 0x21fc32e87c50d52) (w 0x1f6c2db85b90cd2 0x31427683611386 0x84c00f85590d9e 0x85c04c87671022))) (q (q (w 0x8ec00f813d0d12 0x84c41186688543 0x1a243b388110d9e 0x13b400f823b0542) (w 0x1dfc1af423b842e 0x1c4c38b84ed070e 0x4f404c8217003e 0x384009413d8476)) (q (w 0xedc1e4889e8477 0xb401480788543 0x70c330435f850a 0x202e226878e8f8b) (w 0x1082411c06b00f1 0xc04007486f8602 0x16744a948d585ba 0x251614286829283))))) (q (q (q (q (w 0x4b24a3c4f5134d 0xcd41ac412d8586 0x254e19a83548587 0x65a4acc4f7076e) (w 0x26341aa419788ea 0x25ae27b8543138e 0x25aa450c4df1141 0x25ae26b84db0a1a)) (q (w 0xae451b852110f9 0x25d6544842692e3 0x28fc4c2836d0309 0xdb623a84df0a46) (w 0x2512152c2a5061d 0x25161df84f7138a 0x2da1b6c36d12e1 0x23bc48849718112))) (q (q (w 0x20fc26f84cc91df 0x133623a82b9102e 0x1a0a41fc4e11289 0x26b42a3898d09c2) (w 0x1bda341c1ff016a 0x13dc34149458866 0x194c374883e8d07 0x39a329c3bf09ee)) (q (w 0xefc15c80e789ae 0xe1c27b88908dd3 0x22461678268907f 0xefc27b80e70a8d) (w 0x262e4c78aca81cf 0x1c1c4c6cad30ded 0x92c0e0498f9316 0x23f4101835c9323)))) (q (q (q (w 0x72c0c2420389ee 0xa241b189748397 0x23f626f842a86c7 0xb8617082dd0811) (w 0x8564c881c90429 0x2952154c2a91485 0x129418383bf06da 0x10ec3aa836d8ab6)) (q (w 0x25d630489650c92 0x2594324836d0c11 0x4f4304c9750f12 0x6040be899092eb) (w 0x28a40fe816e933b 0x261424d8317084a 0x267409c8991042a 0x108a10ac55b0496))) (q (q (w 0x126c2a380c709ae 0x4e431a8991042a 0xac09e824b133a 0x13dc1b089d90ab6) (w 0x8564fa83bf0c12 0x152c4c2c4070409 0x25d44f7880a933b 0x182410a8755100e)) (q (w 0x180e3018580900f 0x295423a8abb05c5 0x1fd42c0855b07fe 0x25d41df82150c12) (w 0x201c1df8603100e 0x5ba171c5bd042a 0x6140208413035e 0x93444e44138272))))))) (q (q (q (q (q (q (w 0x79420982648b7b 0x2672209c4dd03ce 0xefc1b084850b7a 0x104c403836d09ee) (w 0x28fc4ba813f12be 0x8541ff82e30f82 0x113434b45bd8c12 0x25d41b685bd0166)) (q (w 0x16f610a880705c6 0x8542de844d060d 0x26741268686860f 0x1f042098361090a) (w 0x13dc09f86cb077e 0x25d44af8a3f100e 0x182410a83ff05c6 0x2cc3434215860e))) (q (q (w 0x8564ba8307042a 0x1d84171c90b0f4d 0x1d644a28756860f 0x1ec421f860a8827) (w 0x10dc39044138826 0x16f610a87d2890b 0x180e3b082151031 0x104c09e85cd0d19)) (q (w 0x1bf22dec5bd0aae 0x1e1c3aa86098896 0x22d42de85f88c17 0x1e3420945bd8b7a) (w 0x104e10a86030b7a 0x16f6199838106e9 0x20f2301c63b0ba5 0x126448f463b870a)))) (q (q (q (w 0x1ec626a83748f1b 0x174a3a0c14d0e81 0x15743dc47d388ce 0x29f42a848078f26) (w 0x169c2bc87df0c9e 0x145c0ed81f10742 0x108c43d84209017 0x20b443f8a129033)) (q (w 0x1de243dc32b0b06 0xfca485c753088e 0x180415149458766 0x267621b877a92eb) (w 0x1daa4d1c44d0f01 0x6dc12a49a58b22 0x49c09484ea935b 0x1c4c00f87149363))) (q (q (w 0x85400f860e93b7 0x27be21b875093bb 0x1e0a509c4310ec1 0x286637d87790892) (w 0x28a64aa801f0e7d 0x4c16782651409 0xc7c435873f001e 0x8be1ee822e8e7f)) (q (w 0x25123f2c4cf0fc9 0x133c3d84a0587b2 0x1ffc53d83648f63 0x8fc11c8a0c9457) (w 0x103c014816e946b 0x140448f4a378282 0x21f41de83549477 0x13fc059881c94a3))))) (q (q (q (q (w 0x99c1348374903b 0x2996328855094b3 0x1ffa321c5170c85 0x1032536c48b07a2) (w 0x7c409584c70fa6 0x23ba3e9c23d03ea 0x8f440648ef83b6 0x1c5410a89da901b)) (q (w 0x29ee2ae89c294df 0x24041f983b5059d 0x11d44a34a7d9402 0x265e18f8996928f) (w 0x4a4092800d0db9 0x29fe16c83ac8dbb 0x190a306c60d07ad 0x48c0b44a898386))) (q (q (w 0x11d420841698252 0x1046094812309ea 0xa8a550c43f0c5d 0x48c4634aa385fa) (w 0x11343a548c78252 0x2aae21b861a9553 0x25de36089770409 0xe644d882c703d5)) (q (w 0xe6619981810a06 0x2ac6137846b0f85 0x270a49dc93b0c71 0x23144d94ab38ac2) (w 0xe641ec81ea918b 0x140c19989b10302 0xb4628082d08303 0x4a409284a51559)))) (q (q (q (w 0x25da094c50102f6 0x340938235047a 0x4a455541278246 0x1b2c00680070022) (w 0xe66229862e8253 0xf644bbc3b107e5 0x1d2c22686ca9363 0x3400880070252)) (q (w 0x1b2e1e0881c8253 0x14ca40eca971195 0xeac5584a978752 0x27405180009563) (w 0x11b6236852e8003 0x2ad61c084fb06b5 0x109c21081b50941 0x264e1c18992884f))) (q (q (w 0xd5255dc38106a9 0x17c2563c4f10782 0x14042134acb8252 0xb14133826b094a) (w 0x2aae5658aab0252 0xcac2d188c30e09 0x2b2c5558aa8959f 0x2aae1ec86009553)) (q (w 0x267a565c4c506d1 0x23143e4499f89fe 0x179c1ac48c58656 0xa643c64ad589ee) (w 0x6440cd811a95af 0xcc017411b82ee 0x64623b8408805f 0x264a0cdc3e30b3d)))))) (q (q (q (q (q (w 0xc0c43e49938666 0xccc3fd837b072a 0xc241ba43038a0a 0xdda1bdc5050842) (w 0x260256cc3050612 0xee40044aa7954e 0xa6447c4adb8796 0xef454748f98a0a)) (q (w 0x267e1d8899e95bb 0x40217ac2f51461 0x149a07cc0f90fd6 0xad23f5c2170ab2) (w 0x29ae27a894714d6 0xfba2cfc3d90b3d 0x20c256fc3170aba 0x1f3c3e94ae189de))) (q (q (w 0x2b8e31f86390af2 0xd62572c3e310f9 0x2b9e27f8337015a 0xe5417f82df113d) (w 0x1cbc484836a872b 0x227a397c0c50f96 0x254a484c31f0632 0x10dc38d495389e2)) (q (w 0x2ae61908ab895d3 0x1fec06680cb14b1 0x2bae00180b68ff7 0x2bb618b831d113d) (w 0x1212577c4310e21 0x156438889db0dd2 0x2bbc38c87170e4a 0xe1440a8512890b)))) (q (q (q (w 0x1c5c2ac84850a06 0xe144e144858e4a 0x121438d813d0e2a 0x1c9440a87170ab2) (w 0x1ba60eb8722890b 0x20724edc0950461 0xffc51d84230096 0x12c44a481d8a02)) (q (w 0x206244ac4210846 0xa442b64aef9126 0x168c46187dc95e3 0x13ec528889e8fbb) (w 0x167c04483589187 0x1f0431588c30762 0x23e427d86f11442 0x1ca4229850507fe))) (q (q (w 0xccc1c0871103ae 0xde41ce84ea9443 0x13aa046c089011a 0xd6c1cb8303011e) (w 0x13ec199808d06b2 0x2b5a046c3ff0a0a 0x11dc15a43038a0a 0x1c5a1cec87d072f)) (q (w 0x27144ca4a219442 0xec42cf8aab06b2 0x13ec19988f91186 0x159a461c3810a0a) (w 0x247a028c05500a2 0xbf40eb87290a0a 0x1bc248fca6f0602 0x1ca4229847514d6))))) (q (q (q (q (w 0x1c4419281d783ae 0x247c53a82a105be 0x75e0eb87108543 0x2bb41da86f5116d) (w 0xe9c388844d0e42 0xa8638b82a10e4a 0x10dc38d8a031175 0xfb457687210e22)) (q (w 0xc96150872307d6 0x1c4c37a88b911e1 0xe9c19283b1076a 0xa8439184850a2e) (w 0x1ca61da8680864b 0x227c17e87b10a25 0xc9438a85030e52 0xa8439182df072a))) (q (q (w 0xa8638b83eb07da 0x140c1c1833306e9 0x8d433e86f485bf 0xdd65108722864b) (w 0xa861fb82a107e5 0x22f21cac29f13ed 0x14a429385611186 0x1c6a33ec4850e42)) (q (w 0x20a233ec67d153e 0x22413346f58162 0x1b5616f89190daa 0x149c33e855d0e2d) (w 0x1ca61dc88b28cfb 0xdd2414c00b15d5 0x1b5436843758cfa 0x19f61998383138e)))) (q (q (q (w 0x28fa44fc1b70941 0xba414148b387fe 0x12bc0ca402d805a 0x29920cac42302de) (w 0x64c3b748b78a2e 0x8044f241938442 0x102c0ce82048edf 0x1b9a0cec4fd0286)) (q (w 0x22f60918129128e 0x12c625784b107dd 0x1d2a461c4fd1341 0x234413248f188a6) (w 0x2aa43094919881e 0x13f448c81450c27 0x247e49d85089233 0x222a094c1290dcd))) (q (q (w 0xf6c08846e78672 0x2bc309488b81be 0x7c37d40a98152 0x21f4204493b8df2) (w 0x7c3c1499589f6 0xba44d449a18ee6 0x5f40f549f785de 0x289c51a4a219126)) (q (w 0x17240ab865b04b2 0x145c30385ff10fe 0x1f7c2558550946b 0x145c32189070c8a) (w 0xbe41c786248957 0x154c2a881a50952 0x1f7c31f85c904b2 0xb6429489310c6e)))))))))) (q (q (q (q (q (w 0x8f442385170ba6 0x17aa321c6390f9e 0x251a51fc3b1077a 0x26e623a82b51372) (w 0x1b02528c55d1405 0x49e093823d09fe 0x14c24dec4fb1379 0x62611f82590312)) (q (w 0xcac0628881041d 0x299606e81149103 0x1dfa208c4110251 0xefc370477f89da) (w 0x1bd605986f48dc3 0x20fa4f5c3c713d5 0x1564073483f8ab2 0x29ae19c8aaa81cf))) (q (q (w 0x64253ac387158d 0xccc55a419189de 0x1ca619a8728953f 0x65a041c89b0105) (w 0x13bc266419789ea 0x1cfe18c873e899b 0xdea44dc4d714e5 0x14143fd437b8532)) (q (w 0x250622c89408ff7 0xb42285c50b12d5 0x29f409442d187fe 0x80e101854892d7) (w 0x1d8a0c0c4f10301 0x29439249f193e2 0xff450d80f894e7 0x5e400e895a9437)))) (q (q (q (w 0xcac15983a90f32 0x142431c87cf0ff2 0x108c0d48818803b 0xf6c1fa41a9897a) (w 0x131c16b4799876a 0x17d62fa863892b7 0x274106895b04bd 0x9dc20d85b90146)) (q (w 0x744db863f0c72 0x76062832b0a12 0x1a4212fc317061d 0x210213bc6870876) (w 0x2106465800f008a 0x288a4adc0090c25 0x12fc27e813f0152 0x141c07781d903b6))) (q (q (w 0x56c1048a2393b2 0x16e444e81290296 0x141c07785090c7e 0x98c2ef4a7d8c92) (w 0x4fc52d42638c5a 0x12fc0bb84fd12be 0xf4c13181db1446 0x4a40728a7d1456)) (q (w 0x27641ff840101de 0x141c44e8649082a 0xbdc28b863902ae 0x142431b87cb0fbe) (w 0x177e195801f1392 0x13f44af813f14b9 0x76c131462d87fe 0xf4c31684bf01ca))))) (q (q (q (q (w 0x177c001815d1456 0x55c3e587df05ee 0x145c28486390c6e 0x19244e48401082a) (w 0x7c1a080ef13b2 0x274a25fc32b0a0e 0xea44db8263010e 0xcac4198347054e)) (q (w 0x21e22381570ff2 0x98e15d83d30aa5 0x21a2efc32b0191 0x145c31c883304ba) (w 0x18dc3ef87cb05ee 0x98a043c32b0a12 0x15b4043425d8a3a 0x55c39d825d0192))) (q (q (w 0xbdc3d085170c72 0x142431b87cb0fbe 0x209c00f89f10656 0x1d6c00e40878876) (w 0x203c04387590e4e 0x7c4f884bf094a 0x7c3b4401d904e 0x93408040878ef2)) (q (w 0x9c1024263878e 0x10fc3aa40278152 0xa0457084bf8f12 0xa743c6451d828a) (w 0x14041ff8191001e 0xc6418f8aae8323 0x199605586648e4f 0x51409f87310351)))) (q (q (q (w 0xad44d383ff0a0a 0xbd41b3478d89fa 0x1c4217ac0c51366 0x26644d943678422) (w 0x11a2407c41b0832 0x17fc51a81570346 0x118c1e983d5018a 0x741b3876088d3)) (q (w 0x2a021b3c9b503b6 0x175c0ab80530146 0x62440d45d79462 0x17fc2e487cf02ae) (w 0x53c2eb89b30c0e 0xf541e9814d02a2 0x3141958463041e 0x14c05180d6829b))) (w 0x131c0c4874080a7 0xa7c1e303c2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1824004582758588422),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,85771705958532),(12,770030744659466993303550083092),(13,51177306242105847302383458256748167174),(14,8120885333),(15,16979255381),(16,129659803073003585993244677),(17,936845489248256133),(19,4949502211336056610950438148186246),(21,15302197369),(22,14228693133),(23,990910679572848773),(27,103374595819432220255485959),(28,262474118076930293647676858374),(32,1108012517093875847),(40,1787969188669833225),(41,1261054627659563013),(43,1117018059967357001),(59,6494042131301458346120),(65,68727060881461),(66,155037179535383),(67,1139536064413335652),(70,4685803661178187157829537433280644),(73,12081062043),(74,117661972979867),(79,125359358550057),(83,6247244631740855176926266120110086),(84,1080963426908545158),(95,1540287703248609299),(99,1153060608063275196),(100,1540278906820042759),(112,9224371956933029240979),(114,67),(115,1139547610023633084),(116,8892253978219175354504),(119,16644964520),(124,76170444013856571673182348),(127,7564052382712138514580),(129,557121078272726585324201902213),(141,1153054011194450085),(142,116561924366501),(143,75264340174670879870623957),(144,1139543211977056432),(147,117108928127037),(148,1966243),(150,3726512548007385628713),(151,9335047913926496157736),(153,10773132750418941878276),(154,10773348927599370633253),(155,10773348923201055662084),(156,1040433780048076967),(158,139103724535895),(163,810742502202318980),(164,1026915284316102788),(166,421970906644114275236203774946728854495250),(167,7708107968795620274442294767443972),(171,15385147574503235821645),(176,105014636109975),(178,1950091627557437481),(180,129757741752483),(186,1769972931565568044),(188,1711436585126027349),(191,8449599696438547423365),(192,76171514150221969146683555),(193,20805214246),(194,102266259734690),(195,1139529467276009619),(196,1711543788650840109),(197,210023567122598),(199,1878069770868924493),(200,75264524642111616764641415),(201,105016045478050),(202,349852148866651581191082690796977967628424),(203,76473450461726243993059496),(204,102266662445202),(205,9076784491345179041942),(206,8449626698792509481108),(209,170427591024662),(212,609139345890752032264712487080),(214,72543223797123918272233608),(221,68725785681942),(223,1842034377115516977),(224,77380587498728999716487330),(229,8892168410377017901201),(234,999908530361458823),(235,76473450376144106573209652),(239,252559716987521837668862312452),(245,138555311210682),(247,11363685274753373192237),(257,5192923327529778987907505672716469),(266,139102516093015),(271,15495814494059871223834),(274,210014841978902),(277,999894785459404942),(279,9445746394417134690449),(280,9076897086833086128283),(281,75564874335441879278280861),(285,75566055071188231870718099),(292,851279847053607069),(293,9445872508950931742893),(295,1139514621251829917),(296,9150598493085333971064),(301,80273342496835),(302,123324527390593884409659458),(303,72846562295392469364818062),(304,3791296842547965798876687812898302277837701124),(305,9335065910729531097228),(306,887298196832829572),(307,896305396087570564),(308,950348591616016516),(309,124804368744580),(314,56494339979131811446129347815173931014),(315,15436316793),(316,837766848812695697),(321,116561924366468),(322,125358017388676),(323,125358554259588),(331,12027736546106405347334),(333,74357129229057803783684231),(336,9445746397715736461364),(337,126457663250566),(338,589328980125787105439928926342),(340,115466326014411075037618198),(342,136347495833701),(344,2271773491464582780508344156209156),(346,1099008066954502340),(348,9445872513900143747292),(349,15053020595190753755202),(351,923326993851793540),(353,9003002020299303198868),(354,932334193106534532),(356,1878047778421571637),(357,986377388634980484),(358,20805115957),(359,119860593524899),(360,9187559539626887987366),(362,8892407117650882560162),(363,15385147574503101579341),(365,126941195970631135958433804),(367,1121518367436087494),(368,1099004218328096973),(369,1117024664419237961),(378,6936846558568128991572802887286790),(379,14094852772111974023247),(381,128452427041132916653998094),(385,1085494519158989007),(387,136355549855864),(394,33853834064321745236099138),(402,66498779202507661324034109),(408,77380403053828803833544916),(415,981902380739747986),(424,7674633757517367353480),(425,4401810305995681375456423547379846),(427,990910679573102740),(431,8412652158497456267406),(433,767597181818255697933941399602),(435,1396208799056568392),(438,9335137994716412027049),(442,118211795648564),(443,999917878962077846),(445,8523413694331284504783),(446,125359358795849),(456,1531276106215890964),(458,8523368657784918950023),(459,9003096602489420095684),(460,657599221734514729),(462,604187585475324561788092661965),(463,1040457422433755271),(464,32988905996308),(470,32039965719555534293139522),(471,119688268305299409180672066),(499,125359358877769),(510,138554573168781),(518,129757741613220),(520,139103590449315),(521,1139536064345866327),(530,130857387475110),(531,9076879075184429613254),(532,1026939476591943827),(538,8449626720235536687237),(540,126451421085737),(544,15301812337),(559,15385039467770274086965),(560,8302003224201131188381),(561,8389378135),(562,309521886043794948981476966473),(564,56996938175777286296867056325348573242),(566,63140865403075485556377005533702864942),(568,1711436586065633325),(569,13429734148748914294828),(574,633901773675301922482066571421),(578,136901278269492),(579,1135039063399170220),(580,1135037413527748780),(584,126458870407241),(587,13503521126143398363185),(592,131957436039342),(593,131407076245678),(597,68727060865084),(600,72846599242925462586622168),(603,14966300759),(607,15436873769),(614,77380587629366377950445736),(625,9076770979996205965462),(645,9335174033409237024981),(647,36876406926329292692013126),(654,75264081888719851767242793),(659,140754200223957),(666,1711436585126035516),(667,114856402354971225879183420),(676,1153060608667254972),(678,1387155418501308469),(679,1720443784716410974),(689,1751936540138848260),(690,1135032458745028649),(691,1787965337157812228),(692,4612100396326377136148),(693,277331515939669825596911108140),(694,1842018981268070406),(695,95668787273862),(696,15385147558008749203476),(697,1121526064957112516),(698,15237560077027937501210),(699,51509735027119074660946957828498800644),(700,3547445),(701,1153045214430691535),(702,3318029),(704,16107503737),(705,3514649),(706,3547417),(707,3186971),(708,3219739),(710,3252517),(712,227064654274647),(713,9076838540038265684103),(714,15385134029617613914138),(715,139103523545188),(716,1783483730447679532),(717,1819512527466643500),(718,1842030525603495980),(719,9076811514592278274198),(721,1261055729318830100),(722,15089941082393800966184),(724,131956697989193),(725,68725651447861),(727,1117012568181407864),(728,77380550699847784177729740),(730,1540402052927774742),(732,3547447),(733,14499618272979467206722),(734,9076811516241478590662),(735,14942340130748496445506),(736,80273342496875),(740,3547457),(741,8892344050210917417096),(742,1153060607123431581),(743,208915598770235),(744,131948308373576),(745,1711436586065690677),(746,3252551),(750,1139543212245663940),(751,1540278907021369351),(752,131956831199304),(753,14610298737421724516418),(754,3252585),(755,1153058410180837587),(756,3318111),(757,981897982156013608),(758,1026900988382969956),(759,15089936610131060293671),(760,729663412976517192),(762,13909408032113662918716),(763,1080989261605969961),(764,131956697530441),(766,3800443658184346378260),(768,9076798002144061571207),(769,1697925787183579189),(770,4501501001627026997318),(772,123156577427529),(773,15302656168),(774,32040039506532928642973762),(775,954843394345042004),(776,1134987379439861884),(777,131951194325124),(778,963850593599782998),(779,3416421),(780,3449191),(781,1035908187637710950),(786,2271904730338006202848682145497134),(787,123155101302916),(789,810728206269186100),(790,8523427202928861323396),(791,80273342496840),(792,68009752131199995640766599),(793,138548934582325),(794,15302156409),(797,1139547611433017559),(798,1139534415213011092),(800,29058949142),(801,1697925785841057845),(803,999896434726846606),(804,16108011641),(808,3137845),(809,633901773527669425848832401617),(818,9003002018649833971859),(825,12544348975607361216585),(830,9187478468785342161058),(833,5192923325111779774727307115536533),(834,1035926876180766772),(842,11438089342065642848309),(846,86871217586308),(849,1135039063399170237),(850,3121461),(857,563012082740985904),(861,8892398122548000759940),(863,5111776360372363224598542533501083),(865,21476286524),(866,9335178535360133562461),(867,10604191845),(868,9076883578782177681577),(869,1013428127954018461),(870,8120606758),(872,1121517267924459668),(874,75263823593770421912248452),(876,74357756490422700509298822),(878,135255434117283),(880,1139534415615606868),(881,125358553636948),(882,1139536614974202029),(883,76473634987712128990503090),(884,136354878357556),(886,9187491976835109216406),(890,959353042293014580),(898,12544240880419607224340),(903,77380144799411771899838671),(911,14020088513050138288205),(915,1013429776952729672),(916,9224371956382870790301),(918,138546787590245),(919,15238118617401183158359),(920,116562259910788),(922,25637544058),(924,16107962409),(926,8818336396984582242440),(927,76472860107361394892087380),(929,77380587539282836839481501),(931,15384967400829514850324),(933,1116972980930379896),(935,1139531116677685405),(942,175929444237353),(951,9003042556543971532949),(959,1139547611097522392),(966,596759038729724023150615363765),(972,9445746396065931976861),(977,8301958174457539494028),(982,1711436585125773371),(984,1103503968993730758),(986,59847953106111429574983815),(990,12618036868861838114889),(991,25636610142),(992,1040457422299537541),(993,114860497212369227316109380),(994,92368641335345),(995,968373436358566035),(996,169330495422517),(997,3383639),(998,3383607),(999,3416445),(1000,633900261816956547207403921528),(1001,114859317089171251877290004),(1002,626466879220458553219195666564),(1003,9003042556543501901988),(1004,76171182104325592368906373),(1005,20804182038),(1006,3394592769464282193940),(1007,3383679),(1008,3137917),(1009,134702322122872),(1010,1153060609405583580),(1011,9445872508951535780027),(1012,76171329727819428086251716),(1013,1139534415213011124),(1014,9224493560170953719986),(1015,1139547611097399511),(1016,1153058410315129045),(1017,27716960350),(1018,1139514621721690274),(1019,47834460553269),(1020,3416405),(1021,69823657410009289765150852),(1022,102767107193236858792738836),(1023,210015110414430),(1024,3449173),(1025,25692699239112873404039188),(1026,8117540287063797440645),(1027,1157563659410440304),(1028,25636610158),(1029,563012079855247380),(1030,563016477431971876),(1031,549495785227173927),(1032,139103322218580),(1033,169330495365156),(1034,136905640345652),(1035,9445872508951536042172),(1036,9076870067985174610088),(1037,262470492037476332793191841836),(1038,633900564528076347923328893142),(1039,604183655986736918782690312340),(1040,5192923329041010049397686181052573),(1041,7674561686727914750087),(1042,3416373),(1043,15503138903),(1044,98966516703367),(1045,1026938368556605481),(1046,3514709),(1047,3449209),(1048,1099005318040944804),(1050,131956428562533),(1051,9445872508952140095696),(1052,25636356147),(1053,77380587521269540660576461),(1054,1139547611433017560),(1055,1139547610023633044),(1056,549710062575035626820455342230),(1057,27717918814),(1058,1391681012522254396),(1059,208915598639164),(1060,1026940575633998021),(1061,208923115102268),(1062,138555311251631),(1063,3121463),(1064,25568886822),(1065,563000534983131174),(1066,74357940935341591244529842),(1067,1400688211777126460),(1068,169328817643540),(1069,209460992057364),(1070,1474601),(1071,3449175),(1072,9445818463006959673489),(1073,40546017948455235769150623125876261015),(1074,5192923329041194566386265514852509),(1075,1711498158918287452),(1076,8117526762517597233299),(1077,1013429776952729733),(1078,1855551774141546556),(1079,9076838540037863366854),(1080,169328817643556),(1081,16107118633),(1082,2539539),(1083,1139536614974398628),(1084,20804182054),(1085,1062184593451192378466970550292),(1086,1031444175731146949),(1087,3514711),(1088,47834460635174),(1089,25637642334),(1090,562997787882020937),(1091,8301958157414907936913),(1092,208915598770268),(1093,8302021208909404094606),(1094,74357793383910848532627591),(1095,1153058410315161816),(1096,65894242622850078675615876),(1097,131957435981998),(1098,1108016365720846513),(1099,1080981564085051433),(1100,1711436586065731629),(1101,76473819441644812828483746),(1103,131957436039359),(1104,9445872508951536099516),(1105,1080989263283986504),(1106,1026919676791791668),(1107,1531305793096949828),(1108,1135026966690889852),(1109,131956696752169),(1110,16107995177),(1111,1026913081601105960),(1112,29058850869),(1113,1139537714687090857),(1114,131956697530440),(1115,20737663086),(1116,98966516178965),(1117,1026919678670872628),(1118,139103724937379),(1119,1035947774888738918),(1120,9445872502354264948909),(1121,1085493419445756077),(1122,391859901523525685),(1123,134155788198051),(1124,117655328178217),(1125,117661570228358),(1126,131955623788628),(1127,9002984002601855197205),(1128,1031448573777313925),(1129,1135039055814795305),(1130,1076480171736342663),(1131,125358553333801),(1132,125352446582884),(1133,131955623403604),(1134,125358687567913),(1135,1080989269256486985),(1136,1080980464439205929),(1137,123156577525833),(1138,8117553784115361456276),(1139,9298280544155325767721),(1140,999886538451083406),(1141,1080980465580146761),(1142,9076811516241478590614),(1143,47832782774292),(1144,9150242659781671723049),(1145,8523404687681584226503),(1146,8892267488468435869832),(1147,1121523316177813670),(1148,8523409190731657134287),(1149,9076811514592278274246),(1150,9261373541367915528358),(1151,9445818456959444779215),(1152,9445818456959042117839),(1153,9445746394416664912029),(1154,9445746396066469306525),(1155,14020088513050473963580),(1156,8302016732799110881332),(1157,125358687854678),(1158,626464157218722869561510830228),(1159,15436029993),(1160,20804460597),(1161,1080981565830127687),(1162,609136020532996765652402487430),(1163,136355549446196),(1164,594280438199043157025853948038),(1165,71939277558301698171330705),(1166,1153045214430691423),(1167,68727597793372),(1168,20804427798),(1169,1135032458745126981),(1170,9335052420825128099997),(1171,73752592536779443454517405),(1172,9335025395928627847325),(1173,136355548954665),(1174,210027525054511),(1175,6383334645262242160775),(1176,208924121587772),(1177,1711436585461653564),(1178,114857251049340192068108348),(1179,9003002018649834405909),(1180,208915598639163),(1181,1139528367697362984),(1182,9150553421901131186296),(1183,1720550987703746607),(1184,33854018585804027250196524),(1185,1139542110049312935),(1186,9445872500154973249752),(1187,1139543212379906212),(1188,108312969494662),(1189,1026940575633997924),(1190,60479716868155),(1191,8892371093253319286929),(1192,2271899778577775274351287710793772),(1193,9187469461036398715076),(1194,981902380337037398),(1195,208919893876828),(1196,1139531116745236676),(1197,8855419053362740609158),(1198,123157382602773),(1200,1117019159478968393),(1201,73752887684684622807072900),(1202,15436415097),(1203,131957436039345),(1204,126450615779369),(1205,77379554490087315441213597),(1206,11363649242107861958661),(1207,846820508517993654617098493974),(1208,810733704968315012),(1209,1026919677798555669),(1210,609136020754362200886062203079),(1211,9445746397715938083029),(1212,4949472500775113761823840569344148),(1213,36875853429412795251048468),(1214,32988905996310),(1215,9445746397716005118097),(1216,9076838540037124849798),(1217,138555311235258),(1218,604186376475573839181181763732),(1219,8117490733720443977873),(1220,8892267488468435869836),(1221,16108011561),(1222,126455112409128),(1223,16108011688),(1224,77380587593326032837787810),(1225,1121514519011033236),(1226,8707894651365021622478),(1227,8302034751047588880529),(1229,9187519004481194483847),(1230,1035945569623392329),(1231,8302021238598835544212),(1232,1139547059529613432),(1233,1080981566433968201),(1234,15237965434532391477332),(1235,1099008066954502308),(1236,1121526065091354820),(1237,9076770979996407218326),(1238,16040583354),(1239,8389599342),(1240,9445746396066469306581),(1241,188022327492678),(1243,544983389372465174),(1244,76473561187227784720392404),(1245,8781690634858308878470),(1246,75566940564456010818404530),(1247,12618036865013211799574),(1248,73753182891143742128226472),(1249,1153058410180960472),(1250,9003002018649834406021),(1251,9187469459386929922181),(1252,138554572243065),(1253,74357461301979076927676551),(1254,131956831363145),(1255,27716730967),(1256,2793783),(1257,262470492295739760873408970758),(1258,1896066026362781764),(1259,131949516423269),(1260,16107995257),(1261,74357940935338842264133787),(1262,9334710100518767632471),(1263,1121530463808921815),(1264,20871856238),(1265,169333179981877),(1266,9003042556543971393685),(1267,9335174021313602404500),(1268,9445818456959444811921),(1269,9335137992517186986129),(1270,7584145475),(1271,116555816689748),(1272,138553901154425),(1273,8449563661043385147557),(1274,15302656121),(1275,1121523316177870989),(1276,76473782561670216627486877),(1277,9335178530960543547549),(1278,1139543212245663908),(1279,1878068121400131637),(1280,9445818456959444689053),(1281,1153058409308528856),(1282,9445872500154771898583),(1283,1711436586065559597),(1284,8523409190731656716435),(1285,1153060609539760344),(1286,262472003526792244406432153644),(1287,29058629680),(1288,25568968752),(1289,136347495751781),(1290,1022438075987951764),(1291,123159933731020),(1292,1117018066276122710),(1293,76171182140351088638009492),(1294,56494339979131811446129349467662991366),(1295,549710667369995814319500083332),(1296,9298289548613520146631),(1298,73753182891143744275972293),(1299,210014909112367),(1300,9335034403677772824780),(1302,1108016365720846471),(1303,9335137992517187502287),(1304,262474119257666047147497807878),(1305,210015110439015),(1306,6957176013218409842229331643351088),(1307,73752924623188422783451269),(1308,93098061459272188368846852),(1309,1121527164602982598),(1310,29058572310),(1311,8302030245798761267240),(1312,1540401502702059542),(1313,25300754502),(1314,9187491977934352736390),(1315,1139534415213011077),(1316,9076883578784056729766),(1317,9150598491985956544632),(1318,9150598490336890331256),(1319,9335137992517053251729),(1320,9187564043226515775704),(1321,9335137992517053178015),(1322,9335178533710396661980),(1323,77380587539285585618550941),(1324,609133602681357510002217107588),(1327,14094420484831191548026),(1328,262470492295739762522475110406),(1329,27917697046),(1330,8191210155471250104462),(1331,1013431426018943123),(1332,623995533130296754883110994052),(1333,9076811514592278274183),(1334,210022761750653),(1335,1139528365549494324),(1336,609139345632452554493869236386),(1337,1135006070466060309),(1338,9187491975735597891741),(1339,1261048029314711559),(1340,1261055729318658055),(1341,9187577559523090243800),(1343,32947139713126520442175554),(1345,770030744659466993303550337046),(1346,7768410486155936720075274322067462),(1347,5071218964876397398796687138766994),(1348,563012082606768169),(1349,76171182140351089174880404),(1350,2535563671855448907461402672087084),(1351,9445818456959310561485),(1352,8377402763489958140783750340296726),(1353,9187519004480455884934),(1354,9335137994716412084388),(1355,14020088513048997437500),(1356,1076487318427394198),(1357,1121523316176773159),(1358,98963630645300),(1359,8449622213886928781460),(1360,657599221734367273),(1361,126457864577158),(1362,1117024664285020233),(1363,9076838540037124849815),(1364,80273342496881),(1366,9076879075184429351078),(1368,114860497212371975625351241),(1369,76171514213280611340910808),(1371,1117019159479066697),(1372,9445872508949925068945),(1373,73752777022235678772707524),(1374,126459139850281),(1375,9445818463005819134127),(1376,810742502202318983),(1377,127001042673703),(1378,1035953265332265001),(1380,9445872513899338244253),(1381,1540298698364862486),(1382,74357756490422700509298821),(1383,3726634162791054123028),(1384,626466879220458553219195666567),(1385,1035920280855846952),(1386,77380587629354832205881492),(1388,1076479072627450006),(1389,995412629462950021),(1390,9445818456959042101453),(1391,75264524615086170844102863),(1392,1121523316177797284),(1393,13909876463652198326292),(1394,69219231389185426411004063),(1395,990910679572979859),(1396,1035926877925613620),(1399,74357793383910846921818280),(1400,123615875171910763841863701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693017,get4 s2693017 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693017 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1daa0f1c31f117d 0x1cfa2ebc01f042a 0x1cfe1e383f9120a 0x1d061e38a4f0c91) (w 0x1564419c6490f4d 0xf1c5278905113b 0x78a4afc01f0ef6 0x22741fc41e38632)) (q (w 0xf1c527895f03c6 0x22741c28832913b 0x1ac2419c01f0ef6 0x1dec41989eb07be) (w 0x36c0884833803e 0x15643a087a6913b 0x20cc3b583810e7e 0x1640ac816e8e7f))) (q (q (w 0x91c109840704f2 0xb2c0738a570a86 0x194c058852112b2 0x293c3328ad503c6) (w 0x15641c383f90b9a 0x1cfc3bd82150f4e 0x1b7c419876b09ee 0x83a0f1c671078e)) (q (w 0x53e072820b029e 0x36c07b81930229 0xf6c4bb424791d2 0x13de1ef86b884f3) (w 0x16d239fc9110f0a 0x3142db887f07a2 0x20522dac7250e7e 0x1cfe2788775014a)))) (q (q (q (w 0x1d8a3a0c9750f61 0x20ce277879f0862 0x13c031810301f9 0x18cc06b8679074e) (w 0x160c3fd834b046a 0x16dc35c87f908be 0x1bbc3ed84f70b66 0x13c43ba84ef0f3e)) (q (w 0x248c3b18815070a 0x18ce278877509de 0x1f2c39783631365 0x76c2fd85f30b72) (w 0x18cc3c2832b0e0a 0x205426984cf0ec6 0x13c43ba84ef0f3e 0x17ee195870486c7))) (q (q (w 0x1cfc41983630f51 0x135427b837886c7 0xd8e1c284cf06c6 0x17ec2db8a910be5) (w 0x1ecc3b18a7310f6 0x1f8c26984cf0e9a 0xcac277879f0a0e 0x20540ed84f10eea)) (q (w 0xd8c41987a90f0a 0x1e1437686b886c7 0xd8c05d84d5018a 0x133e21b876286c7) (w 0x1bbc33e83c10d35 0xbb4040463389ee 0xd4425088a9112a 0x21ac272829907e2))))) (q (q (q (q (w 0x16c2cf837906ee 0xd2a176c6ef0ff6 0xc41d388311246 0x4ac11a80f701fa) (w 0x204c3e4810300c6 0x16cc41287f90d36 0x16c17680bb0416 0x1ae426787a90ff6)) (q (w 0x1294319877514e6 0x140c0ed83630dde 0x84439284f7070a 0x277c3dc86790e16) (w 0x4e40c5403186c6 0x184421b892f0f52 0xcd439489c70a4a 0xc7c18c87631152))) (q (q (w 0xe1c1e083f10cca 0x1ae42dc865d06c6 0x1c9448886790d36 0xc43c282110b6a) (w 0x100c00c41038e16 0xcac53988130692 0x20943fc81030eea 0x1d343d989110b66)) (q (w 0x1e1406282110e4a 0xfca081c70b0062 0xe1c2da869b0782 0xc43c282110eea) (w 0x40e3858103100e 0x1d8c43d85b71221 0x1e14062810314e6 0x1c2c10887250062)))) (q (q (q (w 0x1ee2018c74d0f66 0x40e22887a914f6 0x42411a86c300f9 0x19c44383c50202) (w 0x22a433c869b063e 0x168c1ed83e10132 0x273c2e1857f0d72 0x234a084c03107a2)) (q (w 0x10fc08142ed94f6 0x40e018877509e2 0x10fc3d4881505d9 0x2a0c48842ed8062) (w 0x1ecc06282ed0896 0x40e08180310e9a 0x23dc035815f0455 0xa2433c8981154e))) (q (q (w 0xffc280887f1366 0x131c0a58a5e85db 0x16dc32d820b041e 0x140406283ff05da) (w 0xcac3d485650d72 0x40c1c38775087e 0x40e084803102c6 0x1d8c08189df0f09)) (q (w 0x1d8c47384510f72 0x743dd40318062 0x29a2081c7930062 0x109c4c082bd0006) (w 0x232c4c0410987fe 0xb409d80f885db 0x13bc50d89a90816 0xcbc4e9435187fe)))))) (q (q (q (q (q (w 0xcb61a58347065a 0xde61d483ab0629 0xbbe0cf82ef0911 0x1eb2201c2a311f5) (w 0x1192244c2391422 0x2022232c46f0756 0xa2421284cf8916 0x12142ff865506d2)) (q (w 0x181c2968a0e89ef 0x4cc2648369080a 0x5c40d1820b0516 0xeac0ef858f0576) (w 0x27405180010ada 0x22943fe83450ce6 0x1c64062870d0e3a 0x133c2604133890a))) (q (q (w 0x1c5c19181d30aba 0x121443f865b0cc6 0x1fc409987128347 0x1c5c32e855d0b72) (w 0x109424585170aa2 0x68c1b480c90512 0x1fe42808415090a 0x3140a584f70c2e)) (q (w 0x1f343e58a408193 0x289c51980388267 0x145c3e687df041e 0x1c6c47b82848347) (w 0x2a744a98049008e 0xfc418f89091116 0x1ac00183870782 0x57447b8718880b)))) (q (q (q (w 0xa2438886850886 0xcac51a8369099f 0x118c1e884050e26 0x1bc4062870d0e3a) (w 0x198c38b848510ba 0xda2296c6810d42 0x3141958463146a 0x1994192862a8acb)) (q (w 0x121427883870782 0xaec57880d6864b 0x1c4c2b28ab10556 0x118c1ea83d3064a) (w 0x1c3438e852d0e22 0x198c38b8485018a 0x15fc32282570d02 0x177c38945658be6))) (q (q (w 0xc9438887cb0346 0x8fc12b852d0aca 0x2174062871d0472 0x1a043318717090a) (w 0xa440ab8a608347 0x83c44085b30032 0x1c6c1ff8a930296 0xd843868711086e)) (q (w 0x68c25587190a2e 0xf4c1ea871d018a 0x21b212bc48508c6 0x14b426784ad0266) (w 0x68c062851704ae 0x68e242885d0de2 0xfc437a82c31211 0xf041c384f1080a))))) (q (q (q (q (w 0x1a040d18713096e 0x121438b86630d42 0x95e13e83568347 0xa8213eca8d08d9) (w 0x12141c3846307a2 0xb0e0d187210aba 0x16e420b865d0aa1 0xcac407820f1102)) (q (w 0x15b443d4325818a 0x16fc30e84550522 0x16e40ab865d04ba 0x101628b85b30b6e) (w 0x13dc06481571461 0x83c0a5803d11ee 0x58c3868289080a 0xf54062832b0e42))) (q (q (w 0xc9438d846307a6 0x141c38e84850a2e 0x15440f085ee807b 0x196c0c4820b04ba) (w 0x170c32285b902ae 0x220430385ff10fe 0xf5401e83690266 0x68c386851708c6)) (q (w 0xb0c389832b090a 0x72a01ec0c50e3a 0x217437840c983a2 0x3a01ec03d0347) (w 0xc142d841cb876a 0x1c541ef86a083a3 0x1c541c282a1007a 0x277a12ec55d007a)))) (q (q (q (w 0x13543a042a189de 0x192c19489d48587 0xe9c07b852f0d7e 0xb413f84670d46) (w 0x2b84205835104da 0x14a43fd814113ca 0xffc27783850a06 0x1a841ef868115d2)) (q (w 0x145c12e87210d82 0xdd43898711090a 0xf601e87150346 0x14ba1a8c0010b35) (w 0xf445d4369951a 0x1c5c12e87210e22 0xccc36a8962807b 0x25404984ea84bb))) (q (q (w 0x25627d89a68127 0x1ba2202c03d122d 0x65c40b446d807a 0x68c0e98662832f) (w 0x68c09081d68347 0x1c8c38b8a6f06ea 0xe4413a41a3807a 0x83c06984cb0182)) (q (w 0x21d44a081a70412 0xea431241d785f2 0x5ce0b989390756 0xbe40b981d70e21) (w 0x1f3c3ef81890f7e 0x18dc2e485b90ff2 0x14244d7863f0c72 0x209c38a83750e26))))))) (q (q (q (q (q (q (w 0x1c740d187250a2e 0xf439184a50e1a 0x29da01ec46d082a 0xf420241a38182) (w 0x75e2ad8836807b 0x9d61d983c312a9 0x26c21bac3ff1185 0x7842ca44058702)) (q (w 0x1da2242c51f08db 0x20ea255c215003a 0x88c04b44ad8ab6 0x252c0c285ed066a) (w 0x43c037806d00d6 0x89c0c244cf8db6 0x434036894b0e52 0x19c03286db00de))) (q (q (w 0xf6c1f0894a821b 0x33406585ec89ef 0x13dc3c3451f8ef2 0x4342b2c1150a5b) (w 0x18c0338065099e 0x1e72086c0ed01e2 0x267a267c4ab107e 0x163e18c894b050a)) (q (w 0xa142f6809106b9 0x13fc2c7807f007e 0x1943c384cf04a6 0x3d4078806300ce) (w 0x1b429681110a3e 0x4340c9822104aa 0x18c03386db01da 0x1ce039830e8123)))) (q (q (q (w 0x1fa076c3c10f0d 0x1e1c078c3190c62 0x4362f6800f007e 0x24403680ed10d2) (w 0x94e06f806700c6 0x1fa039c04300e5 0x6ac039804d05fa 0x94c08b81b1036e)) (q (w 0x3ec2f680df001e 0x18c03380ed10d2 0x2392026c06d0122 0x14b402642538772) (w 0x3b407d404d80ce 0x1b6c026818501ba 0x1592026c09100ca 0x17b403580eb00ce))) (q (q (w 0x246031804d0156 0xfc411283870f39 0x16e4245865d0f0e 0x2ec4a587db061e) (w 0x14b408881d50e52 0x1d40d58185045a 0xf407580f300ce 0x2ac2f6806b0166)) (q (w 0x1b6c0488063009a 0x29d43ce407580ca 0x1d5c1428335089a 0xc64191894b0f36) (w 0x44401f807f0f0e 0x17b403580eb00ce 0x1d4031804d0156 0x14b2026c0670a5a))))) (q (q (q (q (w 0x3d4119407580ce 0x17b429280e103d2 0x1b4035894b030a 0x19c03286db00de) (w 0x612048c07500c6 0x45c06f80db021a 0x1b6c048811514ca 0x1d4031806700ca)) (q (w 0x1fc18c87868123 0x6144d681ab00e6 0x21ec14b40738db6 0x28342ea856d02a6) (w 0x83c2f182bb1366 0x1f3c16b885f0312 0x195c32d85c90b72 0x122c2a8865d0caa))) (q (q (w 0x118c18c83d3061e 0xcac3cf87870a2e 0x2ec0668779003e 0x5f410e81d50456) (w 0x1cdc3cb82f300e6 0x11a44b74073806a 0x15743cd84270eae 0xcac39b87970f32)) (q (w 0x1e7400f879f0a2e 0x25ba070c787003a 0x12843ab84690856 0x6407083230f36) (w 0xe9404c84db09ca 0x874110822d01f6 0x1d439b879702fa 0x1e7c28b832b01be)))) (q (q (q (w 0x1da43c383b5003e 0x19c4a58091009a 0x7840c4827c81c3 0x21ec10585c70c9a) (w 0x200416d40eb8032 0xaec1d7846b068a 0x28c2b689d30ace 0x1e6c3ab80eb013a)) (q (w 0x6ac03f83110646 0xf5407081850342 0x1e7c3c3851708c6 0x11c3bc801f0656) (w 0x2ec066803f0092 0x252c1c680df0222 0x1cdc3cb803500e6 0x1343b4806700be))) (q (q (w 0x1b6c032809100ea 0x17e28b8324808f 0x8ea039c01f0f3e 0x1fc18c88cb11fa) (w 0x3d41218193135a 0x19c0b0805d12f2 0x1404108808f00c6 0x17b436d80730f2a)) (q (w 0x1e744b984f300c6 0x23e3bc8787003a 0x15440d380eb1281 0x171c326865b0312) (w 0x7843ab807310f6 0x23c00c820b041e 0x145c23183d307aa 0x32c3bc801f0f3e)))))) (q (q (q (q (q (w 0x23a406d81110176 0x1cdc3cb80470bda 0x1d4031804d0ed2 0x3cc1d240478122) (w 0xcf41168229012e 0x41c4a581850bda 0x42c037806d00d6 0x18c03a8091008e)) (q (w 0x11e36d806500ce 0x174c17c84a912a1 0x193c3df855104b2 0x20942bc87df0b8a) (w 0x2a64562404d8b4e 0x1643ab830f0dfe 0x1e427b803f0086 0xf144a5806f0632))) (q (q (w 0x344323403f876a 0x1b6c27b807d048e 0xf144a5806f0632 0x10e1b08047076a) (w 0x1d5c53280c90bed 0x91c2f6805b0dfe 0x1e436d84f700fa 0xf144a5806f0632)) (q (w 0x9a039c047076a 0x86437684f309d2 0x3dc06e81050192 0x16ac01e80730326) (w 0x9402d80430ef2 0xf1c3cf83a70bda 0xc6403e824700f2 0xed44a5806f008e)))) (q (q (q (w 0xfc36d83c509ee 0x8543a94025808e 0xfe1de8256804f 0x10e3c281030ee9) (w 0x11e05880ab0c25 0x1ce10a801f0ee1 0x43a03ac5b91241 0x1a2203ec1130616)) (q (w 0x175c3bd408f9172 0x25e25587788123 0x121a055c00b1489 0x13bc570840b04f6) (w 0x7f408040c987fe 0xbac1738ae10402 0x2062065c3fd090e 0x3ae0bb80e18942))) (q (q (w 0x66437340ed890e 0x226c4dc82b881e7 0x26e426640f59166 0x41644a84c081ef) (w 0xa0c20581451381 0x232c15e87e9090e 0x108c210817702be 0x3da083c3ff1032)) (q (w 0x8dc2a640f789de 0xa0417589a88217 0x4361ff84350fb2 0x6e0f8809b0035) (w 0x22087c7390df9 0x131c2e9411384fe 0x4f42ac877682c3 0x6ae01887928327))))) (q (q (q (q (w 0x174a0eac01f0eed 0x29e4053421d8d4a 0x88618f83f8814f 0x23e41bb84e5154d) (w 0xe52115c29907ba 0x8fc2ce422d819a 0x5860b081f08467 0x8ee344801f0d15)) (q (w 0x1b4211fc8dd1275 0xed40044247879a 0x4f43a94255878a 0x2b6c4e2427d8ec6) (w 0x160c01b82f484ff 0xeac1d487cd0f96 0x1f242d585a70b5a 0x8f419580c5014a))) (q (q (w 0x27ca01bc01f0206 0x15cc20589db01fe 0x126c25781850492 0xffc27985011186) (w 0x3ce00280f281ff 0x12844c082bd15a1 0x270a14bc3ff1126 0x292216dc4ed0ab2)) (q (w 0x2b410242eb82b6 0xe0c1aa42f583ce 0x95a185c4f10666 0x2aa212bc00915b6) (w 0x91e12381870162 0x19140a587df14bd 0xc3e28b884710a6 0x21c2188c4430ea9)))) (q (q (q (w 0x7a43f6421d843a 0xc443c741e98a46 0x4141f5881c8623 0x41650183ff0a02) (w 0x84a0eac1d50ecd 0xefc41f8a030d06 0x29a218fc3870ab2 0xb40a282010f46)) (q (w 0xffc27789a90816 0x32c0bb8aee867b 0x13bc2808109067a 0x13cc10940cb87fe) (w 0x76c0b2433d94f6 0x6f4096847282cb 0x16fc312862302e2 0x15441c782d905f2))) (q (q (w 0xfe2096c5310f7e 0x9620b8c3bf0ca6 0x24c409641bd8f8a 0x594327865d108e) (w 0x8f40ed80e50a2e 0x18941c98574825b 0xb7a0b2c2f91282 0xa5a16fc29907ca)) (q (w 0x158214bc501093e 0x1f5c5704377895e 0xe4e4648780871b 0xcd44de81fb0a95) (w 0x4620fdc521076e 0x14c0a7439581b6 0x19142bf85b900a7 0x26cc09986070b86)))))))) (q (q (q (q (q (q (q (w 0x22420a7c32b018a 0x235421043af8012 0xd641ab84e5066a 0xd5c140860a87d7) (w 0x2b9c1088627016a 0xba402088228503 0xd5c1f584e5050a 0x1a3400180b312c6)) (q (w 0x140414086ad0cda 0x14e41bb43eb89e6 0x7e410087ed0816 0xffc27989c306b2) (w 0x126443e819083f3 0x13a41a789848323 0xd5c1008ae086ef 0x9141bb854a8857))) (q (q (w 0xd3c0ce81850ac2 0x13a419a81910856 0x23dc0af81f909c2 0x270c1f583ff1476) (w 0x57e140800d09e6 0xcd4305887d0855 0x8440af8281053a 0xd3e108860a8323)) (q (w 0xd3c1ff81f90845 0xa040af804b0322 0x804064415f8a02 0xb4419a817706b2) (w 0x246414e804b10fa 0x29ec0948ae707fe 0x32616d842b09e6 0x28ec446830107e1)))) (q (q (q (w 0xffc48c80c9084e 0x29ec0948ae70a02 0x19d2064c4f302be 0x154432e85c9037a) (w 0x1ec0a48205046a 0x2ab4245896702ee 0x109c022804b0846 0xc27985010082)) (q (w 0xa1415e82dd05d2 0x258c1ab84e909ca 0x3242798a7b0166 0x84418f81ab0a2e) (w 0x270a025c00302be 0x22ac33f407b89e6 0x12c53d81498d0e 0x57c10880c909e6))) (q (q (w 0xbf4437404b807a 0x12dc1f841918a02 0x2a243c041bd8356 0x8440de86fb0ef2) (w 0x8d40d584f314f6 0xfc10283af0322 0x13a427283350666 0x184c40280b5005e)) (q (w 0x13cc53d8ae70096 0x57c108831f0192 0xf040a4402f807a 0xfe2798a7b0422) (w 0x20643f6817d1305 0x140430986d903ce 0x6b432f404b87fe 0x14041ff804100d2))))) (q (q (q (q (w 0x67c03c865e80d3 0x2a6403481430816 0x10414e830d154e 0x21f447c804b145a) (w 0xffc08687e9069a 0x84428083ed007e 0xef41d884f314f6 0xfe03d83bf0782)) (q (w 0x1a32020c00f12b5 0x12e01e802f007e 0x225451680230c4d 0x1bc1af835b09ca) (w 0x1264356866d0636 0x140401f8429142e 0x260c3f6402389e6 0x189c0be81e7066e))) (q (q (w 0x285c24c8a2d1032 0xffc28086fd0a3a 0x8e01f82110046 0x8c034c4f31565) (w 0xf3405983b90796 0xf4017803f0096 0x299c1da80408047 0x4c020402f878a)) (q (w 0x884482822f007f 0x41c5668a688083 0x265c457804b87fe 0x118c1e8867f0cc2) (w 0x40c38386f70a02 0x1bf449d86f90df6 0x754034803c80f7 0x238403d40698046)))) (q (q (q (w 0xf427980230422 0x844228807a816b 0x32601e84f30046 0x1e6c2328a61159d) (w 0x53c14482910212 0x118c1e980c90f56 0x1ec0728501110a 0xf427985170422)) (q (w 0x8c03482db0086 0x1ec44b80b50656 0xf427982110046 0xa2408488ac816b) (w 0x1d6c3a98751029e 0x1a416d8043016a 0x844011850100f6 0x22d2034c03d09e6))) (q (q (w 0x44c570407b8422 0x8d406540b5828a 0x12241b440c98eba 0x289c44c848f094e) (w 0x17143ef87cf0aa2 0x145c34380c90b86 0x70c3ad80e50ac2 0x1d8c3a886f70ebe)) (q (w 0x13cc4e1821100f6 0x2134510881880f7 0x287c0f3833b0fda 0x4a42cf80b50c26) (w 0x266c28082110456 0x5f440c40c987fe 0xb043f68a2103d6 0xffc3098a6903ce)))))) (q (q (q (q (q (w 0x32e28084f30212 0x2d420582c101d9 0x3241b980cb028a 0x1584084822b1336) (w 0x270c108850107fe 0x1a403d85f909e6 0x1a601e82110046 0x13cc4e185590e71)) (q (w 0x156437e8069007a 0x84427989c300d2 0xcf43054069807a 0x1ee01e80690422) (w 0xb401480810cd9 0x102c57084b3096a 0xf441ff87fb028a 0x270c108833d0dae))) (q (q (w 0x84419e86ad09e6 0x7f4080868c816b 0xe5c17289a70402 0x66c50b847713ee) (w 0x1f3c35680530176 0x19542e485b90b0a 0x1e2c37e87bf0cba 0x1dfc19e81ab0ece)) (q (w 0xc0c27982110a02 0x1dbc07f4053816a 0x53c144868d1476 0x1ddc3b3878b0dfa) (w 0xffc02986dd0086 0xcf43bf89c300f6 0x1404108802300d2 0x26ca011c03d09e6)))) (q (q (q (w 0x16e442f820f1536 0x3142a8865d0cae 0x14c03a865c80a7 0x72a029c0c50aa2) (w 0x1a2a034c0fb078a 0x6144ed806900a6 0x122c24c849b0db2 0x8441ba85010dba)) (q (w 0x8c1c4876f0a2e 0x1a601e84f307fe 0x2b8203ac55d0209 0xc0fe840b0d76) (w 0x6ac03a86d900d2 0x14042ae821101ee 0xe241ff803d09e6 0xffc1c640698046))) (q (q (w 0x1fb4510810880eb 0xb0419f807503ee 0x1b6400584f30096 0x12e28083ff0422) (w 0x11fc1e181fd0a91 0x1484514407b90ee 0x2d60e08547093e 0x2d41d9853b150d)) (q (w 0x2b844d481f703fa 0x12c372807b0506 0x13cc36c800b0006 0x84428086dd07fe) (w 0x233400f83928017 0x144400581071276 0xf427985010422 0x2e03480230712))))) (q (q (q (q (w 0x1ab2025c51700a5 0xdbc0d881b3022e 0x28ec211881906e2 0xf410883ff0a02) (w 0x3f2029c023070a 0x1ab4346824901ba 0x285c4fb839705ca 0x126c0c281e510aa)) (q (w 0x14c08783750606 0x1b5c1ff84f30a02 0x8c1c2803d0422 0x844304400b8016) (w 0x2c3c38755007a 0x1a6011838500a7 0x19742dc88750299 0xcac0728551129a))) (q (q (w 0x6842b7407b8a2e 0x6245188a0d006a 0x1f3c0ab85c302e6 0x52c10785b30f9a) (w 0x39420a848b084a 0xa241e983d50a2e 0x1ec320865c816b 0x1ee0a780b50aa2)) (q (w 0x173c51384711035 0x197428b83d507a6 0x16cc2dc87cf031e 0x228c22286f706ce) (w 0x118c3ad80e50ebe 0x1bdc28b807a816b 0x118c05a84a50422 0x1ee062803d0eb6)))) (q (q (q (w 0xed42d884990bd5 0x12dc19183f51402 0x1c1a05ac55d0a52 0x1982064c03d0422) (w 0x324108867f016a 0x1ec01e844b0886 0x2d6108803c80f7 0x1d4c22582110df5)) (q (w 0x1ee01e807b0193 0x1ec0d5801f0191 0x2d42fc407b807a 0x944f440c98eae) (w 0x1abc231866f07a2 0x40c34780c90aba 0x14c03d8779003e 0x1be2012c0690016))) (q (q (w 0x2c01288d70422 0x12c04f400b807a 0x17417e88f4804b 0x28ec516881905da) (w 0x112c3c383ff0a3a 0x1ab433680250916 0x1d5401e85010dfa 0xe1c3c783830eee)) (q (w 0xf410880230016 0x11d408f84cc804b 0x6ac2ab82110826 0x1ddc01e878f004a) (w 0x8c00583870706 0xf410888e2804b 0x8c00583870eaa 0x28c130400b804a))))))) (q (q (q (q (q (q (w 0x3cc3ea4023813a 0x9f41c28754804b 0x12e00581ed0a52 0x14e0f6813d11bd) (w 0x1b244aa83db1081 0x219423e8a5308f6 0x2ec029823b078e 0x1ddc1c3823f0fb6)) (q (w 0x13b428086ab0326 0x7b409e86d30096 0xbac23e40538016 0x31c11d84430f02) (w 0x117c1a58235074e 0x1d9411f80a504e2 0x14040c98777070e 0x1de4369804b09da))) (q (q (w 0x1fe400581ed027a 0x662029c0530b66 0x1fb421382230156 0x14841cd8a550a8e) (w 0x13b440e83091452 0x14c1c4855907fe 0x176280800b03da 0x11444f81190d55)) (q (w 0x109c5228049145a 0x28a42908a550126 0x14c1c483ff09da 0x140400581ed027a) (w 0xc1434a404580ba 0x12416688f68093 0x8d43e485a70f9a 0xffc27685010a8e)))) (q (q (q (w 0x2c0f6813d0eca 0x108c0ad821280bb 0x1742918185093e 0x156446086d3008a) (w 0x4f4029838907fe 0x116280800b03da 0x8d43a386550315 0x15242a1816704da)) (q (w 0x11fc03a89c11352 0xffc27688c1008a 0x7b409e8765014a 0x14c1c485590016) (w 0xffc51289a8808b 0x10840b3829680bb 0x169c3e6804911ee 0xffc280812b1026))) (q (q (w 0x2c0f6813d0eca 0x8a403e86aa8093 0xcfc06887ed0332 0x2b8414180050006) (w 0x17429d80930092 0xecc1e189b904ea 0x13b42808389008a 0xffc00581ed027a)) (q (w 0x2b042b7404580a6 0xc1424f88f702ce 0x1dda024c00b03da 0x7b409e8045070e) (w 0xf3c01f40458016 0x3d407b40538776 0x1141c184ed0aae 0xe543464069917a))))) (q (q (q (q (w 0xdc41b786130d5a 0x227c21381b9146e 0x4e40c289bb12ce 0x13b428088b3073e) (w 0xe1403488bd07fe 0x9401f407b808a 0x11fc07589c0804b 0x7b4280807b004a)) (q (w 0x1141c184ed0016 0x382012c06907fe 0x1ee0be83ff0a02 0xdbc1d280530d19) (w 0x140419c8231084e 0x148c1ff838509da 0x14e0228069004a 0x504132833b03d1))) (q (q (w 0xfc23f80751352 0x9403d839f00a6 0x1a445e804509da 0x14e4e88348804b) (w 0x9b43b380a510f2 0xcec309814115c2 0xe7c47b814b0652 0xe144798421052e)) (q (w 0xe0c03483ff0a02 0x114012800b03da 0x8a408a80ce80f7 0x8c40f487ed06fe) (w 0x6141cf852300f6 0x6d414b8309061a 0x17447b84210902 0x1a401282bd11e6)))) (q (q (q (w 0x7b428083ff117a 0xe0c1c284ed0016 0x253c3364025808a 0x285c1e7882080bb) (w 0x1a3436b874f00ba 0x155c02283850d5a 0x17600581ed0426 0x16a2034c0c103bd)) (q (w 0x1141c2804b00ba 0x1a443c4025804a 0x20b4382832f0416 0x117c3e485b30b5a) (w 0x2940ed80e5046e 0x1dfc47540458896 0x282a025c751004a 0xf2401f405d804a))) (q (q (w 0x8b4356403f876e 0x1e3c199868d048e 0x12c02e85590326 0x943bf800b03da) (w 0x189c046887c8097 0xfc1cf87c10616 0xccc1ff837b0426 0x1742ac81930f0e)) (q (w 0x1dfc094800b03da 0xb6c3b3403f804a 0xfe012804b007e 0x52c106826d00a5) (w 0x23dc19480bb15c2 0xa641bd8ad90092 0xffc01f80a503b6 0x2c0f682131166)))))) (q (q (q (q (q (w 0x13143f94049804a 0x1fec40185a707a2 0x76c00b813112da 0x12e0f68212802f) (w 0xf4442140538016 0x204c3fd84230b4e 0xffc095814102ce 0xa640248a3a80d3)) (q (w 0x14040348075142e 0x1ab43a7877f0252 0xfc34681ed0326 0x14c02e85590016) (w 0x1d541f3802509da 0x1dfc02e85590f1e 0x27843ed4025804a 0x116c4bd403f8a2e))) (q (q (w 0x29401b832b08ba 0x21f4424403783b6 0x19f443183b1077a 0x4a428085bd11da) (w 0xccc47c84f114f6 0x138c16f80ce8093 0x1404002800304fe 0xe199838309e2)) (q (w 0xe1402483df0cf5 0x11c40b28550800b 0x1763df83ab127e 0x20b4327834b0a2e) (w 0x16b42bc85c50caa 0x9c43e4845f0b4e 0x14344808f0886 0x1a1c349868f047a)))) (q (q (q (w 0x76c0f680e5082a 0xe9c1f940698016 0x1ee0ed823d061e 0x8f42a9845f0ca9) (w 0xf7c35786a90d4e 0x134c28b807b07a2 0x2c2808a7b0aba 0x114158407b870a)) (q (w 0x24b423880170182 0x1ad413887db10ea 0x4b43e687df0c9e 0x169c2bc875f0f36) (w 0x2943e483a11016 0x8f40948517082a 0x193c0698a3c802f 0x1dc44058935008b))) (q (q (w 0x6ac03d823d002e 0x5e1c2800b004a 0x1ad403dc23d1015 0x29ec36883df0132) (w 0x5c27883c10092 0x6ac005838500d2 0x194442c4017804a 0x258c1e880990aa6)) (q (w 0xe0c199800304ba 0x145c005823d09e2 0x1954327805c8093 0x169c2bc85690b8a) (w 0x1d9c05287c908be 0x145c18884a50092 0x1d540ed80e5082a 0x8f43c3878b0dae))))) (q (q (q (q (w 0x1a3401281ab0016 0x193c0c44017802e 0x20942bc804d0b8a 0x3943e483ab0752) (w 0x992024c517047a 0xc2c3328213073e 0x1243b383830006 0x1a3411e830f074e)) (q (w 0x7b428086d70f16 0x2c01281ab03b6 0x5c1ff84ef0802 0x1f0433286128007) (w 0xe9c4cd8a51000a 0x13bc1ff823d061e 0x14041c2800b03b6 0x108c39e865e800b))) (q (q (w 0x5ac0b3816d05a2 0x184c03a89f71412 0x2944012850114d2 0x13bc1c283ff1336) (w 0x14c40a58850809b 0x102c0148467032a 0x1340a08ae100ea 0x76c280823d000a)) (q (w 0x280c1ff800b004a 0x84c2778517070a 0x7b40d580170006 0x16aa001c0250016) (w 0x943c2877d0092 0xc3b284010016 0xc8c39a84c0800b 0x1e04262855d03a6)))) (q (q (q (w 0x20ac22187050df6 0x20b433580050ef2 0x1f242d385ad0fbe 0x8f43a98765014a) (w 0x9400187850016 0x24cc022880a800b 0x29ec3c0800b047a 0x1e1400284f1070e)) (q (w 0x2a1200bc003004a 0x122c40585510136 0xd451681630a2e 0xffc0bf86150426) (w 0x29ec3c080170ef2 0x13c41e083870cca 0x394280823d000a 0x1e1434581db03da))) (q (q (w 0x1ddc00580250006 0x216c29840038006 0x5e0b18052800b 0x244401f84a910ad) (w 0x145c062823d12fa 0x940d580030016 0x9601281aa806b 0x11612081ef0a61)) (q (w 0x20943e786290b4a 0x16cc1ea81a5092e 0x25f44888463007e 0x76c20a8017047a) (w 0x145c01a80c50016 0x832001c003004a 0x169c3e680370836 0x76c11e87c9118a))))))))) (q (q (q (q (q (q (q (q (w 0x2e00f8103018a 0x153c00bc7e11265 0x1abc1ef8778804b 0x1a9c1ef8752806b) (w 0x19742dc8911006f 0x1234108803d0aaa 0xf4400187590ebe 0xefc1b6850a809b)) (q (w 0x16e432e87bf0356 0x844062803d0fb6 0xf443f885270ea6 0xda026c04d0aba) (w 0x1d44108803d0016 0xc943ac4037809a 0x7c01885170006 0xe1c3a883850ea6))) (q (q (w 0x14e13687d2809b 0x2e108800b0079 0x15742e8405d8ea2 0x1782034c0030eb2) (w 0xc5c0e840758006 0x1fbc3d882c3057a 0x140c034807513be 0xdc001805d0ea6)) (q (w 0xc202ec401009a 0x144c3af85590106 0xf43a985030542 0x1d5c27782110016) (w 0xc3ac875100ba 0x24dc477400b809a 0x144c3a983c109b6 0x1d7c2ae89df0d0e)))) (q (q (q (w 0xc3ac8083047a 0xf400584f1009a 0x1c9c333405d8422 0x15641df894507de) (w 0x13401b805d0356 0x140c47d400b8016 0x136001898e806f 0x263202ec3c50441)) (q (w 0x21f41aa40698006 0x35a03eca3f00eb 0x83a02ac0550142 0x5541a8408d82a6) (w 0xc0c015408f82a6 0xc384409392ca 0x142438440a18e02 0x2ae365803c8147))) (q (q (w 0x8f4059c0b30079 0xf7456f40c78cfe 0x32e18e84ac8193 0x13ec23a887d0569) (w 0x3460f3803c819f 0x2e2070c7bd0ded 0x2e61e0825514ce 0x1fc2075c4fb0739)) (q (w 0x81401e40ed8aba 0x2de0f680b681e7 0xf2057c0af0079 0x7fc01e40ad815a) (w 0x3fe279803c81ef 0xf2080c4f90079 0x13f401e410589fe 0x4260f2803c820f))))) (q (q (q (q (w 0xf2086c2430079 0x4fc01e410f848a 0x45e0f6821a8227 0x51a08fc1ed042d) (w 0x93401e412d83da 0x4e6124803c8263 0xf209fc7f50079 0x1f1c01e41439252)) (q (w 0x51e4a1803c828b 0xf20a4c24b0079 0x7b44ae414d8b9a 0x596372803c82bf) (w 0xf209ec1ed0279 0x264401e41678406 0x5b60f6897082d7 0xf20b9c1ed0fd5))) (q (q (w 0x67401e417d9232 0x62e316803c82ff 0x20a2054c0a90079 0x7b40cb419183da) (w 0x6563c6803c8327 0xf20cbc2630079 0x7b407c419985ea 0x66e1ba803c81f3)) (q (w 0xf20cec1fb0079 0x7b405c403d924e 0x1dcc001876a8173 0x6b62238096833f) (w 0x15443df82f90c19 0xe4430641b58a2e 0x70621f8752837b 0x1d4a0e1c0031339)))) (q (q (q (w 0x142c28941cb886e 0x7c3bd41d189da 0x43407941df833e 0x13ec03a410d8212) (w 0x8ca03ac3810666 0x1f3c0b041e58472 0x15c431c4161904a 0x7a621d875083cf)) (q (w 0x18dc3a8843b1349 0x277a0f5c7650a12 0x190c28440ff81fe 0x1dac39586e30316) (w 0x4340cd8a708317 0x62c08988db015e 0x1a240f585050d9e 0x190c083876b07fe))) (q (q (w 0x1be2057c72b0a12 0x2bc371418b88a6 0x2be0f487510316 0x11ca081c01f0205) (w 0x8f429985d305b2 0x7a621987788317 0x7b600184310ef5 0x1d4a00bc0171465)) (q (w 0x72c3c041ef8862 0x7de3e785368397 0x7e629f8abf027d 0x2592034c0690e11) (w 0x209c38041fb882a 0x3ac2f541fb83f6 0x7f64b2802b0126 0x27141ac808914b1)))))) (q (q (q (q (q (w 0x28fc2cf8a6b07b2 0x24c0fe850509f6 0x1af44b285810056 0x1bea044c3810666) (w 0x22637e808903f6 0x1c22049c3cb130d 0xe0c3f78089009a 0x5a026c0890e12)) (q (w 0x1f440f86ff018e 0xc38083dd07b2 0x1c1c38583830666 0x13c402686fd13be) (w 0x19fa00bc0890e12 0x1bf400b867d0782 0x5e04487090d7a 0xfca026c08900d1))) (q (q (w 0x224384855d070e 0x1a447f8a3e80d3 0xe1c02687070aba 0x1a637e80890e12) (w 0x4bc17f83090971 0x155c0348475099a 0x224384804d0e0e 0x13600b86fb0826)) (q (w 0x5c37d84b700d1 0x263a00bc04d0e16 0x1332026c4a5082a 0x20bc05140698aae) (w 0x1bf203ec7bf0cae 0xcac07040898542 0x142438480890df6 0x5c37c882f10be)))) (q (q (q (w 0x40a051c04d0e0e 0x5c37c86fb0f7e 0x2244b28708818f 0x28c32b80c7082a) (w 0xb22026c04d0e0e 0x1f3c11e80a500a6 0x28e00180ee80a7 0xfd2063c04d0e02)) (q (w 0x6bc0b540e18ab6 0x156c09081d70326 0x1bf427a83ff05c2 0x251c15a80330506) (w 0x5c35e84f508ea 0x31e0268701018e 0x31c385800300f9 0x1c22026c04d0e02))) (q (q (w 0x1a7a03ec003135e 0x60c27583a3022a 0x16e42b781b10366 0x17ac28483390c7e) (w 0x1341e880a308ee 0xa6451680030e12 0xffc211814b0842 0x6a4077404d8a0a)) (q (w 0x102c01987310006 0xffc00b804d0812 0x15e4029404d8a0a 0x14e284863f0c72) (w 0x52c02686cd020d 0x1c2428283ff0846 0x122c03e404d8006 0x3ba03ec70b009a))))) (q (q (q (q (w 0x1f7c2a8851514aa 0xc38485090c6e 0x1f4026848b0dfa 0xdc53582a2809b) (w 0x2b4a01bc503070a 0x10ec384407d809a 0x1c0403e87070112 0x1bea026c6f7009a)) (q (w 0x5c37c804d003a 0x1be402f810280fb 0x1c240018701002e 0x13602686fb00fa) (w 0xde00182c7006d 0x11ca02fc2a1131d 0x14640bc8a07086e 0x1f3c1a2826f13a6))) (q (q (w 0x42ff86230ff2 0xcac2fe89b3013a 0x5541074001851e 0x26fc30385b90002) (w 0x1c0c37d832b018a 0x17ac17984010de6 0xc38083c5076a 0x19fc1e3870b0432)) (q (w 0x1be437b804d074e 0x864001805f002e 0x229c07940018dfa 0x136281883c802f) (w 0x1bfc01584310141 0x25fa000c6f70002 0x10fc3a8402b87c2 0x16bc00188be80bf)))) (q (q (q (w 0x1d4421f819e80fb 0x27621881de8113 0x28604384471341 0x2a943d381491135) (w 0x854375879d0862 0x1e0a051c1010a8e 0x3be3bc80c7888e 0x28405a83bf0146)) (q (w 0x156405040a3816a 0x85455240a18146 0x156c2ac80a101de 0x85437140a18146) (w 0x2d434c40a3803e 0x28605081310146 0x2843bc81ed018d 0xe1c2ac81d08143))) (q (q (w 0x2582063c3bf0147 0x31e063879d027a 0x31c051c0a30f05 0x272050c0a1077e) (w 0x28404389a10006 0x104c051409d835a 0x10fc0ef40a1877e 0x405089a10006)) (q (w 0x2740008453013a 0x1cc2ad80f48143 0x13d421d844d0122 0x400f82150d9e) (w 0x1d2a039c0a108a6 0x28e000805b00b2 0x2a5a063c8cf0a65 0x3144db40ef8a32))))))) (q (q (q (q (q (q (w 0x2f4060856281eb 0x15e451c858b0416 0x2f6284863f0b72 0x4563fc87cf0f85) (w 0x77a05ec1db0179 0x10cc2248a190006 0x1512097c08702c6 0x11d42ab840b09be)) (q (w 0x12e0b1804a8293 0x1a413a831703f1 0x13b436984750292 0x4be0b1804b025e) (w 0x55600181e90ef5 0x46c0eb87e705a9 0x12c097831703f2 0x11d403483bf04ea))) (q (q (w 0x58c2ab86d302aa 0x218433540698006 0x4005809d08ea 0x2005c55700d2) (w 0xae40e84069816a 0x1dda04ec4d70a1a 0xc3bd81cb0016 0x46e2fa85088017)) (q (w 0x18dc3ef88830571 0x2c3c1855b0a12 0x5561e3868a825f 0xc7407083d1025e) (w 0x255452986aa81c3 0x156c15c852101c2 0x44c00040e182aa 0x4be22385ec8227)))) (q (q (q (w 0x10b43ac41558c5e 0x6a655b87608327 0x1d520d6c0031315 0x6ce3c781b1886e) (w 0x10dc3c441cb8f12 0x67a0efc00303a3 0x1a1a0f4c50713de 0x31c42c41ed886e)) (q (w 0x285a063c8250f9e 0x25020fdc3e507c6 0x131c41c855105f2 0x7fe001877a83fb) (w 0x80621b844d0f4d 0x19a2101c7df0369 0x8163358677003a 0x1a1a106c2b307ad))) (q (q (w 0x291c3aa4211888e 0x84e199860114b2 0x85e1ec83dd059d 0xc1508181050d) (w 0x86e16983ac8303 0x10fc36f800311e1 0x88613280010c5e 0xa843a5843b0c35)) (q (w 0x12c2111c62f0c26 0x247c2828423074e 0x27f430881250446 0x119c30982a10e96) (w 0x85c4a4826b0816 0x99446382830702 0x41c029860e824b 0xa843a5812509f6))))) (q (q (q (q (w 0x9ac4a489fd0c22 0x111c3a540538c26 0x9942948181024b 0x184c02985ed0c5e) (w 0x1bbc2ad8adc8303 0xa1c14283810302 0x14e132861300a6 0x15740c0c4a30971)) (q (w 0x9940bd86130006 0xb9c16e82bd024a 0x5ee13d85ed0c5e 0x1bac00184310c35) (w 0x5ee0bd8284842f 0x26411080050169 0x119c1ac81270a2e 0x27f40b484db0c22))) (q (q (w 0x9ac309855d0fe2 0x5ec27d82651292 0x5a43e7884a800b 0x184428481270c72) (w 0x5205ac26513ba 0xe1c00281278782 0x14c30a80b50dd6 0xa0a002c17b04ca)) (q (w 0x7437584ef118e 0x14c30a80050c1e 0x189c002828704ca 0x142088634800b) (w 0x17b431782170c22 0x14e30880050822 0x184a05ac1550e95 0x4bc002826b0bba)))) (q (q (q (w 0x5a602985f0825f 0x4be0b4812f0c21 0xb2c097843100f9 0x5a402982c5057e) (w 0x9ac30985dd0bda 0x14a097c611000a 0x13b41b140538022 0x5ee082819882d3)) (q (w 0x95a0ccc3df03f5 0xaf407540b18162 0xf6082803c81d7 0x15aa0abc1570205) (w 0x4a40be41fb88ae 0x5f622c86248253 0x40a038c07101e1 0x8f40b040f1910a))) (q (q (w 0x85e28b893e82c3 0x7e20cec1010339 0x73400041f98a82 0x73e0e78000839b) (w 0x20e9c1d30001 0x71c00041c98392 0x16e02d8000838f 0x202cc0590001)) (q (w 0x56c000415982b2 0x5760ae800082b7 0x209dc13b0001 0x5bc00041418282) (w 0x4b60b1812c8003 0x45a0b7c1630431 0x2e41aa411782c6 0x13ec54f8381016e)))))) (q (q (q (q (q (w 0x41c089840e8173 0x18fc2c2805482c7 0x183c28480bb017a 0x58c28280b906fe) (w 0x18bc21d84530c36 0x9ac12d86270332 0xafc1348267000a 0x15634e8401058a)) (q (w 0x4bc11e85170439 0x4ac2b9846702c6 0x1543a584ef081e 0x18bc21f800504d6) (w 0xb2c15f805500fa 0x13ec2074055858a 0x142426386028173 0x58c2f640bb901a))) (q (q (w 0x4ac23380ba817b 0x1422380bc8177 0x2b8a05ec39904d6 0x14240978005014a) (w 0x48c20784ef0e96 0x554135800500aa 0x29644b5801482ab 0x15741c2869d07be)) (q (w 0x1d2c30985030c4e 0x29d4313415582aa 0xccc0028993016e 0x18bc09281550c1e) (w 0x2e40918054824b 0x9ac00281250bda 0x142202ac1550c1e 0x29d2092c23d03ce)))) (q (q (q (w 0x184c278855d0bce 0x154a0aac005002a 0xb640ee8217141a 0x7c40fa818d0a56) (w 0x17242bc81610fbe 0x142431f86390c6e 0x2640aa874b024a 0x8f400a83c106ae)) (q (w 0x4bc00285c104b6 0x7ea00ac0550c2a 0xb640ee8217014e 0x1f7c0f881f5031a) (w 0x17242c2857902c2 0x142431f86390c6e 0x170412d823d024a 0x15430a812f1552))) (q (q (w 0x541c3874b0c5e 0x541c380b4814f 0x9a4091840e802b 0x1400a84fb06ba) (w 0x49c053809904d6 0x29e21885ec802b 0x185200ac0150c4d 0x183c11e80550fee)) (q (w 0x186a00ac12f002a 0x29a02ac0031542 0x14317805502c6 0xc30d801504d6) (w 0x5405e40058e96 0x7f2002c62f000a 0x82c10781e1034e 0x5628b855108e2))))) (q (q (q (q (w 0x18c02ac1d30b95 0x2d608280f2814f 0x2f63d780030f41 0x4160e781c90309) (w 0xfda091c23d10b1 0xf4430087b11546 0x277c26a81690f7e 0xe142ae85030006)) (q (w 0x3261c280c8824b 0x49e23b827b0819 0x58a097c3331575 0x2ee204840f0176) (w 0x1d8c439864907fe 0x13ec0978753042a 0x14220aac3bd04f6 0x5a650a809915c6))) (q (q (w 0x11dc48789950226 0x1d8c0aa812701d6 0xb0415e8753042a 0xef413d84fb025e) (w 0x27c40b4899482ab 0x3ac23b81130122 0x4bc16082bd024e 0x10ec1de827b09f6)) (q (w 0x1ee20b4c15508a6 0x1e9410a83ff0176 0x113422981690f02 0x9ec09781550876) (w 0x2b2a05dc4fb077a 0x26406b85d30556 0x3e43e585830c9e 0x1a642d385ad0af2)))) (q (q (q (w 0x1eec11e80c510e2 0xff4241812b0226 0x103c228846708fe 0x3ac1ff87b70812) (w 0x13ec09787830582 0x2ec3b083bd04f6 0x6dc08c4099870e 0x128c04583e90372)) (q (w 0x2dc0b684bd0986 0x1adc33b806703a6 0x265450a831d057a 0x11dc17881410226) (w 0x10fc3db831d024e 0x1d8404c87a70402 0x9ec16082bd0176 0x1922045c387077a))) (q (q (w 0x8543a84099894a 0x2ee48a89aa816f 0x3ae1ff814111a1 0x5201cc1a70071) (w 0x18dc2dc87cf0fbe 0x2ea00ac63f0c72 0x4ac0a440bb8666 0x7c40f98793046a)) (q (w 0x3e627781db0246 0x202208cc48d116d 0x340294127892a 0x56c5244053800e) (w 0x3c00980048257 0xf0c1d980098012 0x27f4090811c801f 0x89c26f81050812)))))))) (q (q (q (q (q (q (w 0x14a402988170572 0x1c3a009c4f508ea 0x22844fe411d87ba 0x14c08981f90243) (w 0xcc09640538a52 0x4b653584028067 0x24042028add0011 0xf84004412f8702)) (q (w 0x11e404a414984f2 0x4ec20541558276 0xaea09dc4f50902 0x16c03c4169837e) (w 0x1634310406380c6 0x2203cc18b026e 0x146c236413780de 0x16842c4817501b2))) (q (q (w 0x139c00b40d9838a 0x41c206840b04da 0x120bac467002f 0x1e0088007001a) (w 0x46c31c826d03ed 0x8d40ba400d8a12 0x1940e680808023 0x119c13681148103)) (q (w 0x16406687b4822b 0x1a8a08dc29f02ba 0x42442a417585ce 0x666066829a8317) (w 0x6de02c805b0c25 0x164a0dcc1130001 0x4dc03f415d82ba 0xc6c004407f81d2)))) (q (q (q (w 0x1fe0e980e900fe 0x1dc208fc507023d 0x64405d413793de 0xe0c36889c702da) (w 0x31c32a40bb8666 0xe0c27883d10aa6 0x145c11e83330cfa 0xf94572416d800e)) (q (w 0x27f401985728323 0xce23a82b909be 0x2ea0dfc43f0ebd 0xca05dc5030006) (w 0x78c3c440338aae 0x149c4ef8766839b 0x1e1a0e7c4ed0aae 0x20f435641dd82e6))) (q (q (w 0x78e1c185030322 0x78c0b9883503b9 0xc0e6867d0616 0x18ec3b34173800e) (w 0xe9c0e7850302e6 0x1e1c0c886ac82e7 0x2418e89028323 0xe14064855d006e)) (q (w 0x6420b6c16d0ece 0xc3c4878f004a 0x6461e881ab047a 0xd435a80250d61) (w 0xf7c43e83d1047a 0xc2c0c883dd07b2 0x6ac00183610cfa 0x20c3b84025800e))))) (q (q (q (q (w 0x6ac0b68025033e 0x27a012c3a702e6 0x2ae433640338066 0x12ec23a837c806b) (w 0x1d3c01a8009093a 0x5dc01981c90d5a 0x1d54276855708fa 0x18ec0038003039a)) (q (w 0x7341d381b30a06 0x50400040338006 0x27e23f8008806b 0xca026c3850099) (w 0x602019c5030c76 0xc8403384771312 0x1e613980788283 0x48c0b6c2030b4d))) (q (q (w 0x57c399878b06c2 0x6ac1d583a90356 0x220b9c0250066 0x3242ae8037151e) (w 0x5b43e44037870a 0x20c072823d0f56 0x1ea064c03706c2 0xc06487a5014a)) (q (w 0xd0c0914037806e 0x197432a857913fe 0xeac01b817280f7 0x9401981ab0752) (w 0x2ec3444025874e 0x1a3402681aa8067 0xfec03d8124806f 0xc34882a10d1e)))) (q (q (q (w 0x20c34b404d8a2e 0x1a3401b8691009a 0x9400183a70066 0xce2ad812e804b) (w 0x61c002822d0d6d 0x1dcc1c08333148e 0x1edc10080250f22 0x1e443b987610066)) (q (w 0x135c3944033804a 0xc7418b85af025a 0x105435b83df08c2 0x943c887730702) (w 0x2c42688728806f 0x1adc1ef87fb138a 0xe9c01b87a711f2 0x1e443b983810666))) (q (q (w 0x19da01bc007004a 0xdc020c55f0082 0x1e443b98381074e 0x22019c0250066) (w 0x156c1ef8a01145e 0x27ac1ef86b6806f 0x1ee495804d8cee 0x12058c0250f22)) (q (w 0x18e031893d113a 0x1e443b0804d05c5 0xf7c03140bb804a 0x6dc040818480c7) (w 0x19c07e80db01ba 0x1b4037824f0012 0x1d3c08d8a4d00c6 0x1adc031c677000e)))))) (q (q (q (w 0xe9c02680b10176 0x6d2033c0250f22 0x1d84024845f0caa 0x8f43a487af06c2) (w 0x1eec01983ab0752 0x22019c02500ce 0x156c0658a05023a 0x9401986988093)) (q (w 0xce0e38076804b 0x14144e580eb0009 0xf7403a40678666 0x211442c407587b2) (w 0x206003818480ef 0xd4a058c0070271 0x1c09f40bb800e 0x32e0038a568193))) (q (q (w 0x1d0a06dc00708f9 0x1c48640dd800e 0x3f6003816a81d7 0x84a08dc00703f1) (w 0x1c082411d800e 0x1d840318200800f 0x1edc3c88699078e 0x16ac3b940638d6e)) (w 0xe041e08040820b 0x1a6403187bb020a 0x20c791004a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,792724804889280552),(1,2040039),(2,9798992004),(3,132503634845736),(4,14631420108),(5,139104932773974),(6,69217054268010177034362940),(7,139103322218702),(8,841868443768254523571012345908),(9,633901773564567417596147302440),(10,13909408043109920317462),(11,841870561786871402707760619572),(12,770030744659466993303550083092),(13,6247229765882061438279230744231942),(14,8120885333),(15,16979255381),(16,129659803073003585993244677),(17,462804790350093481308189430285437289799686),(18,118205553811509),(19,1139528367764086856),(21,9445746396615620681873),(22,14228693133),(23,1080987620459790493),(24,138555177050236),(25,6457076577863084343336),(26,8449401510561984847912),(27,626470505961059945455249776797),(28,274854729018971232707811794950),(30,8117540287063797243956),(31,68726859145238),(32,9150666042676060004392),(33,138552828133500),(34,114859316620756203868667949),(35,1080981019094589574),(36,76473450434700800018809047),(37,434217),(38,76473708761177074921873528),(40,1787969188669833225),(41,5192923329040936266926642786893864),(42,8892344033168151609384),(43,1117018059967357001),(44,79723788034088),(45,79723788017704),(46,9445746394416463192209),(47,116555145445417),(51,571997517344341384279232757800),(52,16710533160),(56,68009715093584563504480391),(57,9335065928869056536649),(58,8449622218285445210325),(59,4612235508163488948244),(60,4237311749177277679332794432255722457343000613),(61,76473708689113979433189417),(62,981897982155620454),(63,72845824128356207287140392),(64,12483674284),(65,68727060881461),(66,155037179535383),(67,1139536064413335652),(68,116556286296105),(69,1031448024290336973),(70,170431214903318),(71,262474421304599456974683562005),(72,1139537163924217958),(73,7859236316688510255249),(74,1062976521022120100),(75,1139536064412590180),(76,15436030065),(78,77380587629369677290635477),(79,1139541013222342862),(80,1139536065151549513),(81,9150242665829321605160),(83,72846082373759442292351016),(84,1080950232232017972),(85,1013428127953821748),(86,117107988783156),(87,116556622143572),(88,103915527053364),(89,117108525670452),(90,7859159749997756579892),(91,1139477232017375304),(92,1031448573777576100),(93,537330359618613447502993694854),(94,8053940326),(95,1540287703248609299),(99,8458368984751771350350179674325045),(100,139100905914420),(101,9445872502354197463197),(103,76473450461726245939486926),(104,12013690932),(108,567611759483451842467783326601552054255634),(109,77380587606848379209236637),(110,9445872502353861918877),(112,9335137994716412035158),(114,67),(115,1139547610023633084),(116,8892253978219175354504),(117,76472675441738631336927380),(118,1121531563320549589),(119,1711436583985127484),(120,47834460708937),(121,9002857882567748780084),(122,66526292648006),(123,12684795956),(124,93096475674368573119569940),(126,9445872508950931685428),(127,1121528813467656244),(128,16980549684),(129,8322211925),(131,16443547700),(132,12550823988),(133,169330495414325),(134,9002853371271070253108),(135,139100906020916),(137,125905154768936),(138,15385652018895737552981),(139,16643432489),(140,169882936025191),(141,76473450416678704055296052),(142,626472017007635983251549601864),(143,991285),(144,9445872508951535780004),(145,169333179719700),(146,1720511963028267223),(147,210015110357039),(148,72543998803594133030092852),(149,9076883578784056729640),(152,139100905775156),(153,227054990180374),(154,10773348927599370633253),(155,131955623256148),(157,1139536614974136360),(158,139103723774005),(160,5192893615155447346304168079106193),(161,9335025395928627650612),(162,968361341596360756),(163,1139542110049198132),(164,77379554494590914934702239),(166,1153060607123234868),(167,4612163447822349811753),(170,8892371100950303449128),(171,1878068120661958733),(172,96218475716648),(173,127005338427432),(174,9076838540038265430056),(175,123151006998549),(176,1878069771338424340),(177,1031448572635545640),(178,1139536614974136372),(179,5192923327529778987907505672716340),(180,279806488733480985624857493553),(183,2031657),(184,77380587588826834210062549),(186,1135039063399112893),(188,1711436585126027349),(189,959370085729984564),(190,277332120254960645426268094510),(191,8449626697142906290228),(193,20805214246),(195,1139529467276009619),(196,1711543788650840109),(197,74357940935341591244529716),(199,1878069770868924493),(201,126451421323336),(202,596759038729724023150615363636),(203,9335065897534787518516),(204,74357129229057803783757959),(205,1085494519158644788),(206,5132058767558347808823805551616052),(207,116556286443604),(209,153936526999559),(212,136354877866097),(213,16913473660),(214,16712073257),(216,15033311335),(218,115457027936646557868851266),(219,1080944184649654312),(220,8449401510561984184360),(221,68725785681942),(222,6896281737245057883437319374520340),(223,131948912369705),(224,117654657089577),(225,1121513962543431753),(227,97318524297256),(229,16108011744),(230,139103657238630),(232,126458870505545),(233,132503030603816),(234,139103255052500),(235,9335137999664482885840),(239,136904230969417),(242,1842040974185308206),(244,136903425663060),(245,117661972242516),(246,10469908583),(247,117654657212502),(253,33853944789819433645621292),(255,136903559790678),(256,136354877808713),(258,136353804877968),(262,1576312102153994317),(264,10469974117),(266,139102516093015),(269,32039965719555534494482498),(271,15495814494059871223834),(274,210014841978902),(296,9150598493085333971064),(297,8080633274370178130068),(303,72846562295392469364818062),(315,15436316793),(316,9445746396066469290143),(321,116561924366468),(336,1121528813736173783),(338,589328980125787105439928926342),(340,115466326014411075037618198),(342,136347495833701),(346,1099008066954502340),(349,15053020595190753755202),(363,15385147574503101579341),(375,138554371768461),(379,14094852772111974023247),(381,128452427041132916653998094),(385,1085494519158989007),(387,136355549855864),(394,33853834064321745236099138),(406,841831266642862133021270769670),(408,77380403053828803833544916),(444,309518863655422903468123865154),(470,32039965719555534293139522),(530,130857387475110),(540,126451421085737),(544,15301812337),(559,15385039467770274086965),(561,8389378135),(568,1711436586065633325),(569,13429734148748914294828),(578,229252201406490),(579,1135039063399170220),(584,126458870407241),(607,15436873769),(647,36876406926329292692013126),(666,1711436585126035516),(692,4612100396326377136148),(694,1842018981268070406),(699,51509735027119074660946957828498800644),(700,3547445),(701,1153045214430691535),(702,3318029),(705,3514649),(706,3547417),(707,3186971),(710,3252517),(712,227064654274647),(715,139103523545188),(716,1783483730447679532),(717,1819512527466643500),(725,68725651447861),(727,1117012568181407864),(732,3547447),(733,14499618272979467206722),(740,3547457),(743,208915598770235),(745,1711436586065690677),(753,14610298737421724516418),(754,3252585),(756,3318111),(765,12544240881519320178708),(770,4501501001627026997318),(774,32040039506532928642973762),(780,3449191),(798,1139534415213011092),(804,16108011641),(849,1135039063399170237),(857,563012082740985904),(866,9335178535360133562461),(867,10604191845),(880,1139534415615606868),(911,14020088513050138288205),(918,138546787590245),(931,15384967400829514850324),(935,1139531116677685405),(972,9445746396065931976861),(991,25636610142),(998,3383607),(999,3416445),(1000,633900261816956547207403921528),(1005,20804182038),(1006,3394592769464282193940),(1007,3383679),(1010,1153060609405583580),(1015,1139547611097399511),(1016,1153058410315129045),(1019,47834460553269),(1020,3416405),(1023,210015110414430),(1024,3449173),(1028,25636610158),(1032,139103322218580),(1037,262470492037476332793191841836),(1042,3416373),(1043,15503138903),(1045,1026938368556605481),(1046,3514709),(1054,1139547611433017560),(1055,1139547610023633044),(1059,208915598639164),(1063,3121463),(1071,3449175),(1075,1711498158918287452),(1076,8117526762517597233299),(1081,16107118633),(1082,2539539),(1085,1062184593451192378466970550292),(1086,1031444175731146949),(1087,3514711),(1088,47834460635174),(1092,208915598770268),(1095,1153058410315161816),(1100,1711436586065731629),(1108,1135026966690889852),(1112,29058850869),(1115,20737663086),(1132,125352446582884),(1143,47832782774292),(1151,9445818456959444779215),(1155,14020088513050473963580),(1157,125358687854678),(1159,15436029993),(1160,20804460597),(1161,1080981565830127687),(1165,71939277558301698171330705),(1166,1153045214430691423),(1170,9335052420825128099997),(1173,136355548954665),(1180,208915598639163),(1184,33854018585804027250196524),(1187,1139543212379906212),(1190,60479716868155),(1195,208919893876828),(1204,126450615779369),(1214,32988905996310),(1221,16108011561),(1227,8302034751047588880529),(1232,1139547059529613432),(1233,1080981566433968201),(1235,1099008066954502308),(1239,8389599342),(1246,75566940564456010818404530),(1247,12618036865013211799574),(1252,138554572243065),(1254,131956831363145),(1257,262470492295739760873408970758),(1259,131949516423269),(1260,16107995257),(1265,169333179981877),(1266,9003042556543971393685),(1267,9335174021313602404500),(1268,9445818456959444811921),(1270,7584145475),(1272,138553901154425),(1274,15302656121),(1276,76473782561670216627486877),(1277,9335178530960543547549),(1278,1139543212245663908),(1280,9445818456959444689053),(1284,8523409190731656716435),(1286,262472003526792244406432153644),(1289,136347495751781),(1294,56494339979131811446129349467662991366),(1313,25300754502),(1317,9150598491985956544632),(1322,9335178533710396661980),(1329,27917697046),(1334,210022761750653),(1338,9187491975735597891741),(1343,32947139713126520442175554),(1349,76171182140351089174880404),(1354,9335137994716412084388),(1366,9076879075184429351078),(1372,9445872508949925068945),(1374,126459139850281),(1377,127001042673703),(1380,9445872513899338244253),(1390,9445818456959042101453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693017 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe041df80750091 0x13602687908093 0x15e409180d30fb5 0x94423864f0b72) (w 0x134031c7bb047a 0x1a62020c0410d32 0x18c020879100f6 0xe1400181ca8083)) (q (w 0x110c3ca404d8082 0x20f40e84063886e 0x10402685030006 0x140c41e878e80f7) (w 0x1ee026804100f6 0x1dc06380d314c5 0x1de11e81db0a2e 0x4160d584f10666))) (q (q (w 0x412091c0770355 0x1ec0268041004a 0x10dc2d5876a820b 0x1ec01281ab0006) (w 0x1dc2096c1050082 0x6ac012812d0b56 0x1ee082804100f6 0x1d8c00180830eb1)) (q (w 0x1d543af8503107a 0x136026804100f6 0xe0c03dc7ef0245 0x1542082c4ef0666) (w 0xd1c19684c50926 0x1f7c2c1882d0346 0x1e2c07c85a70b5a 0x57c00182a10f12)))) (q (q (q (w 0xa8408287550ece 0xe0c278807a81f3 0x12443aa407b8666 0xc3f783850f0e) (w 0x4943b340f981f2 0x211c32287df0b56 0x1ec07c81ab047a 0x960128041009a)) (q (w 0x1063dd813d0351 0x143a026c0250f06 0x193a03dc29307aa 0xb642e980f99162) (w 0x1ebc3a4838f075a 0x41601287830a2e 0x48e01284630f05 0x943c1810508c5))) (q (q (w 0x942082c7b7009a 0x1a6433b833100ba 0x4141a0838b0f22 0x1adc294855f074e) (w 0x1763db804d004a 0x46408581690d65 0x114400d4105847a 0xdac1b2803b0996)) (q (w 0x1d84145831305f6 0x241c01287830e92 0x19643e7885f1132 0x22dc3ff86550cae) (w 0x145c02e848f07aa 0x1e0c3db804d047a 0x9441f8401b804a 0x1e0c02087b68077))))) (q (q (q (q (w 0x3e44234041804a 0x6c0128783047a 0x21ec2d6401b8082 0xaf418b87d08083) (w 0x176051807e809b 0x3e612889250b5d 0x3e456e808b00ad 0x1adc2ad83bf009a)) (q (w 0x4f44d087a70d32 0x1d8400d87830f76 0x362026c791004a 0x20943e7809b008a) (w 0xfc2d988ef034a 0x76c062891112fa 0xfe1e98517047a 0x9425287830f5e))) (q (q (w 0x14c200dc01b009a 0x11628b884714fe 0x1e200dc1170035 0x1d1c22f81f5031a) (w 0x8f441287cf02c2 0x1e60be87fe80af 0x6e00d81230099 0x70a026c1ed0d21)) (q (w 0x943a9801b004a 0x1a5c001804c8117 0x2c3c2404d8036 0x6c400187888017) (w 0x3740e380008137 0x1e3c04d801a81b3 0x101c0db80d88137 0xfe45648a75064e)))) (q (q (q (w 0x135c26d87e50af6 0x5c4065888f02b2 0xe1c0c38559078e 0xc4025883f008e) (w 0x11e00d804d0136 0x13400181370399 0x40c023809b0062 0x11e012801b0016)) (q (w 0xc01280830ef5 0x112026c0470036 0xf4c1ea8911109e 0x8f400187a108c6) (w 0x1341a0808301ca 0x118a026c0470036 0x1e043d5803f807e 0x262c023804d004a))) (q (q (w 0x6a026c01b0006 0x102041c04d03d2 0x1cec05289e3018a 0x10600187590f42) (w 0x16ac1d483ab0209 0x1ee195851700f6 0x27b403d84370eb5 0x11c00d80830082)) (q (w 0x14415740418116 0xde406185e313a6 0x195405f89bf05ee 0x1d7c02b85db0bfe) (w 0xcac3d587451226 0x15a41d483ab0a2e 0x1e9411e8781014a 0x9402687710006)))))) (q (q (q (q (q (w 0x6fc020801b008e 0x6c02080030f4a 0x195448e87be8083 0x136c03b80c7074e) (w 0x1ddc2ae83870fe2 0x8f402084f10a2e 0x943b2801b0016 0x27a453684c0808f)) (q (w 0x1954335832303a6 0x145c2d58057074e 0x1ddc2ae80a5094a 0x10400d80250016) (w 0x1360128753008e 0xac1ed81410011 0xe9c33589e90d56 0x157400185ab0d16))) (q (q (w 0x134415800b0eee 0x10400d8047004a 0x272005c0250ea6 0xa92015c7f1077e) (w 0x1b402c849d0636 0x249406d807f0012 0x6ac1e681d31572 0x1a34356866d07a2)) (q (w 0x94147836b007e 0x1e240628041094a 0x16dc43f878b0006 0x6c278800b1222) (w 0x1f92023c7670eaa 0x4a026c7f1077e 0x28423a804d1022 0x4e00d8041004a)))) (q (q (q (w 0x244428b80c70b65 0xe1c3f884db047a 0x96005801b09e2 0x96012876d007d) (w 0x10425280130356 0x4e00580470036 0x6c018802b0081 0x9400980470ea2)) (q (w 0x11c0058041094a 0x40c11e87f68027 0xfa009c0130016 0x155c25281ab0f16) (w 0x2c02080130aba 0x23fc004400b8036 0xe1c56e82790292 0x2e025800a8027))) (q (q (w 0x6e3c380130d5d 0x1812012c0ed0ea9 0xae1ea84930526 0x1ea2009c55d0025) (w 0x47c00540318122 0xde3a780368017 0xe041ef8a0900cd 0x10618180ce807f)) (q (w 0x6d2023c0b70ea5 0x22025c3ab0752 0x2022026c2530126 0x4c44fd40518caa) (w 0x2c0c540578016 0x21f4036c08100cf 0x66c181812b02c6 0x2c083850507fe))))) (q (q (q (q (w 0x114c3c289f100ef 0xc203dc9c90ec6 0xd843b1843b104e 0x1243aa407b80f6) (w 0x14f44de408380f6 0x1922045c0d102f6 0x2b403a811d0a0a 0x1d5431e83bf0702)) (q (w 0x1d603d80830016 0x137c02b80490d19 0x2c089847513fa 0x15e005808a8093) (w 0x25402b815d0251 0x44c4e6850507fe 0x1ec024800b0666 0x1ec013804980ea))) (q (q (w 0x251c21d8030804f 0x9c03d80490226 0x13a405a40578016 0x2c05981310286) (w 0x9c02b89a280eb 0x9e024807b042a 0x1414020819d128d 0x21cc487800b08ea)) (q (w 0x9a020c02700f6 0x1ec1a0804708a6 0x2c03440278082 0x9c0d587ba8083) (w 0x2c0898a94808f 0x15e1df83070093 0x13407581b700e1 0x1d443480bb01f6)))) (q (q (q (w 0x2cc00583bf0262 0x59435b86770d32 0x12402b83ff02c6 0x9c3dd8791077e) (w 0x75a026c00b0226 0x59c43e8317093a 0x295407e84e10a42 0x1e441df84750ab6)) (q (w 0x24ac00580270f76 0x104013c027009a 0x20fc07b80e6809b 0x53434640578016) (w 0x6b400580570aae 0x9e0238027009a 0x41c04a8175081d 0x2c08980270a52))) (q (q (w 0x1e2403b878e808f 0x11343aa87770876 0x16443c4404d8eaa 0x142431b87550876) (w 0x2ac343404d809a 0x250202bc00b0ea6 0x119c04085cf0342 0x4343bd809502aa)) (q (w 0x9c08380ab0166 0x9da038c00b0226 0x10ec038868b00ee 0x1efc2a8818905f2) (w 0x1f3c31f85c90a2e 0x142431b87df0c72 0x1922038c02700ae 0x1c43c086b5007e))))))) (q (q (q (q (q (q (w 0x10743ac403f809a 0x15442c88133041e 0x18fc2dc80c50a2e 0x1c628486370fbe) (w 0xa4401c4075804e 0x624107845903c2 0x10ec2a8820b0266 0x16e42e480c50a2e)) (q (w 0x1f7c31c87cf0c7e 0x1d401cc5090c6e 0x15a01fc03f004e 0xe40384057889a) (w 0x2540238a8a8073 0x44c013852907fe 0x15a023c00b0166 0x13401f80270072))) (q (q (w 0xfe20b85508073 0x13c33b81d30371 0xe43c8404d8016 0x13c0558698809f) (w 0x15e00580390f06 0x2cc0bd825300b9 0x8d4022405d8016 0x6ec1ea83d300ba)) (q (w 0x3941a086b70d32 0x4cc33b86450f5e 0x9c0628761051e 0x2c01c811300ae) (w 0x14d410d82ae80e3 0xa2409986450bb2 0x2c40ad804d084a 0x27a402e84af046a)))) (q (q (q (w 0x1adc34c86770782 0x6ec1e883d507a6 0x25405c846704da 0xd0403887a707fe) (w 0x1ebc08980e5004e 0xe402b80c50ec2 0x802013c00b009e 0x1edc34c83c1008e)) (q (w 0x13c01c8761004e 0x1d540558752804f 0x9a01cc00b0d0e 0x2c034802782de) (w 0x13e0d68026808f 0x136c00583c10079 0xf60138755004a 0x10fc3c480130d61))) (q (q (w 0x9c0238003007a 0x1a4421f86868027 0x9c02380030026 0x4c1c384be8027) (w 0x4e02380270006 0x4e009804f008d 0x2c08386c5002d 0x340088888804f)) (q (w 0x137c013400d8016 0x44c23a89fd0262 0x219c00b40118016 0x5e00587f90f9e) (w 0x41c20781150815 0x16cc0c140278016 0x2c083802701e6 0x2c009810713ca))))) (q (q (q (q (w 0xf621f8040804f 0x3ca023c0130ea1 0x2c059404f8016 0x17600580f680af) (w 0x41a034c00b0201 0x2c08440718016 0x1de005810e80eb 0x4c203dc00b0269)) (q (w 0x2c05840838016 0x24600580c88117 0x51a049c00b0289 0x2c05540958016) (w 0x276005817e8137 0x65a052c00b0329 0x2c0cd40ab8016 0x2a600580a8815b))) (q (q (w 0x3fa058c00b0219 0x2c08d40b38016 0x2de0058162816b 0x14a05cc00b0225) (w 0x684040400b8016 0x126c040405380ce 0x2ee00980ad014a 0x241d580531035)) (q (w 0xbe444481790b9e 0x6243df846708ee 0x17243e787df014a 0x18fc31c86370916) (w 0x4c0388509135e 0x145c05683ff01ca 0x1a32029c5050606 0x142431c87f90022)))) (q (q (q (w 0x4621e80130ece 0x341d583a90c19 0x1efc2a880b905f2 0x1fe43c580e5087a) (w 0x18dc3ef86390f9e 0x1e4c28b87670a12 0x4c3c783610022 0x3d428b803e8023)) (q (w 0x440ea87770086 0x1d9c28486370fbe 0xb9400440118026 0x1dc29180670a96) (w 0xc0c28282b50176 0x40c3c9877708ea 0xffc009876700e2 0x1d9c3c58052807f))) (q (q (w 0x1e3c0088789007e 0x16443bb403f8026 0x18dc0088789007e 0xf43c440118a12) (w 0x1d5400887910006 0x1b8418b800a8023 0x4c3ba855b0092 0x3c18b80b48017)) (q (w 0x2e42ad80490242 0x1eec20a89f0801f 0xf600882a1001e 0x20423b80671151) (w 0xc0c282812b134e 0xf43d483ff015a 0x4400780b900e2 0x1164025800c801f)))))) (q (q (q (q (q (w 0x26bc3fc87cf0fbe 0x2bc28486390c6e 0x622006c0e50026 0x6d40e286550f9e) (w 0xaec2d081e504b2 0x145c24a84930b76 0x2142c3861e807b 0x173c242803f88e6)) (q (w 0x82024c7cf0472 0x1634139806100f6 0x23c2cc85770afa 0x21d410380490b36) (w 0x784047402182a6 0x134010820b01ae 0x1dcc3d784010296 0x2872010c7610026))) (q (q (w 0x132c20f828d054e 0x83c10480c10992 0x1f3c30c81890042 0x196c2dc85850ff2) (w 0x202432e86550cae 0x3941d583a9007a 0x4c3b987af0a2e 0x2e4007800d0ec2)) (q (w 0x8600882a106c2 0x145c3e78957002d 0x7ec2f4820c802f 0xf60c4852f0b36) (w 0x192c40080d30659 0x82406081e1007a 0x20242498419041e 0x145c20087bf024e)))) (q (q (q (w 0x5c2d987610f5e 0x4c1b0800d0ee6 0x2e400780110542 0x1dcc01080170caa) (w 0xd8405c800f001a 0x8600882a10026 0x17143ef804b002d 0x1dcc07280210b86)) (q (w 0x3c00687af0026 0x4415083610172 0x82c01f821e802f 0x860f082390b9e) (w 0x20423b806700f9 0xc0c282812b134e 0x1c43d383ff015a 0x3c00b800d0172))) (q (q (w 0x4415083610172 0x3c150816e801f 0x743a8400f8022 0x5e00980e100e6) (w 0x1d4c22980b90019 0x5c02181eb003a 0x5e00780110026 0x38400f80890015)) (q (w 0x8a005c0130086 0x16cc00c87f902ae 0x314440820f052a 0x6240108a0c8033) (w 0x170c32285b902ae 0x181c2ff885f02a6 0xa3c4df88810266 0xf4c19580c50a2e))))) (q (q (q (q (w 0x56c01a401f88c6 0xa0c00380810052 0x2dc4f284770162 0x1e9c1ff80ad134e) (w 0x1e0c3b08699003e 0x2e402087730f5e 0x39400980710802 0x4400780170016)) (q (w 0x660a88018800f 0xec52584991235 0x19dc1e88323132e 0x1adc23182890f4e) (w 0x1d8434c814f087e 0x1dcc3d787830716 0xac3ad80188043 0x17c0e0832b087e))) (q (q (w 0x145c07280130802 0x122c0ab80508033 0x1bc2b6825f0576 0x1e641d3807d0fba) (w 0xf4c19189e91402 0x1ac4348867107a2 0x3c4144829108c6 0x1dec0cf8759029e)) (q (w 0xc2ae8019017a 0x4c28b80070042 0x3c00b800b01ca 0x11640da40078022) (w 0x2794027400b935e 0x4c03884d909ba 0xb427380b6801f 0x4c03880ab009e)))) (q (q (q (w 0x27a00bc0830172 0x137c27289f90332 0x3c00b80a913ca 0x343dc80830e9e) (w 0xf7c05c836100e2 0x4400980070d6a 0x1c21d875e801f 0x4402087b68023)) (q (w 0x1c20a898b000e 0x1edc00786968023 0x1c00887a50006 0xc3db875f08a6) (w 0x3e00380110f4a 0xeac1d4860d00f1 0x100400f875e8023 0x1edc00187a50f56))) (q (q (w 0x4c3b88103003a 0x394003800f0f02 0x3e02d80a6800f 0x1a00bc44d000d) (w 0x5c3aa4019889e 0x840ef87908043 0x1a010c0070eaa 0x10400381a90132)) (q (w 0x20403a804e8047 0x1a9c01980910057 0x27943b1813b0cce 0xb9c1418029005a) (w 0x2dc03880b90816 0xffc003844d0026 0x1b403e402d8046 0x1084211829902b6)))))))) (q (q (q (q (q (q (w 0xaa019c505082a 0x2015c09502b6 0xcc0158aad035e 0x10401687bb0276) (w 0xa0c01489e50a0a 0x1c405c840b05ce 0x2dc00384a50026 0x6d2000c02307fe)) (q (w 0x16e41d583a90cba 0x1dcc3d78209004e 0x2ab40ec814b001a 0x121c3518177013a) (w 0x2dc17380010a52 0xffc28289e50816 0x1c405c80410046 0x1c25280e50026))) (q (q (w 0x3600c800186c2 0x660008439000d 0x3400c80030ec1 0x6003800108a2) (w 0x4023801d0ea5 0x660208761001b 0x1d8200ec1ff0f05 0x129400c800d035a)) (q (w 0x5e00b800d800e 0xfcc1028319005d 0x118c2af83d107ee 0x10c1c584a50d32) (w 0x4c00b87831342 0x1040008021000e 0x6006800708a2 0x16408880df00fd)))) (q (q (q (w 0x27d2003c0cd00d6 0x104006c7910002 0x5e218875e8027 0x18c00081930ead) (w 0x340018abc8033 0x2362006c0010026 0x1e7a009c42f0002 0x86000879d012e)) (q (w 0x1a3a011c4330081 0x1abc0008597006e 0x43bc879b001a 0x279a013c0010f3e) (w 0x135c26d854700ba 0x1e54020843f004a 0x840438003077e 0x1a42ad802706c2))) (q (q (w 0x43cd800d0f3e 0x132c16b81bc8043 0x69c104820f01a6 0x18e43fc863f0b72) (w 0x1f7c2a887bf05f2 0x9628b85090c6e 0x9400889391281 0x6243cb87370026)) (q (w 0x18fc2e486390f9e 0x1f7c2a887bf05f2 0x8428b85090c6e 0x26c34740118002) (w 0x343bc80110ed2 0x2cc3ce40118002 0x1de43cd800d0022 0x7844a040118002))))) (q (q (q (q (w 0x82c1ea81a7083a 0x290c2a88189041e 0x172428b80c508c6 0x18e43e7863f0b72) (w 0x4428486370fbe 0x157400d40138042 0x1d5a00dc001001a 0x1cdc00d8769003e)) (q (w 0x1e7400187950f2e 0x843cd80110026 0xf1c01b40118002 0x6e36380108027) (w 0x1600780070009 0x842003c72d0021 0x3400d80070026 0x8e44a040078022))) (q (q (w 0x62400582b701de 0x1f3c0c787df004a 0x18e431b84590b92 0x4428489af0c7e) (w 0x2ba005c51701ca 0x10bc223800b0072 0x44858011000e 0x3ea003c00113b2)) (q (w 0x22c040800901c6 0x19425e849b0932 0xc8c02a80e905de 0x12004c00103a6) (w 0x1ada002c09307be 0x11bc38f400b800e 0x112c0028676801f 0x44006800b0ec2)))) (q (q (q (w 0x2cc0038699000e 0x7bc00e4005801a 0x160038011000a 0x1edc00180230f49) (w 0x160088007000a 0x290c20e85910061 0xd840628225041e 0x18dc3ef863f0b72)) (q (w 0x3141548014800f 0x18dc3ef863f0b72 0x1c00880050a12 0x1d82003c0050a12) (w 0x22005c0010142 0x8d433b88690146 0x1d243d78645008a 0x15c1e083410f76))) (q (q (w 0x2b0c4044009801a 0x1f343ef8133041e 0x4c00486988027 0x1e9c23183d507a6) (w 0x83c20e88088013 0x563e687df0266 0x3140048a130021 0xd8400587bb0d6e)) (q (w 0x26003800d000a 0x6e20c84171101 0x197450685b90119 0x3c00d8551129a) (w 0xfec00a864508e2 0xcac0088517018a 0xaba00ac00508c6 0x3542b683150522)))))) (q (q (q (w 0x179422a82710bf6 0x17cc00785e30576 0x1e9c00986450bb2 0x118c1ea83d3002a) (w 0x1eec28b80090ee6 0x4400680c50016 0x1d243d7800506c2 0x11240084005800e)) (q (w 0x442258761000a 0x1e0208005800a 0x25a2004c44b0021 0x4400380050006) (w 0x1eda002c0070012 0x1e008800513ae 0xc3d280170021 0x1104002c005000e))) (w 0xab400240078002 0x1e00080070f3a 0x400180190009 0xe))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h12 h16 h27 h28 h32 h44 h52 h58 h59 h63 h64 h92 h100
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u32 (R u16 (R u12 Z783 12) 16) 32)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693017 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 Z1328 92),Z2541,Z3719⟩,⟨(R Z405 u80 80),Z1758,Z2797,(R Z3944 u14 14)⟩,⟨(R Z723 u80 80),(R u101 Z1987 101),(R u121 Z3027 121),Z4027⟩,⟨(R u85 Z1069 85),Z2250,Z3433,Z4129⟩⟩,⟨⟨Z61,(R u85 Z1475 85),(R Z2641 u116 116),Z3813⟩,⟨(R u12 Z473 12),(R Z1813 u100 100),(R Z2856 u127 127),(R Z3964 u15 15)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2053,(R u121 Z3137 121),Z4046⟩,⟨Z1129,(R u101 Z2320 101),Z3546,Z4148⟩⟩,⟨⟨(R u65 Z117 65),Z1518,(R u52 Z2658 52),Z3866⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 Z1891 101),(R Z2910 u116 116),Z3984⟩,⟨Z925,Z2117,Z3204,Z4092⟩,⟨(R u32 Z1197 32),Z2368,Z3613,(R u32 Z1197 32)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u14 14),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2742 85) 101),(R Z3900 u8 8)⟩,⟨Z651,(R u101 Z1934 101),(R u121 Z2940 121),Z4007⟩,⟨(R Z983 u91 91),Z2170,(R (R Z3314 u96 96) u127 127),(R Z4111 u100 100)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2417,Z3663,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R Z2588 u116 116),Z3742⟩,⟨(R u65 Z434 65),Z1765,Z2804,(R Z3950 u14 14)⟩,⟨Z765,(R u101 Z1998 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4031⟩,⟨(R u21 Z1080 21),(R (R Z2271 u76 76) u100 100),Z3443,(R Z4134 u48 48)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1484 85),(R Z2645 u116 116),Z3825⟩,⟨Z491,Z1822,Z2863,(R Z3970 u15 15)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2064,Z3158,(R Z4080 u100 100)⟩,⟨(R u85 Z1156 85),Z2335,Z3564,Z4152⟩⟩,⟨⟨(R u65 Z129 65),Z1543,(R u52 Z2662 52),Z3875⟩,⟨(R u27 Z532 27),(R u101 Z1896 101),(R u57 Z2927 57),(R Z3993 u100 100)⟩,⟨Z932,(R (R Z2141 u44 44) u58 58),Z3208,Z4097⟩,⟨Z1215,Z2372,Z3619,Z1215⟩⟩,⟨⟨(R Z298 u69 69),(R u101 (R u65 Z1703 65) 101),Z2764,(R Z3907 u8 8)⟩,⟨(R Z670 u69 69),(R u101 Z1938 101),(R u121 Z2944 121),Z4011⟩,⟨(R u92 Z1020 92),(R (R Z2194 u44 44) u59 59),Z3322,Z4116⟩,⟨(R u121 Z1280 121),Z2467,Z3670,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1435 92),Z2592,Z3756⟩,⟨(R u65 Z447 65),Z1774,(R u63 Z2815 63),(R Z3954 u14 14)⟩,⟨(R Z772 u80 80),Z2011,(R u92 Z3097 92),(R Z4038 u100 100)⟩,⟨(R u85 Z1103 85),(R u37 Z2287 37),Z3500,(R Z4138 u48 48)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1493 85),(R u52 Z2650 52),Z3840⟩,⟨Z503,(R u37 Z1874 37),Z2888,(R Z3974 u15 15)⟩,⟨Z903,(R u57 Z2080 57),(R (R Z3180 u58 58) u64 64),Z4084⟩,⟨(R u85 Z1166 85),Z2356,Z3572,Z4157⟩⟩,⟨⟨(R u12 Z150 12),(R Z1547 u96 96),(R u52 Z2666 52),Z3880⟩,⟨(R (R Z562 u76 76) u91 91),Z1905,(R u121 Z2931 121),Z3997⟩,⟨(R u27 Z945 27),Z2154,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),(R Z4103 u100 100)⟩,⟨Z1224,Z2382,Z3637,Z1224⟩⟩,⟨⟨Z336,Z1726,Z2771,(R Z3911 u8 8)⟩,⟨Z714,Z1957,(R u121 Z2975 121),Z4017⟩,⟨(R u21 Z1044 21),Z2205,Z3331,Z4120⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2483 u80 80),Z3692,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),(R u52 Z2601 52),Z3787⟩,⟨Z459,Z1808,Z2838,(R Z3958 u14 14)⟩,⟨Z776,Z2046,(R u57 Z3111 57),Z4042⟩,⟨(R u85 Z1108 85),(R u101 Z2311 101),Z3521,Z4143⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1504 32),(R u52 Z2654 52),Z3859⟩,⟨(R Z509 u76 76),(R u37 Z1882 37),(R Z2906 u116 116),(R Z3979 u15 15)⟩,⟨Z920,(R u121 Z2102 121),Z3186,Z4088⟩,⟨(R u85 Z1171 85),Z2362,Z3579,Z4163⟩⟩,⟨⟨Z173,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u37 (R u21 Z2716 21) 37),Z3884⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1913 37),(R u121 Z2936 121),Z4001⟩,⟨Z968,Z2166,Z3302,(R Z4107 u100 100)⟩,⟨Z1235,Z2409,Z3652,Z1235⟩⟩,⟨⟨(R Z401 u80 80),Z1735,Z2792,(R Z3916 u8 8)⟩,⟨(R Z719 u80 80),(R u37 Z1972 37),(R u121 Z2979 121),Z4023⟩,⟨(R u85 Z1064 85),Z2219,Z3339,Z4125⟩,⟨(R u92 Z1317 92),(R Z2487 u80 80),Z3713,(R u92 Z1317 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1331,(R u52 Z2557 52),Z3721⟩,⟨(R u1 Z408 1),(R Z1760 u100 100),Z2798,(R Z3947 u14 14)⟩,⟨Z761,(R u101 Z1995 101),(R u121 Z3028 121),Z4028⟩,⟨(R u85 Z1073 85),Z2252,Z3437,Z4130⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1478 85),(R Z2642 u116 116),Z3816⟩,⟨(R u12 Z474 12),(R Z1814 u100 100),(R Z2858 u127 127),(R Z3967 u15 15)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2057,(R u121 Z3138 121),Z4047⟩,⟨(R u21 Z1130 21),(R u101 Z2322 101),Z3547,Z4149⟩⟩,⟨⟨(R u65 Z118 65),Z1532,(R u52 Z2659 52),Z3868⟩,⟨(R u12 Z521 12),(R u101 Z1892 101),(R Z2911 u116 116),Z3989⟩,⟨Z927,Z2124,Z3205,Z4093⟩,⟨(R u32 Z1200 32),Z2369,Z3614,(R u32 Z1200 32)⟩⟩,⟨⟨Z284,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2745 85) 101),(R Z3901 u8 8)⟩,⟨Z654,(R u101 Z1935 101),(R u121 Z2941 121),Z4008⟩,⟨Z989,Z2188,Z3317,(R Z4112 u100 100)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2421,Z3665,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R Z2589 u116 116),Z3746⟩,⟨(R u65 Z437 65),Z1770,Z2806,(R Z3951 u14 14)⟩,⟨Z767,(R u101 Z1999 101),(R u92 Z3085 92),Z4032⟩,⟨(R u21 Z1081 21),(R (R Z2273 u76 76) u100 100),Z3488,(R Z4135 u48 48)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1487 85),Z2646,Z3830⟩,⟨Z492,(R u52 Z1828 52),(R u52 Z2866 52),(R Z3971 u15 15)⟩,⟨Z883,(R u57 Z2067 57),Z3166,Z4081⟩,⟨(R u85 Z1157 85),Z2346,Z3566,Z4154⟩⟩,⟨⟨(R u65 Z130 65),Z1544,(R u52 Z2663 52),Z3876⟩,⟨Z551,(R u101 Z1898 101),(R u57 Z2928 57),(R Z3994 u100 100)⟩,⟨Z936,(R (R Z2143 u44 44) u58 58),Z3209,Z4098⟩,⟨Z1218,Z2373,Z3620,Z1218⟩⟩,⟨⟨Z331,(R u101 (R u65 Z1704 65) 101),Z2767,(R Z3908 u8 8)⟩,⟨Z702,(R u101 Z1939 101),(R u121 Z2945 121),Z4012⟩,⟨(R u92 Z1026 92),(R (R Z2195 u44 44) u59 59),Z3325,Z4117⟩,⟨(R Z1282 u91 91),Z2472,Z3674,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R Z2593 u116 116),Z3763⟩,⟨(R u65 Z449 65),Z1782,(R u63 Z2823 63),(R Z3955 u14 14)⟩,⟨(R Z773 u80 80),Z2017,(R Z3099 u116 116),Z4039⟩,⟨(R u85 Z1104 85),(R u37 Z2291 37),Z3505,(R Z4139 u48 48)⟩⟩,⟨⟨(R u65 Z71 65),Z1496,(R u52 Z2651 52),Z3841⟩,⟨Z504,(R u37 Z1875 37),Z2899,(R Z3976 u15 15)⟩,⟨Z904,(R u121 Z2093 121),(R (R Z3181 u58 58) u64 64),(R Z4085 u48 48)⟩,⟨(R u85 Z1167 85),Z2358,Z3574,Z4158⟩⟩,⟨⟨(R u12 Z155 12),(R Z1548 u96 96),(R u52 Z2667 52),Z3881⟩,⟨(R u16 (R u12 Z566 12) 16),(R u37 Z1907 37),(R u121 Z2932 121),Z3998⟩,⟨(R u27 Z954 27),Z2158,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),(R Z4104 u100 100)⟩,⟨Z1227,(R u63 Z2394 63),Z3639,Z1227⟩⟩,⟨⟨Z392,Z1727,Z2776,(R Z3913 u8 8)⟩,⟨Z715,Z1958,(R u121 Z2976 121),Z4020⟩,⟨(R u21 Z1050 21),Z2211,Z3333,Z4121⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2484 u80 80),Z3707,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u92 (R Z1446 u76 76) 92) u96 96),(R u52 Z2604 52),Z3795⟩,⟨(R u12 Z462 12),Z1809,Z2839,(R Z3959 u14 14)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2047,(R u57 Z3112 57),Z4043⟩,⟨(R u85 Z1109 85),(R u101 Z2313 101),Z3524,Z4144⟩⟩,⟨⟨(R u1 Z99 1),(R u32 Z1511 32),(R u52 Z2655 52),Z3860⟩,⟨Z512,(R u37 (R Z1888 u5 5) 37),(R Z2907 u116 116),Z3981⟩,⟨Z922,(R u121 Z2106 121),Z3192,Z4089⟩,⟨Z1182,Z2365,Z3589,Z4165⟩⟩,⟨⟨Z179,Z1659,(R u37 (R u21 Z2719 21) 37),Z3885⟩,⟨Z645,Z1931,(R u121 Z2937 121),Z4002⟩,⟨Z969,Z2167,Z3304,(R Z4108 u100 100)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2412,Z3653,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z402,Z1755,Z2793,(R (R Z3940 u14 14) u15 15)⟩,⟨(R Z720 u80 80),Z1983,(R u121 Z2980 121),Z4024⟩,⟨(R u85 Z1065 85),Z2220,Z3341,Z4126⟩,⟨Z1319,(R u57 Z2490 57),Z3715,Z1319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1339,(R Z2566 u58 58),Z3722⟩,⟨(R u1 Z417 1),(R Z1761 u100 100),Z2802,(R Z3948 u14 14)⟩,⟨Z762,(R u101 Z1996 101),(R u121 Z3039 121),Z4029⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2255,Z3439,Z4131⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1481 85),(R Z2643 u116 116),Z3820⟩,⟨(R u12 Z475 12),(R Z1815 u100 100),Z2859,(R Z3968 u15 15)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2058 u100 100),(R u121 Z3150 121),Z4048⟩,⟨(R u21 Z1133 21),Z2325,Z3551,Z4150⟩⟩,⟨⟨(R u65 Z127 65),Z1533,(R u52 Z2660 52),Z3873⟩,⟨(R u27 (R u12 Z522 12) 27),(R u101 Z1894 101),(R u57 Z2924 57),Z3991⟩,⟨Z929,(R (R Z2138 u44 44) u58 58),Z3206,Z4095⟩,⟨(R Z1205 u8 8),Z2370,Z3615,(R Z1205 u8 8)⟩⟩,⟨⟨Z287,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),(R Z3904 u8 8)⟩,⟨(R Z666 u69 69),(R u101 Z1936 101),(R u121 Z2942 121),Z4009⟩,⟨Z990,(R (R Z2191 u44 44) u59 59),Z3318,Z4114⟩,⟨(R u121 Z1268 121),Z2426,Z3666,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2590 u116 116),Z3752⟩,⟨(R u65 Z440 65),Z1771,(R u63 Z2811 63),(R (R Z3952 u14 14) u48 48)⟩,⟨Z768,(R u101 Z2000 101),(R u92 Z3088 92),Z4036⟩,⟨(R u21 Z1083 21),Z2276,Z3491,(R Z4136 u48 48)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1488 85),(R u52 Z2648 52),Z3833⟩,⟨Z495,(R u52 Z1834 52),(R u52 Z2872 52),(R (R Z3972 u15 15) u48 48)⟩,⟨Z898,(R u57 Z2070 57),Z3178,Z4082⟩,⟨(R u85 Z1158 85),(R (R Z2351 u14 14) u48 48),Z3569,Z4155⟩⟩,⟨⟨Z139,Z1545,(R u52 Z2664 52),Z3878⟩,⟨Z556,(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3995⟩,⟨(R u27 Z941 27),Z2148,Z3210,Z4099⟩,⟨Z1220,Z2374,Z3632,Z1220⟩⟩,⟨⟨Z334,Z1712,Z2768,(R (R Z3909 u8 8) u48 48)⟩,⟨Z705,(R u101 Z1940 101),(R u121 Z2973 121),Z4013⟩,⟨(R u92 Z1029 92),(R Z2196 u59 59),Z3327,Z4118⟩,⟨Z1288,Z2475,Z3684,Z1288⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2594,Z3773⟩,⟨(R u65 Z450 65),Z1785,(R u63 Z2824 63),(R Z3956 u14 14)⟩,⟨(R Z774 u80 80),(R (R Z2035 u8 8) u48 48),Z3105,Z4040⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z3517,Z4141⟩⟩,⟨⟨Z88,Z1500,(R u52 Z2652 52),Z3854⟩,⟨Z505,(R u37 Z1878 37),Z2900,(R Z3977 u15 15)⟩,⟨Z905,(R u121 Z2096 121),(R Z3182 u64 64),(R Z4086 u48 48)⟩,⟨(R u85 Z1168 85),Z2359,Z3575,Z4159⟩⟩,⟨⟨(R u12 Z156 12),(R (R (R Z1601 u91 91) u96 96) u127 127),(R u52 Z2672 52),Z3882⟩,⟨(R u16 (R u12 Z576 12) 16),(R u37 Z1910 37),(R u121 Z2933 121),(R Z3999 u48 48)⟩,⟨(R u27 Z956 27),Z2164,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R (R Z4105 u48 48) u100 100)⟩,⟨(R Z1229 u96 96),(R u63 Z2399 63),Z3645,(R Z1229 u96 96)⟩⟩,⟨⟨Z395,Z1729,Z2790,(R Z3914 u8 8)⟩,⟨Z717,(R u37 Z1969 37),(R u121 Z2977 121),Z4021⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2217,Z3336,Z4122⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2485 u80 80),Z3708,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1447,Z2613,Z3799⟩,⟨(R u12 Z463 12),Z1810,Z2842,(R Z3962 u15 15)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2051,(R u63 (R u57 Z3117 57) 63),Z4044⟩,⟨(R u85 Z1111 85),(R u101 Z2316 101),Z3525,Z4145⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1513 32),(R u52 Z2656 52),Z3861⟩,⟨(R u27 (R u12 Z515 12) 27),(R u101 Z1889 101),(R Z2908 u116 116),Z3982⟩,⟨Z923,(R u121 Z2109 121),Z3193,Z4090⟩,⟨(R u32 Z1187 32),Z2366,Z3591,(R u32 Z1187 32)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),Z3886⟩,⟨Z647,(R u101 Z1932 101),(R u121 Z2938 121),Z4003⟩,⟨Z972,Z2168,Z3307,(R Z4109 u100 100)⟩,⟨(R u57 Z1242 57),Z2413,Z3656,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z403 u80 80),Z1756,Z2794,(R Z3942 u14 14)⟩,⟨(R Z721 u80 80),(R u101 Z1985 101),(R u121 Z2981 121),(R Z4025 u48 48)⟩,⟨(R u85 Z1066 85),Z2221,Z3378,Z4127⟩,⟨(R u92 Z1325 92),Z2511,Z3716,(R u92 Z1325 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u27 Z1355 27),Z2586,Z3724⟩,⟨(R u1 Z420 1),(R Z1762 u100 100),Z2803,(R (R Z3949 u14 14) u100 100)⟩,⟨Z764,(R u101 Z1997 101),Z3052,Z4030⟩,⟨(R u21 Z1077 21),Z2261,Z3441,(R Z4133 u48 48)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1482 85),(R Z2644 u116 116),Z3823⟩,⟨Z479,(R u52 Z1821 52),(R u52 Z2860 52),(R (R Z3969 u15 15) u100 100)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2060 u100 100),(R Z3155 u127 127),(R Z4079 u100 100)⟩,⟨(R u21 Z1142 21),Z2329,Z3563,Z4151⟩⟩,⟨⟨(R u65 Z128 65),Z1536,(R u52 Z2661 52),Z3874⟩,⟨(R u27 Z528 27),(R u101 Z1895 101),(R u57 Z2925 57),Z3992⟩,⟨Z930,(R (R Z2140 u44 44) u58 58),Z3207,Z4096⟩,⟨Z1214,Z2371,Z3618,Z1214⟩⟩,⟨⟨Z288,(R u101 (R u65 Z1698 65) 101),Z2753,(R (R Z3906 u8 8) u100 100)⟩,⟨(R Z669 u69 69),(R u101 Z1937 101),(R u121 Z2943 121),Z4010⟩,⟨(R u92 Z1017 92),(R (R Z2193 u44 44) u59 59),Z3321,(R Z4115 u48 48)⟩,⟨(R u121 Z1271 121),Z2466,Z3668,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R Z2591 u116 116),Z3755⟩,⟨(R u65 Z446 65),Z1773,(R u63 Z2814 63),(R Z3953 u14 14)⟩,⟨(R Z771 u80 80),Z2009,(R u92 Z3091 92),Z4037⟩,⟨(R u21 Z1085 21),(R u37 Z2278 37),Z3495,(R Z4137 u48 48)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1490 85),(R u52 Z2649 52),Z3835⟩,⟨Z502,(R Z1840 u44 44),Z2887,(R Z3973 u15 15)⟩,⟨Z901,(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64),Z4083⟩,⟨(R u85 Z1159 85),(R (R Z2353 u14 14) u48 48),Z3570,Z4156⟩⟩,⟨⟨Z141,Z1546,(R u52 Z2665 52),Z3879⟩,⟨(R (R Z559 u76 76) u91 91),(R u101 (R Z1904 u69 69) 101),(R u121 Z2930 121),Z3996⟩,⟨(R u27 Z944 27),Z2152,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4100⟩,⟨Z1221,Z2375,Z3635,Z1221⟩⟩,⟨⟨Z335,Z1723,Z2770,(R Z3910 u8 8)⟩,⟨Z707,(R u101 Z1941 101),(R u121 Z2974 121),Z4014⟩,⟨(R Z1038 u116 116),Z2201,Z3328,Z4119⟩,⟨(R (R Z1310 u28 28) u58 58),Z2482,Z3689,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z35,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),(R u52 Z2600 52),Z3776⟩,⟨Z455,Z1788,Z2829,(R Z3957 u14 14)⟩,⟨(R Z775 u80 80),Z2045,(R u63 (R u57 Z3106 57) 63),(R Z4041 u48 48)⟩,⟨(R u85 Z1107 85),(R u101 Z2310 101),Z3519,Z4142⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1501 32),(R u52 Z2653 52),Z3858⟩,⟨(R Z506 u76 76),(R u37 Z1879 37),Z2905,(R Z3978 u15 15)⟩,⟨Z906,(R u121 Z2100 121),(R (R Z3184 u58 58) u64 64),Z4087⟩,⟨(R u85 Z1170 85),Z2361,Z3578,Z4162⟩⟩,⟨⟨(R u12 Z161 12),(R u32 (R u16 Z1620 16) 32),(R u37 (R u21 Z2710 21) 37),Z3883⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u37 Z1911 37),(R u121 Z2935 121),(R Z4000 u48 48)⟩,⟨Z959,Z2165,Z3301,(R Z4106 u100 100)⟩,⟨(R Z1230 u96 96),(R (R Z2404 u15 15) u48 48),Z3651,(R Z1230 u96 96)⟩⟩,⟨⟨(R Z400 u80 80),Z1732,Z2791,(R Z3915 u8 8)⟩,⟨(R Z718 u80 80),(R u37 Z1970 37),(R u121 Z2978 121),(R Z4022 u100 100)⟩,⟨(R u85 Z1060 85),Z2218,Z3337,(R Z4124 u48 48)⟩,⟨(R u92 Z1316 92),(R Z2486 u80 80),Z3710,(R u92 Z1316 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1470 u31 31),(R Z2620 u59 59),Z3810⟩,⟨Z469,Z1811,Z2851,(R Z3963 u15 15)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2052,(R u63 (R u57 Z3118 57) 63),Z4045⟩,⟨(R u85 Z1112 85),(R u101 Z2317 101),Z3545,Z4146⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1515 32),(R u52 Z2657 52),Z3864⟩,⟨(R u12 Z516 12),(R u101 Z1890 101),Z2909,Z3983⟩,⟨Z924,Z2112,Z3200,Z4091⟩,⟨(R u32 Z1191 32),Z2367,Z3593,(R u32 Z1191 32)⟩⟩,⟨⟨Z247,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),(R (R Z3897 u8 8) u15 15)⟩,⟨Z648,(R u101 Z1933 101),(R u121 Z2939 121),Z4004⟩,⟨Z981,Z2169,(R (R Z3312 u96 96) u127 127),(R Z4110 u100 100)⟩,⟨(R u57 Z1245 57),Z2415,Z3661,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z404 u80 80),Z1757,Z2796,(R Z3943 u14 14)⟩,⟨Z722,(R u101 Z1986 101),(R u121 Z2982 121),Z4026⟩,⟨(R u85 Z1068 85),Z2222,Z3432,Z4128⟩,⟨(R u92 Z1326 92),(R u121 Z2516 121),Z3718,(R u92 Z1326 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
